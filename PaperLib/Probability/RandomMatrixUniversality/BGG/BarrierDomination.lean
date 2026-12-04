/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.TricomiBarrier

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Zero-Constant-Shift Fractional Barrier Domination

Establishes two-sided discrete operator domination of the far-field Tricomi profile
`φ := farPhi w_L w_R S_far y y' y_s` by a **pure** fractional barrier
`b := barrierFn c_b yL' yR'` with **zero additive constant shift** and parameterized amplitude
`c_b := tricomiBarrierCoeff c₀ κ' * M_far * L_0 ^ (1 / 4 : ℝ)` across general window-multiplier
regimes `(α_s, α_w, α_f, α_b)` and error budgets `(ε_bulk, ε_edge)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Probability.RandomMatrixUniversality.BGG.tricomiBarrierCoeff`: parameterized
  barrier amplitude coefficient `max c₀ (1 + tricomiDivK0 κ')`.

## Main results

- `PaperLib.Probability.RandomMatrixUniversality.BGG.one_le_tricomiBarrierCoeff`,
  `PaperLib.Probability.RandomMatrixUniversality.BGG.tricomiBarrierCoeff_pos`:
  uniform lower bound `1 ≤ tricomiBarrierCoeff c₀ κ'` and strict positivity.
- `PaperLib.Probability.RandomMatrixUniversality.BGG.tricomi_zero_const_barrier_dominance`:
  `C³` derivative chains on `[s_L, s_R]` for `φ` and `b`, pointwise `C⁰`/`C¹` bounds for `φ`,
  nonnegativity, wall compatibility `Δ₀ * |b' t| ≤ b t`, sharp interior decay
  `b t ≤ (1 / tricomiRhoLow κ') * c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ)))`,
  and raw and wall-augmented two-sided discrete operator domination.

## References

- P. Bourgade, L. Erdős, and H.-T. Yau, *Universality of general β-ensembles*, Duke Math. J.
  163 (2014), no. 6, 1127–1190, doi:10.1215/00127094-2649752.
- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized
  Wigner matrices*, Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881,
  doi:10.1002/cpa.21624.
- F. W. King, *Hilbert Transforms*, Cambridge University Press, 2009,
  doi:10.1017/cbo9780511721458.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Real
open scoped Topology BigOperators

namespace PaperLib.Probability.RandomMatrixUniversality.BGG

/-! ### 1. Explicit amplitude constant -/

/-- Parameterized barrier amplitude coefficient `max c₀ (1 + tricomiDivK0 κ')` for the
zero-constant-shift fractional barrier `barrierFn c_b yL' yR'`. -/
@[expose] def tricomiBarrierCoeff (c₀ κ' : ℝ) : ℝ :=
  max c₀ (1 + tricomiDivK0 κ')

/-- Uniform lower bound `1 ≤ tricomiBarrierCoeff c₀ κ'`. -/
theorem one_le_tricomiBarrierCoeff (c₀ κ' : ℝ) : 1 ≤ tricomiBarrierCoeff c₀ κ' := by
  have hK0 : 0 ≤ tricomiDivK0 κ' := by
    rw [tricomiDivK0_def, tricomiRhoLow_def]
    positivity
  exact (le_add_of_nonneg_right hK0).trans (le_max_right _ _)

/-- Strict positivity of `tricomiBarrierCoeff c₀ κ'`. -/
theorem tricomiBarrierCoeff_pos (c₀ κ' : ℝ) : 0 < tricomiBarrierCoeff c₀ κ' :=
  lt_of_lt_of_le zero_lt_one (one_le_tricomiBarrierCoeff c₀ κ')

example : tricomiBarrierCoeff 256 0 = 256 := by
  simp [tricomiBarrierCoeff, tricomiDivK0_def, tricomiRhoLow_def]

/-! ### 2. Private geometric and scalar algebraic helpers -/

/-- Strict positivity of the semicircle-cell spacing scale `w = (2π / √(κ'π/2)) / N`. -/
private lemma tricomi_w_pos {N : ℕ} (hN : 1 ≤ N) {κ' : ℝ} (hκ' : 0 < κ') :
    0 < (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ) := by
  have : 0 < Real.sqrt (κ' * Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  positivity

/-- Confinement of `[w_L - δ, w_R + δ]` inside `[-2 + c, 2 - c]` from semicircle CDF margins
`q ≤ cdf (semicircleReal 0 1) w_L` and `cdf (semicircleReal 0 1) w_R ≤ 1 - q`. -/
private lemma window_bulk_margin_dom {q δ c w_L w_R : ℝ}
    (hq : 0 < q)
    (hwL_cdf : q ≤ cdf (TauCeti.Probability.semicircleReal 0 1) w_L)
    (hwR_cdf : cdf (TauCeti.Probability.semicircleReal 0 1) w_R ≤ 1 - q)
    (hcap : c + δ ≤ Real.pi * q) :
    -2 + c ≤ w_L - δ ∧ w_R + δ ≤ 2 - c := by
  have hcdf_neg2 : cdf (TauCeti.Probability.semicircleReal 0 1) (-2) = 0 := by simp
  have hcdf_pos2 : cdf (TauCeti.Probability.semicircleReal 0 1) 2 = 1 := by simp
  constructor
  · have hwL_ge : (-2 : ℝ) ≤ w_L := by
      by_contra hlt; push Not at hlt
      have h0 : cdf (TauCeti.Probability.semicircleReal 0 1) w_L = 0 := by
        have hle := (cdf (TauCeti.Probability.semicircleReal 0 1)).mono hlt.le
        have hnn : 0 ≤ cdf (TauCeti.Probability.semicircleReal 0 1) w_L := cdf_nonneg _ _
        linarith only [hle, hcdf_neg2, hnn]
      linarith only [hwL_cdf, h0, hq]
    have hdiff := cdf_semicircle_sub_le hwL_ge
    rw [hcdf_neg2, sub_zero] at hdiff
    have hmul := mul_le_mul_of_nonneg_left (hwL_cdf.trans hdiff) Real.pi_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at hmul
    linarith only [hmul, hcap]
  · have hwR_le : w_R ≤ (2 : ℝ) := by
      by_contra hgt; push Not at hgt
      have h1 : cdf (TauCeti.Probability.semicircleReal 0 1) w_R = 1 := by
        have hge := (cdf (TauCeti.Probability.semicircleReal 0 1)).mono hgt.le
        have hle1 : cdf (TauCeti.Probability.semicircleReal 0 1) w_R ≤ 1 := cdf_le_one _ _
        linarith only [hge, hcdf_pos2, hle1]
      linarith only [hwR_cdf, h1, hq]
    have hdiff := cdf_semicircle_sub_le hwR_le
    rw [hcdf_pos2] at hdiff
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith only [hwR_cdf, hdiff] : q ≤ Real.pi⁻¹ * (2 - w_R)) Real.pi_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at hmul
    linarith only [hmul, hcap]

/-- Pure scalar helper combining bulk and edge operator approximation bounds for two test profiles
with envelopes `M_f` and `M_b` and relative boundary-distance ratio `Dy ≤ r_D * Dw` into
`(B_bulk + B_edge) * N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ))`. -/
private lemma zero_const_err_combine_le
    {N R L0 M_f M_b k0 k1f k2f k3f k1b k2b k3b Llog Dw Dy E m_e
      w0 w1a w1b w2 w3 ce0 ce1 r_D B_bulk B_edge : ℝ}
    (hN : 0 < N) (hR : 0 ≤ R) (hL0 : 0 < L0) (hMf : 0 ≤ M_f) (hMb : 0 ≤ M_b)
    (hk0 : 0 ≤ k0) (hk1f : 0 ≤ k1f) (hk2f : 0 ≤ k2f) (hk3f : 0 ≤ k3f)
    (hk1b : 0 ≤ k1b) (hk2b : 0 ≤ k2b) (hk3b : 0 ≤ k3b)
    (hLlog : 0 ≤ Llog) (hDw : 0 < Dw) (hDy : 0 < Dy)
    (hDy_L : L0 ≤ Dy) (hDy4 : Dy ≤ 4) (hDy_rw : Dy ≤ r_D * Dw)
    (hE : 0 ≤ E) (hme : 0 < m_e)
    (hw0 : 0 ≤ w0) (hw1a : 0 ≤ w1a) (hw1b : 0 ≤ w1b) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hce0 : 0 ≤ ce0) (hce1 : 0 ≤ ce1)
    (hbulk : (r_D ^ 2 * (w0 * k0 + (w1a + w1b) * k1f + w2 * k2f + w3 * k3f) * M_f +
        (w0 * k0 + (w1a + w1b) * k1b + w2 * k2b + w3 * k3b) * M_b) *
        (R / L0) * (1 + Llog) ≤ B_bulk)
    (hedge : (((8 * ce0 * k0 / m_e + 2 * r_D * ce1 * k1f) * M_f +
        (8 * ce0 * k0 / m_e + 2 * ce1 * k1b) * M_b) / m_e ^ 2) *
        (E / (N * L0 ^ (1 / 4 : ℝ))) ≤ B_edge) :
    (N * R * (w0 * (k0 * M_f) + (w1a + w1b * Llog) * (k1f * M_f) +
        w2 * (k2f * M_f) + w3 * (k3f * M_f)) / Dw ^ 2 +
      ce0 * E / m_e ^ 3 * (k0 * M_f) + ce1 * E / m_e ^ 2 * (k1f * M_f / Dw)) +
    (N * R * (w0 * (k0 * M_b) + (w1a + w1b * Llog) * (k1b * M_b) +
        w2 * (k2b * M_b) + w3 * (k3b * M_b)) / Dy ^ 2 +
      ce0 * E / m_e ^ 3 * (k0 * M_b) + ce1 * E / m_e ^ 2 * (k1b * M_b / Dy)) ≤
      (B_bulk + B_edge) * N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) := by
  have hrD_pos : 0 < r_D := by nlinarith only [hDy, hDw, hDy_rw]
  have hDw_inv1 : 1 / Dw ≤ r_D / Dy := by
    calc 1 / Dw = r_D / (r_D * Dw) := by field_simp [hrD_pos.ne']
      _ ≤ r_D / Dy := div_le_div_of_nonneg_left hrD_pos.le hDy hDy_rw
  have hDw_inv2 : 1 / Dw ^ 2 ≤ r_D ^ 2 / Dy ^ 2 := by
    have hsq : Dy ^ 2 ≤ (r_D * Dw) ^ 2 := pow_le_pow_left₀ hDy.le hDy_rw 2
    calc 1 / Dw ^ 2 = r_D ^ 2 / (r_D * Dw) ^ 2 := by field_simp [hrD_pos.ne']
      _ ≤ r_D ^ 2 / Dy ^ 2 := div_le_div_of_nonneg_left (sq_nonneg r_D) (sq_pos_of_pos hDy) hsq
  have hDy_rpow := inv_sq_le_rpow_five_fourths hL0 hDy_L
  have hDy_edge := rpow_neg_five_fourths_bounds hDy hDy4
  have hL_id : L0 * L0 ^ (-(3 / 4 : ℝ)) = L0 ^ (1 / 4 : ℝ) := by
    rw [show L0 * L0 ^ (-(3 / 4 : ℝ)) = L0 ^ (1 : ℝ) * L0 ^ (-(3 / 4 : ℝ)) by
      rw [Real.rpow_one], ← Real.rpow_add hL0]; norm_num
  have h1_w1 : w1a + w1b * Llog ≤ (w1a + w1b) * (1 + Llog) := by
    nlinarith only [hw1a, hw1b, hLlog]
  set cf := w0 * k0 + (w1a + w1b) * k1f + w2 * k2f + w3 * k3f
  set cb := w0 * k0 + (w1a + w1b) * k1b + w2 * k2b + w3 * k3b
  have hcf_nn : 0 ≤ cf := by dsimp only [cf]; positivity
  have hcb_nn : 0 ≤ cb := by dsimp only [cb]; positivity
  have hlin_num : ∀ (k1 k2 k3 M : ℝ), 0 ≤ k1 → 0 ≤ k2 → 0 ≤ k3 → 0 ≤ M →
      w0 * (k0 * M) + (w1a + w1b * Llog) * (k1 * M) + w2 * (k2 * M) + w3 * (k3 * M) ≤
        (w0 * k0 + (w1a + w1b) * k1 + w2 * k2 + w3 * k3) * M * (1 + Llog) := by
    intro k1 k2 k3 M hk1 hk2 hk3 hM
    have ha := mul_le_mul_of_nonneg_right h1_w1 hk1
    have hb : 0 ≤ (w0 * k0 + w2 * k2 + w3 * k3) * Llog := by positivity
    have h0 : w0 * k0 + (w1a + w1b * Llog) * k1 + w2 * k2 + w3 * k3 ≤
        (w0 * k0 + (w1a + w1b) * k1 + w2 * k2 + w3 * k3) * (1 + Llog) := by
      linarith only [ha, hb, show (w0 * k0 + (w1a + w1b) * k1 + w2 * k2 + w3 * k3) * (1 + Llog) =
        w0 * k0 + (w1a + w1b) * (1 + Llog) * k1 + w2 * k2 + w3 * k3 +
          (w0 * k0 + w2 * k2 + w3 * k3) * Llog by ring]
    calc w0 * (k0 * M) + (w1a + w1b * Llog) * (k1 * M) + w2 * (k2 * M) + w3 * (k3 * M)
        = (w0 * k0 + (w1a + w1b * Llog) * k1 + w2 * k2 + w3 * k3) * M := by ring
      _ ≤ ((w0 * k0 + (w1a + w1b) * k1 + w2 * k2 + w3 * k3) * (1 + Llog)) * M :=
          mul_le_mul_of_nonneg_right h0 hM
      _ = (w0 * k0 + (w1a + w1b) * k1 + w2 * k2 + w3 * k3) * M * (1 + Llog) := by ring
  have hf_num := hlin_num k1f k2f k3f M_f hk1f hk2f hk3f hMf
  have hb_num := hlin_num k1b k2b k3b M_b hk1b hk2b hk3b hMb
  have hbulk1 : (w0 * (k0 * M_f) + (w1a + w1b * Llog) * (k1f * M_f) +
      w2 * (k2f * M_f) + w3 * (k3f * M_f)) / Dw ^ 2 ≤ r_D ^ 2 * cf * M_f * (1 + Llog) / Dy ^ 2 := by
    rw [div_eq_mul_inv, show (Dw ^ 2)⁻¹ = 1 / Dw ^ 2 by rw [one_div]]
    exact (mul_le_mul hf_num hDw_inv2 (by positivity) (by positivity)).trans_eq (by ring)
  have hbulk2 : (w0 * (k0 * M_b) + (w1a + w1b * Llog) * (k1b * M_b) +
      w2 * (k2b * M_b) + w3 * (k3b * M_b)) / Dy ^ 2 ≤ cb * M_b * (1 + Llog) / Dy ^ 2 :=
    div_le_div_of_nonneg_right hb_num (sq_nonneg Dy)
  have hL14_pos : 0 < L0 ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hDy54_nn : 0 ≤ Dy ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg hDy.le _
  have hbulk_tot :
      N * R * (w0 * (k0 * M_f) + (w1a + w1b * Llog) * (k1f * M_f) +
        w2 * (k2f * M_f) + w3 * (k3f * M_f)) / Dw ^ 2 +
      N * R * (w0 * (k0 * M_b) + (w1a + w1b * Llog) * (k1b * M_b) +
        w2 * (k2b * M_b) + w3 * (k3b * M_b)) / Dy ^ 2 ≤
      B_bulk * N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) := by
    have hs : _ ≤ (r_D ^ 2 * cf * M_f + cb * M_b) * (1 + Llog) * (1 / Dy ^ 2) :=
      (add_le_add hbulk1 hbulk2).trans_eq (by ring)
    calc _ = N * R * _ := by ring
      _ ≤ N * R * ((r_D ^ 2 * cf * M_f + cb * M_b) * (1 + Llog) * (1 / Dy ^ 2)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ N * R * ((r_D ^ 2 * cf * M_f + cb * M_b) * (1 + Llog) *
            (L0 ^ (-(3 / 4 : ℝ)) * Dy ^ (-(5 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDy_rpow (by positivity))
            (by positivity)
      _ = ((r_D ^ 2 * cf * M_f + cb * M_b) * (R / L0) * (1 + Llog)) *
            (N * (L0 * L0 ^ (-(3 / 4 : ℝ))) * Dy ^ (-(5 / 4 : ℝ))) := by field_simp [hL0.ne']
      _ = ((r_D ^ 2 * cf * M_f + cb * M_b) * (R / L0) * (1 + Llog)) *
            (N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ))) := by rw [hL_id]
      _ ≤ B_bulk * (N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right hbulk (by positivity)
      _ = B_bulk * N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) := by ring
  have hf1_d : 1 / Dw ≤ 2 * r_D * Dy ^ (-(5 / 4 : ℝ)) :=
    hDw_inv1.trans (by
      rw [div_eq_mul_inv, ← one_div]
      exact (mul_le_mul_of_nonneg_left hDy_edge.2 hrD_pos.le).trans_eq (by ring))
  have h_edge_pair : ∀ (k1 M Dinv c1 : ℝ), 0 ≤ M → 0 ≤ k1 → 0 ≤ c1 →
      Dinv ≤ c1 * Dy ^ (-(5 / 4 : ℝ)) →
      ce0 * E / m_e ^ 3 * (k0 * M) + ce1 * E / m_e ^ 2 * (k1 * M * Dinv) ≤
        ((8 * ce0 * k0 / m_e + c1 * ce1 * k1) * M) / m_e ^ 2 * E * Dy ^ (-(5 / 4 : ℝ)) := by
    intro k1 M Dinv c1 hM hk1 hc1 hDinv
    have htA : ce0 * E / m_e ^ 3 * (k0 * M) ≤
        (8 * ce0 * k0 / m_e * M) / m_e ^ 2 * E * Dy ^ (-(5 / 4 : ℝ)) :=
      (show ce0 * E / m_e ^ 3 * (k0 * M) = (ce0 * k0 / m_e * M) / m_e ^ 2 * E * 1 by ring).trans_le
        ((mul_le_mul_of_nonneg_left hDy_edge.1 (by positivity)).trans_eq (by ring))
    have htB : ce1 * E / m_e ^ 2 * (k1 * M * Dinv) ≤
        (c1 * ce1 * k1 * M) / m_e ^ 2 * E * Dy ^ (-(5 / 4 : ℝ)) :=
      (show ce1 * E / m_e ^ 2 * (k1 * M * Dinv) =
          (ce1 * k1 * M) / m_e ^ 2 * E * Dinv by ring).trans_le
        ((mul_le_mul_of_nonneg_left hDinv (by positivity)).trans_eq (by ring))
    linarith only [htA, htB, show (8 * ce0 * k0 / m_e * M) / m_e ^ 2 * E * Dy ^ (-(5 / 4 : ℝ)) +
        (c1 * ce1 * k1 * M) / m_e ^ 2 * E * Dy ^ (-(5 / 4 : ℝ)) =
      ((8 * ce0 * k0 / m_e + c1 * ce1 * k1) * M) / m_e ^ 2 * E * Dy ^ (-(5 / 4 : ℝ)) by ring]
  have ht_f := h_edge_pair k1f M_f (1 / Dw) (2 * r_D) hMf hk1f (by positivity) hf1_d
  have ht_b := h_edge_pair k1b M_b (1 / Dy) 2 hMb hk1b zero_le_two hDy_edge.2
  rw [one_div, ← div_eq_mul_inv] at ht_f ht_b
  have hedge_tot :
      (ce0 * E / m_e ^ 3 * (k0 * M_f) + ce1 * E / m_e ^ 2 * (k1f * M_f / Dw)) +
      (ce0 * E / m_e ^ 3 * (k0 * M_b) + ce1 * E / m_e ^ 2 * (k1b * M_b / Dy)) ≤
      B_edge * N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) := by
    have hsum :
        (ce0 * E / m_e ^ 3 * (k0 * M_f) + ce1 * E / m_e ^ 2 * (k1f * M_f / Dw)) +
        (ce0 * E / m_e ^ 3 * (k0 * M_b) + ce1 * E / m_e ^ 2 * (k1b * M_b / Dy)) ≤
        (((8 * ce0 * k0 / m_e + 2 * r_D * ce1 * k1f) * M_f +
          (8 * ce0 * k0 / m_e + 2 * ce1 * k1b) * M_b) / m_e ^ 2) * E * Dy ^ (-(5 / 4 : ℝ)) := by
      linarith only [ht_f, ht_b, show
        ((8 * ce0 * k0 / m_e + 2 * r_D * ce1 * k1f) * M_f) / m_e ^ 2 * E * Dy ^ (-(5 / 4 : ℝ)) +
        ((8 * ce0 * k0 / m_e + 2 * ce1 * k1b) * M_b) / m_e ^ 2 * E * Dy ^ (-(5 / 4 : ℝ)) =
        (((8 * ce0 * k0 / m_e + 2 * r_D * ce1 * k1f) * M_f +
          (8 * ce0 * k0 / m_e + 2 * ce1 * k1b) * M_b) / m_e ^ 2) * E * Dy ^ (-(5 / 4 : ℝ)) by
        ring]
    calc _ ≤ _ := hsum
      _ = ((((8 * ce0 * k0 / m_e + 2 * r_D * ce1 * k1f) * M_f +
            (8 * ce0 * k0 / m_e + 2 * ce1 * k1b) * M_b) / m_e ^ 2) *
            (E / (N * L0 ^ (1 / 4 : ℝ)))) *
            (N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ))) := by field_simp [hN.ne', hL14_pos.ne']
      _ ≤ B_edge * (N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right hedge (by positivity)
      _ = B_edge * N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) := by ring
  linarith only [hbulk_tot, hedge_tot,
    show B_bulk * N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) +
        B_edge * N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) =
      (B_bulk + B_edge) * N * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) by ring]

/-- Pure scalar final assembly proving two-sided domination `|A - d_op_f| ≤ d_op_b`. -/
private lemma zero_const_final_algebra
    {A sum_far sum_in_y sum_mid d_op_f c_op_f e_in_f tailL tailR
      d_op_b c_op_b e_in_b B_f B_b θ_mt θ_err θ_cb W : ℝ}
    (hW : 0 ≤ W) (hθ : θ_mt + θ_err ≤ θ_cb)
    (hA : A = sum_far + sum_in_y + sum_mid)
    (hcf : c_op_f = sum_far + tailL + tailR)
    (he_in : |sum_in_y - e_in_f| ≤ e_in_b)
    (herr_f : |d_op_f - c_op_f - e_in_f| ≤ B_f)
    (herr_b : |d_op_b - c_op_b - e_in_b| ≤ B_b)
    (hmid_tail : |sum_mid| + (|tailL| + |tailR|) ≤ θ_mt * W)
    (herr_sum : B_f + B_b ≤ θ_err * W)
    (hcb : θ_cb * W ≤ c_op_b) :
    |A - d_op_f| ≤ d_op_b := by
  have hid : A - d_op_f = (sum_in_y - e_in_f) + sum_mid - tailL - tailR -
      (d_op_f - c_op_f - e_in_f) := by
    rw [hA, hcf]; ring
  have htri : |A - d_op_f| ≤ |sum_in_y - e_in_f| + |sum_mid| + |tailL| + |tailR| +
      |d_op_f - c_op_f - e_in_f| := by
    rw [hid]
    have h1 := abs_sub ((sum_in_y - e_in_f) + sum_mid - tailL - tailR)
      (d_op_f - c_op_f - e_in_f)
    have h2 := abs_sub ((sum_in_y - e_in_f) + sum_mid - tailL) tailR
    have h3 := abs_sub ((sum_in_y - e_in_f) + sum_mid) tailL
    have h4 := abs_add_le (sum_in_y - e_in_f) sum_mid
    linarith only [h1, h2, h3, h4]
  have hb_lo := (abs_le.mp herr_b).1
  have hθW : (θ_mt + θ_err) * W ≤ θ_cb * W := mul_le_mul_of_nonneg_right hθ hW
  linarith only [htri, he_in, herr_f, hb_lo, hmid_tail, herr_sum, hcb, hθW]

/-- Elementary lower bound on the pure fractional barrier in a boundary strip of width `w`:
`Real.pi * A * w ^ (-(1 / 4 : ℝ)) ≤ barrierFn A yL' yR' t`. -/
private lemma barrierFn_ge_coeff_of_strip {A yL' yR' w t : ℝ}
    (hA : 0 ≤ A) (hw : 0 < w)
    (ht_bar : t ∈ Ioo yL' yR') (ht_sc : t ∈ Ioo (-2 : ℝ) 2)
    (ht_strip : t - yL' ≤ w ∨ yR' - t ≤ w) :
    Real.pi * A * w ^ (-(1 / 4 : ℝ)) ≤ barrierFn A yL' yR' t := by
  have hsum_ge : w ^ (-(1 / 4 : ℝ)) ≤
      (t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ)) := by
    rcases ht_strip with hL | hR
    · have hle : w ^ (-(1 / 4 : ℝ)) ≤ (t - yL') ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht_bar.1) hL (by norm_num)
      have hnn : 0 ≤ (yR' - t) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_nonneg (sub_pos.mpr ht_bar.2).le _
      linarith only [hle, hnn]
    · have hle : w ^ (-(1 / 4 : ℝ)) ≤ (yR' - t) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht_bar.2) hR (by norm_num)
      have hnn : 0 ≤ (t - yL') ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_nonneg (sub_pos.mpr ht_bar.1).le _
      linarith only [hle, hnn]
  have hbarr_ge : A * w ^ (-(1 / 4 : ℝ)) ≤ barrG A yL' yR' t := by
    rw [barrG_def, fracBarrierL_def, fracBarrierR_def]
    exact mul_le_mul_of_nonneg_left hsum_ge hA
  have hρ_pos : 0 < stdSemicircleDensity t := stdSemicircleDensity_pos_iff.mpr ht_sc
  have hρ_le : stdSemicircleDensity t ≤ Real.pi⁻¹ := stdSemicircleDensity_le_inv_pi t
  have hinv_ge : Real.pi ≤ (stdSemicircleDensity t)⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hρ_pos hρ_le
  rw [barrierFn_def, div_eq_mul_inv]
  have hAw_nn : 0 ≤ A * w ^ (-(1 / 4 : ℝ)) := mul_nonneg hA (Real.rpow_nonneg hw.le _)
  calc Real.pi * A * w ^ (-(1 / 4 : ℝ))
      = (A * w ^ (-(1 / 4 : ℝ))) * Real.pi := by ring
    _ ≤ barrG A yL' yR' t * (stdSemicircleDensity t)⁻¹ :=
        mul_le_mul hbarr_ge hinv_ge Real.pi_pos.le (hAw_nn.trans hbarr_ge)

/-- Shared cardinality bound for a strip of particles whose classical locations lie in
`[lo - Δ_b, hi + Δ_b]`. -/
private lemma card_strip_le_of_injOn {ι : Type*}
    {N : ℕ} (hN1 : 1 ≤ N) (idx : ι → Fin N) (hidx : Function.Injective idx)
    {L_0 lo hi Δ_b W_mid c_card : ℝ}
    (hL0 : 0 < L_0) (hΔb : 0 ≤ Δ_b) (hc_card : 0 ≤ c_card)
    (hW : (hi - lo) + 2 * Δ_b ≤ W_mid)
    (hcard_bound : 1 + W_mid * (N : ℝ) / Real.pi ≤ c_card * (N : ℝ) * L_0)
    (y_s : ι → ℝ) (S : Finset ι)
    (hS : ∀ r ∈ S, lo ≤ y_s r ∧ y_s r ≤ hi ∧ |y_s r - classicalIncLoc N (idx r)| ≤ Δ_b) :
    (S.card : ℝ) ≤ c_card * (N : ℝ) * L_0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  by_cases hne : S.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hne
    have hr₀_b := hS r₀ hr₀
    set T := Finset.univ.filter fun m : Fin N ↦
      lo - Δ_b ≤ classicalIncLoc N m ∧ classicalIncLoc N m ≤ hi + Δ_b
    have hmap : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn idx ?_ (fun _ _ _ _ heq ↦ hidx heq)
      intro r hr
      have ⟨hlo, hhi, hrig⟩ := hS r hr
      have hrb := abs_le.mp hrig
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by linarith only [hlo, hrb.2], by linarith only [hhi, hrb.1]⟩
    have hT := card_classicalIncLoc_mem_Icc_le hN1 (a := lo - Δ_b) (b := hi + Δ_b)
      (by linarith only [hr₀_b.1, hr₀_b.2.1, hΔb])
    have hW_le : ((hi + Δ_b) - (lo - Δ_b)) * (N : ℝ) / Real.pi ≤
        W_mid * (N : ℝ) / Real.pi := by
      have hlen : (hi + Δ_b) - (lo - Δ_b) ≤ W_mid := by linarith only [hW]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlen hN_pos.le) Real.pi_pos.le
    calc (S.card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hmap
      _ ≤ 1 + ((hi + Δ_b) - (lo - Δ_b)) * (N : ℝ) / Real.pi := hT
      _ ≤ 1 + W_mid * (N : ℝ) / Real.pi := by linarith only [hW_le]
      _ ≤ c_card * (N : ℝ) * L_0 := hcard_bound
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Cardinality + denominator bound on the middle strips
`S_mid := (Finset.univ \ S_far) \ E_in` over an injective index embedding `idx : ι → Fin N`. -/
private lemma sum_mid_strip_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (hN1 : 1 ≤ N) (idx : ι → Fin N) (hidx : Function.Injective idx)
    {L_0 s_L s_R w_L_far w_R_far yL' yR' x Δ_b W_mid B_diff c_card ρ_den : ℝ}
    (hL0 : 0 < L_0) (hΔb : 0 ≤ Δ_b) (hB_diff : 0 ≤ B_diff) (hc_card : 0 ≤ c_card)
    (hsL_x : s_L < x) (hx_sR : x < s_R)
    (hsL_len : (s_L - w_L_far) + 2 * Δ_b ≤ W_mid)
    (hsR_len : (w_R_far - s_R) + 2 * Δ_b ≤ W_mid)
    (hcard_bound : 1 + W_mid * (N : ℝ) / Real.pi ≤ c_card * (N : ℝ) * L_0)
    (hdenL : x - yL' ≤ ρ_den * (x - s_L)) (hdenR : yR' - x ≤ ρ_den * (s_R - x))
    (hdL : L_0 ≤ x - yL') (hdR : L_0 ≤ yR' - x)
    (y y' y_s : ι → ℝ) (S_far E_in : Finset ι)
    (hS_far : ∀ r : ι, r ∈ S_far ↔ y_s r ≤ w_L_far ∨ w_R_far ≤ y_s r)
    (hE_in : ∀ r : ι, r ∈ E_in ↔ s_L < y_s r ∧ y_s r < s_R)
    (hmid_diff : ∀ r : ι, r ∉ S_far → |y' r - y r| ≤ B_diff)
    (hmid_rig : ∀ r : ι, r ∉ S_far → |y_s r - classicalIncLoc N (idx r)| ≤ Δ_b) :
    |∑ r ∈ (Finset.univ \ S_far) \ E_in, (y' r - y r) / (x - y_s r) ^ 2| ≤
      c_card * ρ_den ^ 2 * B_diff * (N : ℝ) * L_0 ^ (1 / 4 : ℝ) *
        ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ))) := by
  have hρ_pos : 0 < ρ_den := by nlinarith only [hL0, hdL, hsL_x, hdenL]
  have hL_id : L_0 * L_0 ^ (-(3 / 4 : ℝ)) = L_0 ^ (1 / 4 : ℝ) := by
    rw [show L_0 * L_0 ^ (-(3 / 4 : ℝ)) = L_0 ^ (1 : ℝ) * L_0 ^ (-(3 / 4 : ℝ)) by
      rw [Real.rpow_one], ← Real.rpow_add hL0]; norm_num
  set S_mid := (Finset.univ \ S_far) \ E_in
  set S_L := S_mid.filter fun r ↦ y_s r ≤ s_L
  set S_R := S_mid.filter fun r ↦ s_R ≤ y_s r
  have hdisj : Disjoint S_L S_R := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    linarith only [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, hsL_x, hx_sR]
  have hunion : S_mid = S_L ∪ S_R := by
    ext r; simp only [Finset.mem_union, S_L, S_R, Finset.mem_filter]
    refine ⟨fun hr ↦ ?_, by rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr⟩
    have hnotE : r ∉ E_in := (Finset.mem_sdiff.mp hr).2
    rcases not_and_or.mp (by rwa [hE_in] at hnotE) with h1 | h2
    · exact Or.inl ⟨hr, not_lt.mp h1⟩
    · exact Or.inr ⟨hr, not_lt.mp h2⟩
  have hcardL : (S_L.card : ℝ) ≤ c_card * (N : ℝ) * L_0 :=
    card_strip_le_of_injOn hN1 idx hidx hL0 hΔb hc_card hsL_len hcard_bound y_s S_L fun r hr ↦ by
      have hr_nf : r ∉ S_far :=
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).2
      have hgt : w_L_far < y_s r := by
        by_contra hle; push Not at hle; exact hr_nf ((hS_far r).mpr (Or.inl hle))
      exact ⟨hgt.le, (Finset.mem_filter.mp hr).2, hmid_rig r hr_nf⟩
  have hcardR : (S_R.card : ℝ) ≤ c_card * (N : ℝ) * L_0 :=
    card_strip_le_of_injOn hN1 idx hidx hL0 hΔb hc_card hsR_len hcard_bound y_s S_R fun r hr ↦ by
      have hr_nf : r ∉ S_far :=
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).2
      have hlt : y_s r < w_R_far := by
        by_contra hge; push Not at hge; exact hr_nf ((hS_far r).mpr (Or.inr hge))
      exact ⟨(Finset.mem_filter.mp hr).2, hlt.le, hmid_rig r hr_nf⟩
  have hbd_side : ∀ (S : Finset ι) (d : ℝ), L_0 ≤ d →
      (S.card : ℝ) ≤ c_card * (N : ℝ) * L_0 →
      (∀ r ∈ S, r ∉ S_far ∧ (d / ρ_den) ^ 2 ≤ (x - y_s r) ^ 2) →
      ∑ r ∈ S, |(y' r - y r) / (x - y_s r) ^ 2| ≤
        c_card * ρ_den ^ 2 * B_diff * (N : ℝ) * L_0 ^ (1 / 4 : ℝ) * d ^ (-(5 / 4 : ℝ)) := by
    intro S d hdL hcard hS
    have hd_pos : 0 < d := lt_of_lt_of_le hL0 hdL
    have hinv := inv_sq_le_rpow_five_fourths (d := d) hL0 hdL
    have hterm : ∀ r ∈ S, |(y' r - y r) / (x - y_s r) ^ 2| ≤
        ρ_den ^ 2 * B_diff * L_0 ^ (-(3 / 4 : ℝ)) * d ^ (-(5 / 4 : ℝ)) := by
      intro r hr
      have ⟨hr_nf, hsq⟩ := hS r hr
      have hrec : 1 / (x - y_s r) ^ 2 ≤ ρ_den ^ 2 * (1 / d ^ 2) :=
        (div_le_div_of_nonneg_left zero_le_one (by positivity) hsq).trans_eq
          (by field_simp [hd_pos.ne', hρ_pos.ne'])
      rw [abs_div, abs_of_nonneg (sq_nonneg (x - y_s r)), div_eq_mul_inv,
        show ((x - y_s r) ^ 2)⁻¹ = 1 / (x - y_s r) ^ 2 by rw [one_div]]
      calc |y' r - y r| * (1 / (x - y_s r) ^ 2)
          ≤ B_diff * (ρ_den ^ 2 * (1 / d ^ 2)) :=
            mul_le_mul (hmid_diff r hr_nf) hrec (by positivity) hB_diff
        _ ≤ B_diff * (ρ_den ^ 2 * (L_0 ^ (-(3 / 4 : ℝ)) * d ^ (-(5 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (sq_nonneg ρ_den)) hB_diff
        _ = ρ_den ^ 2 * B_diff * L_0 ^ (-(3 / 4 : ℝ)) * d ^ (-(5 / 4 : ℝ)) := by ring
    calc ∑ r ∈ S, |(y' r - y r) / (x - y_s r) ^ 2|
        ≤ (S.card : ℝ) * (ρ_den ^ 2 * B_diff * L_0 ^ (-(3 / 4 : ℝ)) * d ^ (-(5 / 4 : ℝ))) :=
          (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (c_card * (N : ℝ) * L_0) *
            (ρ_den ^ 2 * B_diff * L_0 ^ (-(3 / 4 : ℝ)) * d ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by
            have := Real.rpow_nonneg hL0.le (-(3 / 4 : ℝ))
            have := Real.rpow_nonneg hd_pos.le (-(5 / 4 : ℝ)); positivity)
      _ = c_card * ρ_den ^ 2 * B_diff * (N : ℝ) * (L_0 * L_0 ^ (-(3 / 4 : ℝ))) *
            d ^ (-(5 / 4 : ℝ)) := by ring
      _ = c_card * ρ_den ^ 2 * B_diff * (N : ℝ) * L_0 ^ (1 / 4 : ℝ) * d ^ (-(5 / 4 : ℝ)) := by
          rw [hL_id]
  have hbdL := hbd_side S_L (x - yL') hdL hcardL fun r hr ↦ by
    refine ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).2, ?_⟩
    have h1 : (x - yL') / ρ_den ≤ x - s_L := (div_le_iff₀' hρ_pos).mpr hdenL
    exact pow_le_pow_left₀ (div_nonneg (by linarith only [hdL, hL0]) hρ_pos.le)
      (by linarith only [h1, (Finset.mem_filter.mp hr).2]) 2
  have hbdR := hbd_side S_R (yR' - x) hdR hcardR fun r hr ↦ by
    refine ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).2, ?_⟩
    have h1 : (yR' - x) / ρ_den ≤ s_R - x := (div_le_iff₀' hρ_pos).mpr hdenR
    rw [show (x - y_s r) ^ 2 = (y_s r - x) ^ 2 by ring]
    exact pow_le_pow_left₀ (div_nonneg (by linarith only [hdR, hL0]) hρ_pos.le)
      (by linarith only [h1, (Finset.mem_filter.mp hr).2]) 2
  calc |∑ r ∈ S_mid, (y' r - y r) / (x - y_s r) ^ 2|
      ≤ (∑ r ∈ S_L, |(y' r - y r) / (x - y_s r) ^ 2|) +
          ∑ r ∈ S_R, |(y' r - y r) / (x - y_s r) ^ 2| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (by rw [hunion, Finset.sum_union hdisj])
    _ ≤ c_card * ρ_den ^ 2 * B_diff * (N : ℝ) * L_0 ^ (1 / 4 : ℝ) * (x - yL') ^ (-(5 / 4 : ℝ)) +
          c_card * ρ_den ^ 2 * B_diff * (N : ℝ) * L_0 ^ (1 / 4 : ℝ) *
            (yR' - x) ^ (-(5 / 4 : ℝ)) := add_le_add hbdL hbdR
    _ = _ := by ring

/-- Specialized combination of the `farPhi` and `barrierFn` discretization error bounds into
the normalized `S_pow` budget `C_b * ((ε_bulk + ε_edge) / 64) * W`. -/
private lemma tricomi_zero_const_err_W
    {N : ℕ} (hN1 : 1 ≤ N)
    {κ' τ Δ_b L_0 C_b M_far ε_bulk ε_edge Dw Dy dL dR err_f err_b : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hΔb : 0 < Δ_b) (hL0 : 0 < L_0)
    (hCb : 64 ≤ C_b) (hMfar : 0 < M_far) (hε_bulk : 0 ≤ ε_bulk) (hε_edge : 0 ≤ ε_edge)
    (hDw : 0 < Dw) (hDy : 0 < Dy) (hDy_L : L_0 ≤ Dy) (hDy4 : Dy ≤ 4) (hDy2w : Dy ≤ 2 * Dw)
    (hdL : 0 ≤ dL) (hdR : 0 ≤ dR) (hDy_eq : Dy = min dL dR)
    (hbulk_scale : tricomiErrBulk κ' *
      ((Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)) / L_0) *
      (1 + max 0 (Real.log (4 / L_0))) ≤ ε_bulk)
    (hedge_scale : tricomiErrEdge κ' *
      ((120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) /
        ((N : ℝ) * L_0 ^ (1 / 4 : ℝ))) ≤ ε_edge)
    (herr_f : err_f ≤
      (N : ℝ) * (Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)) *
          (3776 * (tricomiDivK0 κ' * M_far) +
            (480 + 64 * max 0 (Real.log (4 / L_0))) * (tricomiDivK1 κ' 2 * M_far) +
            3 * (tricomiDivK2 κ' 2 5 * M_far) + tricomiDivK3 κ' 2 5 18 * M_far) / Dw ^ 2 +
        4 * (120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 3 *
          (tricomiDivK0 κ' * M_far) +
        2 * (120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 2 *
          (tricomiDivK1 κ' 2 * M_far / Dw))
    (herr_b : err_b ≤
      (N : ℝ) * (Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)) *
          (3776 * (tricomiDivK0 κ' * (2 * C_b * M_far)) +
            (480 + 64 * max 0 (Real.log (4 / L_0))) *
              (tricomiDivK1 κ' (1 / 4) * (2 * C_b * M_far)) +
            3 * (tricomiDivK2 κ' (1 / 4) (5 / 16) * (2 * C_b * M_far)) +
            tricomiDivK3 κ' (1 / 4) (5 / 16) (45 / 64) * (2 * C_b * M_far)) / Dy ^ 2 +
        4 * (120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 3 *
          (tricomiDivK0 κ' * (2 * C_b * M_far)) +
        2 * (120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 2 *
          (tricomiDivK1 κ' (1 / 4) * (2 * C_b * M_far) / Dy)) :
    err_f + err_b ≤
      C_b * ((ε_bulk + ε_edge) / 64) *
        ((N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) *
          (dL ^ (-(5 / 4 : ℝ)) + dR ^ (-(5 / 4 : ℝ)))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hκ'_pos : 0 < κ' := hκ'.1
  set w := (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)
  set R := Δ_b + w
  have hR_pos : 0 < R := add_pos hΔb (tricomi_w_pos hN1 hκ'_pos)
  set E_edge := 120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4
  set m_e := κ' * Real.pi / 16
  set Llog := max 0 (Real.log (4 / L_0))
  set k0 := tricomiDivK0 κ'
  set k1f := tricomiDivK1 κ' 2
  set k2f := tricomiDivK2 κ' 2 5
  set k3f := tricomiDivK3 κ' 2 5 18
  set k1b := tricomiDivK1 κ' (1 / 4)
  set k2b := tricomiDivK2 κ' (1 / 4) (5 / 16)
  set k3b := tricomiDivK3 κ' (1 / 4) (5 / 16) (45 / 64)
  have hk0 : 0 ≤ k0 := by
    dsimp only [k0]; rw [tricomiDivK0_def, tricomiRhoLow_def]; positivity
  have hk1f : 0 ≤ k1f := by
    dsimp only [k1f]; rw [tricomiDivK1_def, rhoB1_def, tricomiRhoLow_def]; positivity
  have hk2f : 0 ≤ k2f := by
    dsimp only [k2f]; rw [tricomiDivK2_def, rhoB1_def, rhoB2_def, tricomiRhoLow_def]; positivity
  have hk3f : 0 ≤ k3f := by
    dsimp only [k3f]
    rw [tricomiDivK3_def, rhoB1_def, rhoB2_def, rhoB3_def, tricomiRhoLow_def]; positivity
  have hk1b : 0 ≤ k1b := by
    dsimp only [k1b]; rw [tricomiDivK1_def, rhoB1_def, tricomiRhoLow_def]; positivity
  have hk2b : 0 ≤ k2b := by
    dsimp only [k2b]; rw [tricomiDivK2_def, rhoB1_def, rhoB2_def, tricomiRhoLow_def]; positivity
  have hk3b : 0 ≤ k3b := by
    dsimp only [k3b]
    rw [tricomiDivK3_def, rhoB1_def, rhoB2_def, rhoB3_def, tricomiRhoLow_def]; positivity
  set Me := (C_b / 64) * M_far
  have hMe_nn : 0 ≤ Me := mul_nonneg (by positivity) hMfar.le
  have hMf_le_Me : M_far ≤ Me :=
    calc M_far = 1 * M_far := (one_mul M_far).symm
      _ ≤ (C_b / 64) * M_far := mul_le_mul_of_nonneg_right (by linarith only [hCb]) hMfar.le
  have hMb_eq : 2 * C_b * M_far = 128 * Me := by dsimp only [Me]; ring
  have hbulk_Me : (2 ^ 2 * (3776 * k0 + (480 + 64) * k1f + 3 * k2f + 1 * k3f) * M_far +
      (3776 * k0 + (480 + 64) * k1b + 3 * k2b + 1 * k3b) * (2 * C_b * M_far)) *
      (R / L_0) * (1 + Llog) ≤ ε_bulk * Me := by
    have h4cf : 0 ≤ 2 ^ 2 * (3776 * k0 + (480 + 64) * k1f + 3 * k2f + 1 * k3f) := by positivity
    have h1 : 2 ^ 2 * (3776 * k0 + (480 + 64) * k1f + 3 * k2f + 1 * k3f) * M_far +
        (3776 * k0 + (480 + 64) * k1b + 3 * k2b + 1 * k3b) * (2 * C_b * M_far) ≤
        tricomiErrBulk κ' * Me := by
      have hm := mul_le_mul_of_nonneg_left hMf_le_Me h4cf
      have heq : 2 ^ 2 * (3776 * k0 + (480 + 64) * k1f + 3 * k2f + 1 * k3f) * Me +
          (3776 * k0 + (480 + 64) * k1b + 3 * k2b + 1 * k3b) * (128 * Me) =
          tricomiErrBulk κ' * Me := by
        dsimp only [k0, k1f, k2f, k3f, k1b, k2b, k3b]; rw [tricomiErrBulk_def]; ring
      rw [hMb_eq]; linarith only [hm, heq]
    calc _ ≤ (tricomiErrBulk κ' * Me) * (R / L_0) * (1 + Llog) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      _ = (tricomiErrBulk κ' * (R / L_0) * (1 + Llog)) * Me := by ring
      _ ≤ ε_bulk * Me := mul_le_mul_of_nonneg_right hbulk_scale hMe_nn
  have hedge_Me : (((8 * 4 * k0 / m_e + 2 * 2 * 2 * k1f) * M_far +
        (8 * 4 * k0 / m_e + 2 * 2 * k1b) * (2 * C_b * M_far)) / m_e ^ 2) *
      (E_edge / ((N : ℝ) * L_0 ^ (1 / 4 : ℝ))) ≤ ε_edge * Me := by
    have h1 : (8 * 4 * k0 / m_e + 2 * 2 * 2 * k1f) * M_far +
        (8 * 4 * k0 / m_e + 2 * 2 * k1b) * (2 * C_b * M_far) ≤
        (32 * k0 / m_e + 8 * k1f + 128 * (32 * k0 / m_e + 4 * k1b)) * Me := by
      rw [hMb_eq]
      have hcf_nn : 0 ≤ 8 * 4 * k0 / m_e + 2 * 2 * 2 * k1f := by positivity
      have hm := mul_le_mul_of_nonneg_left hMf_le_Me hcf_nn
      linarith only [hm, show (8 * 4 * k0 / m_e + 2 * 2 * 2 * k1f) * Me +
        (8 * 4 * k0 / m_e + 2 * 2 * k1b) * (128 * Me) =
        (32 * k0 / m_e + 8 * k1f + 128 * (32 * k0 / m_e + 4 * k1b)) * Me by ring]
    calc _ ≤ ((32 * k0 / m_e + 8 * k1f + 128 * (32 * k0 / m_e + 4 * k1b)) * Me / m_e ^ 2) *
          (E_edge / ((N : ℝ) * L_0 ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (sq_nonneg m_e)) (by positivity)
      _ = (tricomiErrEdge κ' * (E_edge / ((N : ℝ) * L_0 ^ (1 / 4 : ℝ)))) * Me := by
          dsimp only [k0, k1f, k1b, m_e, E_edge]; rw [tricomiErrEdge_def]; ring
      _ ≤ ε_edge * Me := mul_le_mul_of_nonneg_right hedge_scale hMe_nn
  have hcomb := zero_const_err_combine_le
    (w0 := 3776) (w1a := 480) (w1b := 64) (w2 := 3) (w3 := 1) (ce0 := 4) (ce1 := 2) (r_D := 2)
    hN_pos hR_pos.le hL0 hMfar.le (by positivity) hk0 hk1f hk2f hk3f hk1b hk2b hk3b
    (le_max_left 0 (Real.log (4 / L_0))) hDw hDy hDy_L hDy4 hDy2w
    (by positivity : 0 ≤ E_edge) (by positivity : 0 < m_e)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hbulk_Me hedge_Me
  have hDy_le_sum : Dy ^ (-(5 / 4 : ℝ)) ≤ dL ^ (-(5 / 4 : ℝ)) + dR ^ (-(5 / 4 : ℝ)) := by
    rw [hDy_eq]
    rcases le_total dL dR with hle | hle
    · rw [min_eq_left hle]; linarith only [Real.rpow_nonneg hdR (-(5 / 4 : ℝ))]
    · rw [min_eq_right hle]; linarith only [Real.rpow_nonneg hdL (-(5 / 4 : ℝ))]
  have h1 := mul_le_mul_of_nonneg_left hDy_le_sum
    (by positivity : 0 ≤ (ε_bulk * Me + ε_edge * Me) * (N : ℝ) * L_0 ^ (1 / 4 : ℝ))
  have h2 := (add_le_add herr_f herr_b).trans (by simpa only [one_mul] using hcomb)
  calc err_f + err_b
      ≤ (ε_bulk * Me + ε_edge * Me) * (N : ℝ) * L_0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) := h2
    _ ≤ (ε_bulk * Me + ε_edge * Me) * (N : ℝ) * L_0 ^ (1 / 4 : ℝ) *
          (dL ^ (-(5 / 4 : ℝ)) + dR ^ (-(5 / 4 : ℝ))) := h1
    _ = C_b * ((ε_bulk + ε_edge) / 64) *
          ((N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) *
            (dL ^ (-(5 / 4 : ℝ)) + dR ^ (-(5 / 4 : ℝ)))) := by
        dsimp only [Me]; ring

/-- Claim (4) of `tricomi_zero_const_barrier_dominance`, factored into a non-`let`-bound helper
so kernel `whnf` never unfolds `M_far`, `c_b`, `φ`, or `b` during algebraic assembly. -/
private lemma tricomi_zero_const_op_dom {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ Δ_b Δ₀ L_0 c₀ ε_bulk ε_edge α_s α_w α_f α_b
      y_L y_R s_L s_R w_L w_R yL' yR' M_far C_b c_b : ℝ}
    (S_far : Finset (BlockExt N a K)) (y y' y_s : BlockExt N a K → ℝ)
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hΔb : 0 < Δ_b) (hΔ0 : 0 < Δ₀) (hΔ0_le : Δ₀ ≤ Δ_b)
    (hN_bulk : 16 ≤ κ' * (N : ℝ)) (hL0 : 0 < L_0) (hNL0 : 4 ≤ (N : ℝ) * L_0)
    (hαs : 0 < α_s) (hαsw : 1 ≤ α_w - α_s) (hαsb : 1 ≤ α_b - α_s) (hαwf : 1 ≤ α_f - α_w)
    (hαw_cap : α_w ≤ 4 * α_s) (hαb_cap : α_b ≤ 4 * α_s) (hαbw : α_b ≤ 2 * α_w) (hαb16 : α_b ≤ 16)
    (hc₀_pos : 0 < c₀) (hε_bulk : 0 ≤ ε_bulk) (hε_edge : 0 ≤ ε_edge)
    (hbudget : (1 / 4 + (α_f - α_s + 2) / 3) * (α_b / α_s) ^ 2 * (2 / 3) +
        (α_w - α_s) * (α_b / α_s) ^ 2 + c₀ * ((ε_bulk + ε_edge) / 64) ≤ (3 / 4) * c₀)
    (hCb_ge_c0 : c₀ ≤ C_b) (hCb_ge64 : 64 ≤ C_b) (hCb_ge1K0 : 1 + tricomiDivK0 κ' ≤ C_b)
    (hc_b : c_b = C_b * M_far * L_0 ^ (1 / 4 : ℝ))
    (hy_L : y_L = y_s (blockLeftIdx ha hN)) (hy_R : y_R = y_s (blockRightIdx hN))
    (hs_L : s_L = y_L - α_s * L_0) (hs_R : s_R = y_R + α_s * L_0)
    (hw_L : w_L = y_L - α_w * L_0) (hw_R : w_R = y_R + α_w * L_0)
    (hyL' : yL' = y_L - α_b * L_0) (hyR' : yR' = y_R + α_b * L_0)
    (hS_far : S_far = Finset.univ.filter fun r : BlockExt N a K ↦
      y_s r ≤ y_L - α_f * L_0 ∨ y_R + α_f * L_0 ≤ y_s r)
    (hy_s : y_s ∈ extWeylChamber N a K)
    (hyL'_sc : -2 < yL') (hyR'_sc : yR' < 2)
    (hwL_mem : w_L ∈ Ioo (-2 : ℝ) 2) (hwR_mem : w_R ∈ Ioo (-2 : ℝ) 2)
    (hwL_cdf58 : 5 * κ' / 8 ≤ cdf (TauCeti.Probability.semicircleReal 0 1) w_L)
    (hwR_cdf58 : cdf (TauCeti.Probability.semicircleReal 0 1) w_R ≤ 1 - 5 * κ' / 8)
    (hedge_sep : Δ_b + 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' * Real.pi / 32)
    (h3Δ : 3 * Δ_b ≤ M_far)
    (hRL : Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ) ≤ L_0 / 16)
    (hbulk_scale : tricomiErrBulk κ' *
      ((Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)) / L_0) *
      (1 + max 0 (Real.log (4 / L_0))) ≤ ε_bulk)
    (hedge_scale : tricomiErrEdge κ' *
      ((120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / ((N : ℝ) * L_0 ^ (1 / 4 : ℝ))) ≤ ε_edge)
    (hdiff_bulk : ∀ r : BlockExt N a K, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |y' r - y r| ≤ 2 * Δ_b)
    (hys_bulk : ∀ r : BlockExt N a K, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |y_s r - classicalIncLoc N r.1| ≤ Δ_b)
    (hys_all : ∀ r : BlockExt N a K, |y_s r - classicalIncLoc N r.1| ≤
      Δ_b + rigidityTol N τ r.1)
    (hfar_strict : ∀ r ∈ S_far, y_s r < w_L ∨ w_R < y_s r)
    (hfar_Ioo : ∀ t ∈ Icc s_L s_R, t ∈ Ioo w_L w_R)
    (hbar_Ioo : ∀ t ∈ Icc s_L s_R, t ∈ Ioo yL' yR')
    (hsc_Ioo : ∀ t ∈ Icc s_L s_R, t ∈ Ioo (-2 : ℝ) 2)
    (hfar_env : ∀ t ∈ Ioo w_L w_R, farGAbs w_L w_R S_far y y' y_s t ≤ M_far)
    (hfar_deriv_bds : ∀ t ∈ Icc s_L s_R,
      let dw := min (t - w_L) (w_R - t)
      |farPhi w_L w_R S_far y y' y_s t| ≤ tricomiDivK0 κ' * M_far ∧
      |farPhiDeriv w_L w_R S_far y y' y_s t| ≤ tricomiDivK1 κ' 2 * M_far / dw ∧
      |farPhiDeriv2 w_L w_R S_far y y' y_s t| ≤ tricomiDivK2 κ' 2 5 * M_far / dw ^ 2 ∧
      |farPhiDeriv3 w_L w_R S_far y y' y_s t| ≤ tricomiDivK3 κ' 2 5 18 * M_far / dw ^ 3)
    (hbar_deriv_bds : ∀ t ∈ Icc s_L s_R,
      let dy := min (t - yL') (yR' - t)
      |barrierFn c_b yL' yR' t| ≤ tricomiDivK0 κ' * (2 * C_b * M_far) ∧
      |barrierDeriv c_b yL' yR' t| ≤ tricomiDivK1 κ' (1 / 4) * (2 * C_b * M_far) / dy ∧
      |barrierDeriv2 c_b yL' yR' t| ≤
        tricomiDivK2 κ' (1 / 4) (5 / 16) * (2 * C_b * M_far) / dy ^ 2 ∧
      |barrierDeriv3 c_b yL' yR' t| ≤
        tricomiDivK3 κ' (1 / 4) (5 / 16) (45 / 64) * (2 * C_b * M_far) / dy ^ 3)
    (hb_pt : ∀ t ∈ Icc s_L s_R,
      0 ≤ barrierFn c_b yL' yR' t ∧ Δ₀ * |barrierDeriv c_b yL' yR' t| ≤ barrierFn c_b yL' yR' t ∧
      barrierFn c_b yL' yR' t ≤ (1 / tricomiRhoLow κ') * c_b *
        ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))))
    (hnot_far_bulk : ∀ r : BlockExt N a K, r ∉ S_far →
      (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧ (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ)) :
    ∀ u ∈ rigidBlockDomain ha hN Δ₀ y_s, ∀ k : Fin K,
      |(∑ r : BlockExt N a K, (y' r - y r) / (u k - y_s r) ^ 2) -
          blockDiscreteOp y_s (farPhi w_L w_R S_far y y' y_s)
            (farPhiDeriv w_L w_R S_far y y' y_s) (farPhiDeriv2 w_L w_R S_far y y' y_s) u k| ≤
        blockDiscreteOp y_s (barrierFn c_b yL' yR')
          (barrierDeriv c_b yL' yR') (barrierDeriv2 c_b yL' yR') u k ∧
      |(∑ r : BlockExt N a K, (y' r - y r) / (u k - y_s r) ^ 2) -
          blockDiscreteOp y_s (farPhi w_L w_R S_far y y' y_s)
            (farPhiDeriv w_L w_R S_far y y' y_s) (farPhiDeriv2 w_L w_R S_far y y' y_s) u k| ≤
        blockDiscreteOp y_s (barrierFn c_b yL' yR')
          (barrierDeriv c_b yL' yR') (barrierDeriv2 c_b yL' yR') u k +
          ((1 / Δ₀ ^ 2) * wallPhiDeriv2
              ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) *
                barrierFn c_b yL' yR' (u k) +
            (1 / Δ₀) * wallPhiDeriv
              ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) *
                barrierDeriv c_b yL' yR' (u k)) := by
  intro u hu k
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hκ'_pos : 0 < κ' := hκ'.1
  have hαw_pos : 0 < α_w := by linarith only [hαs, hαsw]
  have hαb_pos : 0 < α_b := by linarith only [hαs, hαsb]
  have hαbs_ge1 : 1 ≤ α_b / α_s := by rw [le_div_iff₀ hαs]; linarith only [hαsb]
  have hαwL_pos : 0 < α_w * L_0 := mul_pos hαw_pos hL0
  have hαbL : L_0 ≤ α_b * L_0 := by nlinarith only [hαsb, hαs, hL0]
  have hαwL : L_0 ≤ α_w * L_0 := by nlinarith only [hαsw, hαs, hL0]
  have hsw_L0 : L_0 ≤ (α_w - α_s) * L_0 := by nlinarith only [hαsw, hL0]
  have hsb_L0 : L_0 ≤ (α_b - α_s) * L_0 := by nlinarith only [hαsb, hL0]
  have hfw_L0 : L_0 ≤ (α_f - α_w) * L_0 := by nlinarith only [hαwf, hL0]
  have hMfar_pos : 0 < M_far := by linarith only [h3Δ, hΔb]
  have hCb_pos : 0 < C_b := by linarith only [hCb_ge64]
  have hcb_nn : 0 ≤ c_b := by rw [hc_b]; positivity
  have hρ0_pos : 0 < tricomiRhoLow κ' := by
    rw [tricomiRhoLow_def]; exact div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hyLR : y_L < y_R := by
    rw [hy_L, hy_R]
    exact (extWeylChamber_def N a K ▸ hy_s) _ _ (by
      rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp only; omega)
  set w := (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)
  set R := Δ_b + w
  have hw_pos : 0 < w := tricomi_w_pos hN1 hκ'_pos
  have hRL' : R ≤ L_0 / 16 := hRL
  have hΔb_L0 : Δ_b ≤ L_0 := by linarith only [hRL', hw_pos, hL0]
  have hu' := rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu
  have hch := blockChamber_def K y_L y_R ▸ (hy_L ▸ hy_R ▸ hu'.1)
  have hbx := rigidBlockBox_def N a K (le_of_lt hN) Δ₀ ▸ hu'.2
  have hu_in_y : ∀ j : Fin K, y_L < u j ∧ u j < y_R := fun j ↦ hch.2 j
  have hαsL_pos : 0 < α_s * L_0 := mul_pos hαs hL0
  have hu_in_s : ∀ j : Fin K, s_L < u j ∧ u j < s_R := fun j ↦
    ⟨by linarith only [(hu_in_y j).1, hαsL_pos, hs_L],
     by linarith only [(hu_in_y j).2, hαsL_pos, hs_R]⟩
  have hu_ne : ∀ j : Fin K, j ≠ k → u j ≠ u k := fun j hjk ↦ hch.1.injective.ne hjk
  have hy_ext_ord : ∀ r : BlockExt N a K, y_s r ≤ y_L ∨ y_R ≤ y_s r := fun r ↦ by
    rcases r.2 with hL | hR
    · left; by_cases heq : r = blockLeftIdx ha hN
      · rw [hy_L, heq]
      · rw [hy_L]; refine ((extWeylChamber_def N a K ▸ hy_s) _ _ ?_).le
        rw [Fin.lt_def, blockLeftIdx_def]; dsimp only
        have : r.1.val ≠ a - 1 := fun hv ↦
          heq (Subtype.ext (Fin.ext (by rw [blockLeftIdx_def]; exact hv)))
        omega
    · right; by_cases heq : r = blockRightIdx hN
      · rw [hy_R, heq]
      · rw [hy_R]; refine ((extWeylChamber_def N a K ▸ hy_s) _ _ ?_).le
        rw [Fin.lt_def, blockRightIdx_def]; dsimp only
        have : r.1.val ≠ a + K := fun hv ↦
          heq (Subtype.ext (Fin.ext (by rw [blockRightIdx_def]; exact hv)))
        omega
  have hy_ne : ∀ r : BlockExt N a K, y_s r ≠ u k := fun r ↦ by
    rcases hy_ext_ord r with hle | hge
    · exact ne_of_lt (lt_of_le_of_lt hle (hu_in_y k).1)
    · exact ne_of_gt (lt_of_lt_of_le (hu_in_y k).2 hge)
  set x := u k
  set z := blockMerge (le_of_lt hN) u y_s
  have hz_case : ∀ m : Fin N, (∃ j : Fin K, m = blockIdx (le_of_lt hN) j ∧ z m = u j) ∨
      (∃ r : BlockExt N a K, m = r.1 ∧ z m = y_s r) := fun m ↦ by
    by_cases hm : a ≤ m.val ∧ m.val < a + K
    · refine Or.inl ⟨⟨m.val - a, by omega⟩, ?_, ?_⟩
      · ext; rw [blockIdx_def]; dsimp only; omega
      · have hidx : m = blockIdx (le_of_lt hN) ⟨m.val - a, by omega⟩ := by
          ext; rw [blockIdx_def]; dsimp only; omega
        conv_lhs => rw [hidx]
        exact blockMerge_blockIdx (le_of_lt hN) u y_s _
    · refine Or.inr ⟨⟨m, by omega⟩, rfl, blockMerge_ext (le_of_lt hN) u y_s ⟨m, by omega⟩⟩
  have hz_bulk : ∀ m : Fin N, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) →
      (m.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |z m - classicalIncLoc N m| ≤ Δ_b := fun m h1 h2 ↦ by
    rcases hz_case m with ⟨j, rfl, hzm⟩ | ⟨r, rfl, hzm⟩
    · rw [hzm]; exact (hbx j).le.trans hΔ0_le
    · rw [hzm]; exact hys_bulk r h1 h2
  have hz_all : ∀ m : Fin N, |z m - classicalIncLoc N m| ≤ Δ_b + rigidityTol N τ m := fun m ↦ by
    rcases hz_case m with ⟨j, rfl, hzm⟩ | ⟨r, rfl, hzm⟩
    · rw [hzm]; linarith only [(hbx j).le, hΔ0_le,
      rigidityTol_nonneg N τ (blockIdx (le_of_lt hN) j)]
    · rw [hzm]; exact hys_all r
  have hxL_y : y_L < x := (hu_in_y k).1
  have hxR_y : x < y_R := (hu_in_y k).2
  have hxsL : α_s * L_0 ≤ x - s_L := by linarith only [hxL_y, hs_L]
  have hxsR : α_s * L_0 ≤ s_R - x := by linarith only [hxR_y, hs_R]
  have hxwL : α_w * L_0 ≤ x - w_L := by linarith only [hxL_y, hw_L]
  have hxwR : α_w * L_0 ≤ w_R - x := by linarith only [hxR_y, hw_R]
  have hxyL : α_b * L_0 ≤ x - yL' := by linarith only [hxL_y, hyL']
  have hxyR : α_b * L_0 ≤ yR' - x := by linarith only [hxR_y, hyR']
  have hxyL_geL : L_0 ≤ x - yL' := by linarith only [hxyL, hαbL]
  have hxyR_geL : L_0 ≤ yR' - x := by linarith only [hxyR, hαbL]
  set Dw := min (x - w_L) (w_R - x)
  set Dy := min (x - yL') (yR' - x)
  have hDw_pos : 0 < Dw := lt_of_lt_of_le (mul_pos hαw_pos hL0) (le_min hxwL hxwR)
  have hDy_pos : 0 < Dy := lt_of_lt_of_le (mul_pos hαb_pos hL0) (le_min hxyL hxyR)
  have hDw_geL : L_0 ≤ Dw := hαwL.trans (le_min hxwL hxwR)
  have hDy_geL : L_0 ≤ Dy := hαbL.trans (le_min hxyL hxyR)
  have hDy_le4 : Dy ≤ 4 := by
    have hyR_lt2 : y_R < 2 := by
      have : 0 < α_b * L_0 := mul_pos hαb_pos hL0; linarith only [hyR'_sc, hyR', this]
    exact (min_le_left _ _).trans (by linarith only [hyL'_sc, hxR_y, hyR_lt2])
  have hDy_le2Dw : Dy ≤ 2 * Dw := by
    have hbw_L : α_b * L_0 ≤ 2 * α_w * L_0 := mul_le_mul_of_nonneg_right hαbw hL0.le
    rw [show 2 * Dw = min (2 * (x - w_L)) (2 * (w_R - x)) by
      simpa [two_mul] using (mul_min_of_nonneg (x - w_L) (w_R - x) (by norm_num : (0 : ℝ) ≤ 2))]
    exact min_le_min (by linarith only [hxL_y, hbw_L, hyL', hw_L])
      (by linarith only [hxR_y, hbw_L, hyR', hw_R])
  have hDw_margin : Dw / 4 ≤ min (x - s_L) (s_R - x) := by
    have hws_L : (α_w - α_s) * L_0 ≤ 3 * (α_s * L_0) := by nlinarith only [hαw_cap, hL0]
    refine le_min ?_ ?_
    · have : x - w_L = (x - s_L) + (α_w - α_s) * L_0 := by rw [hs_L, hw_L]; ring
      linarith only [min_le_left (x - w_L) (w_R - x), this, hws_L, hxsL]
    · have : w_R - x = (s_R - x) + (α_w - α_s) * L_0 := by rw [hs_R, hw_R]; ring
      linarith only [min_le_right (x - w_L) (w_R - x), this, hws_L, hxsR]
  have hDy_margin : Dy / 4 ≤ min (x - s_L) (s_R - x) := by
    have hbs_L : (α_b - α_s) * L_0 ≤ 3 * (α_s * L_0) := by nlinarith only [hαb_cap, hL0]
    refine le_min ?_ ?_
    · have : x - yL' = (x - s_L) + (α_b - α_s) * L_0 := by rw [hs_L, hyL']; ring
      linarith only [min_le_left (x - yL') (yR' - x), this, hbs_L, hxsL]
    · have : yR' - x = (s_R - x) + (α_b - α_s) * L_0 := by rw [hs_R, hyR']; ring
      linarith only [min_le_right (x - yL') (yR' - x), this, hbs_L, hxsR]
  have hsL_cdf : 5 * κ' / 8 ≤ cdf (TauCeti.Probability.semicircleReal 0 1) s_L :=
    hwL_cdf58.trans ((cdf (TauCeti.Probability.semicircleReal 0 1)).mono
      (by linarith only [hs_L, hw_L, hsw_L0, hL0]))
  have hsR_cdf : cdf (TauCeti.Probability.semicircleReal 0 1) s_R ≤ 1 - 5 * κ' / 8 :=
    ((cdf (TauCeti.Probability.semicircleReal 0 1)).mono
      (by linarith only [hs_R, hw_R, hsw_L0, hL0])).trans hwR_cdf58
  let E_in := Finset.univ.filter fun r : BlockExt N a K ↦ s_L < y_s r ∧ y_s r < s_R
  have herr_far := operator_error_bound_of_deriv_bounds (le_of_lt hN) hN1 hκ' hΔb hN_bulk hL0
    (M₀ := tricomiDivK0 κ' * M_far) (M₁ := tricomiDivK1 κ' 2 * M_far)
    (M₂ := tricomiDivK2 κ' 2 5 * M_far) (M₃ := tricomiDivK3 κ' 2 5 18 * M_far)
    (by rw [tricomiDivK0_def]; positivity)
    (by rw [tricomiDivK1_def, rhoB1_def]; positivity)
    (by rw [tricomiDivK2_def, rhoB1_def, rhoB2_def]; positivity)
    (by rw [tricomiDivK3_def, rhoB1_def, rhoB2_def, rhoB3_def]; positivity)
    (by linarith only [hw_L, hs_L, hsw_L0]) (by linarith only [hw_R, hs_R, hsw_L0])
    hwL_mem.1 hwR_mem.2 hsL_cdf hsR_cdf hedge_sep y_s u k hu_in_s hu_ne hy_ne hz_bulk hz_all
    hDw_margin hRL (by change R ≤ Dw / 16; linarith only [hRL', hDw_geL, hL0])
    (fun t ht ↦ (hasDerivAt_farPhi_chain (y := y) (y' := y') (hfar_Ioo t ht) (hsc_Ioo t ht)
      hfar_strict).1)
    (fun t ht ↦ (hasDerivAt_farPhi_chain (y := y) (y' := y') (hfar_Ioo t ht) (hsc_Ioo t ht)
      hfar_strict).2.1)
    (fun t ht ↦ (hasDerivAt_farPhi_chain (y := y) (y' := y') (hfar_Ioo t ht) (hsc_Ioo t ht)
      hfar_strict).2.2)
    (fun t ht ↦ (hfar_deriv_bds t ht).1) (fun t ht ↦ (hfar_deriv_bds t ht).2.1)
    (fun t ht ↦ (hfar_deriv_bds t ht).2.2.1) (fun t ht ↦ (hfar_deriv_bds t ht).2.2.2)
  have herr_bar := operator_error_bound_of_deriv_bounds (le_of_lt hN) hN1 hκ' hΔb hN_bulk hL0
    (M₀ := tricomiDivK0 κ' * (2 * C_b * M_far))
    (M₁ := tricomiDivK1 κ' (1 / 4) * (2 * C_b * M_far))
    (M₂ := tricomiDivK2 κ' (1 / 4) (5 / 16) * (2 * C_b * M_far))
    (M₃ := tricomiDivK3 κ' (1 / 4) (5 / 16) (45 / 64) * (2 * C_b * M_far))
    (by rw [tricomiDivK0_def]; positivity)
    (by rw [tricomiDivK1_def, rhoB1_def]; positivity)
    (by rw [tricomiDivK2_def, rhoB1_def, rhoB2_def]; positivity)
    (by rw [tricomiDivK3_def, rhoB1_def, rhoB2_def, rhoB3_def]; positivity)
    (by linarith only [hyL', hs_L, hsb_L0]) (by linarith only [hyR', hs_R, hsb_L0])
    hyL'_sc hyR'_sc hsL_cdf hsR_cdf hedge_sep y_s u k hu_in_s hu_ne hy_ne hz_bulk hz_all
    hDy_margin hRL (by change R ≤ Dy / 16; linarith only [hRL', hDy_geL, hL0])
    (fun t ht ↦ (hasDerivAt_barrierFn_chain (c_b := c_b) (hbar_Ioo t ht) (hsc_Ioo t ht)).1)
    (fun t ht ↦ (hasDerivAt_barrierFn_chain (c_b := c_b) (hbar_Ioo t ht) (hsc_Ioo t ht)).2.1)
    (fun t ht ↦ (hasDerivAt_barrierFn_chain (c_b := c_b) (hbar_Ioo t ht) (hsc_Ioo t ht)).2.2)
    (fun t ht ↦ (hbar_deriv_bds t ht).1) (fun t ht ↦ (hbar_deriv_bds t ht).2.1)
    (fun t ht ↦ (hbar_deriv_bds t ht).2.2.1) (fun t ht ↦ (hbar_deriv_bds t ht).2.2.2)
  have hcont_far := continuumOp_farPhi_eq hN1 hwL_mem.1
    (by linarith only [hw_L, hs_L, hsw_L0, hL0]) (hu_in_s k).1 (hu_in_s k).2
    (by linarith only [hw_R, hs_R, hsw_L0, hL0]) hwR_mem.2 hfar_strict (y := y) (y' := y')
  have hcont_bar := continuumOp_barrierFn_ge hcb_nn hyL'_sc
    (by linarith only [hyL', hs_L, hsb_L0, hL0]) (hu_in_s k).1 (hu_in_s k).2
    (by linarith only [hyR', hs_R, hsb_L0, hL0]) hyR'_sc
  set S_pow := (x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ))
  have hSpow_nn : 0 ≤ S_pow :=
    add_nonneg (Real.rpow_nonneg (by linarith only [hxyL_geL, hL0]) _)
      (Real.rpow_nonneg (by linarith only [hxyR_geL, hL0]) _)
  have hdenL : x - yL' ≤ (α_b / α_s) * (x - s_L) := by
    have h1 := le_mul_of_one_le_left (sub_nonneg.mpr hxL_y.le) hαbs_ge1
    have h2 : (α_b / α_s) * (x - s_L) = (α_b / α_s) * (x - y_L) + α_b * L_0 := by
      rw [hs_L]; field_simp [hαs.ne']; ring
    linarith only [h1, h2, show x - yL' = (x - y_L) + α_b * L_0 by rw [hyL']; ring]
  have hdenR : yR' - x ≤ (α_b / α_s) * (s_R - x) := by
    have h1 := le_mul_of_one_le_left (sub_nonneg.mpr hxR_y.le) hαbs_ge1
    have h2 : (α_b / α_s) * (s_R - x) = (α_b / α_s) * (y_R - x) + α_b * L_0 := by
      rw [hs_R]; field_simp [hαs.ne']; ring
    linarith only [h1, h2, show yR' - x = (y_R - x) + α_b * L_0 by rw [hyR']; ring]
  have htail_bd :
      |(N : ℝ) * ∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| +
      |(N : ℝ) * ∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| ≤
      (α_w - α_s) * (α_b / α_s) ^ 2 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) * S_pow := by
    have hg_cont := continuousOn_farG hfar_strict (y := y) (y' := y')
    have hg_end : ∀ e, e = w_L ∨ e = w_R → |farG w_L w_R S_far y y' y_s e| ≤ M_far := fun e he ↦ by
      rw [farG_def]
      have h0 : ∀ r ∈ S_far, tricomiKernel w_L w_R (y_s r) e = 0 := fun r _ ↦ by
        rw [tricomiKernel_def]; rcases he with rfl | rfl <;> simp
      rw [Finset.sum_eq_zero fun r hr ↦ by rw [h0 r hr, mul_zero], mul_zero, abs_zero]
      exact hMfar_pos.le
    have hg_bdL : ∀ t ∈ Icc w_L s_L, |farG w_L w_R S_far y y' y_s t| ≤ M_far := fun t ht ↦ by
      by_cases he : t = w_L
      · subst he; exact hg_end _ (Or.inl rfl)
      · have hto : t ∈ Ioo w_L w_R := ⟨lt_of_le_of_ne ht.1 (Ne.symm he),
          by linarith only [ht.2, hyLR, hs_L, hw_R, hαwL_pos, hαsL_pos]⟩
        exact (farG_deriv_le_farGAbs hto hfar_strict (y := y) (y' := y')).1.trans (hfar_env t hto)
    have hg_bdR : ∀ t ∈ Icc s_R w_R, |farG w_L w_R S_far y y' y_s t| ≤ M_far := fun t ht ↦ by
      by_cases he : t = w_R
      · subst he; exact hg_end _ (Or.inr rfl)
      · have hto : t ∈ Ioo w_L w_R :=
          ⟨by linarith only [ht.1, hyLR, hs_R, hw_L, hαwL_pos, hαsL_pos], lt_of_le_of_ne ht.2 he⟩
        exact (farG_deriv_le_farGAbs hto hfar_strict (y := y) (y' := y')).1.trans (hfar_env t hto)
    have hgiL : IntervalIntegrable (farG w_L w_R S_far y y' y_s) volume w_L s_L :=
      (hg_cont.mono (Icc_subset_Icc le_rfl
        (by linarith only [hyLR, hs_L, hw_R, hαwL_pos, hαsL_pos]))).intervalIntegrable_of_Icc
        (by linarith only [hw_L, hs_L, hsw_L0, hL0])
    have hgiR : IntervalIntegrable (farG w_L w_R S_far y y' y_s) volume s_R w_R :=
      (hg_cont.mono (Icc_subset_Icc
        (by linarith only [hyLR, hs_R, hw_L, hαwL_pos, hαsL_pos]) le_rfl)).intervalIntegrable_of_Icc
        (by linarith only [hs_R, hw_R, hsw_L0, hL0])
    have htL := abs_tail_integral_le (by linarith only [hw_L, hs_L, hsw_L0, hL0])
      (hu_in_s k).1 hMfar_pos.le hgiL hg_bdL
    have htR := abs_tail_integral_right_le (by linarith only [hs_R, hw_R, hsw_L0, hL0])
      (hu_in_s k).2 hMfar_pos.le hgiR hg_bdR
    have hL_id : L_0 * L_0 ^ (-(3 / 4 : ℝ)) = L_0 ^ (1 / 4 : ℝ) := by
      rw [show L_0 * L_0 ^ (-(3 / 4 : ℝ)) = L_0 ^ (1 : ℝ) * L_0 ^ (-(3 / 4 : ℝ)) by
        rw [Real.rpow_one], ← Real.rpow_add hL0]; norm_num
    have hpow_side : ∀ (d ds dw : ℝ), L_0 ≤ d → 0 < ds → d ≤ (α_b / α_s) * ds → ds ≤ dw →
        M_far * ((α_w - α_s) * L_0) / (ds * dw) ≤
          (α_w - α_s) * (α_b / α_s) ^ 2 * M_far * L_0 ^ (1 / 4 : ℝ) * d ^ (-(5 / 4 : ℝ)) := by
      intro d ds dw hdL hds hd_rho hdw
      have hd_pos : 0 < d := lt_of_lt_of_le hL0 hdL
      have h1 : d / (α_b / α_s) ≤ ds := (div_le_iff₀' (by positivity)).mpr hd_rho
      have hsq : (d / (α_b / α_s)) ^ 2 ≤ ds ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hd_pos.le (by positivity)) h1 2
      have hden : (d / (α_b / α_s)) ^ 2 ≤ ds * dw := by nlinarith only [hsq, hdw, hds]
      have hinv := inv_sq_le_rpow_five_fourths (d := d) hL0 hdL
      calc M_far * ((α_w - α_s) * L_0) / (ds * dw)
          ≤ M_far * ((α_w - α_s) * L_0) / ((d / (α_b / α_s)) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (α_w - α_s) * (α_b / α_s) ^ 2 * M_far * L_0 * (1 / d ^ 2) := by
            field_simp [hd_pos.ne', hαs.ne', hαb_pos.ne']
        _ ≤ (α_w - α_s) * (α_b / α_s) ^ 2 * M_far * L_0 *
              (L_0 ^ (-(3 / 4 : ℝ)) * d ^ (-(5 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (α_w - α_s) * (α_b / α_s) ^ 2 * M_far * (L_0 * L_0 ^ (-(3 / 4 : ℝ))) *
              d ^ (-(5 / 4 : ℝ)) := by ring
        _ = (α_w - α_s) * (α_b / α_s) ^ 2 * M_far * L_0 ^ (1 / 4 : ℝ) *
              d ^ (-(5 / 4 : ℝ)) := by rw [hL_id]
    have hL_pow : M_far * (s_L - w_L) / ((x - s_L) * (x - w_L)) ≤
        (α_w - α_s) * (α_b / α_s) ^ 2 * M_far * L_0 ^ (1 / 4 : ℝ) *
          (x - yL') ^ (-(5 / 4 : ℝ)) := by
      rw [show s_L - w_L = (α_w - α_s) * L_0 by rw [hs_L, hw_L]; ring]
      exact hpow_side (x - yL') (x - s_L) (x - w_L) hxyL_geL
        (by linarith only [hxsL, hαsL_pos]) hdenL (by linarith only [hs_L, hw_L, hsw_L0, hL0])
    have hR_pow : M_far * (w_R - s_R) / ((s_R - x) * (w_R - x)) ≤
        (α_w - α_s) * (α_b / α_s) ^ 2 * M_far * L_0 ^ (1 / 4 : ℝ) *
          (yR' - x) ^ (-(5 / 4 : ℝ)) := by
      rw [show w_R - s_R = (α_w - α_s) * L_0 by rw [hs_R, hw_R]; ring]
      exact hpow_side (yR' - x) (s_R - x) (w_R - x) hxyR_geL
        (by linarith only [hxsR, hαsL_pos]) hdenR (by linarith only [hs_R, hw_R, hsw_L0, hL0])
    rw [abs_mul, abs_mul, abs_of_pos hN_pos]
    have h1 := mul_le_mul_of_nonneg_left (htL.trans hL_pow) hN_pos.le
    have h2 := mul_le_mul_of_nonneg_left (htR.trans hR_pow) hN_pos.le
    linarith only [h1, h2, show (N : ℝ) *
        ((α_w - α_s) * (α_b / α_s) ^ 2 * M_far * L_0 ^ (1 / 4 : ℝ) * (x - yL') ^ (-(5 / 4 : ℝ))) +
      (N : ℝ) *
        ((α_w - α_s) * (α_b / α_s) ^ 2 * M_far * L_0 ^ (1 / 4 : ℝ) * (yR' - x) ^ (-(5 / 4 : ℝ))) =
      (α_w - α_s) * (α_b / α_s) ^ 2 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) * S_pow by
        dsimp only [S_pow]; ring]
  have hE_sub : E_in ⊆ Finset.univ \ S_far := by
    intro r hr
    have hm := (Finset.mem_filter.mp hr).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hf ↦ ?_⟩
    rw [hS_far] at hf
    rcases (Finset.mem_filter.mp hf).2 with h1 | h2
    · linarith only [hm.1, h1, hs_L, hsw_L0, hfw_L0, hL0]
    · linarith only [hm.2, h2, hs_R, hsw_L0, hfw_L0, hL0]
  have hsplit3 : ∑ r : BlockExt N a K, (y' r - y r) / (x - y_s r) ^ 2 =
      (∑ r ∈ S_far, (y' r - y r) / (x - y_s r) ^ 2) +
      (∑ r ∈ E_in, (y' r - y r) / (x - y_s r) ^ 2) +
      (∑ r ∈ (Finset.univ \ S_far) \ E_in, (y' r - y r) / (x - y_s r) ^ 2) := by
    have h1 := (Finset.sum_sdiff (Finset.subset_univ S_far)
      (f := fun r ↦ (y' r - y r) / (x - y_s r) ^ 2)).symm
    have h2 := (Finset.sum_sdiff hE_sub
      (f := fun r ↦ (y' r - y r) / (x - y_s r) ^ 2)).symm
    linarith only [h1, h2]
  have hEin_le : |(∑ r ∈ E_in, (y' r - y r) / (x - y_s r) ^ 2) -
      ∑ r ∈ E_in, farPhi w_L w_R S_far y y' y_s (y_s r) / (x - y_s r) ^ 2| ≤
      ∑ r ∈ E_in, barrierFn c_b yL' yR' (y_s r) / (x - y_s r) ^ 2 := by
    have h16_eq : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hαb_neg14 : (1 / 2 : ℝ) ≤ α_b ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hαb_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hαb_pos _)
        ((Real.rpow_le_rpow hαb_pos.le hαb16 (by norm_num)).trans h16_eq.le)
    have hpi_ab : 1 ≤ Real.pi * α_b ^ (-(1 / 4 : ℝ)) := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith only [hpi3, hαb_neg14]
    have hmul_eq : Real.pi * c_b * (α_b * L_0) ^ (-(1 / 4 : ℝ)) =
        (Real.pi * α_b ^ (-(1 / 4 : ℝ))) * (C_b * M_far) := by
      have hcancel : L_0 ^ (1 / 4 : ℝ) * L_0 ^ (-(1 / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
      rw [Real.mul_rpow hαb_pos.le hL0.le, hc_b]
      calc Real.pi * (C_b * M_far * L_0 ^ (1 / 4 : ℝ)) *
            (α_b ^ (-(1 / 4 : ℝ)) * L_0 ^ (-(1 / 4 : ℝ)))
          = Real.pi * α_b ^ (-(1 / 4 : ℝ)) * (C_b * M_far) *
              (L_0 ^ (1 / 4 : ℝ) * L_0 ^ (-(1 / 4 : ℝ))) := by ring
        _ = Real.pi * α_b ^ (-(1 / 4 : ℝ)) * (C_b * M_far) := by rw [hcancel, mul_one]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hm := (Finset.mem_filter.mp hr).2
    have hr_in : y_s r ∈ Icc s_L s_R := ⟨hm.1.le, hm.2.le⟩
    have hbk := hnot_far_bulk r (Finset.mem_sdiff.mp (hE_sub hr)).2
    have hdy : |y' r - y r| ≤ M_far :=
      (hdiff_bulk r hbk.1 hbk.2).trans (by linarith only [h3Δ, hΔb])
    have hnum : |(y' r - y r) - farPhi w_L w_R S_far y y' y_s (y_s r)| ≤ C_b * M_far := by
      have hm1 := mul_le_mul_of_nonneg_right hCb_ge1K0 hMfar_pos.le
      linarith only [abs_sub (y' r - y r) (farPhi w_L w_R S_far y y' y_s (y_s r)), hdy,
        (hfar_deriv_bds (y_s r) hr_in).1,
        show M_far + tricomiDivK0 κ' * M_far = (1 + tricomiDivK0 κ') * M_far by ring, hm1]
    have hstrip : y_s r - yL' ≤ α_b * L_0 ∨ yR' - y_s r ≤ α_b * L_0 := by
      rcases hy_ext_ord r with hle | hge
      · left; linarith only [hle, hyL']
      · right; linarith only [hge, hyR']
    have hb_ge : C_b * M_far ≤ barrierFn c_b yL' yR' (y_s r) := by
      have hcm := mul_le_mul_of_nonneg_right hpi_ab (mul_nonneg hCb_pos.le hMfar_pos.le)
      rw [one_mul, ← hmul_eq] at hcm
      exact hcm.trans (barrierFn_ge_coeff_of_strip hcb_nn (mul_pos hαb_pos hL0)
        (hbar_Ioo _ hr_in) (hsc_Ioo _ hr_in) hstrip)
    rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (x - y_s r))]
    exact div_le_div_of_nonneg_right (hnum.trans hb_ge) (sq_nonneg (x - y_s r))
  have hcard_bd : 1 + ((α_f - α_s + 2) * L_0) * (N : ℝ) / Real.pi ≤
      (1 / 4 + (α_f - α_s + 2) / 3) * (N : ℝ) * L_0 := by
    have h1 : (1 : ℝ) ≤ (1 / 4) * ((N : ℝ) * L_0) := by linarith only [hNL0]
    have hdiv : 1 / Real.pi ≤ 1 / 3 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) Real.pi_gt_three.le
    have hnn : 0 ≤ (α_f - α_s + 2) * ((N : ℝ) * L_0) := by
      have : 0 ≤ α_f - α_s + 2 := by linarith only [hαsw, hαwf]
      positivity
    have h2 : ((α_f - α_s + 2) * L_0) * (N : ℝ) / Real.pi ≤
        ((α_f - α_s + 2) / 3) * ((N : ℝ) * L_0) :=
      (show ((α_f - α_s + 2) * L_0) * (N : ℝ) / Real.pi =
          ((α_f - α_s + 2) * ((N : ℝ) * L_0)) * (1 / Real.pi) by ring).trans_le
        ((mul_le_mul_of_nonneg_left hdiv hnn).trans_eq (by ring))
    linarith only [h1, h2]
  have hc_card_nn : 0 ≤ 1 / 4 + (α_f - α_s + 2) / 3 := by linarith only [hαsw, hαwf]
  have hmid_raw := sum_mid_strip_abs_le hN1 Subtype.val Subtype.val_injective
    (w_L_far := y_L - α_f * L_0) (w_R_far := y_R + α_f * L_0)
    (yL' := yL') (yR' := yR') (W_mid := (α_f - α_s + 2) * L_0)
    (B_diff := 2 * Δ_b) (c_card := 1 / 4 + (α_f - α_s + 2) / 3) (ρ_den := α_b / α_s)
    hL0 hΔb.le (by positivity) hc_card_nn (hu_in_s k).1 (hu_in_s k).2
    (by linarith only [hs_L, hΔb_L0]) (by linarith only [hs_R, hΔb_L0])
    hcard_bd hdenL hdenR hxyL_geL hxyR_geL y y' y_s S_far E_in
    (fun r ↦ by rw [hS_far]; simp) (fun r ↦ by simp [E_in])
    (fun r hr ↦ let hbk := hnot_far_bulk r hr; hdiff_bulk r hbk.1 hbk.2)
    (fun r hr ↦ let hbk := hnot_far_bulk r hr; hys_bulk r hbk.1 hbk.2)
  have hmid_bd : |∑ r ∈ (Finset.univ \ S_far) \ E_in, (y' r - y r) / (x - y_s r) ^ 2| ≤
      (1 / 4 + (α_f - α_s + 2) / 3) * (α_b / α_s) ^ 2 * (2 / 3) *
        (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) * S_pow := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [h3Δ] : 2 * Δ_b ≤ (2 / 3 : ℝ) * M_far)
      (mul_nonneg hc_card_nn (sq_nonneg (α_b / α_s)))
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (mul_nonneg (mul_nonneg hN_pos.le (Real.rpow_nonneg hL0.le (1 / 4 : ℝ))) hSpow_nn)
    calc |∑ r ∈ (Finset.univ \ S_far) \ E_in, (y' r - y r) / (x - y_s r) ^ 2|
        ≤ (1 / 4 + (α_f - α_s + 2) / 3) * (α_b / α_s) ^ 2 * (2 * Δ_b) *
            ((N : ℝ) * L_0 ^ (1 / 4 : ℝ) * S_pow) := hmid_raw.trans_eq (by ring)
      _ ≤ (1 / 4 + (α_f - α_s + 2) / 3) * (α_b / α_s) ^ 2 * (2 / 3 * M_far) *
            ((N : ℝ) * L_0 ^ (1 / 4 : ℝ) * S_pow) := hmul2
      _ = _ := by ring
  set W := (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) * S_pow
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  set θ_mt := (1 / 4 + (α_f - α_s + 2) / 3) * (α_b / α_s) ^ 2 * (2 / 3) +
    (α_w - α_s) * (α_b / α_s) ^ 2
  have hθmt_nn : 0 ≤ θ_mt := by
    dsimp only [θ_mt]
    have : 0 ≤ α_f - α_s + 2 := by linarith only [hαsw, hαwf]
    have : 0 ≤ α_w - α_s := by linarith only [hαsw]
    positivity
  have hmid_tail : |∑ r ∈ (Finset.univ \ S_far) \ E_in, (y' r - y r) / (x - y_s r) ^ 2| +
      (|(N : ℝ) * ∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| +
       |(N : ℝ) * ∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2|) ≤ θ_mt * W := by
    dsimp only [θ_mt, W]
    linarith only [hmid_bd, htail_bd, show
      ((1 / 4 + (α_f - α_s + 2) / 3) * (α_b / α_s) ^ 2 * (2 / 3) +
        (α_w - α_s) * (α_b / α_s) ^ 2) * ((N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) * S_pow) =
      (1 / 4 + (α_f - α_s + 2) / 3) * (α_b / α_s) ^ 2 * (2 / 3) *
          (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) * S_pow +
        (α_w - α_s) * (α_b / α_s) ^ 2 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) * S_pow by ring]
  set θ_err := C_b * ((ε_bulk + ε_edge) / 64)
  have hcomb_W := tricomi_zero_const_err_W hN1 hκ' hΔb hL0 hCb_ge64 hMfar_pos hε_bulk hε_edge
    hDw_pos hDy_pos hDy_geL hDy_le4 hDy_le2Dw (by linarith only [hxyL_geL, hL0])
    (by linarith only [hxyR_geL, hL0]) rfl hbulk_scale hedge_scale
    (by dsimp only at herr_far; exact herr_far) (by dsimp only at herr_bar; exact herr_bar)
  set θ_cb := (3 / 4 : ℝ) * C_b
  have hcb_lo : θ_cb * W ≤ (N : ℝ) * continuumOp s_L s_R (barrierFn c_b yL' yR')
      (barrierDeriv c_b yL' yR') x := by
    have h1 : (3 / 4 : ℝ) ≤ Real.pi / 4 := by linarith only [Real.pi_gt_three]
    calc θ_cb * W = (N : ℝ) * (c_b * (3 / 4) * S_pow) := by dsimp only [θ_cb, W]; rw [hc_b]; ring
      _ ≤ (N : ℝ) * (c_b * (Real.pi / 4) * S_pow) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hcb_nn) hSpow_nn) hN_pos.le
      _ ≤ (N : ℝ) * continuumOp s_L s_R (barrierFn c_b yL' yR') (barrierDeriv c_b yL' yR') x :=
          mul_le_mul_of_nonneg_left hcont_bar hN_pos.le
  have hθ_budget : θ_mt + θ_err ≤ θ_cb := by
    set B := (ε_bulk + ε_edge) / 64
    have hB_le : B ≤ 3 / 4 := by
      have hcB : c₀ * B ≤ c₀ * (3 / 4) := by
        dsimp only [θ_mt, B] at hbudget hθmt_nn ⊢; linarith only [hbudget, hθmt_nn]
      exact le_of_mul_le_mul_left hcB hc₀_pos
    have hcb_mul := mul_le_mul_of_nonneg_left hCb_ge_c0 (by linarith only [hB_le] : 0 ≤ 3 / 4 - B)
    dsimp only [θ_mt, θ_err, θ_cb, B] at hbudget hcb_mul ⊢; linarith only [hbudget, hcb_mul]
  have hmain : |(∑ r : BlockExt N a K, (y' r - y r) / (x - y_s r) ^ 2) -
      blockDiscreteOp y_s (farPhi w_L w_R S_far y y' y_s)
        (farPhiDeriv w_L w_R S_far y y' y_s) (farPhiDeriv2 w_L w_R S_far y y' y_s) u k| ≤
      blockDiscreteOp y_s (barrierFn c_b yL' yR')
        (barrierDeriv c_b yL' yR') (barrierDeriv2 c_b yL' yR') u k :=
    zero_const_final_algebra hW_nn hθ_budget hsplit3 hcont_far hEin_le le_rfl le_rfl
      hmid_tail hcomb_W hcb_lo
  have hwall_nn : 0 ≤ (1 / Δ₀ ^ 2) * wallPhiDeriv2
      ((x - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * barrierFn c_b yL' yR' x +
      (1 / Δ₀) * wallPhiDeriv
      ((x - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * barrierDeriv c_b yL' yR' x := by
    set v := (x - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀
    set bx := barrierFn c_b yL' yR' x
    set bpx := barrierDeriv c_b yL' yR' x
    set w2 := wallPhiDeriv2 v
    set w1 := wallPhiDeriv v
    have hcompat : Δ₀ * |bpx| ≤ bx := (hb_pt x ⟨(hu_in_s k).1.le, (hu_in_s k).2.le⟩).2.1
    have hw2_nn : 0 ≤ w2 := wallPhiDeriv2_nonneg v
    have habs : |(1 / Δ₀) * w1 * bpx| ≤ (1 / Δ₀ ^ 2) * w2 * bx := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hΔ0)]
      calc (1 / Δ₀) * |w1| * |bpx| = (1 / Δ₀ ^ 2) * |w1| * (Δ₀ * |bpx|) := by
            field_simp [hΔ0.ne']
        _ ≤ (1 / Δ₀ ^ 2) * w2 * bx :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_wallPhiDeriv_le_wallPhiDeriv2 v)
              (by positivity)) hcompat (by positivity) (mul_nonneg (by positivity) hw2_nn)
    linarith only [(abs_le.mp habs).1]
  exact ⟨hmain, hmain.trans (le_add_of_nonneg_right hwall_nn)⟩

/-! ### 3. Main zero-constant-shift barrier domination theorem -/

/-- **Zero-constant-shift Tricomi + fractional barrier domination theorem**:
for an interpolated exterior configuration `y_s ∈ extWeylChamber N a K` bridging `y` and `y'`,
with far-field Tricomi profile `φ := farPhi w_L w_R S_far y y' y_s` and **pure** fractional
barrier `b := barrierFn c_b yL' yR'` (with zero additive constant shift and no `farPhi` inside `b`),
where `c_b := tricomiBarrierCoeff c₀ κ' * M_far * L_0 ^ (1 / 4 : ℝ)`:
1. `C³` derivative chain on `[s_L, s_R]` for both `φ` and `b`.
2. Pointwise `C⁰` and `C¹` bounds on `[s_L, s_R]` for `φ`.
3. Nonnegativity, wall compatibility `Δ₀ * |b' t| ≤ b t`, and decaying upper bound
   `b t ≤ (1 / tricomiRhoLow κ') * c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ)))`
   on `[s_L, s_R]`.
4. Two-sided discrete operator domination (both raw and wall-augmented) for every
   `u ∈ rigidBlockDomain ha hN Δ₀ y_s` and `k : Fin K`. -/
theorem tricomi_zero_const_barrier_dominance {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ Δ_b Δ₀ L_0 c₀ ε_bulk ε_edge q α_s α_w α_f α_b : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hΔb : 0 < Δ_b) (hΔ0 : 0 < Δ₀)
    (hΔ0_le : Δ₀ ≤ Δ_b)
    (hN_bulk : 16 ≤ κ' * (N : ℝ)) (hL0 : 0 < L_0) (hNL0 : 4 ≤ (N : ℝ) * L_0)
    (hq : 5 * κ' / 8 ≤ q)
    (hαs : 0 < α_s) (hαsw : 1 ≤ α_w - α_s) (hαsb : 1 ≤ α_b - α_s)
    (hαwf : 1 ≤ α_f - α_w) (hαwb : α_w ≤ α_b) (hαw_cap : α_w ≤ 4 * α_s)
    (hαb_cap : α_b ≤ 4 * α_s) (hαbw : α_b ≤ 2 * α_w) (hαb16 : α_b ≤ 16)
    (hc₀ : 64 ≤ c₀) (hε_bulk : 0 ≤ ε_bulk) (hε_edge : 0 ≤ ε_edge)
    (hbudget :
      (1 / 4 + (α_f - α_s + 2) / 3) * (α_b / α_s) ^ 2 * (2 / 3) +
        (α_w - α_s) * (α_b / α_s) ^ 2 +
        c₀ * ((ε_bulk + ε_edge) / 64) ≤ (3 / 4) * c₀)
    (hL0_cap : κ' * Real.pi / 4 + (α_b - α_w) * L_0 ≤ Real.pi * q)
    (y y' y_s : BlockExt N a K → ℝ) (hy_s : y_s ∈ extWeylChamber N a K)
    (hwL_cdf : q ≤
      cdf (TauCeti.Probability.semicircleReal 0 1) (y_s (blockLeftIdx ha hN) - α_w * L_0))
    (hwR_cdf : cdf (TauCeti.Probability.semicircleReal 0 1)
      (y_s (blockRightIdx hN) + α_w * L_0) ≤ 1 - q)
    (hedge_sep : Δ_b + 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' * Real.pi / 32)
    (hnear_sep : (α_f - α_w) * L_0 ≤ κ' * Real.pi / 32)
    (hdiff_bulk : ∀ r : BlockExt N a K, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |y' r - y r| ≤ 2 * Δ_b)
    (hdiff_all : ∀ r : BlockExt N a K, |y' r - y r| ≤ 2 * rigidityTol N τ r.1)
    (hys_bulk : ∀ r : BlockExt N a K, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |y_s r - classicalIncLoc N r.1| ≤ Δ_b)
    (hys_all : ∀ r : BlockExt N a K, |y_s r - classicalIncLoc N r.1| ≤
      Δ_b + rigidityTol N τ r.1)
    (hRL : Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ) ≤ L_0 / 16)
    (hwall_ratio : Δ₀ * (1 / (4 * (α_b - α_s) * L_0) + 1 / (κ' * Real.pi / 4)) ≤ 1)
    (hbulk_scale : tricomiErrBulk κ' *
      ((Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)) / L_0) *
      (1 + max 0 (Real.log (4 / L_0))) ≤ ε_bulk)
    (hedge_scale : tricomiErrEdge κ' *
      ((120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) /
        ((N : ℝ) * L_0 ^ (1 / 4 : ℝ))) ≤ ε_edge) :
    let y_L := y_s (blockLeftIdx ha hN)
    let y_R := y_s (blockRightIdx hN)
    let s_L := y_L - α_s * L_0
    let s_R := y_R + α_s * L_0
    let w_L := y_L - α_w * L_0
    let w_R := y_R + α_w * L_0
    let yL' := y_L - α_b * L_0
    let yR' := y_R + α_b * L_0
    let S_far := Finset.univ.filter fun r : BlockExt N a K ↦
      y_s r ≤ y_L - α_f * L_0 ∨ y_R + α_f * L_0 ≤ y_s r
    let M_far := tricomiFarEnv N κ' τ Δ_b
    let c_b := tricomiBarrierCoeff c₀ κ' * M_far * L_0 ^ (1 / 4 : ℝ)
    let φ := farPhi w_L w_R S_far y y' y_s
    let φ' := farPhiDeriv w_L w_R S_far y y' y_s
    let φ'' := farPhiDeriv2 w_L w_R S_far y y' y_s
    let φ''' := farPhiDeriv3 w_L w_R S_far y y' y_s
    let b := barrierFn c_b yL' yR'
    let b' := barrierDeriv c_b yL' yR'
    let b'' := barrierDeriv2 c_b yL' yR'
    let b''' := barrierDeriv3 c_b yL' yR'
    (∀ t ∈ Icc s_L s_R,
      (HasDerivAt φ (φ' t) t ∧ HasDerivAt φ' (φ'' t) t ∧ HasDerivAt φ'' (φ''' t) t) ∧
      (HasDerivAt b (b' t) t ∧ HasDerivAt b' (b'' t) t ∧ HasDerivAt b'' (b''' t) t)) ∧
    (∀ t ∈ Icc s_L s_R,
      |φ t| ≤ tricomiDivK0 κ' * M_far ∧
      |φ' t| ≤ tricomiDivK1 κ' 2 * M_far / min (t - w_L) (w_R - t)) ∧
    (∀ t ∈ Icc s_L s_R,
      0 ≤ b t ∧ Δ₀ * |b' t| ≤ b t ∧
      b t ≤ (1 / tricomiRhoLow κ') * c_b *
        ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ)))) ∧
    (∀ u ∈ rigidBlockDomain ha hN Δ₀ y_s, ∀ k : Fin K,
      |(∑ r : BlockExt N a K, (y' r - y r) / (u k - y_s r) ^ 2) -
          blockDiscreteOp y_s φ φ' φ'' u k| ≤
        blockDiscreteOp y_s b b' b'' u k ∧
      |(∑ r : BlockExt N a K, (y' r - y r) / (u k - y_s r) ^ 2) -
          blockDiscreteOp y_s φ φ' φ'' u k| ≤
        blockDiscreteOp y_s b b' b'' u k +
          ((1 / Δ₀ ^ 2) * wallPhiDeriv2
              ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * b (u k) +
            (1 / Δ₀) * wallPhiDeriv
              ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * b' (u k))) := by
  intro y_L y_R s_L s_R w_L w_R yL' yR' S_far M_far c_b φ φ' φ'' φ''' b b' b'' b'''
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hκ'_pos : 0 < κ' := hκ'.1
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hc₀_pos : 0 < c₀ := by linarith only [hc₀]
  have hαw_pos : 0 < α_w := by linarith only [hαs, hαsw]
  set C_b := tricomiBarrierCoeff c₀ κ'
  have hCb_ge_c0 : c₀ ≤ C_b := le_max_left _ _
  have hCb_ge64 : 64 ≤ C_b := hc₀.trans hCb_ge_c0
  have hCb_ge1K0 : 1 + tricomiDivK0 κ' ≤ C_b := le_max_right _ _
  have hyLR : y_L < y_R := by
    have hlt : (blockLeftIdx ha hN).1 < (blockRightIdx hN).1 := by
      rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp only; omega
    exact (extWeylChamber_def N a K ▸ hy_s) _ _ hlt
  have hαwL_pos : 0 < α_w * L_0 := mul_pos hαw_pos hL0
  have hwLR : w_L < w_R := by dsimp only [w_L, w_R]; linarith only [hyLR, hαwL_pos]
  have hcm := window_bulk_margin_dom hq_pos hwL_cdf hwR_cdf hL0_cap
  set c := κ' * Real.pi / 4
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hyL'_bulk : -2 + c ≤ yL' := by
    have heq : yL' = w_L - (α_b - α_w) * L_0 := by dsimp only [yL', w_L]; ring
    linarith only [hcm.1, heq]
  have hyR'_bulk : yR' ≤ 2 - c := by
    have heq : yR' = w_R + (α_b - α_w) * L_0 := by dsimp only [yR', w_R]; ring
    linarith only [hcm.2, heq]
  have hyL'_sc : -2 < yL' := by linarith only [hyL'_bulk, hc_pos]
  have hyR'_sc : yR' < 2 := by linarith only [hyR'_bulk, hc_pos]
  have hbw_L0_nn : 0 ≤ (α_b - α_w) * L_0 := mul_nonneg (sub_nonneg.mpr hαwb) hL0.le
  have hwL_mem : w_L ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by dsimp only [yL', w_L] at hyL'_sc ⊢; linarith only [hyL'_sc, hbw_L0_nn],
     by dsimp only [w_R, yR'] at hwLR hyR'_sc ⊢; linarith only [hwLR, hyR'_sc, hbw_L0_nn]⟩
  have hwR_mem : w_R ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by linarith only [hwL_mem.1, hwLR],
     by dsimp only [w_R, yR'] at hyR'_sc ⊢; linarith only [hyR'_sc, hbw_L0_nn]⟩
  have hwL_cdf58 : 5 * κ' / 8 ≤ cdf (TauCeti.Probability.semicircleReal 0 1) w_L :=
    hq.trans hwL_cdf
  have hwR_cdf58 : cdf (TauCeti.Probability.semicircleReal 0 1) w_R ≤ 1 - 5 * κ' / 8 :=
    hwR_cdf.trans (by linarith only [hq])
  have hρ0_pos : 0 < tricomiRhoLow κ' := by
    rw [tricomiRhoLow_def]; exact div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have h3Δ : 3 * Δ_b ≤ M_far := by
    dsimp only [M_far]; rw [tricomiFarEnv_def]
    have h3le : (3 : ℝ) ≤ 12 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_four])
    have h1 := mul_le_mul_of_nonneg_right h3le hΔb.le
    have h2 : 0 ≤ 480 / (Real.pi * (κ' * Real.pi / 16) ^ 2) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hN_pos.le _)
    linarith only [h1, h2]
  have hMfar_pos : 0 < M_far := by linarith only [h3Δ, hΔb]
  have hcb_nn : 0 ≤ c_b := by dsimp only [c_b]; positivity
  have hsw_L0 : L_0 ≤ (α_w - α_s) * L_0 := by nlinarith only [hαsw, hL0]
  have hsb_L0 : L_0 ≤ (α_b - α_s) * L_0 := by nlinarith only [hαsb, hL0]
  have hfw_L0 : L_0 ≤ (α_f - α_w) * L_0 := by nlinarith only [hαwf, hL0]
  have hfar_sep : ∀ r ∈ S_far,
      y_s r ≤ w_L - (α_f - α_w) * L_0 ∨ w_R + (α_f - α_w) * L_0 ≤ y_s r := fun r hr ↦ by
    rcases (Finset.mem_filter.mp hr).2 with h1 | h2
    · exact Or.inl (by dsimp only [w_L]; linarith only [h1])
    · exact Or.inr (by dsimp only [w_R]; linarith only [h2])
  have hfar_strict : ∀ r ∈ S_far, y_s r < w_L ∨ w_R < y_s r := fun r hr ↦ by
    rcases hfar_sep r hr with h1 | h2
    · exact Or.inl (by linarith only [h1, hfw_L0, hL0])
    · exact Or.inr (by linarith only [h2, hfw_L0, hL0])
  have hfar_Ioo : ∀ t ∈ Icc s_L s_R, t ∈ Ioo w_L w_R := fun t ht ↦
    ⟨by dsimp only [s_L, w_L] at ht ⊢; linarith only [ht.1, hsw_L0, hL0],
     by dsimp only [s_R, w_R] at ht ⊢; linarith only [ht.2, hsw_L0, hL0]⟩
  have hbar_Ioo : ∀ t ∈ Icc s_L s_R, t ∈ Ioo yL' yR' := fun t ht ↦
    ⟨by dsimp only [s_L, yL'] at ht ⊢; linarith only [ht.1, hsb_L0, hL0],
     by dsimp only [s_R, yR'] at ht ⊢; linarith only [ht.2, hsb_L0, hL0]⟩
  have hbulk_Icc : ∀ t ∈ Icc s_L s_R, t ∈ Icc (-2 + c) (2 - c) := fun t ht ↦
    ⟨by linarith only [hyL'_bulk, (hbar_Ioo t ht).1],
     by linarith only [hyR'_bulk, (hbar_Ioo t ht).2]⟩
  have hsc_Ioo : ∀ t ∈ Icc s_L s_R, t ∈ Ioo (-2 : ℝ) 2 := fun t ht ↦
    ⟨by linarith only [(hbulk_Icc t ht).1, hc_pos],
     by linarith only [(hbulk_Icc t ht).2, hc_pos]⟩
  set w := (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)
  set R := Δ_b + w
  have hR_pos : 0 < R := add_pos hΔb (tricomi_w_pos hN1 hκ'_pos)
  have hfar_env : ∀ t ∈ Ioo w_L w_R,
      farGAbs w_L w_R S_far y y' y_s t ≤ M_far := fun t ht ↦ by
    dsimp only [M_far]; rw [tricomiFarEnv_def]
    exact farGAbs_le hN1 hκ' hΔb hN_bulk hwLR hwL_mem hwR_mem hwL_cdf58 hwR_cdf58
      (L_sep := (α_f - α_w) * L_0) (by linarith only [hRL, hR_pos, hfw_L0])
      hedge_sep S_far y y' y_s hfar_sep
      (fun r _ h1 h2 ↦ hdiff_bulk r h1 h2) (fun r _ ↦ hdiff_all r)
      (fun r _ h1 h2 ↦ hys_bulk r h1 h2) (fun r _ ↦ hys_all r) ht
  have hfar_deriv_bds : ∀ t ∈ Icc s_L s_R,
      let dw := min (t - w_L) (w_R - t)
      |φ t| ≤ tricomiDivK0 κ' * M_far ∧
      |φ' t| ≤ tricomiDivK1 κ' 2 * M_far / dw ∧
      |φ'' t| ≤ tricomiDivK2 κ' 2 5 * M_far / dw ^ 2 ∧
      |φ''' t| ≤ tricomiDivK3 κ' 2 5 18 * M_far / dw ^ 3 := by
    intro t ht dw
    have htw := hfar_Ioo t ht
    have hdw_pos : 0 < dw := lt_min (sub_pos.mpr htw.1) (sub_pos.mpr htw.2)
    have hdw_le4 : dw ≤ 4 :=
      (min_le_left _ _).trans (by linarith only [hwL_mem.1, htw.2, hwR_mem.2])
    have hfg := farG_deriv_le_farGAbs htw hfar_strict (y := y) (y' := y')
    have hM := hfar_env t htw
    have hmul : ∀ a p : ℝ, 0 ≤ a → 0 < p →
        a / p * farGAbs w_L w_R S_far y y' y_s t ≤ a * M_far / p := fun a p ha hp ↦
      (mul_le_mul_of_nonneg_left hM (div_nonneg ha hp.le)).trans_eq (by ring)
    have hbd := divRho_deriv_bounds (g := farG w_L w_R S_far y y' y_s)
      (g' := farGDeriv w_L w_R S_far y y' y_s) (g'' := farGDeriv2 w_L w_R S_far y y' y_s)
      (g''' := farGDeriv3 w_L w_R S_far y y' y_s) (A₁ := 2) (A₂ := 5) (A₃ := 18)
      hc_pos (hbulk_Icc t ht) hdw_pos hdw_le4 hMfar_pos.le (by norm_num) (by norm_num) (by norm_num)
      ((hfg.1).trans hM)
      ((hfg.2.1).trans (hmul 2 dw (by norm_num) hdw_pos))
      ((hfg.2.2.1).trans (hmul 5 (dw ^ 2) (by norm_num) (sq_pos_of_pos hdw_pos)))
      ((hfg.2.2.2).trans (hmul 18 (dw ^ 3) (by norm_num) (pow_pos hdw_pos 3)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [φ]; rw [farPhi_def, tricomiDivK0_def, tricomiRhoLow_def]; convert hbd.1 using 1
    · dsimp only [φ']; rw [farPhiDeriv_def, tricomiDivK1_def, tricomiRhoLow_def, rhoB1_def]
      convert hbd.2.1 using 1
    · dsimp only [φ'']; rw [farPhiDeriv2_def, tricomiDivK2_def, tricomiRhoLow_def,
        rhoB1_def, rhoB2_def]; convert hbd.2.2.1 using 1
    · dsimp only [φ''']; rw [farPhiDeriv3_def, tricomiDivK3_def, tricomiRhoLow_def,
        rhoB1_def, rhoB2_def, rhoB3_def]; convert hbd.2.2.2 using 1
  have hbarr_env : ∀ t ∈ Icc s_L s_R, barrG c_b yL' yR' t ≤ 2 * C_b * M_far := fun t ht ↦ by
    rw [barrG_def, fracBarrierL_def, fracBarrierR_def]
    have h1 : L_0 ≤ t - yL' := by
      have : s_L - yL' = (α_b - α_s) * L_0 := by dsimp only [s_L, yL']; ring
      linarith only [ht.1, this, hsb_L0]
    have h2 : L_0 ≤ yR' - t := by
      have : yR' - s_R = (α_b - α_s) * L_0 := by dsimp only [s_R, yR']; ring
      linarith only [ht.2, this, hsb_L0]
    have hr1 := Real.rpow_le_rpow_of_nonpos hL0 h1 (by norm_num : (-(1 / 4 : ℝ)) ≤ 0)
    have hr2 := Real.rpow_le_rpow_of_nonpos hL0 h2 (by norm_num : (-(1 / 4 : ℝ)) ≤ 0)
    have hcancel : L_0 ^ (1 / 4 : ℝ) * L_0 ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    calc c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ)))
        ≤ c_b * (L_0 ^ (-(1 / 4 : ℝ)) + L_0 ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) hcb_nn
      _ = 2 * C_b * M_far * (L_0 ^ (1 / 4 : ℝ) * L_0 ^ (-(1 / 4 : ℝ))) := by
          dsimp only [c_b, C_b]; ring
      _ = 2 * C_b * M_far := by rw [hcancel, mul_one]
  have hbar_deriv_bds : ∀ t ∈ Icc s_L s_R,
      let dy := min (t - yL') (yR' - t)
      |b t| ≤ tricomiDivK0 κ' * (2 * C_b * M_far) ∧
      |b' t| ≤ tricomiDivK1 κ' (1 / 4) * (2 * C_b * M_far) / dy ∧
      |b'' t| ≤ tricomiDivK2 κ' (1 / 4) (5 / 16) * (2 * C_b * M_far) / dy ^ 2 ∧
      |b''' t| ≤ tricomiDivK3 κ' (1 / 4) (5 / 16) (45 / 64) * (2 * C_b * M_far) / dy ^ 3 := by
    intro t ht dy
    have hty := hbar_Ioo t ht
    have hdy_pos : 0 < dy := lt_min (sub_pos.mpr hty.1) (sub_pos.mpr hty.2)
    have hdy_le4 : dy ≤ 4 :=
      (min_le_left _ _).trans (by linarith only [hyL'_sc, hty.2, hyR'_sc])
    have hbg := barrG_rel_deriv_bounds hcb_nn hty
    have hbg_nn : 0 ≤ barrG c_b yL' yR' t := by
      rw [barrG_def, fracBarrierL_def, fracBarrierR_def]
      exact mul_nonneg hcb_nn (add_nonneg (Real.rpow_nonneg (sub_pos.mpr hty.1).le _)
        (Real.rpow_nonneg (sub_pos.mpr hty.2).le _))
    have hM := hbarr_env t ht
    have hbd := divRho_deriv_bounds (g := barrG c_b yL' yR') (g' := barrGDeriv c_b yL' yR')
      (g'' := barrGDeriv2 c_b yL' yR') (g''' := barrGDeriv3 c_b yL' yR')
      (A₁ := 1 / 4) (A₂ := 5 / 16) (A₃ := 45 / 64)
      hc_pos (hbulk_Icc t ht) hdy_pos hdy_le4 (by positivity) (by norm_num) (by norm_num)
      (by norm_num) (by rw [abs_of_nonneg hbg_nn]; exact hM)
      (hbg.1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM (by norm_num)) hdy_pos.le))
      (hbg.2.1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM (by norm_num)) (sq_nonneg dy)))
      (hbg.2.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM (by norm_num)) (pow_nonneg hdy_pos.le 3)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [b]; rw [barrierFn_def, tricomiDivK0_def, tricomiRhoLow_def]; convert hbd.1 using 1
    · dsimp only [b']; rw [barrierDeriv_def, tricomiDivK1_def, tricomiRhoLow_def, rhoB1_def]
      convert hbd.2.1 using 1
    · dsimp only [b'']; rw [barrierDeriv2_def, tricomiDivK2_def, tricomiRhoLow_def,
        rhoB1_def, rhoB2_def]; convert hbd.2.2.1 using 1
    · dsimp only [b''']; rw [barrierDeriv3_def, tricomiDivK3_def, tricomiRhoLow_def,
        rhoB1_def, rhoB2_def, rhoB3_def]; convert hbd.2.2.2 using 1
  have hb_pt : ∀ t ∈ Icc s_L s_R,
      0 ≤ b t ∧ Δ₀ * |b' t| ≤ b t ∧
      b t ≤ (1 / tricomiRhoLow κ') * c_b *
        ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) := by
    intro t ht
    have hty := hbar_Ioo t ht
    have hbr := abs_barrierDeriv_le_mul_barrierFn hcb_nn hc_pos hty (hbulk_Icc t ht)
    have hdy_ge_bs : (α_b - α_s) * L_0 ≤ min (t - yL') (yR' - t) :=
      le_min (by dsimp only [s_L, yL'] at ht ⊢; linarith only [ht.1])
        (by dsimp only [s_R, yR'] at ht ⊢; linarith only [ht.2])
    have hb_nn : 0 ≤ b t := by
      dsimp only [b]; rw [barrierFn_def]
      refine div_nonneg ?_ (stdSemicircleDensity_nonneg t)
      rw [barrG_def, fracBarrierL_def, fracBarrierR_def]
      exact mul_nonneg hcb_nn (add_nonneg (Real.rpow_nonneg (sub_pos.mpr hty.1).le _)
        (Real.rpow_nonneg (sub_pos.mpr hty.2).le _))
    have hwall_b : Δ₀ * |b' t| ≤ b t := by
      have h1 : 1 / (4 * min (t - yL') (yR' - t)) ≤ 1 / (4 * (α_b - α_s) * L_0) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hdy_ge_bs])
      have hratio : 1 / (4 * min (t - yL') (yR' - t)) + 1 / c ≤
          1 / (4 * (α_b - α_s) * L_0) + 1 / (κ' * Real.pi / 4) := by
        dsimp only [c]; linarith only [h1]
      calc Δ₀ * |b' t|
          ≤ Δ₀ * ((1 / (4 * min (t - yL') (yR' - t)) + 1 / c) * b t) :=
            mul_le_mul_of_nonneg_left hbr hΔ0.le
        _ = (Δ₀ * (1 / (4 * min (t - yL') (yR' - t)) + 1 / c)) * b t := by ring
        _ ≤ (Δ₀ * (1 / (4 * (α_b - α_s) * L_0) + 1 / (κ' * Real.pi / 4))) * b t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hΔ0.le) hb_nn
        _ ≤ 1 * b t := mul_le_mul_of_nonneg_right hwall_ratio hb_nn
        _ = b t := one_mul _
    have hρ_lo : tricomiRhoLow κ' ≤ stdSemicircleDensity t := by
      rw [tricomiRhoLow_def]
      exact (stdSemicircleDensity_deriv_bounds_of_margin hc_pos t (hbulk_Icc t ht)).1
    have hbar_up : b t ≤ (1 / tricomiRhoLow κ') * c_b *
        ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) := by
      dsimp only [b]; rw [barrierFn_def, barrG_def, fracBarrierL_def, fracBarrierR_def]
      have hgnn : 0 ≤ c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) :=
        mul_nonneg hcb_nn (add_nonneg (Real.rpow_nonneg (sub_pos.mpr hty.1).le _)
          (Real.rpow_nonneg (sub_pos.mpr hty.2).le _))
      calc c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) /
              stdSemicircleDensity t
          ≤ c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) /
              tricomiRhoLow κ' := div_le_div_of_nonneg_left hgnn hρ0_pos hρ_lo
        _ = (1 / tricomiRhoLow κ') * c_b *
              ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) := by ring
    exact ⟨hb_nn, hwall_b, hbar_up⟩
  have hnot_far_bulk : ∀ r : BlockExt N a K, r ∉ S_far →
      (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧
        (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
    intro r hr
    have hmem : ¬(y_s r ≤ y_L - α_f * L_0 ∨ y_R + α_f * L_0 ≤ y_s r) := by
      simpa [S_far] using hr
    push Not at hmem
    constructor <;> by_contra hnb <;> push Not at hnb
    · have htol := rigidityTol_le_global hN1 τ r.1
      have hcls := classicalIncLoc_mem_cell_Ioo r.1
      have hcdf_q : cdf (TauCeti.Probability.semicircleReal 0 1)
          (semicircleCell N (r.1.val + 1)) = (r.1.val + 1 : ℝ) / (N : ℝ) := by
        rw [cdf_semicircleCell hN1 (Nat.le_of_lt_succ (Nat.lt_succ_of_le r.1.isLt))]
        push_cast; rfl
      have hlt1 : (r.1.val + 1 : ℝ) / (N : ℝ) < κ' / 2 := (div_lt_iff₀ hN_pos).mpr hnb
      have hq_le : semicircleCell N (r.1.val + 1) ≤ w_L := by
        by_contra hgt; push Not at hgt
        have := (cdf (TauCeti.Probability.semicircleReal 0 1)).mono hgt.le
        rw [hcdf_q] at this; linarith only [hwL_cdf58, this, hlt1, hκ'_pos]
      have hdiff := cdf_semicircle_sub_le hq_le; rw [hcdf_q] at hdiff
      have hgap := mul_le_mul_of_nonneg_left (by linarith only [hwL_cdf58, hlt1, hdiff] :
        κ' / 8 ≤ Real.pi⁻¹ * (w_L - semicircleCell N (r.1.val + 1))) Real.pi_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at hgap
      have hys_hi := (abs_le.mp (hys_all r)).2
      have hpk : 0 < κ' * Real.pi := by positivity
      have heq : y_L - α_f * L_0 = w_L - (α_f - α_w) * L_0 := by dsimp only [w_L]; ring
      linarith only [hmem.1, heq, hys_hi, hcls.2, hgap, htol, hedge_sep, hnear_sep, hpk]
    · have htol := rigidityTol_le_global hN1 τ r.1
      have hcls := classicalIncLoc_mem_cell_Ioo r.1
      have hcdf_q : cdf (TauCeti.Probability.semicircleReal 0 1) (semicircleCell N r.1.val) =
          (r.1.val : ℝ) / (N : ℝ) := cdf_semicircleCell hN1 r.1.isLt.le
      have hgt1 : 1 - κ' / 2 < (r.1.val : ℝ) / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr hnb
      have hq_ge : w_R ≤ semicircleCell N r.1.val := by
        by_contra hlt; push Not at hlt
        have := (cdf (TauCeti.Probability.semicircleReal 0 1)).mono hlt.le
        rw [hcdf_q] at this; linarith only [hwR_cdf58, this, hgt1, hκ'_pos]
      have hdiff := cdf_semicircle_sub_le hq_ge; rw [hcdf_q] at hdiff
      have hgap := mul_le_mul_of_nonneg_left (by linarith only [hwR_cdf58, hgt1, hdiff] :
        κ' / 8 ≤ Real.pi⁻¹ * (semicircleCell N r.1.val - w_R)) Real.pi_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at hgap
      have hys_lo := (abs_le.mp (hys_all r)).1
      have hpk : 0 < κ' * Real.pi := by positivity
      have heq : y_R + α_f * L_0 = w_R + (α_f - α_w) * L_0 := by dsimp only [w_R]; ring
      linarith only [hmem.2, heq, hys_lo, hcls.1, hgap, htol, hedge_sep, hnear_sep, hpk]
  refine ⟨?_, ?_, hb_pt, ?_⟩
  · intro t ht
    exact ⟨hasDerivAt_farPhi_chain (hfar_Ioo t ht) (hsc_Ioo t ht) hfar_strict,
      hasDerivAt_barrierFn_chain (hbar_Ioo t ht) (hsc_Ioo t ht)⟩
  · intro t ht
    exact ⟨(hfar_deriv_bds t ht).1, (hfar_deriv_bds t ht).2.1⟩
  · exact tricomi_zero_const_op_dom ha hN S_far y y' y_s hκ' hΔb hΔ0 hΔ0_le hN_bulk hL0 hNL0
      hαs hαsw hαsb hαwf hαw_cap hαb_cap hαbw hαb16 hc₀_pos hε_bulk hε_edge hbudget
      hCb_ge_c0 hCb_ge64 hCb_ge1K0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hy_s hyL'_sc hyR'_sc hwL_mem hwR_mem hwL_cdf58 hwR_cdf58 hedge_sep h3Δ hRL
      hbulk_scale hedge_scale hdiff_bulk hys_bulk hys_all hfar_strict hfar_Ioo hbar_Ioo hsc_Ioo
      hfar_env hfar_deriv_bds hbar_deriv_bds hb_pt hnot_far_bulk

end PaperLib.Probability.RandomMatrixUniversality.BGG
