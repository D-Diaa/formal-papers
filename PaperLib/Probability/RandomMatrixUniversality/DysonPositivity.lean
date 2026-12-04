module

public import PaperLib.Probability.RandomMatrixUniversality.DysonShellTail

/-!
# High-Probability Positivity Propagation for `dysonProp`

This module combines `prob_energy1_bounds_compl_le`, `prob_moser_log_dirichlet_compl_le`,
and `prob_degiorgi_linfty_compl_le` to establish `prob_dysonProp_positivity_compl_le`:
if an adapted set `S₀ ⊆ idxBall i (2 * R_in)` covers at least half of `idxBall i (2 * R_in)`,
then `dysonProp *ᵥ 1_{S₀}` stays bounded below by a universal `δ₀(κ') > 0` on
`idxBall i R_in` across `n ∈ [L / 2, L]` with overwhelming probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix BigOperators

namespace ProbabilityTheory

section DysonPositivity

/-- Complement identity for the row-stochastic Dyson propagator:
`(dysonProp B h k₁ k₂ *ᵥ (1 - f)) x = 1 - (dysonProp B h k₁ k₂ *ᵥ f) x`. -/
theorem dysonProp_mulVec_one_sub {N : ℕ} (B : ℕ → Fin N → Fin N → ℝ) (h : ℝ)
    (k₁ k₂ : ℕ) (f : Fin N → ℝ) (x : Fin N) :
    (dysonProp B h k₁ k₂ *ᵥ fun y ↦ 1 - f y) x = 1 - (dysonProp B h k₁ k₂ *ᵥ f) x := by
  simp only [Matrix.mulVec, dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib,
    dysonProp_row_sum]

/-- Polynomial upper bound for the per-step remainder and Chebyshev variance numerator of
`prob_moser_log_dirichlet_compl_le`, reduced directly to `trunc_rem_and_var_le` at `M_v = 2 / ε`. -/
private lemma moser_rem_var_le {N : ℕ} (hN : 1 ≤ N)
    {h w ε r_gap R_G : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hw : 0 < w) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 < r_gap) (hRG : 0 ≤ R_G) :
    let L_ε : ℝ := Real.log (2 / ε)
    let B_det : ℝ := 5 + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
    let Rem_mos : ℝ :=
      (N : ℝ) * (4 * ((1 / ε) * 1 + (1 / ε ^ 2) * 1 ^ 2) * (h / r_gap ^ 2) ^ 2 +
        L_ε * ((4 / w) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
            h ^ 2 * (5 / 2 + 2 / r_gap)) +
          (38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
            h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          (300 / w ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
        2 * (4 / w) * (1 / ε) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2)
    Rem_mos ≤ (10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h * (1 + R_G) ^ 9 *
        (1 + 1 / w) ^ 3 * (1 + 1 / r_gap) ^ 6 * (1 + 2 / ε) ^ 2 ∧
    (((38 / w ^ 2) * L_ε) ^ 2 / 2 + 8 * (N : ℝ) ^ 2 * ((4 / w) * L_ε / r_gap) ^ 2) ≤
      (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / w) ^ 4 * (1 + 1 / r_gap) ^ 2 * (1 + 2 / ε) ^ 4 := by
  intro L_ε B_det Rem_mos
  set M_v : ℝ := 2 / ε
  have hMv_ge2 : 2 ≤ M_v := by
    dsimp only [M_v]; rw [le_div_iff₀ hε0]; linarith only [hε1]
  have hMv_pos : 0 < M_v := by linarith only [hMv_ge2]
  have hLε_nn : 0 ≤ L_ε := Real.log_nonneg (by linarith only [hMv_ge2])
  have hLε_le_Mv2 : L_ε ≤ M_v ^ 2 := by
    have h1 : L_ε ≤ M_v - 1 := Real.log_le_sub_one_of_pos hMv_pos
    have h2 : M_v ≤ M_v ^ 2 := by nlinarith only [hMv_ge2]
    linarith only [h1, h2]
  have hinv_le : 1 / ε ≤ M_v ^ 2 := by
    have h1 : 1 / ε ≤ M_v := by dsimp only [M_v]; linarith only [div_pos zero_lt_one hε0,
      show 2 / ε = 2 * (1 / ε) by ring]
    have h2 : M_v ≤ M_v ^ 2 := by nlinarith only [hMv_ge2]
    exact h1.trans h2
  have hinv2_le : 1 / ε ^ 2 ≤ M_v ^ 2 := by
    dsimp only [M_v]; rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
  obtain ⟨hRtr, hVtr⟩ := trunc_rem_and_var_le hN hh0 hh1 hw hr hRG hMv_pos.le
  have hB_nn : 0 ≤ B_det := by dsimp only [B_det]; positivity
  constructor
  · have h1 : 4 * ((1 / ε) * 1 + (1 / ε ^ 2) * 1 ^ 2) * (h / r_gap ^ 2) ^ 2 ≤
        4 * (2 * M_v * M_v + 2 * M_v ^ 2) * (h / r_gap ^ 2) ^ 2 := by
      have hcoef : (1 / ε) * 1 + (1 / ε ^ 2) * 1 ^ 2 ≤ 2 * M_v * M_v + 2 * M_v ^ 2 := by
        nlinarith only [hinv_le, hinv2_le, sq_nonneg M_v]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by norm_num))
        (sq_nonneg _)
    have h2 : L_ε * ((4 / w) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
            h ^ 2 * (5 / 2 + 2 / r_gap)) +
          (38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
            h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          (300 / w ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) ≤
        M_v ^ 2 * ((4 / w) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
            h ^ 2 * (5 / 2 + 2 / r_gap)) +
          (38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
            h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          (300 / w ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) :=
      mul_le_mul_of_nonneg_right hLε_le_Mv2 (by positivity)
    have h3 : 2 * (4 / w) * (1 / ε) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 ≤
        2 * (4 / w) * (2 * M_v) * M_v * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 := by
      have hfac : 0 ≤ 2 * (4 / w) * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 := by positivity
      have hcoef : (1 / ε) * 1 ≤ (2 * M_v) * M_v := by nlinarith only [hinv_le, sq_nonneg M_v]
      have hmul := mul_le_mul_of_nonneg_right hcoef hfac
      linarith only [hmul,
        show 2 * (4 / w) * (1 / ε) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 =
          ((1 / ε) * 1) * (2 * (4 / w) * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) by ring,
        show 2 * (4 / w) * (2 * M_v) * M_v * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 =
          ((2 * M_v) * M_v) * (2 * (4 / w) * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) by ring]
    have hle : Rem_mos ≤ (N : ℝ) * (4 * (2 * M_v * M_v + 2 * M_v ^ 2) * (h / r_gap ^ 2) ^ 2 +
        M_v ^ 2 * ((4 / w) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
            h ^ 2 * (5 / 2 + 2 / r_gap)) +
          (38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
            h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          (300 / w ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
        2 * (4 / w) * (2 * M_v) * M_v * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) (Nat.cast_nonneg N)
    exact hle.trans hRtr
  · have ha : ((38 / w ^ 2) * L_ε) ^ 2 / 2 ≤ ((38 / w ^ 2) * M_v ^ 2) ^ 2 / 2 :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hLε_le_Mv2 (by positivity)) 2)
        (by norm_num)
    have hb : 8 * (N : ℝ) ^ 2 * ((4 / w) * L_ε / r_gap) ^ 2 ≤
        8 * (N : ℝ) ^ 2 * ((4 / w) * M_v ^ 2 / r_gap) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLε_le_Mv2 (by positivity)) hr.le)
          2)
        (by positivity)
    exact (add_le_add ha hb).trans hVtr

/-- Coarse remainder bound for `prob_energy1_bounds_compl_le` at `M_v = 1`. -/
private lemma energy1_rem_var_le {N : ℕ} (hN : 1 ≤ N)
    {h d r_gap R_G : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hd : 0 < d) (hr : 0 < r_gap) (hRG : 0 ≤ R_G) :
    let B_det : ℝ := 5 + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
    let Rem1 : ℝ :=
      (N : ℝ) * (4 * (1 * (1 : ℝ) + 0 * (1 : ℝ) ^ 2) * (h / r_gap ^ 2) ^ 2 +
        (1 : ℝ) * ((1 / d) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
            h ^ 2 * (5 / 2 + 2 / r_gap)) +
          (6 / d ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
            h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          (24 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
        2 * (1 / d) * 1 * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2)
    Rem1 ≤ 4 * (10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h * (1 + R_G) ^ 9 *
        (1 + 1 / d) ^ 3 * (1 + 1 / r_gap) ^ 6 ∧
    (((6 / d ^ 2) * (1 : ℝ)) ^ 2 / 2 + 8 * (N : ℝ) ^ 2 * ((1 / d) * (1 : ℝ) / r_gap) ^ 2) ≤
      16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / d) ^ 4 * (1 + 1 / r_gap) ^ 2 := by
  intro B_det Rem1
  obtain ⟨hRtr, hVtr⟩ := trunc_rem_and_var_le hN hh0 hh1 hd hr hRG zero_le_one
  have hB_nn : 0 ≤ B_det := by dsimp only [B_det]; positivity
  constructor
  · have h1 : 4 * (1 * (1 : ℝ) + 0 * (1 : ℝ) ^ 2) * (h / r_gap ^ 2) ^ 2 ≤
        4 * (2 * (1 : ℝ) * 1 + 2 * (1 : ℝ) ^ 2) * (h / r_gap ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have h2 : (1 / d) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
          h ^ 2 * (5 / 2 + 2 / r_gap)) ≤
        (4 / d) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
          h ^ 2 * (5 / 2 + 2 / r_gap)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hd.le) (by positivity)
    have h3 : (6 / d ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
          h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) ≤
        (38 / d ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
          h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg d))
        (by positivity)
    have h4 : (24 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 ≤
        (300 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 := by
      have hfac : 0 ≤ h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 := by positivity
      have hm := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num : (24 : ℝ) ≤ 300) (pow_nonneg hd.le 3)) hfac
      linarith only [hm,
        show (24 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 =
          (24 / d ^ 3) * (h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) by ring,
        show (300 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 =
          (300 / d ^ 3) * (h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) by ring]
    have h5 : 2 * (1 / d) * 1 * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 ≤
        2 * (4 / d) * (2 * 1) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 := by
      have hfac : 0 ≤ (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 := by positivity
      have hm := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 16) hd.le) hfac
      linarith only [hm,
        show 2 * (1 / d) * 1 * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 =
          (2 / d) * ((R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) by ring,
        show 2 * (4 / d) * (2 * 1) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2 =
          (16 / d) * ((R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) by ring]
    have hle : Rem1 ≤ (N : ℝ) * (4 * (2 * (1 : ℝ) * 1 + 2 * (1 : ℝ) ^ 2) * (h / r_gap ^ 2) ^ 2 +
        (1 : ℝ) ^ 2 * ((4 / d) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
            h ^ 2 * (5 / 2 + 2 / r_gap)) +
          (38 / d ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
            h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          (300 / d ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
        2 * (4 / d) * (2 * 1) * 1 * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2) :=
      mul_le_mul_of_nonneg_left
        (by simp only [one_pow, one_mul]; linarith only [h1, h2, h3, h4, h5])
        (Nat.cast_nonneg N)
    exact hle.trans (hRtr.trans_eq (by ring))
  · have ha : ((6 / d ^ 2) * (1 : ℝ)) ^ 2 / 2 ≤ ((38 / d ^ 2) * (1 : ℝ) ^ 2) ^ 2 / 2 :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity)
          (by rw [one_pow, mul_one, mul_one]
              exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg d)) 2)
        (by norm_num)
    have hb : 8 * (N : ℝ) ^ 2 * ((1 / d) * (1 : ℝ) / r_gap) ^ 2 ≤
        8 * (N : ℝ) ^ 2 * ((4 / d) * (1 : ℝ) ^ 2 / r_gap) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right
            (by rw [one_pow, mul_one, mul_one]
                exact div_le_div_of_nonneg_right (by norm_num) hd.le) hr.le) 2)
        (by positivity)
    exact (add_le_add ha hb).trans (hVtr.trans_eq (by ring))

private lemma positivity_caps {N L : ℕ}
    {h R_in r_inf R d w_mos r_gap R_G C_w C_w_sum c_lo ε L_ε C_h_dg C_h
      C_V1 lam_d1 lam_e1 lam_e_mos err_h rem1 var1 remMos varMos : ℝ}
    (hN_ge1 : (1 : ℝ) ≤ N) (hh0 : 0 < h) (hh_le_sh : h ≤ Real.sqrt h)
    (hRin_ge1 : 1 ≤ R_in) (hr_inf_pos : 0 < r_inf) (hR_ge_Rin : R_in ≤ R)
    (hR_eq_Nr : R = (N : ℝ) * r_inf) (hd_eq : d = 8 * r_inf)
    (hLh_hi : (L : ℝ) * h ≤ 4 * r_inf) (hLh_le_4 : (L : ℝ) * h ≤ 4)
    (h1_rinf_le : 1 + 1 / r_inf ≤ 2 * (N : ℝ)) (h1_d_le : 1 + 1 / d ≤ 2 * (N : ℝ))
    (hw_mos_pos : 0 < w_mos) (h1_wmos_le : 1 + 1 / w_mos ≤ 2 * (N : ℝ))
    (hr : 0 < r_gap) (hRG : 0 ≤ R_G) (hCw_pos : 0 < C_w) (hCwsum_pos : 0 < C_w_sum)
    (hclo_pos : 0 < c_lo) (hε_pos : 0 < ε) (hLε_ge2 : 2 ≤ L_ε) (hChdg_pos : 0 < C_h_dg)
    (hCV1_eq : C_V1 = Real.exp (C_w / 2) * (C_w_sum + c_lo) / 16)
    (hlam_d1_eq : lam_d1 = (c_lo / 8) * R_in) (hlam_e1_eq : lam_e1 = (c_lo / 16) * R_in)
    (hlam_e_mos_eq : lam_e_mos = R * L_ε)
    (herr_eq : err_h = C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6)
    (herr1 : err_h ≤ 1)
    (hCh_rem1 : 128 * (10 : ℝ) ^ 11 * (8 / c_lo) ≤ C_h)
    (hCh_w : 4 * C_w ≤ C_h)
    (hCh_rem2 : 128 * (10 : ℝ) ^ 11 * (1 + 2 / ε) ^ 2 ≤ C_h)
    (hCh_var1 : 3 * (1024 * (10 : ℝ) ^ 4 * (16 / c_lo) ^ 2) ≤ C_h)
    (hCh_var2 : 3 * (64 * (10 : ℝ) ^ 4 * (1 + 2 / ε) ^ 4) ≤ C_h)
    (hCh_dg : 3 * (256 * C_h_dg * (1 + 2 / ε) ^ 4) ≤ C_h)
    (hrem1_nn : 0 ≤ rem1)
    (hRem1_bd : rem1 ≤ 4 * (10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h * (1 + R_G) ^ 9 *
      (1 + 1 / d) ^ 3 * (1 + 1 / r_gap) ^ 6)
    (hvar1_nn : 0 ≤ var1)
    (hVar1_bd : var1 ≤ 16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / d) ^ 4 *
      (1 + 1 / r_gap) ^ 2)
    (hRemMos_bd : remMos ≤ (10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h * (1 + R_G) ^ 9 *
      (1 + 1 / w_mos) ^ 3 * (1 + 1 / r_gap) ^ 6 * (1 + 2 / ε) ^ 2)
    (hvarMos_nn : 0 ≤ varMos)
    (hVarMos_bd : varMos ≤ (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / w_mos) ^ 4 *
      (1 + 1 / r_gap) ^ 2 * (1 + 2 / ε) ^ 4) :
    (L : ℝ) * rem1 ≤ (c_lo / 8) * R_in ∧
    C_w * h / d ≤ 1 / 2 ∧
    ((L : ℝ) * h / ((N : ℝ) * d ^ 2)) * 1 *
      (Real.exp (C_w * (L : ℝ) * h / d) * (C_w_sum * R + (lam_d1 + 2 * lam_e1 +
        (L : ℝ) * rem1))) ≤ C_V1 ∧
    C_h_dg * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 9 * (1 + 1 / r_inf) ^ 4 *
      (1 + 1 / r_gap) ^ 6 * (1 + 1 / (ε / 2)) ^ 4 * (1 + (1 : ℝ)) ^ 4 ≤ err_h / 3 ∧
    ((L : ℝ) * h ^ 2 * var1) / lam_e1 ^ 2 ≤ err_h / 3 ∧
    ((L : ℝ) * h ^ 2 * varMos) / lam_e_mos ^ 2 ≤ err_h / 3 ∧
    4 * (L : ℝ) * remMos ≤ R * L_ε := by
  have hRin_pos : 0 < R_in := by linarith only [hRin_ge1]
  have hR_ge1 : 1 ≤ R := hRin_ge1.trans hR_ge_Rin
  have hR_pos : 0 < R := by linarith only [hR_ge1]
  have hd_pos : 0 < d := by linarith only [hd_eq, hr_inf_pos]
  have hN_pos : (0 : ℝ) < N := by linarith only [hN_ge1]
  have hCh_pos : 0 < C_h := lt_of_lt_of_le (by positivity) hCh_w
  have hG9 : (1 : ℝ) ≤ (1 + R_G) ^ 9 := one_le_pow₀ (by linarith only [hRG])
  have hG9_nn : 0 ≤ (1 + R_G) ^ 9 := by positivity
  have hΓ1 : (1 : ℝ) ≤ (1 + 1 / r_gap) ^ 6 := by
    have : 0 < 1 / r_gap := by positivity
    exact one_le_pow₀ (by linarith only [this])
  have hΓ6_nn : 0 ≤ (1 + 1 / r_gap) ^ 6 := by positivity
  have hΓ26 : (1 + 1 / r_gap) ^ 2 ≤ (1 + 1 / r_gap) ^ 6 := by
    have : 0 < 1 / r_gap := by positivity
    exact pow_le_pow_right₀ (by linarith only [this]) (by norm_num)
  have hΓ2_nn : 0 ≤ (1 + 1 / r_gap) ^ 2 := by positivity
  have hd3 : (1 + 1 / d) ^ 3 ≤ 8 * (N : ℝ) ^ 3 := by
    calc (1 + 1 / d) ^ 3 ≤ (2 * (N : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h1_d_le 3
      _ = 8 * (N : ℝ) ^ 3 := by ring
  have hd3_nn : 0 ≤ (1 + 1 / d) ^ 3 := by positivity
  have hd4 : (1 + 1 / d) ^ 4 ≤ 16 * (N : ℝ) ^ 4 := by
    calc (1 + 1 / d) ^ 4 ≤ (2 * (N : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h1_d_le 4
      _ = 16 * (N : ℝ) ^ 4 := by ring
  have hd4_nn : 0 ≤ (1 + 1 / d) ^ 4 := by positivity
  have hr4 : (1 + 1 / r_inf) ^ 4 ≤ 16 * (N : ℝ) ^ 4 := by
    calc (1 + 1 / r_inf) ^ 4 ≤ (2 * (N : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h1_rinf_le 4
      _ = 16 * (N : ℝ) ^ 4 := by ring
  have hr4_nn : 0 ≤ (1 + 1 / r_inf) ^ 4 := by positivity
  have hw3 : (1 + 1 / w_mos) ^ 3 ≤ 8 * (N : ℝ) ^ 3 := by
    calc (1 + 1 / w_mos) ^ 3 ≤ (2 * (N : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h1_wmos_le 3
      _ = 8 * (N : ℝ) ^ 3 := by ring
  have hw3_nn : 0 ≤ (1 + 1 / w_mos) ^ 3 := by positivity
  have hw4 : (1 + 1 / w_mos) ^ 4 ≤ 16 * (N : ℝ) ^ 4 := by
    calc (1 + 1 / w_mos) ^ 4 ≤ (2 * (N : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h1_wmos_le 4
      _ = 16 * (N : ℝ) ^ 4 := by ring
  have hw4_nn : 0 ≤ (1 + 1 / w_mos) ^ 4 := by positivity
  have hE2_nn : 0 ≤ (1 + 2 / ε) ^ 2 := by positivity
  have hE4_nn : 0 ≤ (1 + 2 / ε) ^ 4 := by positivity
  rw [show 1 + 1 / (ε / 2) = 1 + 2 / ε by rw [one_div_div]]
  generalize (1 + R_G) ^ 9 = G9 at herr_eq hRem1_bd hRemMos_bd hG9 hG9_nn ⊢
  generalize (1 + 1 / r_gap) ^ 6 = Γ6 at herr_eq hRem1_bd hRemMos_bd hΓ1 hΓ26 hΓ6_nn ⊢
  generalize (1 + 1 / r_gap) ^ 2 = Γ2 at hVar1_bd hVarMos_bd hΓ26 hΓ2_nn
  generalize (1 + 1 / d) ^ 3 = D3 at hRem1_bd hd3 hd3_nn
  generalize (1 + 1 / d) ^ 4 = D4 at hVar1_bd hd4 hd4_nn
  generalize (1 + 1 / r_inf) ^ 4 = R4 at hr4 hr4_nn ⊢
  generalize (1 + 1 / w_mos) ^ 3 = W3 at hRemMos_bd hw3 hw3_nn
  generalize (1 + 1 / w_mos) ^ 4 = W4 at hVarMos_bd hw4 hw4_nn
  generalize (1 + 2 / ε) ^ 2 = E2 at hCh_rem2 hRemMos_bd hE2_nn
  generalize (1 + 2 / ε) ^ 4 = E4 at hCh_var2 hCh_dg hVarMos_bd hE4_nn ⊢
  have hPfac_nn : 0 ≤ Real.sqrt h * G9 * Γ6 := by positivity
  have hN417 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 17 := pow_le_pow_right₀ hN_ge1 (by norm_num)
  have hN617 : (N : ℝ) ^ 6 ≤ (N : ℝ) ^ 17 := pow_le_pow_right₀ hN_ge1 (by norm_num)
  have hLh_div_d : (L : ℝ) * h / d ≤ 1 / 2 := by
    rw [div_le_iff₀ hd_pos]; linarith only [hLh_hi, hd_eq]
  have hLRem1_le : (L : ℝ) * rem1 ≤ (c_lo / 8) * R_in := by
    have h1 := mul_le_mul_of_nonneg_left hRem1_bd (Nat.cast_nonneg L)
    have h2 : (L : ℝ) * (4 * (10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h * G9 * D3 * Γ6) ≤
        128 * (10 : ℝ) ^ 11 * (N : ℝ) ^ 4 * (Real.sqrt h * G9 * Γ6) := by
      calc (L : ℝ) * (4 * (10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h * G9 * D3 * Γ6)
          = ((L : ℝ) * h) * D3 * (4 * (10 : ℝ) ^ 11 * (N : ℝ) * (Real.sqrt h * G9 * Γ6)) := by ring
        _ ≤ 4 * (8 * (N : ℝ) ^ 3) *
            (4 * (10 : ℝ) ^ 11 * (N : ℝ) * (Real.sqrt h * G9 * Γ6)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hLh_le_4 hd3 hd3_nn (by norm_num)) (by positivity)
        _ = 128 * (10 : ℝ) ^ 11 * (N : ℝ) ^ 4 * (Real.sqrt h * G9 * Γ6) := by ring
    have h3 : 128 * (10 : ℝ) ^ 11 * (N : ℝ) ^ 4 * (Real.sqrt h * G9 * Γ6) ≤ (c_lo / 8) * R_in := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul hCh_rem1 hN417 (by positivity) (by positivity)) hPfac_nn
      have hle1 : 128 * (10 : ℝ) ^ 11 * (8 / c_lo) * (N : ℝ) ^ 4 * (Real.sqrt h * G9 * Γ6) ≤ 1 := by
        calc 128 * (10 : ℝ) ^ 11 * (8 / c_lo) * (N : ℝ) ^ 4 * (Real.sqrt h * G9 * Γ6)
            ≤ C_h * (N : ℝ) ^ 17 * (Real.sqrt h * G9 * Γ6) := hm
          _ = err_h := by rw [herr_eq]; ring
          _ ≤ 1 := herr1
      have hmul := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ c_lo / 8)
      have hsc : (c_lo / 8) * 1 ≤ (c_lo / 8) * R_in :=
        mul_le_mul_of_nonneg_left hRin_ge1 (by positivity)
      calc 128 * (10 : ℝ) ^ 11 * (N : ℝ) ^ 4 * (Real.sqrt h * G9 * Γ6)
          = (c_lo / 8) * (128 * (10 : ℝ) ^ 11 * (8 / c_lo) * (N : ℝ) ^ 4 *
              (Real.sqrt h * G9 * Γ6)) := by field_simp [hclo_pos.ne']
        _ ≤ (c_lo / 8) * 1 := hmul
        _ ≤ (c_lo / 8) * R_in := hsc
    exact (h1.trans h2).trans h3
  have hCw_h_d : C_w * h / d ≤ 1 / 2 := by
    have h1 : C_w * h / d ≤ (2 * C_w) * Real.sqrt h * (N : ℝ) := by
      have hd_inv : 1 / d ≤ 2 * (N : ℝ) := by linarith only [h1_d_le]
      calc C_w * h / d = C_w * (h * (1 / d)) := by ring
        _ ≤ C_w * (Real.sqrt h * (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hh_le_sh hd_inv (by positivity) (by positivity))
              hCw_pos.le
        _ = (2 * C_w) * Real.sqrt h * (N : ℝ) := by ring
    have h2 : (4 * C_w) * Real.sqrt h * (N : ℝ) ≤ err_h := by
      have hN17 : (N : ℝ) ≤ (N : ℝ) ^ 17 := le_self_pow₀ hN_ge1 (by norm_num)
      have hm1 := mul_le_mul hCh_w hN17 (by positivity) (by positivity)
      have hm2 := one_le_mul_of_one_le_of_one_le hG9 hΓ1
      calc (4 * C_w) * Real.sqrt h * (N : ℝ)
          = ((4 * C_w) * (N : ℝ)) * Real.sqrt h := by ring
        _ ≤ (C_h * (N : ℝ) ^ 17) * Real.sqrt h :=
            mul_le_mul_of_nonneg_right hm1 (Real.sqrt_nonneg h)
        _ ≤ ((C_h * (N : ℝ) ^ 17) * Real.sqrt h) * (G9 * Γ6) :=
            le_mul_of_one_le_right (by positivity) hm2
        _ = err_h := by rw [herr_eq]; ring
    linarith only [h1, h2, herr1]
  have hV1_ge : ((L : ℝ) * h / ((N : ℝ) * d ^ 2)) * 1 *
      (Real.exp (C_w * (L : ℝ) * h / d) * (C_w_sum * R + (lam_d1 + 2 * lam_e1 +
        (L : ℝ) * rem1))) ≤ C_V1 := by
    have hfac : (L : ℝ) * h / ((N : ℝ) * d ^ 2) ≤ 1 / (16 * R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (L : ℝ) * h * (16 * R) ≤ (4 * r_inf) * (16 * R) :=
            mul_le_mul_of_nonneg_right hLh_hi (by positivity)
        _ = 1 * ((N : ℝ) * d ^ 2) := by rw [hR_eq_Nr, hd_eq]; ring
    have hexp : Real.exp (C_w * (L : ℝ) * h / d) ≤ Real.exp (C_w / 2) :=
      Real.exp_le_exp.mpr (by rw [mul_assoc, mul_div_assoc]; nlinarith only [hLh_div_d, hCw_pos])
    have hsum : C_w_sum * R + (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1) ≤ (C_w_sum + c_lo) * R := by
      have hRinR : c_lo * R_in ≤ c_lo * R := mul_le_mul_of_nonneg_left hR_ge_Rin hclo_pos.le
      have hcloRin_nn : 0 ≤ c_lo * R_in := mul_nonneg hclo_pos.le hRin_pos.le
      rw [hlam_d1_eq, hlam_e1_eq]; linarith only [hLRem1_le, hRinR, hcloRin_nn]
    have hsum_nn : 0 ≤ C_w_sum * R + (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1) := by
      rw [hlam_d1_eq, hlam_e1_eq]; positivity
    have hcap : Real.exp (C_w * (L : ℝ) * h / d) *
          (C_w_sum * R + (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1)) ≤
        Real.exp (C_w / 2) * ((C_w_sum + c_lo) * R) :=
      mul_le_mul hexp hsum hsum_nn (by positivity)
    calc ((L : ℝ) * h / ((N : ℝ) * d ^ 2)) * 1 *
          (Real.exp (C_w * (L : ℝ) * h / d) *
            (C_w_sum * R + (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1)))
        = ((L : ℝ) * h / ((N : ℝ) * d ^ 2)) *
          (Real.exp (C_w * (L : ℝ) * h / d) *
            (C_w_sum * R + (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1))) := by ring
      _ ≤ (1 / (16 * R)) * (Real.exp (C_w / 2) * ((C_w_sum + c_lo) * R)) :=
          mul_le_mul hfac hcap (mul_nonneg (Real.exp_pos _).le hsum_nn) (by positivity)
      _ = C_V1 := by rw [hCV1_eq]; field_simp [hR_pos.ne']
  have herr_dg_le : C_h_dg * Real.sqrt h * G9 * (N : ℝ) ^ 9 * R4 * Γ6 * E4 * (1 + (1 : ℝ)) ^ 4 ≤
      err_h / 3 := by
    have hN1317 : (N : ℝ) ^ 13 ≤ (N : ℝ) ^ 17 := pow_le_pow_right₀ hN_ge1 (by norm_num)
    have hCh_dg' : 256 * C_h_dg * E4 ≤ C_h / 3 := by linarith only [hCh_dg]
    calc C_h_dg * Real.sqrt h * G9 * (N : ℝ) ^ 9 * R4 * Γ6 * E4 * (1 + (1 : ℝ)) ^ 4
        = (16 * C_h_dg * E4) * ((N : ℝ) ^ 9 * R4) * (Real.sqrt h * G9 * Γ6) := by ring
      _ ≤ (16 * C_h_dg * E4) * ((N : ℝ) ^ 9 * (16 * (N : ℝ) ^ 4)) * (Real.sqrt h * G9 * Γ6) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr4 (by positivity))
              (by positivity)) hPfac_nn
      _ = (256 * C_h_dg * E4) * (N : ℝ) ^ 13 * (Real.sqrt h * G9 * Γ6) := by ring
      _ ≤ (C_h / 3) * (N : ℝ) ^ 17 * (Real.sqrt h * G9 * Γ6) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hCh_dg' hN1317 (by positivity) (by positivity)) hPfac_nn
      _ = err_h / 3 := by rw [herr_eq]; ring
  have hChb1 : ((L : ℝ) * h ^ 2 * var1) / lam_e1 ^ 2 ≤ err_h / 3 := by
    have hinv_e1 : 1 / lam_e1 ^ 2 ≤ (16 / c_lo) ^ 2 := by
      rw [hlam_e1_eq, mul_pow, div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ R_in ^ 2 := one_le_pow₀ hRin_ge1
      have h2 : (16 / c_lo) ^ 2 * (c_lo / 16) ^ 2 = 1 := by field_simp [hclo_pos.ne']
      calc (1 : ℝ) = (16 / c_lo) ^ 2 * (c_lo / 16) ^ 2 * 1 := by rw [h2, mul_one]
        _ ≤ (16 / c_lo) ^ 2 * (c_lo / 16) ^ 2 * R_in ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (16 / c_lo) ^ 2 * ((c_lo / 16) ^ 2 * R_in ^ 2) := by ring
    have hCh_v1' : 1024 * (10 : ℝ) ^ 4 * (16 / c_lo) ^ 2 ≤ C_h / 3 := by linarith only [hCh_var1]
    have hm1 := mul_le_mul hCh_v1' hN617 (by positivity) (by positivity)
    have hm2 : Real.sqrt h * Γ6 ≤ Real.sqrt h * G9 * Γ6 := by
      calc Real.sqrt h * Γ6 ≤ (Real.sqrt h * Γ6) * G9 := le_mul_of_one_le_right (by positivity) hG9
        _ = Real.sqrt h * G9 * Γ6 := by ring
    calc ((L : ℝ) * h ^ 2 * var1) / lam_e1 ^ 2
        = ((L : ℝ) * h) * h * var1 * (1 / lam_e1 ^ 2) := by ring
      _ ≤ 4 * Real.sqrt h * (16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * D4 * Γ2) * (16 / c_lo) ^ 2 :=
          mul_le_mul (mul_le_mul (mul_le_mul hLh_le_4 hh_le_sh hh0.le (by norm_num)) hVar1_bd
            hvar1_nn (by positivity)) hinv_e1 (by positivity) (by positivity)
      _ ≤ 4 * Real.sqrt h * (16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4) * Γ6) *
            (16 / c_lo) ^ 2 := by
          have hm := mul_le_mul hd4 hΓ26 hΓ2_nn (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hm
            (by positivity : 0 ≤ 16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.sqrt h)
          have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (16 / c_lo) ^ 2)
          calc _ = 4 * Real.sqrt h * (16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (D4 * Γ2)) *
                (16 / c_lo) ^ 2 := by ring
            _ ≤ 4 * Real.sqrt h * (16 * (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 *
                ((16 * (N : ℝ) ^ 4) * Γ6)) * (16 / c_lo) ^ 2 := h3
            _ = _ := by ring
      _ = (1024 * (10 : ℝ) ^ 4 * (16 / c_lo) ^ 2) * (N : ℝ) ^ 6 * (Real.sqrt h * Γ6) := by ring
      _ ≤ (C_h / 3) * (N : ℝ) ^ 17 * (Real.sqrt h * G9 * Γ6) :=
          mul_le_mul hm1 hm2 (by positivity) (by positivity)
      _ = err_h / 3 := by rw [herr_eq]; ring
  have hChb2 : ((L : ℝ) * h ^ 2 * varMos) / lam_e_mos ^ 2 ≤ err_h / 3 := by
    have hinv_e2 : 1 / lam_e_mos ^ 2 ≤ 1 := by
      rw [hlam_e_mos_eq]
      exact div_le_one_of_le₀ (one_le_pow₀ (by nlinarith only [hR_ge1, hLε_ge2])) (by positivity)
    have hCh_v2' : 64 * (10 : ℝ) ^ 4 * E4 ≤ C_h / 3 := by linarith only [hCh_var2]
    have hm1 := mul_le_mul hCh_v2' hN617 (by positivity) (by positivity)
    have hm2 : Real.sqrt h * Γ6 ≤ Real.sqrt h * G9 * Γ6 := by
      calc Real.sqrt h * Γ6 ≤ (Real.sqrt h * Γ6) * G9 := le_mul_of_one_le_right (by positivity) hG9
        _ = Real.sqrt h * G9 * Γ6 := by ring
    calc ((L : ℝ) * h ^ 2 * varMos) / lam_e_mos ^ 2
        = ((L : ℝ) * h) * h * varMos * (1 / lam_e_mos ^ 2) := by ring
      _ ≤ 4 * Real.sqrt h * ((10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * W4 * Γ2 * E4) * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul hLh_le_4 hh_le_sh hh0.le (by norm_num)) hVarMos_bd
            hvarMos_nn (by positivity)) hinv_e2 (by positivity) (by positivity)
      _ ≤ 4 * Real.sqrt h * ((10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4) * Γ6 * E4) := by
          have hm := mul_le_mul hw4 hΓ26 hΓ2_nn (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (10 : ℝ) ^ 4 * (N : ℝ) ^ 2)
          have h2 := mul_le_mul_of_nonneg_right h1 hE4_nn
          have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * Real.sqrt h)
          calc _ = 4 * Real.sqrt h * ((10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (W4 * Γ2) * E4) := by ring
            _ ≤ 4 * Real.sqrt h * ((10 : ℝ) ^ 4 * (N : ℝ) ^ 2 *
                ((16 * (N : ℝ) ^ 4) * Γ6) * E4) := h3
            _ = _ := by ring
      _ = (64 * (10 : ℝ) ^ 4 * E4) * (N : ℝ) ^ 6 * (Real.sqrt h * Γ6) := by ring
      _ ≤ (C_h / 3) * (N : ℝ) ^ 17 * (Real.sqrt h * G9 * Γ6) :=
          mul_le_mul hm1 hm2 (by positivity) (by positivity)
      _ = err_h / 3 := by rw [herr_eq]; ring
  have hLRemMos_le : 4 * (L : ℝ) * remMos ≤ R * L_ε := by
    have h1 := mul_le_mul_of_nonneg_left hRemMos_bd (by positivity : 0 ≤ 4 * (L : ℝ))
    have h2 : 4 * (L : ℝ) * ((10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h * G9 * W3 * Γ6 * E2) ≤
        1 := by
      calc 4 * (L : ℝ) * ((10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h * G9 * W3 * Γ6 * E2)
          = ((L : ℝ) * h) * W3 *
            (4 * (10 : ℝ) ^ 11 * E2 * (N : ℝ) * (Real.sqrt h * G9 * Γ6)) := by ring
        _ ≤ 4 * (8 * (N : ℝ) ^ 3) *
            (4 * (10 : ℝ) ^ 11 * E2 * (N : ℝ) * (Real.sqrt h * G9 * Γ6)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hLh_le_4 hw3 hw3_nn (by norm_num)) (by positivity)
        _ = (128 * (10 : ℝ) ^ 11 * E2) * (N : ℝ) ^ 4 * (Real.sqrt h * G9 * Γ6) := by ring
        _ ≤ C_h * (N : ℝ) ^ 17 * (Real.sqrt h * G9 * Γ6) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hCh_rem2 hN417 (by positivity) (by positivity)) hPfac_nn
        _ = err_h := by rw [herr_eq]; ring
        _ ≤ 1 := herr1
    exact h1.trans (h2.trans (by nlinarith only [hR_ge1, hLε_ge2]))
  exact ⟨hLRem1_le, hCw_h_d, hV1_ge, herr_dg_le, hChb1, hChb2, hLRemMos_le⟩

private lemma positivity_det_deduction {N L : ℕ}
    {κ' h δ_rig R_in R_min r_inf R d C_w C_mos C_w_sum V₀_thr c_r c_N c_lo c₁ K_ball
      c₀ c_g C_D C_ratio M_eps ε L_ε r₁_mos r₂_mos lam_d1 lam_e1 lam_d_mos lam_e_mos
      rem1 remMos : ℝ}
    {i : Fin N} {S₀ : Finset (Fin N)}
    {z v uSol : ℕ → Fin N → ℝ}
    (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hN1 : 1 ≤ N)
    (hκN32 : 32 ≤ κ' * (N : ℝ)) (hh0 : 0 < h)
    (hδ0 : 0 ≤ δ_rig) (hδκ : δ_rig ≤ κ' / 32)
    (hRin_ge1 : 1 ≤ R_in) (hRmin1 : 1 ≤ R_min) (hRmin_le_Rin : R_min ≤ R_in)
    (hNδ : (N : ℝ) * δ_rig ≤ R_min)
    (hr_inf_eq : r_inf = (2 / bulkMinDensity κ') * (R_in / (N : ℝ)))
    (hr_inf_pos : 0 < r_inf) (hr_inf_κ : r_inf ≤ κ' / 100)
    (hR_eq_Nr : R = (N : ℝ) * r_inf) (hR_eq_cr : R = c_r * R_in)
    (hcr_eq : c_r = 2 / bulkMinDensity κ') (hcN_eq : c_N = bulkMinDensity κ' ^ 2 / 2)
    (hd_eq : d = 8 * r_inf) (hLh_hi : (L : ℝ) * h ≤ 4 * r_inf)
    (hCw_pos : 0 < C_w) (hCmos_pos : 0 < C_mos) (hCwsum_eq : C_w_sum = 8 * (7 + 64 / κ' ^ 2))
    (hV₀_pos : 0 < V₀_thr) (hclo_eq : c_lo = Real.exp (-C_w) / 2) (hc1_eq : c₁ = c_lo / 4)
    (hKball_ge_4cr : 4 * c_r ≤ K_ball) (hKball_ge_tail : 128 * (4 + 8 / κ') * c_r ^ 2 / c₁ ≤ K_ball)
    (hKball_ge8 : 8 ≤ K_ball) (hR_mos_top : K_ball * R_in ≤ (κ' / 8) * (N : ℝ))
    (hc0_eq : c₀ = c₁ / (4 * K_ball)) (hcg_eq : c_g = c₁ / (12 * K_ball))
    (hCD_eq : C_D = 40 * K_ball + 32 * C_mos + 13)
    (hCratio_eq : C_ratio = 20 * K_ball * C_D / (c₀ * c_N * c_r))
    (hM_big : 16 * C_ratio / V₀_thr ≤ M_eps) (hMeps_pos : 0 < M_eps)
    (hε_pos : 0 < ε) (h2ε_lt_cg : 2 * ε < c_g) (hLε_ge2 : 2 ≤ L_ε)
    (h1Lε_le : 1 + L_ε ≤ 2 * M_eps) (hlog_cg_2ε : Real.log (c_g / (2 * ε)) = M_eps)
    (hr1_eq : r₁_mos = K_ball * r_inf) (hr2_eq : r₂_mos = 2 * K_ball * r_inf)
    (hlam_d1_eq : lam_d1 = (c_lo / 8) * R_in) (hlam_e1_eq : lam_e1 = (c_lo / 16) * R_in)
    (hlam_d_mos_eq : lam_d_mos = R * L_ε) (hlam_e_mos_eq : lam_e_mos = R * L_ε)
    (hLRem1_le : (L : ℝ) * rem1 ≤ (c_lo / 8) * R_in)
    (hLRemMos_le : 4 * (L : ℝ) * remMos ≤ R * L_ε)
    (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1) (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    (hS₀_sub : S₀ ⊆ idxBall i (2 * R_in))
    (hS₀_card : (idxBall i (2 * R_in)).card ≤ 2 * S₀.card)
    (hz_sm : ∀ m ≤ L, StrictMono (z m))
    (hz_rig : ∀ m ≤ L, ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z m a - semicircleClassicalLocation N a.rev| ≤ δ_rig)
    (hv_mem : ∀ m ≤ L, ∀ y : Fin N, 0 ≤ v m y ∧ v m y ≤ 1)
    (hv0_eq : ∀ y : Fin N, v 0 y = if y ∈ S₀ then 1 else 0)
    (hu_eq : ∀ m x, uSol m x = 1 - v m x)
    (hE1_imp : ∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z 0 y) * v 0 y ≤
        C_w_sum * R →
      ∀ m ≤ L, Real.exp (-2 * C_w * (L : ℝ) * h / d) *
          (∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z 0 y) * v 0 y) -
        2 * (lam_d1 + 2 * lam_e1 + (L : ℝ) * rem1) ≤
        ∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z m y) * v m y)
    (hmos : ∑ m ∈ Finset.range L, h *
        (∑ x : Fin N, ∑ y : Fin N, dysonRate (z m) x y *
          (smoothBump (semicircleClassicalLocation N i.rev) r₁_mos r₂_mos (z m x) *
              Real.sqrt ((v m y + ε) / (v m x + ε)) -
            smoothBump (semicircleClassicalLocation N i.rev) r₁_mos r₂_mos (z m y) *
              Real.sqrt ((v m x + ε) / (v m y + ε))) ^ 2) ≤
      20 * (N : ℝ) * r₂_mos * L_ε +
        4 * C_mos * ((L : ℝ) * h) * ((N : ℝ) * r₂_mos / (r₂_mos - r₁_mos)) * (1 + L_ε) +
        4 * lam_d_mos + 8 * lam_e_mos + 4 * (L : ℝ) * remMos)
    (hDG_imp :
      (∀ m < L, ∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z m y) *
          max (uSol m y - (1 - ε)) 0 ≤ (2 * C_w_sum) * (R * (ε / 2))) →
      (∀ m < L, ∑ x ∈ Finset.univ.filter
          (fun x : Fin N ↦ |z m x - semicircleClassicalLocation N i.rev| ≤ 2 * r_inf),
          max (uSol m x - (1 - ε)) 0 ^ 2 ≤ 36 * ((ε / 2) ^ 2 * R)) →
      (∑ m ∈ Finset.range L, h * (∑ x ∈ Finset.univ.filter
          (fun x : Fin N ↦ |z m x - semicircleClassicalLocation N i.rev| ≤ 2 * r_inf),
          max (uSol m x - (1 - ε)) 0 ^ 2) ≤ V₀_thr * ((ε / 2) ^ 2 * R * r_inf)) →
      ∀ n, L / 2 ≤ n → n ≤ L → ∀ x : Fin N,
        |z n x - semicircleClassicalLocation N i.rev| ≤ r_inf → uSol n x ≤ 1 - ε + ε / 2) :
    ∀ n, L / 2 ≤ n → n ≤ L → ∀ x ∈ idxBall i R_in, ε / 2 ≤ v n x := by
  have hκp : 0 < κ' := hκ'.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hκN_pos : 0 < κ' * (N : ℝ) := by linarith only [hκN32]
  have hz_rig_half : ∀ m ≤ L, ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z m a - semicircleClassicalLocation N a.rev| ≤ δ_rig := fun m hm a ha1 ha2 ↦
    hz_rig m hm a (by linarith only [ha1, hκN_pos]) (by linarith only [ha2, hκN_pos])
  have hρ_pos : 0 < bulkMinDensity κ' := bulkMinDensity_pos hκ'
  have hρ_le1 : bulkMinDensity κ' ≤ 1 :=
    (bulkMinDensity_le_inv_pi κ').trans (inv_le_one_of_one_le₀ (by linarith only [Real.two_le_pi]))
  have hcr_ge2 : 2 ≤ c_r := by rw [hcr_eq, le_div_iff₀ hρ_pos]; linarith only [hρ_le1]
  have hRin_pos : 0 < R_in := by linarith only [hRin_ge1]
  have hR_ge_Rin : R_in ≤ R := by rw [hR_eq_cr]; nlinarith only [hcr_ge2, hRin_pos]
  have hR_ge1 : 1 ≤ R := hRin_ge1.trans hR_ge_Rin
  have hR_pos : 0 < R := by linarith only [hR_ge1]
  have hd_pos : 0 < d := by linarith only [hd_eq, hr_inf_pos]
  have hd_le1 : d ≤ 1 := by linarith only [hd_eq, hr_inf_κ, hκ'.2]
  have hNd_eq : (N : ℝ) * d = 8 * R := by rw [hd_eq, hR_eq_Nr]; ring
  have hNd_ge1 : 1 ≤ (N : ℝ) * d := by rw [hNd_eq]; linarith only [hR_ge1]
  have hNδ_le_Rin : (N : ℝ) * δ_rig ≤ R_in := hNδ.trans hRmin_le_Rin
  have hδ_le_rinf : δ_rig ≤ r_inf :=
    le_of_mul_le_mul_left (hNδ_le_Rin.trans (hR_ge_Rin.trans_eq hR_eq_Nr)) hN_pos
  have hδd : 8 * δ_rig ≤ d := by linarith only [hd_eq, hδ_le_rinf]
  have hLh_div_d : (L : ℝ) * h / d ≤ 1 / 2 := by
    rw [div_le_iff₀ hd_pos]; linarith only [hLh_hi, hd_eq]
  have hKball_pos : 0 < K_ball := by linarith only [hKball_ge8]
  have h2Rin_top : 2 * R_in ≤ (κ' / 8) * (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hKball_ge8]) hRin_pos.le).trans hR_mos_top
  have hcN_pos : 0 < c_N := by rw [hcN_eq]; positivity
  have hclo_pos : 0 < c_lo := by rw [hclo_eq]; positivity
  have hc1_pos : 0 < c₁ := by rw [hc1_eq]; positivity
  have hc0_pos : 0 < c₀ := by rw [hc0_eq]; positivity
  have hw_mos_eq : r₂_mos - r₁_mos = K_ball * r_inf := by rw [hr1_eq, hr2_eq]; ring
  have hr1_lt_r2 : r₁_mos < r₂_mos := by
    have : 0 < K_ball * r_inf := mul_pos hKball_pos hr_inf_pos
    linarith only [hw_mos_eq, this]
  let z₀ : ℝ := semicircleClassicalLocation N i.rev
  let w := polyWeight z₀ d
  have hsum_w : ∀ m ≤ L, ∑ y : Fin N, w (z m y) ≤ C_w_sum * R := fun m hm ↦ by
    have hs := polyWeight_sum_le_of_rigidity hκ' (by linarith only [hκN32]) (hz_sm m hm).monotone
      (by linarith only [hδκ, hκp]) hd_pos hNd_ge1 (by linarith only [hδd, hδ0])
      (hz_rig_half m hm) hi1 hi2
    have h1 : 7 * (N : ℝ) * d + 64 * (N : ℝ) * d ^ 2 / κ' ^ 2 ≤
        (7 + 64 / κ' ^ 2) * ((N : ℝ) * d) := by
      have hd2 : d ^ 2 ≤ d := by nlinarith only [hd_pos, hd_le1]
      have hm1 := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ 64 * (N : ℝ) / κ' ^ 2)
      have ha : 64 * (N : ℝ) * d ^ 2 / κ' ^ 2 = (64 * (N : ℝ) / κ' ^ 2) * d ^ 2 := by ring
      have hb : (7 + 64 / κ' ^ 2) * ((N : ℝ) * d) =
          7 * (N : ℝ) * d + (64 * (N : ℝ) / κ' ^ 2) * d := by ring
      linarith only [hm1, ha, hb]
    exact hs.trans (h1.trans_eq (by rw [hNd_eq, hCwsum_eq]; ring))
  have hE1_0_hi : ∑ y : Fin N, w (z 0 y) * v 0 y ≤ C_w_sum * R := by
    calc ∑ y : Fin N, w (z 0 y) * v 0 y
        ≤ ∑ y : Fin N, w (z 0 y) * 1 := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hv_mem 0 (Nat.zero_le L) y).2 (polyWeight_pos ..).le
      _ = ∑ y : Fin N, w (z 0 y) := by simp only [mul_one]
      _ ≤ C_w_sum * R := hsum_w 0 (Nat.zero_le L)
  have hE1_0_lo : (1 / 2 : ℝ) * R_in ≤ ∑ y : Fin N, w (z 0 y) * v 0 y := by
    have hcard_ball : 2 * R_in ≤ ((idxBall i (2 * R_in)).card : ℝ) :=
      idxBall_card_ge_of_bulk hκ' (by linarith only [hκN32]) hi2
        (by linarith only [hRin_ge1]) (by linarith only [h2Rin_top, hκN_pos])
    have hcard_S0 : R_in ≤ (S₀.card : ℝ) := by
      have h1 : ((idxBall i (2 * R_in)).card : ℝ) ≤ 2 * (S₀.card : ℝ) := by
        exact_mod_cast hS₀_card
      linarith only [hcard_ball, h1]
    have hw_ge_half : ∀ y ∈ S₀, (1 / 2 : ℝ) ≤ w (z 0 y) := fun y hy ↦ by
      have hsp := idxBall_subset_spectralBall hκ' (by linarith only [hκN32])
        (by linarith only [h2Rin_top, hκN_pos]) (by linarith only [hNδ_le_Rin, hRin_pos])
        (hz_rig_half 0 (Nat.zero_le L)) hi1 hi2 (hS₀_sub hy)
      have hrat : |(z 0 y - z₀) / d| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
        calc |z 0 y - z₀| ≤ (2 / bulkMinDensity κ') * ((2 * R_in) / (N : ℝ)) := hsp
          _ = (1 / 4) * d := by rw [hd_eq, hr_inf_eq]; ring
      have hsq : ((z 0 y - z₀) / d) ^ 2 ≤ 1 / 16 := by
        rw [← sq_abs]
        calc |(z 0 y - z₀) / d| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hrat 2
          _ = 1 / 16 := by norm_num
      change (1 / 2 : ℝ) ≤ (1 + ((z 0 y - z₀) / d) ^ 2)⁻¹
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      linarith only [hsq]
    calc (1 / 2 : ℝ) * R_in ≤ (1 / 2 : ℝ) * (S₀.card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_S0 (by norm_num)
      _ = ∑ _y ∈ S₀, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ S₀, w (z 0 y) := Finset.sum_le_sum hw_ge_half
      _ = ∑ y : Fin N, w (z 0 y) * v 0 y := by
          rw [← Finset.sum_subset (Finset.subset_univ S₀)]
          · exact Finset.sum_congr rfl fun y hy ↦ by rw [hv0_eq y]; simp [hy]
          · intro y _ hy; rw [hv0_eq y]; simp [hy]
  have hE1_lo := hE1_imp hE1_0_hi
  have hE1_ge : ∀ m ≤ L, c₁ * R_in ≤ ∑ y : Fin N, w (z m y) * v m y := fun m hm ↦ by
    have h1 := hE1_lo m hm
    have hexp_ge : Real.exp (-C_w) ≤ Real.exp (-2 * C_w * (L : ℝ) * h / d) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show -2 * C_w * (L : ℝ) * h / d = -2 * C_w * ((L : ℝ) * h / d) by ring]
      nlinarith only [hLh_div_d, hCw_pos]
    have h2 : c_lo * R_in ≤ Real.exp (-2 * C_w * (L : ℝ) * h / d) *
        (∑ y : Fin N, w (z 0 y) * v 0 y) := by
      calc c_lo * R_in = Real.exp (-C_w) * ((1 / 2 : ℝ) * R_in) := by rw [hclo_eq]; ring
        _ ≤ Real.exp (-2 * C_w * (L : ℝ) * h / d) * (∑ y : Fin N, w (z 0 y) * v 0 y) :=
            mul_le_mul hexp_ge hE1_0_lo (by positivity) (by positivity)
    rw [hc1_eq]; rw [hlam_d1_eq, hlam_e1_eq] at h1
    linarith only [h1, h2, hLRem1_le]
  let R_mos : ℝ := K_ball * R_in
  have hRmos_pos : 0 < R_mos := by dsimp only [R_mos]; positivity
  have hRmos_ge8 : 8 ≤ R_mos := by dsimp only [R_mos]; nlinarith only [hKball_ge8, hRin_ge1]
  have hG_card : ∀ m ≤ L,
      c₀ * R_mos ≤ (((idxBall i R_mos).filter fun x ↦ c_g ≤ v m x).card : ℝ) := fun m hm ↦ by
    have hout : ∑ y ∈ Finset.univ \ idxBall i R_mos, w (z m y) ≤ (c₁ / 2) * R_in := by
      have h1 := polyWeight_outer_sum_le_of_rigidity hκ' (by linarith only [hκN32])
        (hz_sm m hm).monotone (by linarith only [hδκ, hκp]) hd_pos (by linarith only [hRmos_ge8])
        (by nlinarith only [hNδ_le_Rin, hKball_ge8, hRin_pos])
        hR_mos_top (hz_rig_half m hm) hi1 hi2
      have h2 : (4 + 8 / κ') * ((N : ℝ) * d) ^ 2 / R_mos ≤ (c₁ / 2) * R_in := by
        rw [hNd_eq, hR_eq_cr]; dsimp only [R_mos]
        rw [div_le_iff₀ (by positivity)]
        have h3 := (div_le_iff₀ hc1_pos).mp hKball_ge_tail
        have h4 : (4 + 8 / κ') * (8 * (c_r * R_in)) ^ 2 =
            (64 * (4 + 8 / κ') * c_r ^ 2) * R_in ^ 2 := by ring
        have h5 : (c₁ / 2) * R_in * (K_ball * R_in) = (c₁ * K_ball / 2) * R_in ^ 2 := by ring
        rw [h4, h5]
        exact mul_le_mul_of_nonneg_right (by linarith only [h3]) (sq_nonneg R_in)
      exact h1.trans h2
    have hsplit := (Finset.sum_sdiff (Finset.subset_univ (idxBall i R_mos))
      (f := fun y : Fin N ↦ w (z m y) * v m y)).symm
    have hout_v : ∑ y ∈ Finset.univ \ idxBall i R_mos, w (z m y) * v m y ≤ (c₁ / 2) * R_in :=
      (Finset.sum_le_sum fun y _ ↦
        (mul_le_mul_of_nonneg_left (hv_mem m hm y).2 (polyWeight_pos ..).le).trans_eq
          (mul_one _)).trans hout
    have hin_v : (c₁ / 2) * R_in ≤ ∑ x ∈ idxBall i R_mos, v m x := by
      have h1 : ∑ x ∈ idxBall i R_mos, w (z m x) * v m x ≤ ∑ x ∈ idxBall i R_mos, v m x :=
        Finset.sum_le_sum fun x _ ↦
          (mul_le_mul_of_nonneg_right (polyWeight_le_one z₀ d (z m x))
            (hv_mem m hm x).1).trans_eq (one_mul _)
      linarith only [hE1_ge m hm, hsplit, hout_v, h1]
    have hcard_le : ((idxBall i R_mos).card : ℝ) ≤ 3 * R_mos := by
      have hsub : idxBall i R_mos ⊆ Finset.univ.filter
          (fun y : Fin N ↦ Int.natAbs ((y.val : ℤ) - (i.val : ℤ)) ≤ Nat.floor R_mos) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hdist_eq : idxDist y i = (Int.natAbs ((y.val : ℤ) - (i.val : ℤ)) : ℝ) := by
          rw [idxDist_def, ← Int.cast_natCast (R := ℝ) y.val, ← Int.cast_natCast (R := ℝ) i.val,
            ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        exact Nat.le_floor (hdist_eq ▸ mem_idxBall.mp hy)
      have hc1 := (Nat.cast_le (α := ℝ)).mpr
        ((Finset.card_le_card hsub).trans (card_filter_natAbs_le i (Nat.floor R_mos)))
      have hfl : (Nat.floor R_mos : ℝ) ≤ R_mos := Nat.floor_le hRmos_pos.le
      push_cast at hc1; linarith only [hc1, hfl, hRmos_ge8]
    have hsum_mos : (c₁ / (2 * K_ball)) * R_mos ≤ ∑ x ∈ idxBall i R_mos, v m x := by
      have heq : (c₁ / (2 * K_ball)) * R_mos = (c₁ / 2) * R_in := by
        dsimp only [R_mos]; field_simp [hKball_pos.ne']
      rw [heq]; exact hin_v
    have hrev := card_ge_of_sum_ge_and_le_one (by positivity : 0 ≤ c₁ / (2 * K_ball))
      (fun x _ ↦ (hv_mem m hm x).2) hcard_le hsum_mos
    have hc0_r : c₁ / (2 * K_ball) / 2 = c₀ := by rw [hc0_eq]; ring
    have hcg_r : c₁ / (2 * K_ball) / 6 = c_g := by rw [hcg_eq]; ring
    rwa [hc0_r, hcg_r] at hrev
  have hDir_le : ∑ m ∈ Finset.range L, h *
      (∑ x : Fin N, ∑ y : Fin N, dysonRate (z m) x y *
        (smoothBump z₀ r₁_mos r₂_mos (z m x) * Real.sqrt ((v m y + ε) / (v m x + ε)) -
          smoothBump z₀ r₁_mos r₂_mos (z m y) * Real.sqrt ((v m x + ε) / (v m y + ε))) ^ 2) ≤
      C_D * R * (1 + L_ε) := by
    have ht1 : 20 * (N : ℝ) * r₂_mos * L_ε = 40 * K_ball * R * L_ε := by
      rw [hr2_eq, hR_eq_Nr]; ring
    have ht2 : 4 * C_mos * ((L : ℝ) * h) * ((N : ℝ) * r₂_mos / (r₂_mos - r₁_mos)) * (1 + L_ε) ≤
        32 * C_mos * R * (1 + L_ε) := by
      have hrat : (N : ℝ) * r₂_mos / (r₂_mos - r₁_mos) = 2 * (N : ℝ) := by
        rw [hw_mos_eq, hr2_eq]; field_simp [hKball_pos.ne', hr_inf_pos.ne']
      rw [hrat]
      have hLε_nn : 0 ≤ 1 + L_ε := by linarith only [hLε_ge2]
      calc 4 * C_mos * ((L : ℝ) * h) * (2 * (N : ℝ)) * (1 + L_ε)
          ≤ 4 * C_mos * (4 * r_inf) * (2 * (N : ℝ)) * (1 + L_ε) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLh_hi (by positivity))
                (by positivity)) hLε_nn
        _ = 32 * C_mos * R * (1 + L_ε) := by rw [hR_eq_Nr]; ring
    have ht3 : 4 * lam_d_mos + 8 * lam_e_mos = 12 * R * L_ε := by
      rw [hlam_d_mos_eq, hlam_e_mos_eq]; ring
    have h1 : 40 * K_ball * R * L_ε + 32 * C_mos * R * (1 + L_ε) + 12 * R * L_ε + R * L_ε ≤
        C_D * R * (1 + L_ε) := by
      have hRnn : 0 ≤ (40 * K_ball + 13) * R := by positivity
      rw [hCD_eq]; nlinarith only [hRnn]
    linarith only [hmos, ht1, ht2, ht3, hLRemMos_le, h1]
  have hbad_pt : ∀ m < L,
      (((idxBall i R_mos).filter fun y ↦ v m y ≤ ε).card : ℝ) ≤
        (20 * R_mos / (c₀ * c_N * (N : ℝ) * M_eps ^ 2)) *
          ∑ x : Fin N, ∑ y : Fin N, dysonRate (z m) x y *
            (smoothBump z₀ r₁_mos r₂_mos (z m x) * Real.sqrt ((v m y + ε) / (v m x + ε)) -
              smoothBump z₀ r₁_mos r₂_mos (z m y) * Real.sqrt ((v m x + ε) / (v m y + ε))) ^ 2 :=
    fun m hm ↦ by
    have hmL : m ≤ L := hm.le
    have hB_low : ∀ x ∈ idxBall i R_mos, ∀ y ∈ idxBall i R_mos, x ≠ y →
        (N : ℝ) * c_N / (idxDist x y ^ 2 + R_min ^ 2) ≤ dysonRate (z m) x y := by
      intro x hx y hy hxy
      have hxb : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 ∧
          (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by
        have hd := mem_idxBall.mp hx; rw [idxDist_def] at hd
        rcases abs_le.mp (hd.trans hR_mos_top) with ⟨hlo, hhi⟩
        exact ⟨by linarith only [hi1, hlo, hκN_pos], by linarith only [hi2, hhi, hκN_pos]⟩
      have hyb : (κ' / 2) * (N : ℝ) ≤ (y.val : ℝ) + 1 ∧
          (y.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by
        have hd := mem_idxBall.mp hy; rw [idxDist_def] at hd
        rcases abs_le.mp (hd.trans hR_mos_top) with ⟨hlo, hhi⟩
        exact ⟨by linarith only [hi1, hlo, hκN_pos], by linarith only [hi2, hhi, hκN_pos]⟩
      rw [hcN_eq]
      exact dysonRate_lower_of_rigidity hκ' (by linarith only [hκN32]) (by linarith only [hRmin1])
        hNδ (hz_sm m hmL) (hz_rig_half m hmL) hxy hxb.1 hxb.2 hyb.1 hyb.2
    have hφ1 : ∀ x ∈ idxBall i R_mos, smoothBump z₀ r₁_mos r₂_mos (z m x) = 1 := fun x hx ↦ by
      have hsp := idxBall_subset_spectralBall hκ' (by linarith only [hκN32])
        (by linarith only [hR_mos_top, hκN_pos])
        (by dsimp only [R_mos]; nlinarith only [hNδ_le_Rin, hKball_ge8, hRin_pos])
        (hz_rig_half m hmL) hi1 hi2 hx
      refine smoothBump_of_abs_le hr1_lt_r2 (hsp.trans_eq ?_)
      dsimp only [R_mos]; rw [hr1_eq, hr_inf_eq]; ring
    have hmp := moser_poincare_bad_card_le (by omega) hRmos_pos (by linarith only [hRmin1])
      (hRmin_le_Rin.trans (by dsimp only [R_mos]; nlinarith only [hKball_ge8, hRin_pos]))
      hcN_pos hc0_pos hε_pos h2ε_lt_cg (fun x y ↦ dysonRate_nonneg _ x y) hB_low
      hφ1 (fun x ↦ (hv_mem m hmL x).1) (hG_card m hmL)
    rwa [hlog_cg_2ε] at hmp
  have hmax_le : ∀ m ≤ L, ∀ x : Fin N, max (uSol m x - (1 - ε)) 0 ≤ ε := fun m hm x ↦ by
    rw [hu_eq m x]; exact max_le (by linarith only [(hv_mem m hm x).1]) hε_pos.le
  have hS3_sub : ∀ m < L,
      Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf) ⊆ idxBall i R_mos := by
    intro m hm x hx
    have hball4 : x ∈ idxBall i (4 * R) := by
      have h1 := spectralBall_subset_idxBall hκ' hκN32 (hz_sm m hm.le).monotone hδκ
        (by linarith only [hr_inf_κ, hκp]) (by linarith only [hδ_le_rinf, hr_inf_pos])
        (hz_rig m hm.le) hi1 hi2 (Finset.mem_filter.mp hx).2
      rwa [show 2 * (N : ℝ) * (2 * r_inf) = 4 * R by rw [hR_eq_Nr]; ring] at h1
    rw [mem_idxBall] at hball4 ⊢
    exact hball4.trans
      (by rw [hR_eq_cr]; dsimp only [R_mos]; nlinarith only [hKball_ge_4cr, hRin_pos])
  have hDG_E1 : ∀ m < L, ∑ y : Fin N, w (z m y) * max (uSol m y - (1 - ε)) 0 ≤
      (2 * C_w_sum) * (R * (ε / 2)) := fun m hm ↦ by
    calc ∑ y : Fin N, w (z m y) * max (uSol m y - (1 - ε)) 0
        ≤ ∑ y : Fin N, w (z m y) * ε := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hmax_le m hm.le y) (polyWeight_pos ..).le
      _ = (∑ y : Fin N, w (z m y)) * ε := by rw [← Finset.sum_mul]
      _ ≤ (C_w_sum * R) * ε := mul_le_mul_of_nonneg_right (hsum_w m hm.le) hε_pos.le
      _ = (2 * C_w_sum) * (R * (ε / 2)) := by ring
  have hDG_S0 : ∀ m < L, ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf),
      max (uSol m x - (1 - ε)) 0 ^ 2 ≤ 36 * ((ε / 2) ^ 2 * R) := fun m hm ↦ by
    have hcard4 : ((Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf)).card : ℝ) ≤
        9 * R := by
      have hsub : Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf) ⊆
          Finset.univ.filter (fun y : Fin N ↦
            Int.natAbs ((y.val : ℤ) - (i.val : ℤ)) ≤ Nat.floor (4 * R)) := by
        intro x hx
        have hball4 : x ∈ idxBall i (4 * R) := by
          have h1 := spectralBall_subset_idxBall hκ' hκN32 (hz_sm m hm.le).monotone hδκ
            (by linarith only [hr_inf_κ, hκp]) (by linarith only [hδ_le_rinf, hr_inf_pos])
            (hz_rig m hm.le) hi1 hi2 (Finset.mem_filter.mp hx).2
          rwa [show 2 * (N : ℝ) * (2 * r_inf) = 4 * R by rw [hR_eq_Nr]; ring] at h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hdist_eq : idxDist x i = (Int.natAbs ((x.val : ℤ) - (i.val : ℤ)) : ℝ) := by
          rw [idxDist_def, ← Int.cast_natCast (R := ℝ) x.val, ← Int.cast_natCast (R := ℝ) i.val,
            ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        exact Nat.le_floor (hdist_eq ▸ mem_idxBall.mp hball4)
      have hc := (Nat.cast_le (α := ℝ)).mpr
        ((Finset.card_le_card hsub).trans (card_filter_natAbs_le i (Nat.floor (4 * R))))
      have hfl : (Nat.floor (4 * R) : ℝ) ≤ 4 * R := Nat.floor_le (by positivity)
      push_cast at hc; linarith only [hc, hfl, hR_ge1]
    calc ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf),
          max (uSol m x - (1 - ε)) 0 ^ 2
        ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf), ε ^ 2 :=
          Finset.sum_le_sum fun x _ ↦
            pow_le_pow_left₀ (le_max_right _ _) (hmax_le m hm.le x) 2
      _ = ((Finset.univ.filter
            (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf)).card : ℝ) * ε ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * R) * ε ^ 2 := mul_le_mul_of_nonneg_right hcard4 (sq_nonneg ε)
      _ = 36 * ((ε / 2) ^ 2 * R) := by ring
  have hDG_V0 : ∑ m ∈ Finset.range L, h *
      (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf),
        max (uSol m x - (1 - ε)) 0 ^ 2) ≤ V₀_thr * ((ε / 2) ^ 2 * R * r_inf) := by
    have hterm : ∀ m < L,
        ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf),
          max (uSol m x - (1 - ε)) 0 ^ 2 ≤
          ε ^ 2 * (((idxBall i R_mos).filter fun y ↦ v m y ≤ ε).card : ℝ) := fun m hm ↦ by
      calc ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf),
            max (uSol m x - (1 - ε)) 0 ^ 2
          ≤ ∑ x ∈ idxBall i R_mos, max (uSol m x - (1 - ε)) 0 ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (hS3_sub m hm) (fun _ _ _ ↦ sq_nonneg _)
        _ = ∑ x ∈ (idxBall i R_mos).filter (fun y ↦ v m y ≤ ε),
              max (uSol m x - (1 - ε)) 0 ^ 2 := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun x hxB hxf ↦ ?_
            simp only [Finset.mem_filter, hxB, true_and, not_le] at hxf
            rw [hu_eq m x, max_eq_right (by linarith only [hxf]), zero_pow (by norm_num)]
        _ ≤ ∑ _x ∈ (idxBall i R_mos).filter (fun y ↦ v m y ≤ ε), ε ^ 2 :=
            Finset.sum_le_sum fun x _ ↦
              pow_le_pow_left₀ (le_max_right _ _) (hmax_le m hm.le x) 2
        _ = ε ^ 2 * (((idxBall i R_mos).filter fun y ↦ v m y ≤ ε).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsum_bad : ∑ m ∈ Finset.range L, h *
        (((idxBall i R_mos).filter fun y ↦ v m y ≤ ε).card : ℝ) ≤
        (20 * R_mos / (c₀ * c_N * (N : ℝ) * M_eps ^ 2)) * (C_D * R * (1 + L_ε)) := by
      calc ∑ m ∈ Finset.range L, h * (((idxBall i R_mos).filter fun y ↦ v m y ≤ ε).card : ℝ)
          ≤ ∑ m ∈ Finset.range L, h * ((20 * R_mos / (c₀ * c_N * (N : ℝ) * M_eps ^ 2)) *
              (∑ x : Fin N, ∑ y : Fin N, dysonRate (z m) x y *
                (smoothBump z₀ r₁_mos r₂_mos (z m x) * Real.sqrt ((v m y + ε) / (v m x + ε)) -
                  smoothBump z₀ r₁_mos r₂_mos (z m y) *
                    Real.sqrt ((v m x + ε) / (v m y + ε))) ^ 2)) :=
            Finset.sum_le_sum fun m hm ↦
              mul_le_mul_of_nonneg_left (hbad_pt m (Finset.mem_range.mp hm)) hh0.le
        _ = (20 * R_mos / (c₀ * c_N * (N : ℝ) * M_eps ^ 2)) *
            ∑ m ∈ Finset.range L, h * (∑ x : Fin N, ∑ y : Fin N, dysonRate (z m) x y *
              (smoothBump z₀ r₁_mos r₂_mos (z m x) * Real.sqrt ((v m y + ε) / (v m x + ε)) -
                smoothBump z₀ r₁_mos r₂_mos (z m y) *
                  Real.sqrt ((v m x + ε) / (v m y + ε))) ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (20 * R_mos / (c₀ * c_N * (N : ℝ) * M_eps ^ 2)) * (C_D * R * (1 + L_ε)) :=
            mul_le_mul_of_nonneg_left hDir_le (by positivity)
    have hratio_le : (20 * R_mos / (c₀ * c_N * (N : ℝ) * M_eps ^ 2)) * (C_D * R * (1 + L_ε)) ≤
        (V₀_thr / 8) * (R * r_inf) := by
      have h1 : 2 * C_ratio / M_eps ≤ V₀_thr / 8 := by
        rw [div_le_iff₀ hMeps_pos]
        have h2 := (div_le_iff₀ hV₀_pos).mp hM_big
        linarith only [h2]
      have hEq : (20 * R_mos / (c₀ * c_N * (N : ℝ) * M_eps ^ 2)) * (C_D * R * (2 * M_eps)) =
          (2 * C_ratio / M_eps) * (R * r_inf) := by
        dsimp only [R_mos]; rw [hCratio_eq, hr_inf_eq, hcr_eq]
        field_simp [hc0_pos.ne', hcN_pos.ne', hN_pos.ne', hMeps_pos.ne', hρ_pos.ne']
      have hCD_pos : 0 < C_D := by rw [hCD_eq]; positivity
      calc (20 * R_mos / (c₀ * c_N * (N : ℝ) * M_eps ^ 2)) * (C_D * R * (1 + L_ε))
          ≤ (20 * R_mos / (c₀ * c_N * (N : ℝ) * M_eps ^ 2)) * (C_D * R * (2 * M_eps)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1Lε_le (by positivity))
              (by positivity)
        _ = (2 * C_ratio / M_eps) * (R * r_inf) := hEq
        _ ≤ (V₀_thr / 8) * (R * r_inf) := mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ∑ m ∈ Finset.range L, h *
          (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ 2 * r_inf),
            max (uSol m x - (1 - ε)) 0 ^ 2)
        ≤ ∑ m ∈ Finset.range L, h *
            (ε ^ 2 * (((idxBall i R_mos).filter fun y ↦ v m y ≤ ε).card : ℝ)) :=
          Finset.sum_le_sum fun m hm ↦
            mul_le_mul_of_nonneg_left (hterm m (Finset.mem_range.mp hm)) hh0.le
      _ = ε ^ 2 * ∑ m ∈ Finset.range L, h *
            (((idxBall i R_mos).filter fun y ↦ v m y ≤ ε).card : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ε ^ 2 * ((V₀_thr / 8) * (R * r_inf)) :=
          mul_le_mul_of_nonneg_left (hsum_bad.trans hratio_le) (sq_nonneg ε)
      _ = (V₀_thr / 2) * ((ε / 2) ^ 2 * R * r_inf) := by ring
      _ ≤ V₀_thr * ((ε / 2) ^ 2 * R * r_inf) :=
          mul_le_mul_of_nonneg_right (by linarith only [hV₀_pos]) (by positivity)
  have hDG_out := hDG_imp hDG_E1 hDG_S0 hDG_V0
  intro n hn1 hn2 x hxB
  have hsp : |z n x - z₀| ≤ r_inf :=
    (idxBall_subset_spectralBall hκ' (by linarith only [hκN32])
      (by linarith only [h2Rin_top, hRin_pos, hκN_pos]) hNδ_le_Rin
      (hz_rig_half n hn2) hi1 hi2 hxB).trans_eq hr_inf_eq.symm
  have hu_le : uSol n x ≤ 1 - ε + ε / 2 := hDG_out n hn1 hn2 x hsp
  rw [hu_eq n x] at hu_le
  linarith only [hu_le]

/-- **High-probability forward positivity propagation** for the discrete Dyson semigroup
`dysonProp` along `dysonChain`: if an adapted measurable set `S₀ ⊆ idxBall i (2 * R_in)` covers at
least half of `idxBall i (2 * R_in)`, then outside an event of probability
`≤ 5 * exp(-c_pos * R_in^(1/5)) + err_h`, the solution `dysonProp *ᵥ 1_{S₀}` stays bounded below
by `δ₀(κ') > 0` on `idxBall i R_in` at every time `n ∈ [L / 2, L]`. -/
theorem prob_dysonProp_positivity_compl_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ δ₀ > (0 : ℝ), δ₀ ≤ 1 ∧ ∃ c_pos > (0 : ℝ), ∃ C_pos > (0 : ℝ),
      ∃ c_top > (0 : ℝ), ∃ C_h > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (N K k₀ L : ℕ), N₀ ≤ N → ∀ (hkL : k₀ + L ≤ K),
      ∀ {h δ_rig R_in R_min r_gap R_G : ℝ},
        0 < h → h ≤ 1 / 2 → 0 ≤ δ_rig → δ_rig ≤ κ' / 32 →
        C_pos ≤ R_in → R_in ≤ c_top * (N : ℝ) →
        1 ≤ R_min → R_min ≤ R_in ^ ((3 : ℝ) / 4) → (N : ℝ) * δ_rig ≤ R_min →
        let r_inf : ℝ := (2 / bulkMinDensity κ') * (R_in / (N : ℝ))
        2 * r_inf ≤ (L : ℝ) * h → (L : ℝ) * h ≤ 4 * r_inf →
        0 < r_gap → 0 ≤ R_G →
        Real.sqrt (1 - Real.exp (-h)) * R_G ≤
          Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8 →
        let err_h : ℝ :=
          C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6
        err_h ≤ 1 →
        ∀ (x₀ : Fin N → ℝ) (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 → (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
          ∀ {S₀ : (Fin K → Fin N × Fin N → ℝ) → Finset (Fin N)},
            (∀ y : Fin N, Measurable fun g ↦ if y ∈ S₀ g then (1 : ℝ) else 0) →
            (∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
              (∀ r : Fin K, r.val < k₀ → g₁ r = g₂ r) → S₀ g₁ = S₀ g₂) →
            (∀ g, S₀ g ⊆ idxBall i (2 * R_in)) →
            (∀ g, (idxBall i (2 * R_in)).card ≤ 2 * (S₀ g).card) →
            let δ : ℝ := 1 - Real.exp (-h)
            let f₀ : (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ :=
              fun g y ↦ if y ∈ S₀ g then 1 else 0
            ∃ Bad : Set (Fin K → Fin N × Fin N → ℝ),
              (dysonChainMeasure N K).real Bad ≤
                5 * Real.exp (-c_pos * R_in ^ ((1 : ℝ) / 5)) + err_h ∧
              ∀ g, g ∉ Bad →
                dysonGoodTraj k₀ L hkL δ x₀ κ' δ_rig r_gap R_G g →
                ∀ n, L / 2 ≤ n → n ≤ L → ∀ x ∈ idxBall i R_in,
                  δ₀ ≤ (dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
                    h k₀ (k₀ + n) *ᵥ f₀ g) x := by
  have hκp : 0 < κ' := hκ'.1
  have hρ_pos : 0 < bulkMinDensity κ' := bulkMinDensity_pos hκ'
  have hρ_le1 : bulkMinDensity κ' ≤ 1 :=
    (bulkMinDensity_le_inv_pi κ').trans (inv_le_one_of_one_le₀ (by linarith only [Real.two_le_pi]))
  let c_r : ℝ := 2 / bulkMinDensity κ'
  have hcr_ge2 : 2 ≤ c_r := by dsimp only [c_r]; rw [le_div_iff₀ hρ_pos]; linarith only [hρ_le1]
  let c_N : ℝ := bulkMinDensity κ' ^ 2 / 2
  have hcN_pos : 0 < c_N := by dsimp only [c_N]; positivity
  obtain ⟨C_w, hCw_pos, N₁, hN₁, hE1_thm⟩ := prob_energy1_bounds_compl_le hκ'
  obtain ⟨C_mos, hCmos_pos, N₂, hN₂, hMos_thm⟩ := prob_moser_log_dirichlet_compl_le hκ'
  let C_w_sum : ℝ := 8 * (7 + 64 / κ' ^ 2)
  have hCwsum_pos : 0 < C_w_sum := by dsimp only [C_w_sum]; positivity
  obtain ⟨V₀_thr, hV₀_pos, c_dg, hcdg_pos, C_dg, hCdg_pos, C_h_dg, hChdg_pos, N₃, hN₃, hDG_thm⟩ :=
    PaperLib.ProbabilityTheory.prob_degiorgi_linfty_compl_le hκ'
      (by positivity : (0 : ℝ) ≤ 2 * C_w_sum) (by norm_num : (0 : ℝ) < 36)
      (α := 1 / 4) (β := 1 / 5) (by norm_num) (by norm_num)
  let c_lo : ℝ := Real.exp (-C_w) / 2
  have hclo_pos : 0 < c_lo := by dsimp only [c_lo]; positivity
  have hclo_le : c_lo ≤ 1 / 2 := by
    dsimp only [c_lo]
    have h1 : Real.exp (-C_w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hCw_pos])
    linarith only [h1]
  let c₁ : ℝ := c_lo / 4
  have hc1_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc1_le : c₁ ≤ 1 / 8 := by dsimp only [c₁]; linarith only [hclo_le]
  let K_ball : ℝ := max (4 * c_r) (128 * (4 + 8 / κ') * c_r ^ 2 / c₁)
  have hKball_ge_4cr : 4 * c_r ≤ K_ball := le_max_left _ _
  have hKball_ge_tail : 128 * (4 + 8 / κ') * c_r ^ 2 / c₁ ≤ K_ball := le_max_right _ _
  have hKball_ge8 : 8 ≤ K_ball := by linarith only [hcr_ge2, hKball_ge_4cr]
  have hKball_pos : 0 < K_ball := by linarith only [hKball_ge8]
  let c₀ : ℝ := c₁ / (4 * K_ball)
  have hc0_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let c_g : ℝ := c₁ / (12 * K_ball)
  have hcg_pos : 0 < c_g := by dsimp only [c_g]; positivity
  have hcg_le1 : c_g ≤ 1 := by
    dsimp only [c_g]; rw [div_le_one (by positivity)]; linarith only [hc1_le, hKball_ge8]
  let C_V1 : ℝ := Real.exp (C_w / 2) * (C_w_sum + c_lo) / 16
  have hCV1_pos : 0 < C_V1 := by dsimp only [C_V1]; positivity
  let C_D : ℝ := 40 * K_ball + 32 * C_mos + 13
  let C_ratio : ℝ := 20 * K_ball * C_D / (c₀ * c_N * c_r)
  let M_eps : ℝ := max 2 (max (2 * Real.log (4 / c_g)) (16 * C_ratio / V₀_thr))
  have hMeps_ge2 : 2 ≤ M_eps := le_max_left _ _
  have hMeps_pos : 0 < M_eps := by linarith only [hMeps_ge2]
  let ε : ℝ := (c_g / 2) * Real.exp (-M_eps)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have h2ε_lt_cg : 2 * ε < c_g := by
    dsimp only [ε]
    have hexp_lt : Real.exp (-M_eps) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hMeps_pos])
    nlinarith only [hexp_lt, hcg_pos]
  have hε_le1 : ε ≤ 1 := by linarith only [h2ε_lt_cg, hcg_le1]
  let δ₀ : ℝ := ε / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀_le1 : δ₀ ≤ 1 := by dsimp only [δ₀]; linarith only [hε_le1]
  let L_ε : ℝ := Real.log (2 / ε)
  have hLε_eq : L_ε = Real.log (4 / c_g) + M_eps := by
    dsimp only [L_ε, ε]
    rw [show 2 / ((c_g / 2) * Real.exp (-M_eps)) = (4 / c_g) * Real.exp M_eps by
      rw [Real.exp_neg]; field_simp [hcg_pos.ne', (Real.exp_pos M_eps).ne']; ring,
      Real.log_mul (by positivity) (Real.exp_pos M_eps).ne', Real.log_exp]
  have hlog_4cg_nn : 0 ≤ Real.log (4 / c_g) :=
    Real.log_nonneg ((one_le_div hcg_pos).mpr (by linarith only [hcg_le1]))
  have hLε_ge2 : 2 ≤ L_ε := by linarith only [hLε_eq, hlog_4cg_nn, hMeps_ge2]
  have hLε_pos : 0 < L_ε := by linarith only [hLε_ge2]
  have h1Lε_le : 1 + L_ε ≤ 2 * M_eps := by
    have h1 : 2 * Real.log (4 / c_g) ≤ M_eps := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith only [hLε_eq, h1, hMeps_ge2]
  have hlog_cg_2ε : Real.log (c_g / (2 * ε)) = M_eps := by
    dsimp only [ε]
    rw [show c_g / (2 * ((c_g / 2) * Real.exp (-M_eps))) = Real.exp M_eps by
      rw [Real.exp_neg]; field_simp [hcg_pos.ne', (Real.exp_pos M_eps).ne'], Real.log_exp]
  let c_pos : ℝ := min ((c_lo / 8) ^ 2 / (2 * C_V1)) (min (1 / 1280) c_dg)
  have hcpos_pos : 0 < c_pos := by dsimp only [c_pos]; positivity
  let C_pos : ℝ := max 1 C_dg
  have hCpos_ge1 : 1 ≤ C_pos := le_max_left _ _
  have hCpos_pos : 0 < C_pos := by linarith only [hCpos_ge1]
  let c_top : ℝ := min (κ' * bulkMinDensity κ' / (96 * K_ball)) (κ' / (8 * K_ball))
  have hctop_pos : 0 < c_top := by dsimp only [c_top]; positivity
  let C_rem1 : ℝ := 128 * (10 : ℝ) ^ 11 * (8 / c_lo)
  let C_rem2 : ℝ := 128 * (10 : ℝ) ^ 11 * (1 + 2 / ε) ^ 2
  let C_var1 : ℝ := 1024 * (10 : ℝ) ^ 4 * (16 / c_lo) ^ 2
  let C_var2 : ℝ := 64 * (10 : ℝ) ^ 4 * (1 + 2 / ε) ^ 4
  let C_dg_f : ℝ := 256 * C_h_dg * (1 + 2 / ε) ^ 4
  let C_h : ℝ :=
    max (max (max C_rem1 (4 * C_w)) C_rem2) (3 * max (max C_var1 C_var2) C_dg_f)
  have hCh_rem1 : C_rem1 ≤ C_h :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCh_w : 4 * C_w ≤ C_h :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCh_rem2 : C_rem2 ≤ C_h := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCh_var1 : 3 * C_var1 ≤ C_h :=
    le_trans (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _))
      (by norm_num)) (le_max_right _ _)
  have hCh_var2 : 3 * C_var2 ≤ C_h :=
    le_trans (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_left _ _))
      (by norm_num)) (le_max_right _ _)
  have hCh_dg : 3 * C_dg_f ≤ C_h :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (le_max_right _ _)
  have hCh_pos : 0 < C_h := lt_of_lt_of_le (by positivity) hCh_w
  let N₀ : ℕ := max (max N₁ N₂) (max N₃ (Nat.ceil (32 / κ') + 1))
  have hN₀1 : 1 ≤ N₀ := le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨δ₀, hδ₀_pos, hδ₀_le1, c_pos, hcpos_pos, C_pos, hCpos_pos, c_top, hctop_pos,
    C_h, hCh_pos, N₀, hN₀1, ?_⟩
  intro N K k₀ L hN hkL h δ_rig R_in R_min r_gap R_G hh0 hh1 hδ0 hδκ hRin_lo hRin_top
    hRmin1 hRmin_le hNδ r_inf hLh_lo hLh_hi hr hRG hsmall err_h herr1 x₀ i hi1 hi2
    S₀ hS₀_meas hS₀_adapt hS₀_sub hS₀_card δ f₀
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃' : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans hN₁ hN₁'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hκN32 : 32 ≤ κ' * (N : ℝ) := by
    have h1 : (Nat.ceil (32 / κ') : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    linarith only [(div_le_iff₀ hκp).mp (le_trans (Nat.le_ceil _) h1)]
  have hRin_ge1 : 1 ≤ R_in := le_trans hCpos_ge1 hRin_lo
  have hRin_pos : 0 < R_in := by linarith only [hRin_ge1]
  have hR_mos_top : K_ball * R_in ≤ (κ' / 8) * (N : ℝ) := by
    have h1 : R_in ≤ (κ' / (8 * K_ball)) * (N : ℝ) :=
      hRin_top.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN_pos.le)
    calc K_ball * R_in ≤ K_ball * ((κ' / (8 * K_ball)) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hKball_pos.le
      _ = (κ' / 8) * (N : ℝ) := by field_simp [hKball_pos.ne']
  let R : ℝ := (N : ℝ) * r_inf
  have hR_eq : R = c_r * R_in := by dsimp only [R, r_inf, c_r]; field_simp [hN_pos.ne']
  have hR_ge_Rin : R_in ≤ R := by rw [hR_eq]; nlinarith only [hcr_ge2, hRin_pos]
  have hR_ge_Cdg : C_dg ≤ R := (le_trans (le_max_right _ _) hRin_lo).trans hR_ge_Rin
  have hR_ge1 : 1 ≤ R := hRin_ge1.trans hR_ge_Rin
  have hr_inf_pos : 0 < r_inf := by dsimp only [r_inf]; positivity
  have h3Kr_κ : 3 * K_ball * r_inf ≤ κ' / 16 := by
    have h1 : R_in ≤ (κ' * bulkMinDensity κ' / (96 * K_ball)) * (N : ℝ) :=
      hRin_top.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN_pos.le)
    dsimp only [r_inf]
    rw [show 3 * K_ball * ((2 / bulkMinDensity κ') * (R_in / (N : ℝ))) =
      (6 * K_ball / (bulkMinDensity κ' * (N : ℝ))) * R_in by ring]
    calc (6 * K_ball / (bulkMinDensity κ' * (N : ℝ))) * R_in
        ≤ (6 * K_ball / (bulkMinDensity κ' * (N : ℝ))) *
          ((κ' * bulkMinDensity κ' / (96 * K_ball)) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = κ' / 16 := by field_simp [hKball_pos.ne', hρ_pos.ne', hN_pos.ne']; ring
  have hr_inf_κ : r_inf ≤ κ' / 100 := by
    have : 3 * 8 * r_inf ≤ 3 * K_ball * r_inf := by nlinarith only [hKball_ge8, hr_inf_pos]
    linarith only [this, h3Kr_κ, hκp]
  let d : ℝ := 8 * r_inf
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_le1 : d ≤ 1 := by dsimp only [d]; linarith only [hr_inf_κ, hκ'.2]
  have hNd_ge1 : 1 ≤ (N : ℝ) * d := by
    rw [show (N : ℝ) * d = 8 * R by dsimp only [d, R]; ring]; linarith only [hR_ge1]
  have hRmin_le_Rin : R_min ≤ R_in := hRmin_le.trans (by
    conv_rhs => rw [← Real.rpow_one R_in]
    exact Real.rpow_le_rpow_of_exponent_le hRin_ge1 (by norm_num))
  have hRmin_le_R34 : R_min ≤ R ^ ((3 : ℝ) / 4) :=
    hRmin_le.trans (Real.rpow_le_rpow hRin_pos.le hR_ge_Rin (by norm_num))
  have hδ_le_rinf : δ_rig ≤ r_inf :=
    le_of_mul_le_mul_left ((hNδ.trans hRmin_le_Rin).trans hR_ge_Rin) hN_pos
  have hδd : 8 * δ_rig ≤ d := by dsimp only [d]; linarith only [hδ_le_rinf]
  have h1_rinf_le : 1 + 1 / r_inf ≤ 2 * (N : ℝ) := by
    have hinv : 1 / r_inf ≤ (N : ℝ) := by rw [div_le_iff₀ hr_inf_pos]; linarith only [hR_ge1]
    linarith only [hinv, hN_ge1]
  have h1_d_le : 1 + 1 / d ≤ 2 * (N : ℝ) := by
    have h1 : 1 / d ≤ 1 / r_inf :=
      div_le_div_of_nonneg_left zero_le_one hr_inf_pos
        (by dsimp only [d]; linarith only [hr_inf_pos])
    linarith only [h1, h1_rinf_le]
  have hh_le_sh : h ≤ Real.sqrt h := by
    have hsh1 : Real.sqrt h ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hh1])
    have : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
    nlinarith only [this, hsh1, Real.sqrt_nonneg h]
  have hLh_le_4 : (L : ℝ) * h ≤ 4 := by linarith only [hLh_hi, hr_inf_κ, hκ'.2]
  let r₁_mos : ℝ := K_ball * r_inf
  let r₂_mos : ℝ := 2 * K_ball * r_inf
  have hw_mos_eq : r₂_mos - r₁_mos = K_ball * r_inf := by dsimp only [r₁_mos, r₂_mos]; ring
  have hw_mos_pos : 0 < r₂_mos - r₁_mos := by rw [hw_mos_eq]; positivity
  have hr1_mos_pos : 0 < r₁_mos := by dsimp only [r₁_mos]; positivity
  have hr1_lt_r2 : r₁_mos < r₂_mos := by linarith only [hw_mos_pos]
  have hr2_w_le : r₂_mos + (r₂_mos - r₁_mos) ≤ κ' / 16 := by
    rw [hw_mos_eq]; dsimp only [r₂_mos]; linarith only [h3Kr_κ]
  have hNw_mos : 1 ≤ (N : ℝ) * (r₂_mos - r₁_mos) := by
    rw [hw_mos_eq, show (N : ℝ) * (K_ball * r_inf) = K_ball * R by dsimp only [R]; ring]
    nlinarith only [hKball_ge8, hR_ge1]
  have h8δ_wmos : 8 * δ_rig ≤ r₂_mos - r₁_mos := by
    rw [hw_mos_eq]; nlinarith only [hKball_ge8, hδ_le_rinf, hr_inf_pos]
  have h1_wmos_le : 1 + 1 / (r₂_mos - r₁_mos) ≤ 2 * (N : ℝ) := by
    have h1 : 1 / (r₂_mos - r₁_mos) ≤ 1 / r_inf := by
      rw [hw_mos_eq]
      exact div_le_div_of_nonneg_left zero_le_one hr_inf_pos
        (by nlinarith only [hKball_ge8, hr_inf_pos])
    linarith only [h1, h1_rinf_le]
  let E₀ : ℝ := C_w_sum * R
  let lam_d1 : ℝ := (c_lo / 8) * R_in
  let lam_e1 : ℝ := (c_lo / 16) * R_in
  let V_cap_mos : ℝ := 640 * L_ε ^ 2
  let lam_d_mos : ℝ := R * L_ε
  let lam_e_mos : ℝ := R * L_ε
  have hE₀_nn : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hlamd1_nn : 0 ≤ lam_d1 := by dsimp only [lam_d1]; positivity
  have hlame1_pos : 0 < lam_e1 := by dsimp only [lam_e1]; positivity
  have hVmos_pos : 0 < V_cap_mos := by dsimp only [V_cap_mos]; positivity
  have hlamd_mos_nn : 0 ≤ lam_d_mos := by dsimp only [lam_d_mos]; positivity
  have hlame_mos_pos : 0 < lam_e_mos := by dsimp only [lam_e_mos]; positivity
  have hVmos_ge : 80 * ((L : ℝ) * h) * (r₂_mos / (r₂_mos - r₁_mos) ^ 2) *
      (Real.log (2 / ε)) ^ 2 ≤ V_cap_mos := by
    have hr_rat : r₂_mos / (r₂_mos - r₁_mos) ^ 2 = 2 / (K_ball * r_inf) := by
      rw [hw_mos_eq]; dsimp only [r₂_mos]; field_simp [hKball_pos.ne', hr_inf_pos.ne']
    rw [hr_rat]
    have h1 : 80 * ((L : ℝ) * h) * (2 / (K_ball * r_inf)) ≤ 640 := by
      calc 80 * ((L : ℝ) * h) * (2 / (K_ball * r_inf))
          ≤ 80 * (4 * r_inf) * (2 / (K_ball * r_inf)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLh_hi (by norm_num))
              (by positivity)
        _ = 640 / K_ball := by field_simp [hKball_pos.ne', hr_inf_pos.ne']; ring
        _ ≤ 640 := div_le_self (by norm_num) (by linarith only [hKball_ge8])
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  obtain ⟨hRem1_bd, hVar1_bd⟩ := energy1_rem_var_le hN1 hh0 hh1 hd_pos hr hRG
  obtain ⟨hRemMos_bd, hVarMos_bd⟩ := moser_rem_var_le hN1 hh0 hh1 hw_mos_pos hε_pos hε_le1 hr hRG
  obtain ⟨hLRem1_le, hCw_h_d, hV1_ge, herr_dg_le, hChb1, hChb2, hLRemMos_le⟩ :=
    positivity_caps hN_ge1 hh0 hh_le_sh hRin_ge1 hr_inf_pos hR_ge_Rin rfl rfl hLh_hi hLh_le_4
      h1_rinf_le h1_d_le hw_mos_pos h1_wmos_le hr hRG hCw_pos hCwsum_pos hclo_pos hε_pos hLε_ge2
      hChdg_pos rfl rfl rfl rfl rfl herr1 hCh_rem1 hCh_w hCh_rem2 hCh_var1 hCh_var2 hCh_dg
      (by positivity) hRem1_bd (by positivity) hVar1_bd hRemMos_bd (by positivity) hVarMos_bd
  have hf₀_meas : ∀ y : Fin N, Measurable fun g ↦ f₀ g y := hS₀_meas
  have hf₀_adapt : ∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
      (∀ r : Fin K, r.val < k₀ → g₁ r = g₂ r) → f₀ g₁ = f₀ g₂ := fun g₁ g₂ h12 ↦ by
    ext y; dsimp only [f₀]; rw [hS₀_adapt g₁ g₂ h12]
  have hf₀_bd : ∀ g y, 0 ≤ f₀ g y ∧ f₀ g y ≤ 1 := fun g y ↦ by
    dsimp only [f₀]; split_ifs <;> norm_num
  obtain ⟨Bad₁, hBad₁_prob, hBad₁_good⟩ := hE1_thm N K k₀ L hN₁' hkL hh0 hh1 hδ0 hδκ hd_pos hd_le1
    hNd_ge1 hδd hr hRG zero_le_one hE₀_nn hCV1_pos hlamd1_nn hlame1_pos hsmall
    x₀ i hi1 hi2 hf₀_meas hf₀_adapt hf₀_bd hV1_ge
  obtain ⟨Bad₂, hBad₂_prob, hBad₂_good⟩ := hMos_thm N K k₀ L hN₂' hkL hh0 hh1 hδ0 hδκ
    hr1_mos_pos hr1_lt_r2 hr2_w_le hNw_mos h8δ_wmos
    hε_pos hε_le1 hr hRG hVmos_pos hlamd_mos_nn hlame_mos_pos
    hsmall hVmos_ge x₀ i hi1 hi2 hf₀_meas hf₀_adapt hf₀_bd
  let f₁ : (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ := fun g y ↦ 1 - f₀ g y
  have hf₁_meas : ∀ y : Fin N, Measurable fun g ↦ f₁ g y :=
    fun y ↦ measurable_const.sub (hf₀_meas y)
  have hf₁_adapt : ∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
      (∀ r : Fin K, r.val < k₀ → g₁ r = g₂ r) → f₁ g₁ = f₁ g₂ := fun g₁ g₂ h12 ↦ by
    ext y; dsimp only [f₁]; rw [hf₀_adapt g₁ g₂ h12]
  have hf₁_bd : ∀ g y, 0 ≤ f₁ g y ∧ f₁ g y ≤ 1 := fun g y ↦ by
    rcases hf₀_bd g y with ⟨h0, h1⟩; dsimp only [f₁]; exact ⟨by linarith, by linarith⟩
  have herr_nn : 0 ≤ err_h := by dsimp only [err_h]; positivity
  have h2rinf_le_d : 2 * r_inf ≤ d := by dsimp only [d]; linarith only [hr_inf_pos]
  have h1mε_nn : 0 ≤ 1 - ε := by linarith only [hε_le1]
  have hε2_pos : 0 < ε / 2 := by positivity
  obtain ⟨Bad₃, hBad₃_prob, hBad₃_good⟩ := hDG_thm N K k₀ L hN₃' hkL hh0 hh1 hδ0 hδκ hr_inf_pos
    h2rinf_le_d hr_inf_κ hLh_lo hLh_hi hR_ge_Cdg hRmin1
    (hRmin_le_R34.trans_eq (by dsimp only [R]; norm_num)) hNδ hr hRG
    (zero_le_one : (0 : ℝ) ≤ 1) h1mε_nn hε2_pos
    hsmall (herr_dg_le.trans (by linarith only [herr1, herr_nn]))
    x₀ i hi1 hi2 hf₁_meas hf₁_adapt hf₁_bd
  have hRin_15_le_sq : R_in ^ ((1 : ℝ) / 5) ≤ R_in ^ 2 := by
    rw [← Real.rpow_natCast R_in 2]
    exact Real.rpow_le_rpow_of_exponent_le hRin_ge1 (by norm_num)
  have hexp1 : Real.exp (-(lam_d1 ^ 2) / (2 * C_V1)) ≤
      Real.exp (-c_pos * R_in ^ ((1 : ℝ) / 5)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c_pos ≤ (c_lo / 8) ^ 2 / (2 * C_V1) := min_le_left _ _
    have h2 : -(lam_d1 ^ 2) / (2 * C_V1) = -(((c_lo / 8) ^ 2 / (2 * C_V1)) * R_in ^ 2) := by
      dsimp only [lam_d1]; ring
    rw [h2]
    nlinarith only [h1, hRin_15_le_sq, hcpos_pos, Real.rpow_nonneg hRin_pos.le ((1 : ℝ) / 5)]
  have hexp2 : Real.exp (-(lam_d_mos ^ 2) / (2 * V_cap_mos)) ≤
      Real.exp (-c_pos * R_in ^ ((1 : ℝ) / 5)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c_pos ≤ 1 / 1280 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : -(lam_d_mos ^ 2) / (2 * V_cap_mos) = -((1 / 1280) * R ^ 2) := by
      dsimp only [lam_d_mos, V_cap_mos]; field_simp [hLε_pos.ne']; ring
    have h3 : R_in ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hRin_pos.le hR_ge_Rin 2
    rw [h2]
    nlinarith only [h1, h3, hRin_15_le_sq, hcpos_pos, Real.rpow_nonneg hRin_pos.le ((1 : ℝ) / 5)]
  have hexp3 : Real.exp (-c_dg * R ^ ((1 : ℝ) / 5)) ≤
      Real.exp (-c_pos * R_in ^ ((1 : ℝ) / 5)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c_pos ≤ c_dg := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : R_in ^ ((1 : ℝ) / 5) ≤ R ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow hRin_pos.le hR_ge_Rin (by norm_num)
    nlinarith only [h1, h2, hcpos_pos, Real.rpow_nonneg hRin_pos.le ((1 : ℝ) / 5)]
  refine ⟨Bad₁ ∪ Bad₂ ∪ Bad₃, ?_, ?_⟩
  · have hu1 : (dysonChainMeasure N K).real (Bad₁ ∪ Bad₂ ∪ Bad₃) ≤
        (dysonChainMeasure N K).real Bad₁ + (dysonChainMeasure N K).real Bad₂ +
          (dysonChainMeasure N K).real Bad₃ :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    have herr_dg_le' : PaperLib.ProbabilityTheory.dysonDeGiorgiStepError
        C_h_dg h R_G N r_inf r_gap (ε / 2) 1 ≤ err_h / 3 := herr_dg_le
    linarith only [hu1, hBad₁_prob, hBad₂_prob, hBad₃_prob, hexp1, hexp2, hexp3,
      hChb1, hChb2, herr_dg_le']
  · intro g hg hgood
    have hg1 : g ∉ Bad₁ := fun h ↦ hg (Or.inl (Or.inl h))
    have hg2 : g ∉ Bad₂ := fun h ↦ hg (Or.inl (Or.inr h))
    have hg3 : g ∉ Bad₃ := fun h ↦ hg (Or.inr h)
    have hz_sm : ∀ m ≤ L, StrictMono (dysonChain δ (extendNoise g) x₀ (k₀ + m)) :=
      fun m hm a b hab ↦ by
        have hg_gap := (dysonGoodTraj_def .. |>.mp hgood).1 m hm a b hab
        linarith only [hg_gap, hr]
    have hz_rig : ∀ m ≤ L, ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
        (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
        |dysonChain δ (extendNoise g) x₀ (k₀ + m) a - semicircleClassicalLocation N a.rev| ≤
          δ_rig := fun m hm a ha1 ha2 ↦
      (dysonGoodTraj_def .. |>.mp hgood).2.2.1 m hm a ha1 ha2
    have hv_mem : ∀ m ≤ L, ∀ y : Fin N,
        0 ≤ (dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
              h k₀ (k₀ + m) *ᵥ f₀ g) y ∧
        (dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
              h k₀ (k₀ + m) *ᵥ f₀ g) y ≤ 1 := fun m _ y ↦
      (dysonProp_mulVec_mem_Icc_and_abs_le hh0.le (fun _ _ _ ↦ dysonRate_nonneg _ _ _)
        k₀ (k₀ + m) (fun x ↦ hf₀_bd g x)
        (fun x ↦ by rw [abs_of_nonneg (hf₀_bd g x).1]; exact (hf₀_bd g x).2) y).1
    have hv0_eq : ∀ y : Fin N,
        (dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
          h k₀ (k₀ + 0) *ᵥ f₀ g) y = if y ∈ S₀ g then 1 else 0 := fun y ↦ by
      rw [add_zero, dysonProp_self, Matrix.one_mulVec]
    have hu_eq : ∀ m x,
        (dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
          h k₀ (k₀ + m) *ᵥ f₁ g) x =
        1 - (dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
          h k₀ (k₀ + m) *ᵥ f₀ g) x := fun m x ↦
      dysonProp_mulVec_one_sub _ h k₀ (k₀ + m) (f₀ g) x
    exact positivity_det_deduction hκ' hN1 hκN32 hh0 hδ0 hδκ hRin_ge1 hRmin1 hRmin_le_Rin hNδ
      rfl hr_inf_pos hr_inf_κ rfl hR_eq rfl rfl rfl hLh_hi hCw_pos hCmos_pos rfl hV₀_pos rfl rfl
      hKball_ge_4cr hKball_ge_tail hKball_ge8 hR_mos_top rfl rfl rfl rfl
      (le_trans (le_max_right _ _) (le_max_right _ _)) hMeps_pos hε_pos h2ε_lt_cg hLε_ge2 h1Lε_le
      hlog_cg_2ε rfl rfl rfl rfl rfl rfl hLRem1_le hLRemMos_le hi1 hi2 (hS₀_sub g) (hS₀_card g)
      hz_sm hz_rig hv_mem hv0_eq hu_eq
      (fun h0 ↦ (hBad₁_good g hg1 hgood h0).2 hCw_h_d)
      (hBad₂_good g hg2 hgood)
      (hBad₃_good g hg3 hgood)

end DysonPositivity

end ProbabilityTheory
