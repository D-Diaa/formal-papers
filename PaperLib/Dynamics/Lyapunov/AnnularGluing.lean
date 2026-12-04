module

public import PaperLib.Dynamics.Lyapunov.MasseraLyapunov

import PaperLib.Dynamics.Lyapunov.SmoothMollification
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Monotone Smooth-Max Gluing Across Sublevel Annuli

This module glues local `C^∞` strict Lyapunov approximations to Massera's locally Lipschitz
Lyapunov function (`ODE.locallyLipschitzMassera`) across nested sublevel annuli
`{2^{-(k+1)} ≤ W(x) ≤ 2^{k+1}}` using monotone `smoothMin` and `smoothMax` regularizations,
producing a `C^∞` strict Lyapunov function on the punctured space `EuclideanSpace ℝ (Fin n) \ {0}`
that vanishes continuously at the origin and remains comparable to `W(x)` on `{W(x) ≤ 1}`.

## Main declarations

- `ODE.exists_open_smooth_lyapunov`: constructs `V_open : EuclideanSpace ℝ (Fin n) → ℝ` with
  `V_open 0 = 0`, `C^∞` away from `0`, `⟪gradient V_open x, g x⟫_ℝ < 0` for all `x ≠ 0`, and
  two-sided linear comparison with `ODE.locallyLipschitzMassera` on `{W(x) ≤ 1}`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace Topology

namespace ODE

section MonotoneGluing

variable {n : ℕ}

private lemma one_div_mul_le_of_le_mul {M A B : ℝ} (hM : 0 < M) (h : A ≤ M * B) :
    (1 / M) * A ≤ B := by
  rw [one_div, inv_mul_le_iff₀ hM]
  exact h

private lemma le_one_div_mul_of_mul_le {M A B : ℝ} (hM : 0 < M) (h : M * A ≤ B) :
    A ≤ (1 / M) * B := by
  rw [one_div, le_inv_mul_iff₀ hM]
  exact h

private noncomputable def annulusStepBIn (k : ℕ)
    (V_next : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2000 * V_next x + (2 : ℝ) ^ k * (V_next x) ^ 2

private noncomputable def annulusStepVIn (k : ℕ)
    (V_next : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 128 : ℝ) * V_next x + 2040 * (1 / 2 : ℝ) ^ k

private noncomputable def annulusStepVOut (k : ℕ)
    (V_next : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (8 : ℝ) ^ (k + 7) * V_next x - (8 : ℝ) ^ (k + 6) * (2 : ℝ) ^ k

private noncomputable def annulusStepUCap (k : ℕ)
    (U_prev V_next : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let M_k : ℝ := (2 : ℝ) ^ (k + 12)
  (1 / M_k) * smoothMin (fun y ↦ M_k * U_prev y) (fun y ↦ M_k * annulusStepBIn k V_next y) x

private noncomputable def annulusStepUMid (k : ℕ)
    (U_prev V_next : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let M_k : ℝ := (2 : ℝ) ^ (k + 12)
  (1 / M_k) * smoothMax (fun y ↦ M_k * annulusStepUCap k U_prev V_next y)
    (fun y ↦ M_k * annulusStepVIn k V_next y) x

private noncomputable def annulusStepGlue (k : ℕ)
    (U_prev V_next : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  let M_k : ℝ := (2 : ℝ) ^ (k + 12)
  fun x ↦ (1 / M_k) * smoothMax (fun y ↦ M_k * annulusStepUMid k U_prev V_next y)
    (fun y ↦ M_k * annulusStepVOut k V_next y) x

private lemma annulusStepGlue_contDiff (k : ℕ)
    {U_prev V_next : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ContDiff ℝ ∞ U_prev) (hV : ContDiff ℝ ∞ V_next) :
    ContDiff ℝ ∞ (annulusStepGlue k U_prev V_next) := by
  dsimp only [annulusStepGlue, annulusStepUMid, annulusStepUCap, annulusStepBIn,
    annulusStepVIn, annulusStepVOut]
  exact contDiff_const.mul (smoothMax_contDiff
    (contDiff_const.mul (contDiff_const.mul (smoothMax_contDiff
      (contDiff_const.mul (contDiff_const.mul (smoothMin_contDiff
        (contDiff_const.mul hU)
        (contDiff_const.mul ((contDiff_const.mul hV).add (contDiff_const.mul (hV.pow 2)))))))
      (contDiff_const.mul ((contDiff_const.mul hV).add contDiff_const)))))
    (contDiff_const.mul ((contDiff_const.mul hV).sub contDiff_const)))

/-- Linear upper bound on `gluedU` at step `m + 1` in the interior regime
`(1 / 2) ^ (m - 18) ≤ W x ≤ (2 : ℝ) ^ (m - 18)` where `V_out` is negative and `V_in` is
dominated by `B_in`. -/
private lemma annulusStepGlue_interior_ub
    {W U_prev V_next : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW_nn : ∀ x, 0 ≤ W x) {m : ℕ} (hm : 29 ≤ m) {x : EuclideanSpace ℝ (Fin n)}
    (hx : (1 / 2 : ℝ) ^ (m - 18) ≤ W x ∧ W x ≤ (2 : ℝ) ^ (m - 18))
    (hV_sand : (63 / 64 : ℝ) * W x ≤ V_next x ∧ V_next x ≤ (65 / 64 : ℝ) * W x) :
    annulusStepGlue m U_prev V_next x ≤
      2000 * (65 / 64 : ℝ) * W x + (2 : ℝ) ^ m * ((65 / 64 : ℝ) * W x) ^ 2 +
        (1 / 2 : ℝ) ^ (m + 1) := by
  dsimp only [annulusStepGlue]
  have hWx_nn : 0 ≤ W x := hW_nn x
  let M_m : ℝ := (2 : ℝ) ^ (m + 12)
  have hMm_pos : 0 < M_m := by positivity
  let B_in : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ 2000 * V_next y + (2 : ℝ) ^ m * (V_next y) ^ 2
  let V_in : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (1 / 128 : ℝ) * V_next y + 2040 * (1 / 2 : ℝ) ^ m
  let V_out : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (8 : ℝ) ^ (m + 7) * V_next y - (8 : ℝ) ^ (m + 6) * (2 : ℝ) ^ m
  let U_cap : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (1 / M_m) * smoothMin (fun z ↦ M_m * U_prev z) (fun z ↦ M_m * B_in z) y
  let U_mid : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (1 / M_m) * smoothMax (fun z ↦ M_m * U_cap z) (fun z ↦ M_m * V_in z) y
  let R_ub : ℝ := 2000 * (65 / 64 : ℝ) * W x + (2 : ℝ) ^ m * ((65 / 64 : ℝ) * W x) ^ 2
  have hV_nn : 0 ≤ V_next x := by linarith [hV_sand.1]
  have hsq_ub : (V_next x) ^ 2 ≤ ((65 / 64 : ℝ) * W x) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hV_nn, abs_of_nonneg (by positivity)]; exact hV_sand.2)
  have hBin_ub : B_in x ≤ R_ub := by
    dsimp only [B_in, R_ub]
    have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    nlinarith [hV_sand.2]
  have hUcap_ub : U_cap x ≤ R_ub := by
    have h2 := smoothMin_le_right (fun y ↦ M_m * U_prev y) (fun y ↦ M_m * B_in y) x
    dsimp only [U_cap]
    refine one_div_mul_le_of_le_mul hMm_pos ?_
    exact h2.trans (mul_le_mul_of_nonneg_left hBin_ub hMm_pos.le)
  have hpow_neg_rel : (1 / 2 : ℝ) ^ (m - 18) = 524288 * (1 / 2 : ℝ) ^ (m + 1) := by
    have hsub : m + 1 = (m - 18) + 19 := by omega
    conv_rhs => rw [hsub, pow_add]
    ring
  have hW_ge : 524288 * (1 / 2 : ℝ) ^ (m + 1) ≤ W x := hpow_neg_rel ▸ hx.1
  have hm_pow : (1 / 2 : ℝ) ^ m = 2 * (1 / 2 : ℝ) ^ (m + 1) := by ring
  have hVin_ub : V_in x ≤ R_ub := by
    dsimp only [V_in, R_ub]
    have hquad_nn : 0 ≤ (2 : ℝ) ^ m * ((65 / 64 : ℝ) * W x) ^ 2 := by positivity
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
    linarith [hV_sand.2]
  have h4M : 4 / M_m ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    rw [div_le_iff₀ hMm_pos, mul_comm]
    have heq : M_m * (1 / 2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ 11 := by
      calc M_m * (1 / 2 : ℝ) ^ (m + 1) =
            (2 : ℝ) ^ 11 * ((2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1)) := by
              dsimp only [M_m]
              have hexp : m + 12 = (m + 1) + 11 := by omega
              rw [hexp, pow_add]; ring
        _ = (2 : ℝ) ^ 11 := by
              rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
    rw [heq]; norm_num
  have hUmid_ub : U_mid x ≤ R_ub + 2 / M_m := by
    have h1 := smoothMax_le_max_add_two (fun y ↦ M_m * U_cap y) (fun y ↦ M_m * V_in y) x
    have hmax : max (M_m * U_cap x) (M_m * V_in x) ≤ M_m * R_ub :=
      max_le (mul_le_mul_of_nonneg_left hUcap_ub hMm_pos.le)
        (mul_le_mul_of_nonneg_left hVin_ub hMm_pos.le)
    have heq : M_m * (R_ub + 2 / M_m) = M_m * R_ub + 2 := by field_simp [hMm_pos.ne']
    dsimp only [U_mid]
    refine one_div_mul_le_of_le_mul hMm_pos ?_
    linarith
  have hVout_neg : V_out x < 0 := by
    have h8_split : (8 : ℝ) ^ (m + 7) = 8 * (8 : ℝ) ^ (m + 6) := by ring
    have h8_pos : (0 : ℝ) < (8 : ℝ) ^ (m + 6) := by positivity
    have h2_rel : (2 : ℝ) ^ m = 262144 * (2 : ℝ) ^ (m - 18) := by
      have hsub : m = (m - 18) + 18 := by omega
      conv_lhs => rw [hsub, pow_add]
      ring
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 18) := by positivity
    have hx2 := hx.2
    have hub_s := hV_sand.2
    have hprod : (8 : ℝ) ^ (m + 6) * V_next x ≤
        (8 : ℝ) ^ (m + 6) * ((65 / 64 : ℝ) * (2 : ℝ) ^ (m - 18)) := by
      nlinarith
    dsimp only [V_out]
    nlinarith
  have hglued_le : (1 / M_m) * smoothMax (fun y ↦ M_m * U_mid y)
      (fun y ↦ M_m * V_out y) x ≤ U_mid x + 2 / M_m := by
    have h1 := smoothMax_le_max_add_two (fun y ↦ M_m * U_mid y) (fun y ↦ M_m * V_out y) x
    have hUmid_nn : 0 ≤ U_mid x := by
      dsimp only [U_mid]
      refine le_one_div_mul_of_mul_le hMm_pos ?_
      have h2 := right_sub_two_le_smoothMax (fun y ↦ M_m * U_cap y) (fun y ↦ M_m * V_in y) x
      have hVin_lb : 2040 * (1 / 2 : ℝ) ^ m ≤ V_in x := by dsimp only [V_in]; linarith
      have h2M_le : 2 ≤ M_m * (1 / 2 : ℝ) ^ m := by
        calc (2 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
          _ = M_m * (1 / 2 : ℝ) ^ m := by
              calc (2 : ℝ) ^ 12 = (2 : ℝ) ^ 12 * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) := by
                    rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
                _ = M_m * (1 / 2 : ℝ) ^ m := by dsimp only [M_m]; rw [pow_add]; ring
      have hprod : 2040 * (M_m * (1 / 2 : ℝ) ^ m) ≤ M_m * V_in x := by
        calc 2040 * (M_m * (1 / 2 : ℝ) ^ m) = M_m * (2040 * (1 / 2 : ℝ) ^ m) := by ring
          _ ≤ M_m * V_in x := mul_le_mul_of_nonneg_left hVin_lb hMm_pos.le
      linarith
    have hmax : max (M_m * U_mid x) (M_m * V_out x) ≤ M_m * U_mid x :=
      max_le le_rfl (by nlinarith [mul_neg_of_pos_of_neg hMm_pos hVout_neg])
    have heq : M_m * (U_mid x + 2 / M_m) = M_m * U_mid x + 2 := by field_simp [hMm_pos.ne']
    refine one_div_mul_le_of_le_mul hMm_pos ?_
    linarith
  have h4eq : 4 / M_m = 2 / M_m + 2 / M_m := by ring
  change (1 / M_m) * smoothMax (fun y ↦ M_m * U_mid y) (fun y ↦ M_m * V_out y) x ≤
    R_ub + (1 / 2 : ℝ) ^ (m + 1)
  linarith

private lemma annulusStepGlue_stabilizes
    {W U_prev V_next : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW_nn : ∀ x, 0 ≤ W x) {k : ℕ} (hk : 30 ≤ k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : (1 / 2 : ℝ) ^ (k - 19) ≤ W x ∧ W x ≤ (2 : ℝ) ^ (k - 19))
    (hUk_lb : (1 / 64 : ℝ) * W x ≤ U_prev x)
    (hUk_ub : U_prev x ≤ 2000 * (65 / 64 : ℝ) * W x +
      (2 : ℝ) ^ (k - 1) * ((65 / 64 : ℝ) * W x) ^ 2 + (1 / 2 : ℝ) ^ k)
    (hV_sand : (63 / 64 : ℝ) * W x ≤ V_next x ∧ V_next x ≤ (65 / 64 : ℝ) * W x)
    (hramp1 : rampConst = 1) :
    annulusStepGlue k U_prev V_next x = U_prev x := by
  dsimp only [annulusStepGlue]
  have hWx_nn : 0 ≤ W x := hW_nn x
  let M_k : ℝ := (2 : ℝ) ^ (k + 12)
  have hMk_pos : 0 < M_k := by positivity
  have hMk_pow_neg : 1 ≤ M_k * (1 / 2 : ℝ) ^ k := by
    have heq : M_k * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ 12 := by
      calc M_k * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ 12 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by
            dsimp only [M_k]; rw [pow_add]; ring
        _ = (2 : ℝ) ^ 12 := by
            rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
    rw [heq]; norm_num
  have hpow_neg_rel : (1 / 2 : ℝ) ^ (k - 19) = 524288 * (1 / 2 : ℝ) ^ k := by
    have hsub : k = (k - 19) + 19 := by omega
    conv_rhs => rw [hsub, pow_add]
    ring
  have hpow_pos_rel : (2 : ℝ) ^ k = 524288 * (2 : ℝ) ^ (k - 19) := by
    have hsub : k = (k - 19) + 19 := by omega
    conv_lhs => rw [hsub, pow_add]
    ring
  let B_in := annulusStepBIn k V_next; let V_in := annulusStepVIn k V_next
  let V_out := annulusStepVOut k V_next
  let U_cap := annulusStepUCap k U_prev V_next; let U_mid := annulusStepUMid k U_prev V_next
  have hW_ge : 524288 * (1 / 2 : ℝ) ^ k ≤ W x := hpow_neg_rel ▸ hx.1
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have h2k_split : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hsub : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ]
    ring
  have h2k_W : 524288 ≤ (2 : ℝ) ^ k * W x := by
    calc (524288 : ℝ) = (2 : ℝ) ^ k * (524288 * (1 / 2 : ℝ) ^ k) := by
          calc (524288 : ℝ) = 524288 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by
                rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
            _ = (2 : ℝ) ^ k * (524288 * (1 / 2 : ℝ) ^ k) := by ring
      _ ≤ (2 : ℝ) ^ k * W x := mul_le_mul_of_nonneg_left hW_ge (by positivity)
  have hsq_lb : ((63 / 64 : ℝ) * W x) ^ 2 ≤ (V_next x) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith [hV_sand.1])]
      exact hV_sand.1)
  have hquad_gap : 7000 * W x ≤
      (2 : ℝ) ^ k * (V_next x) ^ 2 - (2 : ℝ) ^ (k - 1) * ((65 / 64 : ℝ) * W x) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsq_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    have h2 : 0 ≤ (2 : ℝ) ^ k * W x := by positivity
    nlinarith
  have hBin_ge : U_prev x + 6000 * W x - (1 / 2 : ℝ) ^ k ≤ B_in x := by
    dsimp only [B_in, annulusStepBIn]
    linarith [hV_sand.1, hUk_ub]
  have hUcap_eq : U_cap x = U_prev x := by
    dsimp only [U_cap, annulusStepUCap]
    have hdiff1 : 1 ≤ M_k * B_in x - M_k * U_prev x := by
      have hgap : (1 / 2 : ℝ) ^ k ≤ B_in x - U_prev x := by linarith
      have hmul := mul_le_mul_of_nonneg_left hgap hMk_pos.le
      have heq : M_k * (B_in x - U_prev x) = M_k * B_in x - M_k * U_prev x := by ring
      linarith
    rw [smoothMin_eq_left hdiff1, hramp1, sub_self, sub_zero]
    field_simp [hMk_pos.ne']
  have hVin_le : V_in x ≤ (1 / 128 : ℝ) * (65 / 64 : ℝ) * W x + 2040 * (1 / 2 : ℝ) ^ k := by
    dsimp only [V_in, annulusStepVIn]; linarith [hV_sand.2]
  have hUmid_eq : U_mid x = U_prev x := by
    dsimp only [U_mid, annulusStepUMid]
    have hdiff2 : M_k * V_in x - M_k * U_cap x ≤ -1 := by
      rw [hUcap_eq]
      have hW_scaled : 4032 * (1 / 2 : ℝ) ^ k ≤ (63 / 8192 : ℝ) * W x := by linarith
      have hgap : V_in x - U_prev x ≤ -(1 / 2 : ℝ) ^ k := by linarith [hUk_lb]
      have hmul := mul_le_mul_of_nonneg_left hgap hMk_pos.le
      have heq1 : M_k * (V_in x - U_prev x) = M_k * V_in x - M_k * U_prev x := by ring
      have heq2 : M_k * (-(1 / 2 : ℝ) ^ k) = -(M_k * (1 / 2 : ℝ) ^ k) := by ring
      linarith
    rw [smoothMax_eq_left hdiff2]
    change (1 / M_k) * (M_k * U_cap x) = U_prev x
    rw [hUcap_eq]
    field_simp [hMk_pos.ne']
  have hVout_neg : V_out x < 0 := by
    have h8_split : (8 : ℝ) ^ (k + 7) = 8 * (8 : ℝ) ^ (k + 6) := by ring
    have h8_pos : (0 : ℝ) < (8 : ℝ) ^ (k + 6) := by positivity
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 19) := by positivity
    have hx2 := hx.2
    have hub_s := hV_sand.2
    have hprod : (8 : ℝ) ^ (k + 6) * V_next x ≤
        (8 : ℝ) ^ (k + 6) * ((65 / 64 : ℝ) * (2 : ℝ) ^ (k - 19)) := by
      nlinarith
    dsimp only [V_out, annulusStepVOut]
    nlinarith
  have hdiff3 : M_k * V_out x - M_k * U_mid x ≤ -1 := by
    rw [hUmid_eq]
    have hMv_neg : M_k * V_out x < 0 := mul_neg_of_pos_of_neg hMk_pos hVout_neg
    have hMu_ge : (1 / 64 : ℝ) * 524288 * (M_k * (1 / 2 : ℝ) ^ k) ≤ M_k * U_prev x := by
      calc (1 / 64 : ℝ) * 524288 * (M_k * (1 / 2 : ℝ) ^ k) =
            M_k * ((1 / 64 : ℝ) * (524288 * (1 / 2 : ℝ) ^ k)) := by ring
        _ ≤ M_k * U_prev x := mul_le_mul_of_nonneg_left (by linarith) hMk_pos.le
    linarith
  rw [smoothMax_eq_left hdiff3]
  change (1 / M_k) * (M_k * U_mid x) = U_prev x
  rw [hUmid_eq]
  field_simp [hMk_pos.ne']

private lemma annulusStepGlue_grad_neg
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {W U_prev V_next : EuclideanSpace ℝ (Fin n) → ℝ}
    {k : ℕ} (hk : 10 ≤ k)
    (hU_cd : ContDiff ℝ ∞ U_prev) (hV_cd : ContDiff ℝ ∞ V_next)
    (hU_grad : ∀ x, (1 / 2 : ℝ) ^ k ≤ W x ∧ W x ≤ (2 : ℝ) ^ k →
      ⟪gradient U_prev x, g x⟫_ℝ < 0)
    (hV_grad : ∀ x, (1 / 2 : ℝ) ^ (k + 2) ≤ W x ∧ W x ≤ (2 : ℝ) ^ (k + 2) →
      ⟪gradient V_next x, g x⟫_ℝ < 0)
    (hV_sand : ∀ x, (1 / 2 : ℝ) ^ (k + 2) ≤ W x ∧ W x ≤ (2 : ℝ) ^ (k + 2) →
      (63 / 64 : ℝ) * W x ≤ V_next x ∧ V_next x ≤ (65 / 64 : ℝ) * W x) :
    ∀ x, (1 / 2 : ℝ) ^ (k + 1) ≤ W x ∧ W x ≤ (2 : ℝ) ^ (k + 1) →
      ⟪gradient (annulusStepGlue k U_prev V_next) x, g x⟫_ℝ < 0 := by
  intro x hx
  let core_k : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | (1 / 2 : ℝ) ^ k ≤ W y ∧ W y ≤ (2 : ℝ) ^ k}
  let ann_next : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | (1 / 2 : ℝ) ^ (k + 2) ≤ W y ∧ W y ≤ (2 : ℝ) ^ (k + 2)}
  have hx_ann : x ∈ ann_next :=
    ⟨le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hx.1,
      hx.2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  dsimp only [annulusStepGlue]
  let M_k : ℝ := (2 : ℝ) ^ (k + 12); have hMk_pos : 0 < M_k := by positivity
  let B_in := annulusStepBIn k V_next; let V_in := annulusStepVIn k V_next
  let V_out := annulusStepVOut k V_next
  let U_cap := annulusStepUCap k U_prev V_next; let U_mid := annulusStepUMid k U_prev V_next
  have hBin_cd : ContDiff ℝ ∞ B_in :=
    (contDiff_const.mul hV_cd).add (contDiff_const.mul (hV_cd.pow 2))
  have hVin_cd : ContDiff ℝ ∞ V_in := (contDiff_const.mul hV_cd).add contDiff_const
  have hVout_cd : ContDiff ℝ ∞ V_out := (contDiff_const.mul hV_cd).sub contDiff_const
  have hUcap_cd : ContDiff ℝ ∞ U_cap :=
    contDiff_const.mul (smoothMin_contDiff
      (contDiff_const.mul hU_cd) (contDiff_const.mul hBin_cd))
  have hUmid_cd : ContDiff ℝ ∞ U_mid :=
    contDiff_const.mul (smoothMax_contDiff
      (contDiff_const.mul hUcap_cd) (contDiff_const.mul hVin_cd))
  have hBin_grad : ∀ y ∈ ann_next, ⟪gradient B_in y, g y⟫_ℝ < 0 := by
    intro y hy
    have hV_diff := (hV_cd.differentiable (by simp) y).hasFDerivAt
    have hd : HasFDerivAt B_in
        ((2000 + (2 : ℝ) ^ k * (2 * V_next y)) • fderiv ℝ V_next y) y := by
      refine ((hV_diff.const_mul (2000 : ℝ)).add
        ((hV_diff.pow 2).const_mul ((2 : ℝ) ^ k))).congr_fderiv ?_
      ext v
      simp [smul_eq_mul]
      ring
    have hV_pos : 0 < V_next y := by
      have h1 := (hV_sand y hy).1
      have h2 := hy.1
      have h3 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
      linarith
    have hcoeff_pos : 0 < 2000 + (2 : ℝ) ^ k * (2 * V_next y) := by positivity
    rw [inner_gradient_left, hd.fderiv]
    simp only [smul_apply, smul_eq_mul]
    have hg := hV_grad y hy
    rw [inner_gradient_left] at hg
    exact mul_neg_of_pos_of_neg hcoeff_pos hg
  have hVin_grad : ∀ y ∈ ann_next, ⟪gradient V_in y, g y⟫_ℝ < 0 := by
    intro y hy
    have hd : HasFDerivAt V_in ((1 / 128 : ℝ) • fderiv ℝ V_next y) y :=
      ((hV_cd.differentiable (by simp) y).hasFDerivAt.const_smul (1 / 128 : ℝ)).add_const _
    rw [inner_gradient_left, hd.fderiv]
    simp only [smul_apply, smul_eq_mul]
    have hg := hV_grad y hy
    rw [inner_gradient_left] at hg
    nlinarith
  have hVout_grad : ∀ y ∈ ann_next, ⟪gradient V_out y, g y⟫_ℝ < 0 := by
    intro y hy
    have hd : HasFDerivAt V_out (((8 : ℝ) ^ (k + 7)) • fderiv ℝ V_next y) y :=
      ((hV_cd.differentiable (by simp) y).hasFDerivAt.const_smul ((8 : ℝ) ^ (k + 7))).sub_const _
    rw [inner_gradient_left, hd.fderiv]
    simp only [smul_apply, smul_eq_mul]
    have hg := hV_grad y hy
    rw [inner_gradient_left] at hg
    exact mul_neg_of_pos_of_neg (by positivity) hg
  have hscale_grad : ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)),
      DifferentiableAt ℝ F y → ⟪gradient F y, g y⟫_ℝ < 0 →
      ⟪gradient (fun z ↦ M_k * F z) y, g y⟫_ℝ < 0 := by
    intro F y hF hgF
    have hd : HasFDerivAt (fun z ↦ M_k * F z) (M_k • fderiv ℝ F y) y :=
      hF.hasFDerivAt.const_smul M_k
    rw [inner_gradient_left] at hgF ⊢
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hMk_pos hgF
  have hinv_grad : ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)),
      DifferentiableAt ℝ F y → ⟪gradient F y, g y⟫_ℝ < 0 →
      ⟪gradient (fun z ↦ (1 / M_k) * F z) y, g y⟫_ℝ < 0 := by
    intro F y hF hgF
    have hd : HasFDerivAt (fun z ↦ (1 / M_k) * F z) ((1 / M_k) • fderiv ℝ F y) y :=
      hF.hasFDerivAt.const_smul (1 / M_k)
    rw [inner_gradient_left] at hgF ⊢
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr hMk_pos) hgF
  have hMk_pow_neg : 1 ≤ M_k * (1 / 2 : ℝ) ^ k := by
    have heq : M_k * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ 12 := by
      calc M_k * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ 12 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by
            dsimp only [M_k]; rw [pow_add]; ring
        _ = (2 : ℝ) ^ 12 := by
            rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
    rw [heq]; norm_num
  by_cases hx_core : x ∈ core_k
  · have hU_g := hU_grad x hx_core
    have hUcap_g : ⟪gradient U_cap x, g x⟫_ℝ < 0 := by
      refine hinv_grad _ x
        ((smoothMin_contDiff (contDiff_const.mul hU_cd)
          (contDiff_const.mul hBin_cd)).differentiable (by simp) x) ?_
      exact inner_gradient_smoothMin_neg
        ((contDiff_const.mul hU_cd).differentiable (by simp) x)
        ((contDiff_const.mul hBin_cd).differentiable (by simp) x)
        (hscale_grad _ x (hU_cd.differentiable (by simp) x) hU_g)
        (hscale_grad _ x (hBin_cd.differentiable (by simp) x) (hBin_grad x hx_ann))
    have hUmid_g : ⟪gradient U_mid x, g x⟫_ℝ < 0 := by
      refine hinv_grad _ x
        ((smoothMax_contDiff (contDiff_const.mul hUcap_cd)
          (contDiff_const.mul hVin_cd)).differentiable (by simp) x) ?_
      exact inner_gradient_smoothMax_neg
        ((contDiff_const.mul hUcap_cd).differentiable (by simp) x)
        ((contDiff_const.mul hVin_cd).differentiable (by simp) x)
        (hscale_grad _ x (hUcap_cd.differentiable (by simp) x) hUcap_g)
        (hscale_grad _ x (hVin_cd.differentiable (by simp) x) (hVin_grad x hx_ann))
    refine hinv_grad _ x
      ((smoothMax_contDiff (contDiff_const.mul hUmid_cd)
        (contDiff_const.mul hVout_cd)).differentiable (by simp) x) ?_
    exact inner_gradient_smoothMax_neg
      ((contDiff_const.mul hUmid_cd).differentiable (by simp) x)
      ((contDiff_const.mul hVout_cd).differentiable (by simp) x)
      (hscale_grad _ x (hUmid_cd.differentiable (by simp) x) hUmid_g)
      (hscale_grad _ x (hVout_cd.differentiable (by simp) x) (hVout_grad x hx_ann))
  · obtain ⟨hlb, hub⟩ := hV_sand x hx_ann
    have hWx_nn : 0 ≤ W x :=
      le_trans (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1)) hx.1
    rcases lt_or_ge (W x) ((1 / 2 : ℝ) ^ k) with hlow | hhigh
    · have hUcap_ub : U_cap x ≤ 2035 * (1 / 2 : ℝ) ^ k := by
        have h1 := smoothMin_le_right (fun y ↦ M_k * U_prev y) (fun y ↦ M_k * B_in y) x
        have hV_nn : 0 ≤ V_next x := by linarith
        have hV_le : V_next x ≤ (65 / 64 : ℝ) * (1 / 2 : ℝ) ^ k := by linarith
        have hsq : (V_next x) ^ 2 ≤ ((65 / 64 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hV_nn, abs_of_nonneg (by positivity)]; exact hV_le)
        have hquad : (2 : ℝ) ^ k * (V_next x) ^ 2 ≤ 2 * (1 / 2 : ℝ) ^ k := by
          calc (2 : ℝ) ^ k * (V_next x) ^ 2
              ≤ (2 : ℝ) ^ k * ((65 / 64 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = (65 / 64 : ℝ) ^ 2 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k := by ring
            _ = (65 / 64 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k := by
                rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
            _ ≤ 2 * (1 / 2 : ℝ) ^ k := by
                have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
                nlinarith
        have h2 : B_in x ≤ 2035 * (1 / 2 : ℝ) ^ k := by
          dsimp only [B_in, annulusStepBIn]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          linarith
        dsimp only [U_cap, annulusStepUCap]
        refine one_div_mul_le_of_le_mul hMk_pos ?_
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hMk_pos.le)
      have hgap1 : M_k * U_cap x - M_k * V_in x < -1 := by
        have hVin_lb : 2040 * (1 / 2 : ℝ) ^ k ≤ V_in x := by
          dsimp only [V_in, annulusStepVIn]; linarith
        have hdiff : U_cap x - V_in x ≤ -5 * (1 / 2 : ℝ) ^ k := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff hMk_pos.le
        have hmul_eq : M_k * (-5 * (1 / 2 : ℝ) ^ k) = -5 * (M_k * (1 / 2 : ℝ) ^ k) := by ring
        linarith
      have hUmid_x : U_mid x = V_in x + (rampConst - 1) / M_k := by
        dsimp only [U_mid, annulusStepUMid]
        change (1 / M_k) * smoothMax (fun z ↦ M_k * U_cap z) (fun z ↦ M_k * V_in z) x =
          V_in x + (rampConst - 1) / M_k
        rw [smoothMax_eq_right (by linarith)]
        field_simp [hMk_pos.ne']
      have hVout_ub : V_out x < 0 := by
        have h1 : (8 : ℝ) ^ (k + 7) = 8 * (8 : ℝ) ^ (k + 6) := by ring
        have hhalf_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2k_ge : (1024 : ℝ) ≤ (2 : ℝ) ^ k :=
          le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hk)
        have h8 : (0 : ℝ) < (8 : ℝ) ^ (k + 6) := by positivity
        have hVs_le : V_next x ≤ (65 / 64 : ℝ) * (1 / 2 : ℝ) ^ k := by linarith
        have hprod : (8 : ℝ) ^ (k + 6) * V_next x ≤ (8 : ℝ) ^ (k + 6) * (65 / 64 : ℝ) := by
          nlinarith
        dsimp only [V_out, annulusStepVOut]
        nlinarith
      have hgap2 : M_k * V_out x - M_k * U_mid x < -1 := by
        rw [hUmid_x]
        have hcr1 : -1 ≤ rampConst - 1 := by linarith [rampConst_nonneg]
        have hVin_lb : 2040 * (1 / 2 : ℝ) ^ k ≤ V_in x := by
          dsimp only [V_in, annulusStepVIn]; linarith
        have heq : M_k * (V_in x + (rampConst - 1) / M_k) = M_k * V_in x + (rampConst - 1) := by
          field_simp [hMk_pos.ne']
        rw [heq]
        have hMv_neg : M_k * V_out x < 0 := mul_neg_of_pos_of_neg hMk_pos hVout_ub
        have hMVin : 2040 * (M_k * (1 / 2 : ℝ) ^ k) ≤ M_k * V_in x := by
          calc 2040 * (M_k * (1 / 2 : ℝ) ^ k) = M_k * (2040 * (1 / 2 : ℝ) ^ k) := by ring
            _ ≤ M_k * V_in x := mul_le_mul_of_nonneg_left hVin_lb hMk_pos.le
        linarith
      let O : Set (EuclideanSpace ℝ (Fin n)) :=
        {y | M_k * U_cap y - M_k * V_in y < -1 ∧ M_k * V_out y - M_k * U_mid y < -1}
      have hO_open : IsOpen O :=
        (isOpen_lt ((continuous_const.mul hUcap_cd.continuous).sub
          (continuous_const.mul hVin_cd.continuous)) continuous_const).inter
        (isOpen_lt ((continuous_const.mul hVout_cd.continuous).sub
          (continuous_const.mul hUmid_cd.continuous)) continuous_const)
      have hev_eq : (fun y ↦ (1 / M_k) * smoothMax (fun z ↦ M_k * U_mid z)
          (fun z ↦ M_k * V_out z) y) =ᶠ[𝓝 x] fun y ↦ V_in y + (rampConst - 1) / M_k := by
        filter_upwards [hO_open.mem_nhds ⟨hgap1, hgap2⟩] with y hy
        have hUmid_y : U_mid y = V_in y + (rampConst - 1) / M_k := by
          dsimp only [U_mid, annulusStepUMid]
          change (1 / M_k) * smoothMax (fun z ↦ M_k * U_cap z) (fun z ↦ M_k * V_in z) y =
            V_in y + (rampConst - 1) / M_k
          rw [smoothMax_eq_right (by linarith [hy.1])]
          field_simp [hMk_pos.ne']
        rw [smoothMax_eq_left hy.2.le, ← mul_assoc, one_div_mul_cancel hMk_pos.ne', one_mul]
        exact hUmid_y
      have hfd_eq : fderiv ℝ (fun y ↦ (1 / M_k) * smoothMax (fun z ↦ M_k * U_mid z)
          (fun z ↦ M_k * V_out z) y) x = fderiv ℝ (fun y ↦ V_in y + (rampConst - 1) / M_k) x :=
        hev_eq.fderiv_eq
      have hd_shift : fderiv ℝ (fun y ↦ V_in y + (rampConst - 1) / M_k) x = fderiv ℝ V_in x :=
        ((hVin_cd.differentiable (by simp) x).hasFDerivAt.add_const _).fderiv
      rw [inner_gradient_left, hfd_eq, hd_shift, ← inner_gradient_left]
      exact hVin_grad x hx_ann
    · have hhigh_gt : (2 : ℝ) ^ k < W x := by
        by_contra hle; exact hx_core ⟨hhigh, not_lt.mp hle⟩
      have hUcap_ub : U_cap x ≤ (8 : ℝ) ^ (k + 10) := by
        have h2 := smoothMin_le_right (fun y ↦ M_k * U_prev y) (fun y ↦ M_k * B_in y) x
        have hV_nn : 0 ≤ V_next x := by linarith
        have hV_le : V_next x ≤ (65 / 64 : ℝ) * (2 : ℝ) ^ (k + 2) := by
          have := hx_ann.2; linarith
        have h2pow : (2 : ℝ) ^ (k + 2) ≤ (8 : ℝ) ^ (k + 6) :=
          (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 8) (k + 2)).trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
        have hsq : (2 : ℝ) ^ k * (V_next x) ^ 2 ≤ (8 : ℝ) ^ (k + 6) := by
          have h1 : (V_next x) ^ 2 ≤ ((65 / 64 : ℝ) * (2 : ℝ) ^ (k + 2)) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hV_nn, abs_of_nonneg (by positivity)]; exact hV_le)
          have h2k_2 : (2 : ℝ) ^ k * ((2 : ℝ) ^ (k + 2)) ^ 2 = (2 : ℝ) ^ (3 * k + 4) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          have h3k_8 : (2 : ℝ) ^ (3 * k + 4) ≤ (8 : ℝ) ^ (k + 4) := by
            have h8_2 : (8 : ℝ) = 2 ^ 3 := by norm_num
            rw [h8_2, ← pow_mul]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have h8_step : (8 : ℝ) ^ (k + 6) = 64 * (8 : ℝ) ^ (k + 4) := by
            have hexp : k + 6 = (k + 4) + 2 := by omega
            rw [hexp, pow_add]; ring
          have h8_nn : (0 : ℝ) ≤ (8 : ℝ) ^ (k + 4) := by positivity
          calc (2 : ℝ) ^ k * (V_next x) ^ 2
              ≤ (2 : ℝ) ^ k * ((65 / 64 : ℝ) * (2 : ℝ) ^ (k + 2)) ^ 2 :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (65 / 64 : ℝ) ^ 2 * ((2 : ℝ) ^ k * ((2 : ℝ) ^ (k + 2)) ^ 2) := by ring
            _ ≤ 2 * (8 : ℝ) ^ (k + 4) := by nlinarith
            _ ≤ (8 : ℝ) ^ (k + 6) := by linarith
        have h8_step2 : (8 : ℝ) ^ (k + 10) = 4096 * (8 : ℝ) ^ (k + 6) := by
          have hexp : k + 10 = (k + 6) + 4 := by omega
          rw [hexp, pow_add]; ring
        have h2000_le : 2000 * V_next x ≤ 2500 * (8 : ℝ) ^ (k + 6) := by
          have h8_nn : (0 : ℝ) ≤ (8 : ℝ) ^ (k + 6) := by positivity
          nlinarith
        have hBin_le : B_in x ≤ (8 : ℝ) ^ (k + 10) := by
          dsimp only [B_in, annulusStepBIn]; linarith
        dsimp only [U_cap, annulusStepUCap]
        refine one_div_mul_le_of_le_mul hMk_pos ?_
        exact h2.trans (mul_le_mul_of_nonneg_left hBin_le hMk_pos.le)
      have hVin_ub : V_in x ≤ (8 : ℝ) ^ (k + 10) := by
        have h1 : V_next x ≤ (65 / 64 : ℝ) * (2 : ℝ) ^ (k + 2) := by
          have := hx_ann.2; linarith
        have h2 : (2 : ℝ) ^ (k + 2) ≤ (8 : ℝ) ^ (k + 10) :=
          (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 8) (k + 2)).trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
        have h3 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h8 : (5000 : ℝ) ≤ (8 : ℝ) ^ (k + 10) :=
          le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 20 ≤ k + 10))
        dsimp only [V_in, annulusStepVIn]
        nlinarith
      have hUmid_ub : U_mid x ≤ (8 : ℝ) ^ (k + 10) + 2 := by
        have h1 := smoothMax_le_max_add_two (fun y ↦ M_k * U_cap y) (fun y ↦ M_k * V_in y) x
        have hmax_le : max (M_k * U_cap x) (M_k * V_in x) ≤ M_k * (8 : ℝ) ^ (k + 10) :=
          max_le (mul_le_mul_of_nonneg_left hUcap_ub hMk_pos.le)
            (mul_le_mul_of_nonneg_left hVin_ub hMk_pos.le)
        have hMk1 : (1 : ℝ) ≤ M_k := by dsimp only [M_k]; exact one_le_pow₀ (by norm_num)
        have hMk2 : M_k * ((8 : ℝ) ^ (k + 10) + 2) = M_k * (8 : ℝ) ^ (k + 10) + 2 * M_k := by ring
        dsimp only [U_mid, annulusStepUMid]
        refine one_div_mul_le_of_le_mul hMk_pos ?_
        exact h1.trans (by linarith [hmax_le, hMk2])
      have hVout_lb : (8 : ℝ) ^ (k + 10) + 4 ≤ V_out x := by
        have h8_step : (8 : ℝ) ^ (k + 10) = 4096 * (8 : ℝ) ^ (k + 6) := by
          have hexp : k + 10 = (k + 6) + 4 := by omega
          rw [hexp, pow_add]; ring
        have h2k_ge : (1024 : ℝ) ≤ (2 : ℝ) ^ k :=
          le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hk)
        have h8_pos : (0 : ℝ) < (8 : ℝ) ^ (k + 6) := by positivity
        have h8_6_ge : (4 : ℝ) ≤ (8 : ℝ) ^ (k + 6) :=
          le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 16 ≤ k + 6))
        have hVs_gt : (63 / 64 : ℝ) * (2 : ℝ) ^ k < V_next x := by linarith
        have h1 : (8 : ℝ) ^ (k + 7) = 8 * (8 : ℝ) ^ (k + 6) := by ring
        have hprod : 8 * ((8 : ℝ) ^ (k + 6) * ((63 / 64 : ℝ) * (2 : ℝ) ^ k)) ≤
            (8 : ℝ) ^ (k + 7) * V_next x := by
          rw [h1]
          have hmul := mul_le_mul_of_nonneg_left hVs_gt.le h8_pos.le
          linarith
        have hsub : 1024 * (8 : ℝ) ^ (k + 6) ≤ (8 : ℝ) ^ (k + 6) * (2 : ℝ) ^ k := by
          nlinarith
        dsimp only [V_out, annulusStepVOut]
        nlinarith
      let O : Set (EuclideanSpace ℝ (Fin n)) := {y | 1 < M_k * V_out y - M_k * U_mid y}
      have hO_open : IsOpen O :=
        isOpen_lt continuous_const ((continuous_const.mul hVout_cd.continuous).sub
          (continuous_const.mul hUmid_cd.continuous))
      have hdiff_ge : 2 ≤ V_out x - U_mid x := by linarith
      have hgap_strict : 1 < M_k * V_out x - M_k * U_mid x := by
        have hMk1 : (1 : ℝ) ≤ M_k := by dsimp only [M_k]; exact one_le_pow₀ (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left hdiff_ge hMk_pos.le
        have hmul_eq : M_k * (V_out x - U_mid x) = M_k * V_out x - M_k * U_mid x := by ring
        linarith
      have hev_eq : (fun y ↦ (1 / M_k) * smoothMax (fun z ↦ M_k * U_mid z)
          (fun z ↦ M_k * V_out z) y) =ᶠ[𝓝 x] fun y ↦ V_out y + (rampConst - 1) / M_k := by
        filter_upwards [hO_open.mem_nhds hgap_strict] with y hy
        rw [smoothMax_eq_right hy.le]
        field_simp [hMk_pos.ne']
      have hfd_eq : fderiv ℝ (fun y ↦ (1 / M_k) * smoothMax (fun z ↦ M_k * U_mid z)
          (fun z ↦ M_k * V_out z) y) x = fderiv ℝ (fun y ↦ V_out y + (rampConst - 1) / M_k) x :=
        hev_eq.fderiv_eq
      have hd_shift : fderiv ℝ (fun y ↦ V_out y + (rampConst - 1) / M_k) x = fderiv ℝ V_out x :=
        ((hVout_cd.differentiable (by simp) x).hasFDerivAt.add_const _).fderiv
      rw [inner_gradient_left, hfd_eq, hd_shift, ← inner_gradient_left]
      exact hVout_grad x hx_ann

private lemma annulusStepGlue_sandwich
    {W U_prev V_next : EuclideanSpace ℝ (Fin n) → ℝ}
    {k : ℕ} (hk : 10 ≤ k) (hramp : rampConst = 1)
    (hU_sand : ∀ x, (1 / 2 : ℝ) ^ k ≤ W x ∧ W x ≤ (2 : ℝ) ^ k →
      (1 / 64 : ℝ) * W x ≤ U_prev x ∧ (W x ≤ 1 → U_prev x ≤ (2 : ℝ) ^ 31 * W x))
    (hU_stab : ∀ x, 30 ≤ k → (1 / 2 : ℝ) ^ (k - 19) ≤ W x → W x ≤ (2 : ℝ) ^ (k - 19) →
      annulusStepGlue k U_prev V_next x = U_prev x)
    (hV_sand : ∀ x, (1 / 2 : ℝ) ^ (k + 2) ≤ W x ∧ W x ≤ (2 : ℝ) ^ (k + 2) →
      (63 / 64 : ℝ) * W x ≤ V_next x ∧ V_next x ≤ (65 / 64 : ℝ) * W x) :
    ∀ x, (1 / 2 : ℝ) ^ (k + 1) ≤ W x ∧ W x ≤ (2 : ℝ) ^ (k + 1) →
      (1 / 64 : ℝ) * W x ≤ annulusStepGlue k U_prev V_next x ∧
      (W x ≤ 1 → annulusStepGlue k U_prev V_next x ≤ (2 : ℝ) ^ 31 * W x) := by
  intro x hx
  have hx_ann : (1 / 2 : ℝ) ^ (k + 2) ≤ W x ∧ W x ≤ (2 : ℝ) ^ (k + 2) :=
    ⟨le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hx.1,
      hx.2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  obtain ⟨hlb_s, hub_s⟩ := hV_sand x hx_ann
  have hWx_nn : 0 ≤ W x := le_trans (by positivity) hx.1
  dsimp only [annulusStepGlue]
  let M_k : ℝ := (2 : ℝ) ^ (k + 12)
  have hMk_pos : 0 < M_k := by positivity
  let B_in := annulusStepBIn k V_next; let V_in := annulusStepVIn k V_next
  let V_out := annulusStepVOut k V_next
  let U_cap := annulusStepUCap k U_prev V_next; let U_mid := annulusStepUMid k U_prev V_next
  have hMk_pow_2 : 2 ≤ M_k * (1 / 2 : ℝ) ^ k := by
    calc (2 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
      _ = M_k * (1 / 2 : ℝ) ^ k := by
          calc (2 : ℝ) ^ 12 = (2 : ℝ) ^ 12 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by
                rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
            _ = M_k * (1 / 2 : ℝ) ^ k := by dsimp only [M_k]; rw [pow_add]; ring
  have hMk_pow_neg : 1 ≤ M_k * (1 / 2 : ℝ) ^ k := by linarith
  have hglued_ge_Umid : U_mid x ≤ (1 / M_k) * smoothMax (fun y ↦ M_k * U_mid y)
      (fun y ↦ M_k * V_out y) x :=
    le_one_div_mul_of_mul_le hMk_pos
      (left_le_smoothMax (fun y ↦ M_k * U_mid y) (fun y ↦ M_k * V_out y) x)
  have hUmid_ge_Ucap : U_cap x ≤ U_mid x := by
    dsimp only [U_mid, annulusStepUMid]
    exact le_one_div_mul_of_mul_le hMk_pos
      (left_le_smoothMax (fun y ↦ M_k * U_cap y) (fun y ↦ M_k * V_in y) x)
  refine ⟨?_, fun hW1 ↦ ?_⟩
  · by_cases hx_core : (1 / 2 : ℝ) ^ k ≤ W x ∧ W x ≤ (2 : ℝ) ^ k
    · obtain ⟨hUk_lb, _⟩ := hU_sand x hx_core
      have hUcap_lb : (1 / 64 : ℝ) * W x ≤ U_cap x := by
        have hquad_nn : 0 ≤ (2 : ℝ) ^ k * (V_next x) ^ 2 := by positivity
        have hBin_lb : 1968 * W x ≤ B_in x := by dsimp only [B_in, annulusStepBIn]; linarith
        rcases le_or_gt (U_prev x) (1000 * W x) with hU_le | hU_gt
        · have hdiff : 1 ≤ M_k * B_in x - M_k * U_prev x := by
            have hsub : 968 * W x ≤ B_in x - U_prev x := by linarith
            have hmul := mul_le_mul_of_nonneg_left hsub hMk_pos.le
            have heq : M_k * (968 * W x) = 968 * (M_k * W x) := by ring
            have hMW : M_k * (1 / 2 : ℝ) ^ k ≤ M_k * W x :=
              mul_le_mul_of_nonneg_left hx_core.1 hMk_pos.le
            linarith
          dsimp only [U_cap, annulusStepUCap]
          rw [smoothMin_eq_left hdiff, hramp, sub_self, sub_zero]
          have heq : (1 / M_k) * (M_k * U_prev x) = U_prev x := by field_simp [hMk_pos.ne']
          linarith
        · have h1 := min_sub_two_le_smoothMin (fun z ↦ M_k * U_prev z) (fun z ↦ M_k * B_in z) x
          have h2_le : 2 / M_k ≤ W x := by
            have h2M : 2 / M_k ≤ (1 / 2 : ℝ) ^ k := by
              rw [div_le_iff₀ hMk_pos]
              have heq : (1 / 2 : ℝ) ^ k * M_k = M_k * (1 / 2 : ℝ) ^ k := mul_comm _ _
              linarith
            linarith [hx_core.1]
          have h2MW : 2 ≤ M_k * W x := by
            have := (div_le_iff₀ hMk_pos).mp h2_le
            linarith
          have hMW_nn : 0 ≤ M_k * W x := mul_nonneg hMk_pos.le hWx_nn
          dsimp only [U_cap, annulusStepUCap]
          refine le_one_div_mul_of_mul_le hMk_pos ?_
          have hmin_ge : M_k * (1000 * W x) ≤ min (M_k * U_prev x) (M_k * B_in x) :=
            le_min (mul_le_mul_of_nonneg_left hU_gt.le hMk_pos.le)
              (mul_le_mul_of_nonneg_left (by linarith) hMk_pos.le)
          have heq : M_k * ((1 / 64 : ℝ) * W x) = (1 / 64 : ℝ) * (M_k * W x) := by ring
          have heq2 : M_k * (1000 * W x) = 1000 * (M_k * W x) := by ring
          linarith
      linarith
    · rcases lt_or_ge (W x) ((1 / 2 : ℝ) ^ k) with hlow | hhigh
      · have hUmid_ge_Vin : V_in x - 2 / M_k ≤ U_mid x := by
          dsimp only [U_mid, annulusStepUMid]
          refine le_one_div_mul_of_mul_le hMk_pos ?_
          have h2 := right_sub_two_le_smoothMax (fun z ↦ M_k * U_cap z) (fun z ↦ M_k * V_in z) x
          have heq : M_k * (V_in x - 2 / M_k) = M_k * V_in x - 2 := by field_simp [hMk_pos.ne']
          linarith
        have hVin_lb : 2040 * (1 / 2 : ℝ) ^ k ≤ V_in x := by
          dsimp only [V_in, annulusStepVIn]; linarith
        have h2M : 2 / M_k ≤ (1 / 2 : ℝ) ^ k := by
          rw [div_le_iff₀ hMk_pos]
          have heq : (1 / 2 : ℝ) ^ k * M_k = M_k * (1 / 2 : ℝ) ^ k := mul_comm _ _
          linarith
        linarith
      · have hgt2k : (2 : ℝ) ^ k < W x := by
          by_contra hle; exact hx_core ⟨hhigh, not_lt.mp hle⟩
        have hVout_ge : V_out x - 2 / M_k ≤
            (1 / M_k) * smoothMax (fun y ↦ M_k * U_mid y) (fun y ↦ M_k * V_out y) x := by
          refine le_one_div_mul_of_mul_le hMk_pos ?_
          have h2 := right_sub_two_le_smoothMax (fun y ↦ M_k * U_mid y) (fun y ↦ M_k * V_out y) x
          have heq : M_k * (V_out x - 2 / M_k) = M_k * V_out x - 2 := by field_simp [hMk_pos.ne']
          linarith
        have h8 : (5000 : ℝ) ≤ (8 : ℝ) ^ (k + 6) :=
          le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 16 ≤ k + 6))
        have h1 : (8 : ℝ) ^ (k + 7) = 8 * (8 : ℝ) ^ (k + 6) := by ring
        have h2M : 2 / M_k ≤ 2 := by
          have hMk1 : (1 : ℝ) ≤ M_k := by dsimp only [M_k]; exact one_le_pow₀ (by norm_num)
          rw [div_le_iff₀ hMk_pos]; linarith
        have hVs_gt : (63 / 64 : ℝ) * (2 : ℝ) ^ k < V_next x := by linarith
        have hW_ub : W x ≤ 2 * (2 : ℝ) ^ k := by
          have := hx.2
          linarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
        have h8_pos : (0 : ℝ) < (8 : ℝ) ^ (k + 6) := by positivity
        have hprod : (8 : ℝ) ^ (k + 6) * ((63 / 64 : ℝ) * (2 : ℝ) ^ k) ≤
            (8 : ℝ) ^ (k + 6) * V_next x :=
          mul_le_mul_of_nonneg_left hVs_gt.le h8_pos.le
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h8_2k : (5000 : ℝ) * (2 : ℝ) ^ k ≤ (8 : ℝ) ^ (k + 6) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right h8 h2k_pos.le
        change (1 / 64 : ℝ) * W x ≤ (1 / M_k) * smoothMax (fun y ↦ M_k * U_mid y)
          (fun y ↦ M_k * V_out y) x
        dsimp only [V_out, annulusStepVOut] at hVout_ge ⊢
        nlinarith
  · by_cases hbig : 30 ≤ k ∧ (1 / 2 : ℝ) ^ (k - 19) ≤ W x
    · obtain ⟨hk30, hge19⟩ := hbig
      have hle19 : W x ≤ (2 : ℝ) ^ (k - 19) := hW1.trans (one_le_pow₀ (by norm_num))
      have hx_core : (1 / 2 : ℝ) ^ k ≤ W x ∧ W x ≤ (2 : ℝ) ^ k :=
        ⟨le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hge19,
          hle19.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
      have hstab := hU_stab x hk30 hge19 hle19
      calc (1 / M_k) * smoothMax (fun y ↦ M_k * U_mid y) (fun y ↦ M_k * V_out y) x
          = U_prev x := hstab
        _ ≤ (2 : ℝ) ^ 31 * W x := (hU_sand x hx_core).2 hW1
    · have h2k_W_le : (2 : ℝ) ^ k * W x ≤ (2 : ℝ) ^ 29 := by
        by_cases hk30 : 30 ≤ k
        · have hlt19 : W x < (1 / 2 : ℝ) ^ (k - 19) := by
            by_contra hge; exact hbig ⟨hk30, not_lt.mp hge⟩
          have hprod : (2 : ℝ) ^ k * W x ≤ 524288 := by
            have hsub : k = (k - 19) + 19 := by omega
            calc (2 : ℝ) ^ k * W x ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k - 19) :=
                  mul_le_mul_of_nonneg_left hlt19.le (by positivity)
              _ = (2 : ℝ) ^ ((k - 19) + 19) * (1 / 2 : ℝ) ^ (k - 19) := by congr 2
              _ = 524288 * ((2 : ℝ) ^ (k - 19) * (1 / 2 : ℝ) ^ (k - 19)) := by
                  rw [pow_add]; ring
              _ = 524288 := by
                  rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
          linarith [show (524288 : ℝ) ≤ (2 : ℝ) ^ 29 by norm_num]
        · have hk29 : k ≤ 29 := by omega
          calc (2 : ℝ) ^ k * W x ≤ (2 : ℝ) ^ 29 * 1 :=
                mul_le_mul (pow_le_pow_right₀ (by norm_num) hk29) hW1 hWx_nn (by positivity)
            _ = (2 : ℝ) ^ 29 := mul_one _
      have hVout_neg : V_out x < 0 := by
        have h1 : (8 : ℝ) ^ (k + 7) = 8 * (8 : ℝ) ^ (k + 6) := by ring
        have h2k : (1024 : ℝ) ≤ (2 : ℝ) ^ k :=
          le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hk)
        have h8 : (0 : ℝ) < (8 : ℝ) ^ (k + 6) := by positivity
        have hVs_le : V_next x ≤ (65 / 64 : ℝ) * (2 : ℝ) ^ (k + 2) := by linarith [hx_ann.2]
        have h2_le_4 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
        dsimp only [V_out, annulusStepVOut]
        nlinarith
      have h2M : 2 / M_k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        rw [div_le_iff₀ hMk_pos, mul_comm]
        have heq : M_k * (1 / 2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ 11 := by
          calc M_k * (1 / 2 : ℝ) ^ (k + 1) =
                (2 : ℝ) ^ 11 * ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) := by
                  dsimp only [M_k]
                  have hexp : k + 12 = (k + 1) + 11 := by omega
                  rw [hexp, pow_add]; ring
            _ = (2 : ℝ) ^ 11 := by
                  rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
        rw [heq]; norm_num
      have hhalf : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
      have hx1 : (1 / 2 : ℝ) ^ (k + 1) ≤ W x := hx.1
      have hV_nn : 0 ≤ V_next x := by linarith
      have hsq : (V_next x) ^ 2 ≤ ((65 / 64 : ℝ) * W x) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hV_nn, abs_of_nonneg (by positivity)]; exact hub_s)
      have hquad_le : (2 : ℝ) ^ k * (V_next x) ^ 2 ≤ (65 / 64 : ℝ) ^ 2 * (2 : ℝ) ^ 29 * W x := by
        calc (2 : ℝ) ^ k * (V_next x) ^ 2
            ≤ (2 : ℝ) ^ k * ((65 / 64 : ℝ) * W x) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (65 / 64 : ℝ) ^ 2 * ((2 : ℝ) ^ k * W x) * W x := by ring
          _ ≤ (65 / 64 : ℝ) ^ 2 * (2 : ℝ) ^ 29 * W x := by nlinarith
      have hUcap_le : U_cap x ≤ ((65 / 64 : ℝ) ^ 2 * (2 : ℝ) ^ 29 + 2035) * W x := by
        have h2 := smoothMin_le_right (fun z ↦ M_k * U_prev z) (fun z ↦ M_k * B_in z) x
        have hBin : B_in x ≤ ((65 / 64 : ℝ) ^ 2 * (2 : ℝ) ^ 29 + 2035) * W x := by
          dsimp only [B_in, annulusStepBIn]; linarith
        dsimp only [U_cap, annulusStepUCap]
        refine one_div_mul_le_of_le_mul hMk_pos ?_
        exact h2.trans (mul_le_mul_of_nonneg_left hBin hMk_pos.le)
      have hVin_le : V_in x ≤ 4085 * W x := by dsimp only [V_in, annulusStepVIn]; linarith
      let C_big : ℝ := (65 / 64 : ℝ) ^ 2 * (2 : ℝ) ^ 29 + 4085
      have hUmid_ub : U_mid x ≤ C_big * W x + 2 / M_k := by
        have h1 := smoothMax_le_max_add_two (fun z ↦ M_k * U_cap z) (fun z ↦ M_k * V_in z) x
        have hmax : max (M_k * U_cap x) (M_k * V_in x) ≤ M_k * (C_big * W x) :=
          max_le (mul_le_mul_of_nonneg_left (by dsimp only [C_big]; linarith) hMk_pos.le)
            (mul_le_mul_of_nonneg_left (by dsimp only [C_big]; nlinarith) hMk_pos.le)
        have heq : M_k * (C_big * W x + 2 / M_k) = M_k * (C_big * W x) + 2 := by
          field_simp [hMk_pos.ne']
        dsimp only [U_mid, annulusStepUMid]
        refine one_div_mul_le_of_le_mul hMk_pos ?_
        calc smoothMax (fun z ↦ M_k * U_cap z) (fun z ↦ M_k * V_in z) x
            ≤ max (M_k * U_cap x) (M_k * V_in x) + 2 := h1
          _ ≤ M_k * (C_big * W x) + 2 := by linarith
          _ = M_k * (C_big * W x + 2 / M_k) := heq.symm
      have hglued_le : (1 / M_k) * smoothMax (fun y ↦ M_k * U_mid y)
          (fun y ↦ M_k * V_out y) x ≤ U_mid x + 2 / M_k := by
        have h1 := smoothMax_le_max_add_two (fun y ↦ M_k * U_mid y) (fun y ↦ M_k * V_out y) x
        have hUmid_nn : 0 ≤ U_mid x := by
          dsimp only [U_mid, annulusStepUMid]
          refine le_one_div_mul_of_mul_le hMk_pos ?_
          have h2 := right_sub_two_le_smoothMax (fun z ↦ M_k * U_cap z) (fun z ↦ M_k * V_in z) x
          have hVin_lb : 2040 * (1 / 2 : ℝ) ^ k ≤ V_in x := by
            dsimp only [V_in, annulusStepVIn]; linarith
          have hprod : 2040 * (M_k * (1 / 2 : ℝ) ^ k) ≤ M_k * V_in x := by
            calc 2040 * (M_k * (1 / 2 : ℝ) ^ k) = M_k * (2040 * (1 / 2 : ℝ) ^ k) := by ring
              _ ≤ M_k * V_in x := mul_le_mul_of_nonneg_left hVin_lb hMk_pos.le
          linarith
        have hmax : max (M_k * U_mid x) (M_k * V_out x) ≤ M_k * U_mid x :=
          max_le le_rfl (by nlinarith [mul_neg_of_pos_of_neg hMk_pos hVout_neg])
        have heq : M_k * (U_mid x + 2 / M_k) = M_k * U_mid x + 2 := by field_simp [hMk_pos.ne']
        refine one_div_mul_le_of_le_mul hMk_pos ?_
        linarith
      have hCbig : C_big + 2 ≤ (2 : ℝ) ^ 31 := by dsimp only [C_big]; norm_num
      nlinarith

private lemma annulusStepGlue_upper_bound
    {W U_prev V_next : EuclideanSpace ℝ (Fin n) → ℝ}
    {k : ℕ} (hk : 10 ≤ k)
    (hV_sand : ∀ x, (1 / 2 : ℝ) ^ (k + 2) ≤ W x ∧ W x ≤ (2 : ℝ) ^ (k + 2) →
      (63 / 64 : ℝ) * W x ≤ V_next x ∧ V_next x ≤ (65 / 64 : ℝ) * W x) :
    ∀ x, (1 / 2 : ℝ) ^ (k + 2) ≤ W x ∧ W x ≤ (2 : ℝ) ^ (k + 2) →
      annulusStepGlue k U_prev V_next x ≤ (64 : ℝ) ^ (k + 7) := by
  intro x hx
  dsimp only [annulusStepGlue]
  let M_k : ℝ := (2 : ℝ) ^ (k + 12)
  have hMk_pos : 0 < M_k := by positivity
  let B_in := annulusStepBIn k V_next; let V_in := annulusStepVIn k V_next
  let V_out := annulusStepVOut k V_next
  let U_cap := annulusStepUCap k U_prev V_next; let U_mid := annulusStepUMid k U_prev V_next
  have hWx_nn : 0 ≤ W x := le_trans (by positivity) hx.1
  have hV_nn : 0 ≤ V_next x := by linarith [(hV_sand x hx).1]
  have hV_le : V_next x ≤ (65 / 64 : ℝ) * (2 : ℝ) ^ (k + 2) :=
    (hV_sand x hx).2.trans (mul_le_mul_of_nonneg_left hx.2 (by norm_num))
  have hUcap_ub : U_cap x ≤ (64 : ℝ) ^ (k + 6) := by
    have h2 := smoothMin_le_right (fun y ↦ M_k * U_prev y) (fun y ↦ M_k * B_in y) x
    have h2pow : (2 : ℝ) ^ (k + 2) ≤ (64 : ℝ) ^ (k + 4) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 64) (k + 2)).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have h64_step : (64 : ℝ) ^ (k + 5) = 64 * (64 : ℝ) ^ (k + 4) := by rw [pow_succ]; ring
    have h64_nn : (0 : ℝ) ≤ (64 : ℝ) ^ (k + 4) := by positivity
    have hsq : (2 : ℝ) ^ k * (V_next x) ^ 2 ≤ (64 : ℝ) ^ (k + 5) := by
      have h1 : (V_next x) ^ 2 ≤ ((65 / 64 : ℝ) * (2 : ℝ) ^ (k + 2)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hV_nn, abs_of_nonneg (by positivity)]; exact hV_le)
      have h2k_2 : (2 : ℝ) ^ k * ((2 : ℝ) ^ (k + 2)) ^ 2 = (2 : ℝ) ^ (3 * k + 4) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h3k_64 : (2 : ℝ) ^ (3 * k + 4) ≤ (64 : ℝ) ^ (k + 4) := by
        have h64_2 : (64 : ℝ) = 2 ^ 6 := by norm_num
        rw [h64_2, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ k * (V_next x) ^ 2
          ≤ (2 : ℝ) ^ k * ((65 / 64 : ℝ) * (2 : ℝ) ^ (k + 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (65 / 64 : ℝ) ^ 2 * ((2 : ℝ) ^ k * ((2 : ℝ) ^ (k + 2)) ^ 2) := by ring
        _ ≤ 2 * (64 : ℝ) ^ (k + 4) := by nlinarith
        _ ≤ (64 : ℝ) ^ (k + 5) := by linarith
    have h64_step2 : (64 : ℝ) ^ (k + 6) = 64 * (64 : ℝ) ^ (k + 5) := by rw [pow_succ]; ring
    have h2000_le : 2000 * V_next x ≤ 2500 * (64 : ℝ) ^ (k + 4) := by nlinarith
    have hBin_le : B_in x ≤ (64 : ℝ) ^ (k + 6) := by
      dsimp only [B_in, annulusStepBIn]; linarith
    dsimp only [U_cap, annulusStepUCap]
    refine one_div_mul_le_of_le_mul hMk_pos ?_
    exact h2.trans (mul_le_mul_of_nonneg_left hBin_le hMk_pos.le)
  have hVin_ub : V_in x ≤ (64 : ℝ) ^ (k + 6) := by
    have h2pow : (2 : ℝ) ^ (k + 2) ≤ (64 : ℝ) ^ (k + 6) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 64) (k + 2)).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have h3 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h64 : (5000 : ℝ) ≤ (64 : ℝ) ^ (k + 6) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 16 ≤ k + 6))
    dsimp only [V_in, annulusStepVIn]
    nlinarith
  have hUmid_ub : U_mid x ≤ (64 : ℝ) ^ (k + 6) + 2 := by
    have h1 := smoothMax_le_max_add_two (fun y ↦ M_k * U_cap y) (fun y ↦ M_k * V_in y) x
    have hmax : max (M_k * U_cap x) (M_k * V_in x) ≤ M_k * (64 : ℝ) ^ (k + 6) :=
      max_le (mul_le_mul_of_nonneg_left hUcap_ub hMk_pos.le)
        (mul_le_mul_of_nonneg_left hVin_ub hMk_pos.le)
    have hMk1 : (1 : ℝ) ≤ M_k := by dsimp only [M_k]; exact one_le_pow₀ (by norm_num)
    have heq : M_k * ((64 : ℝ) ^ (k + 6) + 2) = M_k * (64 : ℝ) ^ (k + 6) + 2 * M_k := by ring
    dsimp only [U_mid, annulusStepUMid]
    refine one_div_mul_le_of_le_mul hMk_pos ?_
    linarith
  have hVout_ub : V_out x ≤ (64 : ℝ) ^ (k + 7) - 4 := by
    have h8_split : (8 : ℝ) ^ (k + 7) = 8 * (8 : ℝ) ^ (k + 6) := by ring
    have h2_le_8 : (2 : ℝ) ^ (k + 2) ≤ (8 : ℝ) ^ (k + 6) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 8) (k + 2)).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have h64_sq : (64 : ℝ) ^ (k + 6) = (8 : ℝ) ^ (k + 6) * (8 : ℝ) ^ (k + 6) := by
      have h64_8 : (64 : ℝ) = 8 ^ 2 := by norm_num
      rw [h64_8, ← pow_mul]
      have hexp : 2 * (k + 6) = (k + 6) + (k + 6) := by omega
      rw [hexp, pow_add]
    have h64_step : (64 : ℝ) ^ (k + 7) = 64 * (64 : ℝ) ^ (k + 6) := by
      rw [pow_succ]; ring
    have h8_ge : (10 : ℝ) ≤ (8 : ℝ) ^ (k + 6) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 16 ≤ k + 6))
    have h8_pos : (0 : ℝ) < (8 : ℝ) ^ (k + 6) := by positivity
    have hprod_le : (8 : ℝ) ^ (k + 6) * V_next x ≤ (65 / 64 : ℝ) * (64 : ℝ) ^ (k + 6) := by
      nlinarith
    have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    dsimp only [V_out, annulusStepVOut]
    nlinarith
  have h1 := smoothMax_le_max_add_two (fun y ↦ M_k * U_mid y) (fun y ↦ M_k * V_out y) x
  refine one_div_mul_le_of_le_mul hMk_pos ?_
  have h64_le : (64 : ℝ) ^ (k + 6) + 2 ≤ (64 : ℝ) ^ (k + 7) - 4 := by
    have h64_step : (64 : ℝ) ^ (k + 7) = 64 * (64 : ℝ) ^ (k + 6) := by
      rw [pow_succ]; ring
    have h64_ge : (10 : ℝ) ≤ (64 : ℝ) ^ (k + 6) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 16 ≤ k + 6))
    linarith
  have hmax : max (M_k * U_mid x) (M_k * V_out x) ≤ M_k * ((64 : ℝ) ^ (k + 7) - 4) :=
    max_le (mul_le_mul_of_nonneg_left (by linarith) hMk_pos.le)
      (mul_le_mul_of_nonneg_left hVout_ub hMk_pos.le)
  have heq : M_k * ((64 : ℝ) ^ (k + 7) - 4 + 2 / M_k) = M_k * ((64 : ℝ) ^ (k + 7) - 4) + 2 := by
    field_simp [hMk_pos.ne']
  have hgoal_le : (64 : ℝ) ^ (k + 7) - 4 + 2 / M_k ≤ (64 : ℝ) ^ (k + 7) := by
    have hMk1 : (1 : ℝ) ≤ M_k := by dsimp only [M_k]; exact one_le_pow₀ (by norm_num)
    have h2M_le : 2 / M_k ≤ 2 := by rw [div_le_iff₀ hMk_pos]; linarith
    linarith
  have hmul_goal := mul_le_mul_of_nonneg_left hgoal_le hMk_pos.le
  linarith

/-- **Punctured-Domain Smooth Strict Lyapunov Function**: given a `C^1`, locally Lipschitz,
speed-bounded vector field `g` with `IsForwardCompleteGAS g 0`, glues local smooth Lyapunov
approximations across nested sublevel annuli to obtain `V_open : EuclideanSpace ℝ (Fin n) → ℝ`
that is `C^∞` on `ℝ^n \ {0}`, vanishes at `0`, satisfies `⟪gradient V_open x, g x⟫_ℝ < 0` for all
`x ≠ 0`, and obeys `(1 / 64) * W x ≤ V_open x` everywhere as well as
`V_open x ≤ (2 : ℝ) ^ 31 * W x` on `{W x ≤ 1}`. -/
lemma exists_open_smooth_lyapunov
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) :
    ∃ V_open : EuclideanSpace ℝ (Fin n) → ℝ,
      V_open 0 = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ContDiffAt ℝ ∞ V_open x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ⟪gradient V_open x, g x⟫_ℝ < 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        (1 / 64 : ℝ) * locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x ≤ V_open x ∧
        (locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x ≤ 1 →
          V_open x ≤ (2 : ℝ) ^ 31 * locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x)) := by
  have hrampConst_eq_one : rampConst = 1 := by
    let φ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s + 1) / 2)
    have hφ_cont : Continuous φ :=
      Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2)
    have hsymm : ∀ s : ℝ, φ (-s) + φ s = 1 := fun s ↦ by
      have h1 : 1 - (-s + 1) / 2 = (s + 1) / 2 := by ring
      have h2 : 1 - (s + 1) / 2 = (-s + 1) / 2 := by ring
      dsimp only [φ, Real.smoothTransition]
      rw [h1, h2]
      have hpos : 0 < expNegInvGlue ((s + 1) / 2) + expNegInvGlue ((-s + 1) / 2) := by
        have hp := Real.smoothTransition.pos_denom ((s + 1) / 2)
        rwa [h2] at hp
      set a := expNegInvGlue ((s + 1) / 2)
      set b := expNegInvGlue ((-s + 1) / 2)
      have hpos' : b + a ≠ 0 := by linarith
      field_simp [hpos.ne', hpos']
      ring
    have hint_neg : ∫ s in (-1 : ℝ)..(1 : ℝ), φ (-s) = ∫ s in (-1 : ℝ)..(1 : ℝ), φ s := by
      simp [intervalIntegral.integral_comp_neg]
    have hint_sum :
        (∫ s in (-1 : ℝ)..(1 : ℝ), (φ (-s) + φ s)) =
          (∫ s in (-1 : ℝ)..(1 : ℝ), φ (-s)) + (∫ s in (-1 : ℝ)..(1 : ℝ), φ s) :=
      intervalIntegral.integral_add
        ((hφ_cont.comp continuous_neg).intervalIntegrable (-1 : ℝ) (1 : ℝ))
        (hφ_cont.intervalIntegrable (-1 : ℝ) (1 : ℝ))
    have hint_one :
        (∫ s in (-1 : ℝ)..(1 : ℝ), (φ (-s) + φ s)) = ∫ _ in (-1 : ℝ)..(1 : ℝ), (1 : ℝ) :=
      intervalIntegral.integral_congr fun s _ ↦ hsymm s
    have hint_two : (∫ _ in (-1 : ℝ)..(1 : ℝ), (1 : ℝ)) = (1 - -1) • (1 : ℝ) := by norm_num
    have hint_sum' : (2 : ℝ) * (∫ s in (-1 : ℝ)..(1 : ℝ), φ s) = 2 := by
      calc (2 : ℝ) * (∫ s in (-1 : ℝ)..(1 : ℝ), φ s)
          = (∫ s in (-1 : ℝ)..(1 : ℝ), φ s) + (∫ s in (-1 : ℝ)..(1 : ℝ), φ s) := by ring
        _ = (∫ s in (-1 : ℝ)..(1 : ℝ), φ (-s)) + (∫ s in (-1 : ℝ)..(1 : ℝ), φ s) := by
              rw [hint_neg]
        _ = ∫ s in (-1 : ℝ)..(1 : ℝ), (φ (-s) + φ s) := hint_sum.symm
        _ = ∫ _ in (-1 : ℝ)..(1 : ℝ), (1 : ℝ) := hint_one
        _ = (1 - -1) • (1 : ℝ) := hint_two
        _ = 2 := by norm_num
    rw [rampConst_def]
    change (2 : ℝ) * (∫ s in (-1 : ℝ)..(1 : ℝ), φ s) = 2 at hint_sum'
    linarith
  let W := locallyLipschitzMassera hg1 hg_lip hg_bdd hgas
  have hW_cont := continuous_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas
  let coreSet : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x | (1 / 2 : ℝ) ^ k ≤ W x ∧ W x ≤ (2 : ℝ) ^ k}
  let annulusSet : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x | (1 / 2 : ℝ) ^ (k + 1) ≤ W x ∧ W x ≤ (2 : ℝ) ^ (k + 1)}
  have hA_comp : ∀ k : ℕ, IsCompact (annulusSet k) := by
    intro k
    have hclosed : IsClosed (annulusSet k) :=
      (isClosed_le continuous_const hW_cont).inter (isClosed_le hW_cont continuous_const)
    let c₀ := masseraLayerCoeff hg1 hg_lip hg_bdd hgas 0
    have hc₀ : 0 < c₀ := masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas 0
    let R := max 2 (Real.sqrt (((2 : ℝ) ^ (k + 1) + 1) * 8 / c₀) + 1)
    have hsub : annulusSet k ⊆ Metric.closedBall 0 R := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have hcoerc := locallyLipschitzMassera_coercive hg1 hg_lip hg_bdd hgas
        (le_max_left 2 _) hgt.le
      have hR_ge : Real.sqrt (((2 : ℝ) ^ (k + 1) + 1) * 8 / c₀) < R :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right 2 _)
      have hsq : ((2 : ℝ) ^ (k + 1) + 1) * 8 / c₀ < R ^ 2 := by
        have h1 := sq_lt_sq'
          (by linarith [Real.sqrt_nonneg (((2 : ℝ) ^ (k + 1) + 1) * 8 / c₀)]) hR_ge
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hge_pow : (2 : ℝ) ^ (k + 1) + 1 ≤ c₀ * (R ^ 2 / 8) := by
        rw [div_lt_iff₀ hc₀] at hsq
        linarith
      have hle_pow : W x ≤ (2 : ℝ) ^ (k + 1) := hx.2
      dsimp only [W] at hle_pow
      linarith
    exact (isCompact_closedBall 0 R).of_isClosed_subset hclosed hsub
  have hA_zero : ∀ k : ℕ, (0 : EuclideanSpace ℝ (Fin n)) ∉ annulusSet k := by
    intro k h0
    have hW0 : W 0 = 0 := locallyLipschitzMassera_zero hg1 hg_lip hg_bdd hgas
    have hge := h0.1
    rw [hW0] at hge
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) by positivity]
  choose V_shell hV_cd hV_close hV_grad using fun k : ℕ ↦
    exists_smooth_lyapunov_on_compact hg1 hg_lip hg_bdd hgas (hA_comp k) (hA_zero k)
      (show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 8) by positivity)
  have hV_sandwich : ∀ k : ℕ, ∀ x ∈ annulusSet k,
      (63 / 64 : ℝ) * W x ≤ V_shell k x ∧ V_shell k x ≤ (65 / 64 : ℝ) * W x := by
    intro k x hx
    have hcl := abs_le.mp (hV_close k x hx)
    have heps_le : (1 / 2 : ℝ) ^ (k + 8) ≤ (1 / 64 : ℝ) * W x := by
      have h1 : (1 / 2 : ℝ) ^ (k + 8) = (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by ring
      have h2 := hx.1
      dsimp only [W] at h2 ⊢
      linarith
    dsimp only [W] at hcl ⊢
    exact ⟨by linarith, by linarith⟩
  let gluedU : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    Nat.rec (V_shell 10)
      (fun m U_prev ↦ if m < 10 then V_shell 10 else annulusStepGlue m U_prev (V_shell (m + 1)))
  have hglued_10 : gluedU 10 = V_shell 10 := rfl
  have hglued_succ : ∀ k : ℕ, 10 ≤ k →
      gluedU (k + 1) = annulusStepGlue k (gluedU k) (V_shell (k + 1)) := by
    intro k hk
    have hnot : ¬ k < 10 := Nat.not_lt.mpr hk
    simp [gluedU, hnot]
  have hglued_cd : ∀ k : ℕ, ContDiff ℝ ∞ (gluedU k) := by
    intro k
    induction k with
    | zero => exact hV_cd 10
    | succ k ih =>
      dsimp only [gluedU]
      split_ifs with hlt
      · exact hV_cd 10
      · exact annulusStepGlue_contDiff k ih (hV_cd (k + 1))
  have hglued_prop : ∀ k : ℕ, 10 ≤ k →
      (∀ x ∈ coreSet k, ⟪gradient (gluedU k) x, g x⟫_ℝ < 0) ∧
      (∀ x ∈ coreSet k,
        (1 / 64 : ℝ) * W x ≤ gluedU k x ∧ (W x ≤ 1 → gluedU k x ≤ (2 : ℝ) ^ 31 * W x)) ∧
      (∀ x ∈ annulusSet k, gluedU k x ≤ (64 : ℝ) ^ (k + 6)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hsub : coreSet 10 ⊆ annulusSet 10 := fun x hx ↦
        ⟨le_trans (by norm_num : (1 / 2 : ℝ) ^ 11 ≤ (1 / 2 : ℝ) ^ 10) hx.1,
          hx.2.trans (by norm_num : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 11)⟩
      rw [hglued_10]
      refine ⟨fun x hx ↦ hV_grad 10 x (hsub hx), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨hlb, hub⟩ := hV_sandwich 10 x (hsub hx)
        have hW_nn : 0 ≤ W x := locallyLipschitzMassera_nonneg hg1 hg_lip hg_bdd hgas x
        dsimp only [W] at hlb hub hW_nn ⊢
        exact ⟨by linarith, fun _ ↦ by linarith [show (65 / 64 : ℝ) ≤ (2 : ℝ) ^ 31 by norm_num]⟩
      · obtain ⟨_, hub⟩ := hV_sandwich 10 x hx
        have hle : W x ≤ (2 : ℝ) ^ 11 := hx.2
        have h64eq : (64 : ℝ) ^ (10 + 6) = (64 : ℝ) ^ 16 := by norm_num
        dsimp only [W] at hub hle
        rw [h64eq]
        have hpow : (65 / 64 : ℝ) * (2 : ℝ) ^ 11 ≤ (64 : ℝ) ^ 16 := by norm_num
        linarith
    | succ k hk ih =>
      obtain ⟨ih_grad, ih_sand, _⟩ := ih
      rw [hglued_succ k hk]
      refine ⟨annulusStepGlue_grad_neg hk (hglued_cd k) (hV_cd (k + 1)) ih_grad
          (hV_grad (k + 1)) (hV_sandwich (k + 1)),
        annulusStepGlue_sandwich hk hrampConst_eq_one ih_sand
          (fun x hk30 hge19 hle19 ↦ by
            have hx_core : x ∈ coreSet k :=
              ⟨le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hge19,
                hle19.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
            have hx_ann : x ∈ annulusSet (k + 1) :=
              ⟨le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hge19,
                hle19.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
            have hx_ann_prev : x ∈ annulusSet k :=
              ⟨le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hge19,
                hle19.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
            have hk1 : k = (k - 1) + 1 := by omega
            have hk_eq : k - 1 + 1 = k := by omega
            have h18 : k - 1 - 18 = k - 19 := by omega
            have hglued_prev :
                gluedU k x = annulusStepGlue (k - 1) (gluedU (k - 1)) (V_shell k) x := by
              conv_lhs => rw [hk1]
              rw [hglued_succ (k - 1) (by omega), hk_eq]
            have hUk_ub : gluedU k x ≤ 2000 * (65 / 64 : ℝ) * W x +
                (2 : ℝ) ^ (k - 1) * ((65 / 64 : ℝ) * W x) ^ 2 + (1 / 2 : ℝ) ^ k := by
              rw [hglued_prev]
              have h1 := annulusStepGlue_interior_ub (U_prev := gluedU (k - 1))
                (locallyLipschitzMassera_nonneg hg1 hg_lip hg_bdd hgas) (by omega : 29 ≤ k - 1)
                ⟨by rw [h18]; exact hge19, by rw [h18]; exact hle19⟩
                (hV_sandwich k x hx_ann_prev)
              rwa [hk_eq] at h1
            exact annulusStepGlue_stabilizes (locallyLipschitzMassera_nonneg hg1 hg_lip hg_bdd hgas)
              hk30 ⟨hge19, hle19⟩ (ih_sand x hx_core).1 hUk_ub
              (hV_sandwich (k + 1) x hx_ann) hrampConst_eq_one)
          (hV_sandwich (k + 1)),
        fun x hx ↦ ?_⟩
      have h64_exp : (64 : ℝ) ^ (k + 1 + 6) = (64 : ℝ) ^ (k + 7) := by congr 1
      rw [h64_exp]
      exact annulusStepGlue_upper_bound hk (hV_sandwich (k + 1)) x hx
  have hglued_stable : ∀ k : ℕ, 30 ≤ k → ∀ x ∈ coreSet (k - 19), gluedU (k + 1) x = gluedU k x := by
    intro k hk x hx
    rw [hglued_succ k (by omega)]
    have hx_core : x ∈ coreSet k :=
      ⟨le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hx.1,
        hx.2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    have hx_ann : x ∈ annulusSet (k + 1) :=
      ⟨le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hx.1,
        hx.2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    have hx_ann_prev : x ∈ annulusSet k :=
      ⟨le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hx.1,
        hx.2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    have hk1 : k = (k - 1) + 1 := by omega
    have hk_eq : k - 1 + 1 = k := by omega
    have h18 : k - 1 - 18 = k - 19 := by omega
    have hglued_prev : gluedU k x = annulusStepGlue (k - 1) (gluedU (k - 1)) (V_shell k) x := by
      conv_lhs => rw [hk1]
      rw [hglued_succ (k - 1) (by omega), hk_eq]
    have hUk_ub : gluedU k x ≤ 2000 * (65 / 64 : ℝ) * W x +
        (2 : ℝ) ^ (k - 1) * ((65 / 64 : ℝ) * W x) ^ 2 + (1 / 2 : ℝ) ^ k := by
      rw [hglued_prev]
      have h1 := annulusStepGlue_interior_ub (U_prev := gluedU (k - 1))
        (locallyLipschitzMassera_nonneg hg1 hg_lip hg_bdd hgas) (by omega : 29 ≤ k - 1)
        ⟨by rw [h18]; exact hx.1, by rw [h18]; exact hx.2⟩
        (hV_sandwich k x hx_ann_prev)
      rwa [hk_eq] at h1
    exact annulusStepGlue_stabilizes (locallyLipschitzMassera_nonneg hg1 hg_lip hg_bdd hgas)
      hk hx ((hglued_prop k (by omega)).2.1 x hx_core).1 hUk_ub
      (hV_sandwich (k + 1) x hx_ann) hrampConst_eq_one
  have hglued_stable_ge : ∀ m k : ℕ, 30 ≤ k → k ≤ m → ∀ x ∈ coreSet (k - 19),
      gluedU m x = gluedU k x := by
    intro m k hk hkm x hx
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hx_m : x ∈ coreSet (m - 19) :=
        ⟨le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hx.1,
          hx.2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
      rw [hglued_stable m (by omega) x hx_m, ih]
  have hexists_idx : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∃ k : ℕ, 30 ≤ k ∧ (1 / 2 : ℝ) ^ (k - 19) < W x ∧ W x < (2 : ℝ) ^ (k - 19) := by
    intro x hx
    have hW_pos : 0 < W x := locallyLipschitzMassera_pos_of_ne hg1 hg_lip hg_bdd hgas hx
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      (W x) hW_pos
    obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt (W x) (by norm_num : (1 : ℝ) < 2)
    let k := max 30 (max k₁ k₂ + 20)
    refine ⟨k, le_max_left _ _, ?_, ?_⟩
    · have h1 := hk₁ (k - 19) (by omega)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    · exact hk₂.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  let idxOf : EuclideanSpace ℝ (Fin n) → ℕ := fun x ↦
    if hx : x = 0 then 30 else (hexists_idx x hx).choose
  let V_open : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if x = 0 then 0 else gluedU (idxOf x) x
  have hVopen_0 : V_open 0 = 0 := by simp [V_open]
  have hVopen_loc : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∃ k : ℕ, 30 ≤ k ∧ V_open =ᶠ[𝓝 x] gluedU k ∧ x ∈ coreSet k := by
    intro x hx
    let k₀ := idxOf x
    have hk₀_spec : 30 ≤ k₀ ∧ (1 / 2 : ℝ) ^ (k₀ - 19) < W x ∧ W x < (2 : ℝ) ^ (k₀ - 19) := by
      simp only [k₀, idxOf, hx, ↓reduceDIte]
      exact (hexists_idx x hx).choose_spec
    let U_nb : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | (1 / 2 : ℝ) ^ (k₀ - 19) < W y ∧ W y < (2 : ℝ) ^ (k₀ - 19)}
    have hU_open : IsOpen U_nb :=
      (isOpen_lt continuous_const hW_cont).inter (isOpen_lt hW_cont continuous_const)
    have hU_mem : x ∈ U_nb := ⟨hk₀_spec.2.1, hk₀_spec.2.2⟩
    refine ⟨k₀, hk₀_spec.1, ?_, ?_⟩
    · filter_upwards [hU_open.mem_nhds hU_mem] with y hy
      have hy_ne : y ≠ 0 := by
        intro hy0
        have hW0 : W 0 = 0 := locallyLipschitzMassera_zero hg1 hg_lip hg_bdd hgas
        have h1 := hy.1
        rw [hy0, hW0] at h1
        linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k₀ - 19) by positivity]
      simp only [V_open, hy_ne, ↓reduceIte]
      let ky := idxOf y
      have hky_spec : 30 ≤ ky ∧ (1 / 2 : ℝ) ^ (ky - 19) < W y ∧ W y < (2 : ℝ) ^ (ky - 19) := by
        simp only [ky, idxOf, hy_ne, ↓reduceDIte]
        exact (hexists_idx y hy_ne).choose_spec
      rcases le_total ky k₀ with hle | hge
      · exact (hglued_stable_ge k₀ ky hky_spec.1 hle y ⟨hky_spec.2.1.le, hky_spec.2.2.le⟩).symm
      · exact hglued_stable_ge ky k₀ hk₀_spec.1 hge y ⟨hy.1.le, hy.2.le⟩
    · exact ⟨le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hk₀_spec.2.1.le,
        hk₀_spec.2.2.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  refine ⟨V_open, hVopen_0, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨k, _, hev, _⟩ := hVopen_loc x hx
    exact ((hglued_cd k).contDiffAt).congr_of_eventuallyEq hev
  · obtain ⟨k, hk, hev, hx_core⟩ := hVopen_loc x hx
    rw [inner_gradient_left, hev.fderiv_eq, ← inner_gradient_left]
    exact (hglued_prop k (by omega)).1 x hx_core
  · by_cases hx : x = 0
    · subst hx
      have hW0 : W 0 = 0 := locallyLipschitzMassera_zero hg1 hg_lip hg_bdd hgas
      dsimp only [W] at hW0
      simp [hVopen_0, hW0]
    · obtain ⟨k, hk, hev, hx_core⟩ := hVopen_loc x hx
      have hval : V_open x = gluedU k x := hev.self_of_nhds
      rw [hval]
      exact (hglued_prop k (by omega)).2.1 x hx_core

end MonotoneGluing

end ODE
