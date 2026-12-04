module

public import PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta.GaussianOffDiagonal
public import PaperLib.NumberTheory.CriticalLineMoments.Moments

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian-Smoothed Second Moment and Dyadic Balasubramanian Bound

This module completes the unconditional proof of Balasubramanian's `O(T ^ (1 / 3 + δ))` asymptotic
formula for the critical-line mean square of the Riemann zeta function:

1. **Gaussian-windowed second-moment asymptotic on `[T₁ / 2, 3 * T₁]`**:
   combines the pointwise `O(1 / t)` Dirichlet decomposition (`CutoffPointwise.lean`), the sharp
   `O(t ^ (-3 / 4))` diagonal contour shift (`CutoffProfile.lean`), and the subconvex windowed
   off-diagonal integral bound (`GaussianOffDiagonal.lean`) to approximate
   `∫ t in (T₁ / 2)..(3 * T₁), gaussianWindow A B G t * ‖ζ(1/2 + it)‖^2` by
   `∫ t in (T₁ / 2)..(3 * T₁), gaussianWindow A B G t * (log t + 2γ - log(2π))`.
2. **Smooth sandwiching of the dyadic block `[T₁, 2 * T₁]`**:
   brackets `1_{[T₁, 2 * T₁]}` between inner and outer Gaussian windows `W_-` and `W_+` with
   transition scale `G = T₁ ^ (1 / 3 + ε)` and width `Δ = G * L₁`, controlling exterior tails via
   nonnegativity of `‖ζ‖^2` and the coarse `O(T₁ * log T₁)` bound from
   `hardyLittlewood_ingham_secondMoment`.
3. **Dyadic telescoping from `[T₁, 2 * T₁]` to `[0, T]`**:
   sums the dyadic differences `E(T / 2 ^ m) - E(T / 2 ^ (m + 1))` down to a compact base interval
   `[T_base, 2 * T_base]` to obtain `zetaMeanSq T - hardyLittlewoodMain T = O(T ^ (1 / 3 + δ))`.

## Main declarations

- `RiemannZeta.exists_abs_windowed_zeta_sq_sub_mainDensity_le`: Gaussian-windowed critical-line
  mean-square asymptotic on `[T₁ / 2, 3 * T₁]`.
- `RiemannZeta.zetaMeanSq_sub_hardyLittlewoodMain_isBigO_one_third_add`: unconditional
  `O(T ^ (1 / 3 + δ))` bound for `zetaMeanSq T - hardyLittlewoodMain T` for every `δ > 0`.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta
open PaperLib.RiemannZeta (diagonalCutoffSum continuousOn_diagonalCutoffSum)

namespace RiemannZeta

/-! ### 1. Elementary Logarithm-Power Bound and Main-Term Density -/

private noncomputable def mainDensity (t : ℝ) : ℝ :=
  Real.log t + 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)

private lemma hasDerivAt_hardyLittlewoodMain_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt hardyLittlewoodMain (mainDensity t) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
  have hd2 : HasDerivAt
      (fun s : ℝ ↦ (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) * s)
      (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) t := by
    simpa using (hasDerivAt_id t).const_mul _
  have hall := (hd1.add hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ hardyLittlewoodMain_def s)
  refine hall.congr_deriv ?_
  dsimp only [mainDensity]
  field_simp [ht.ne']
  ring

private lemma log_le_inv_mul_rpow {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ η⁻¹ * x ^ η := by
  have hrp_pos : 0 < x ^ η := Real.rpow_pos_of_pos hx η
  have h1 := Real.log_le_sub_one_of_pos hrp_pos
  rw [Real.log_rpow hx] at h1
  have h2 : η * Real.log x ≤ x ^ η := by linarith
  calc Real.log x = η⁻¹ * (η * Real.log x) := by field_simp [hη.ne']
    _ ≤ η⁻¹ * x ^ η := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hη.le)

/-! ### 2. Gaussian-Windowed Mean-Square Asymptotic on `[T₁ / 2, 3 * T₁]` -/

/-- Gaussian-windowed critical-line mean-square asymptotic on `[T₁ / 2, 3 * T₁]`: replaces
`‖ζ(1/2 + it)‖^2` by `log t + 2γ - log(2π)` inside the `gaussianWindow A B G` integral up to
`O(√(T₁ * L₁ / G) * log T₁ + T₁ ^ (1 / 4) * log T₁ + G * T₁ ^ (-1 / 2) * log T₁)`. -/
theorem exists_abs_windowed_zeta_sq_sub_mainDensity_le :
    ∃ C_sm : ℝ, 0 < C_sm ∧ ∀ (T₁ A B G L₁ : ℝ),
      400 ≤ T₁ → 3 * T₁ / 4 ≤ A → A ≤ B → B ≤ 9 * T₁ / 4 →
      1 ≤ G → 1 ≤ L₁ → L₁ / G ≤ 1 / 4 → G * L₁ ≤ T₁ / 8 → 16 * Real.log T₁ ≤ L₁ ^ 2 →
        |(∫ t in (T₁ / 2)..(3 * T₁),
            gaussianWindow A B G t *
              ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
          (∫ t in (T₁ / 2)..(3 * T₁),
            gaussianWindow A B G t *
              (Real.log t + 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)))| ≤
          C_sm * (√(T₁ * L₁ / G) * Real.log T₁ +
            T₁ ^ (1 / 4 : ℝ) * Real.log T₁ +
            G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁) := by
  obtain ⟨C_pt, hC_pt, hpt_bd⟩ := exists_abs_zeta_sq_sub_cutoffSums_le
  obtain ⟨C_diag, hC_diag, hdiag_bd⟩ := exists_diagonalCutoffSum_sub_main_three_quarters_le
  obtain ⟨C_win, hC_win, hwin_bd⟩ := exists_norm_integral_offDiag_gaussianWindow_le
  let C_sm : ℝ := 6 * C_pt + 6 * C_diag + 4 * C_win + 1
  refine ⟨C_sm, by positivity,
    fun T₁ A B G L₁ hT₁ hA_lo hAB hB_hi hG hL₁ hrat_q hGL hL₁_sq ↦ ?_⟩
  have hT₁_pos : 0 < T₁ := by linarith
  have hG_pos : 0 < G := by linarith
  have hab : T₁ / 2 ≤ 3 * T₁ := by linarith
  have hlog_T₁_ge1 : 1 ≤ Real.log T₁ := by
    have he : Real.exp 1 ≤ T₁ := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T₁ := Real.log_le_log (Real.exp_pos 1) he
  have hc_win : Continuous (gaussianWindow A B G) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_gaussianWindow A B hG_pos t).continuousAt
  have hc_zeta : Continuous (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) :=
    continuous_norm_riemannZeta_half_add_mul_I_sq
  have hc_diag : ContinuousOn diagonalCutoffSum (Set.uIcc (T₁ / 2) (3 * T₁)) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_diagonalCutoffSum.mono fun t ht ↦ Set.mem_Ioi.mpr (by linarith [ht.1])
  have hc_off_c : ContinuousOn (fun t : ℝ ↦ ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t)
      (Set.uIcc (T₁ / 2) (3 * T₁)) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_tsum_offDiagonalCutoffTerm.mono fun t ht ↦
      Set.mem_Ici.mpr (by linarith [ht.1])
  have hc_off_re : ContinuousOn (fun t : ℝ ↦ (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re)
      (Set.uIcc (T₁ / 2) (3 * T₁)) :=
    Complex.continuous_re.comp_continuousOn hc_off_c
  have hc_main : ContinuousOn mainDensity (Set.uIcc (T₁ / 2) (3 * T₁)) := by
    rw [Set.uIcc_of_le hab, show mainDensity =
      fun t ↦ Real.log t + 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi) from rfl]
    exact ((Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t)).add
      continuousOn_const).sub continuousOn_const
  have hint_z : IntervalIntegrable
      (fun t : ℝ ↦ gaussianWindow A B G t *
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
      volume (T₁ / 2) (3 * T₁) :=
    (hc_win.mul hc_zeta).intervalIntegrable _ _
  have hint_d : IntervalIntegrable
      (fun t : ℝ ↦ gaussianWindow A B G t * diagonalCutoffSum t)
      volume (T₁ / 2) (3 * T₁) :=
    (hc_win.continuousOn.mul hc_diag).intervalIntegrable
  have hint_o : IntervalIntegrable
      (fun t : ℝ ↦ gaussianWindow A B G t * (4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re))
      volume (T₁ / 2) (3 * T₁) :=
    (hc_win.continuousOn.mul (continuousOn_const.mul hc_off_re)).intervalIntegrable
  have hint_m : IntervalIntegrable
      (fun t : ℝ ↦ gaussianWindow A B G t * mainDensity t)
      volume (T₁ / 2) (3 * T₁) :=
    (hc_win.continuousOn.mul hc_main).intervalIntegrable
  -- Split into pointwise error + diagonal contour error + off-diagonal integral
  have hdecomp : (∫ t in (T₁ / 2)..(3 * T₁),
        gaussianWindow A B G t * ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
      (∫ t in (T₁ / 2)..(3 * T₁), gaussianWindow A B G t * mainDensity t) =
      (∫ t in (T₁ / 2)..(3 * T₁),
        gaussianWindow A B G t *
          (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
            (diagonalCutoffSum t + 4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re))) +
      (∫ t in (T₁ / 2)..(3 * T₁),
        gaussianWindow A B G t * (diagonalCutoffSum t - mainDensity t)) +
      (∫ t in (T₁ / 2)..(3 * T₁),
        gaussianWindow A B G t * (4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re)) := by
    have h1 := intervalIntegral.integral_sub hint_z (hint_d.add hint_o)
    have h2 := intervalIntegral.integral_sub hint_d hint_m
    have h3 := intervalIntegral.integral_add hint_d hint_o
    have hc1 : (∫ t in (T₁ / 2)..(3 * T₁),
          gaussianWindow A B G t * ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
            (gaussianWindow A B G t * diagonalCutoffSum t +
              gaussianWindow A B G t * (4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re))) =
        ∫ t in (T₁ / 2)..(3 * T₁),
          gaussianWindow A B G t *
            (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
              (diagonalCutoffSum t + 4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re)) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    have hc2 : (∫ t in (T₁ / 2)..(3 * T₁),
          gaussianWindow A B G t * diagonalCutoffSum t -
            gaussianWindow A B G t * mainDensity t) =
        ∫ t in (T₁ / 2)..(3 * T₁),
          gaussianWindow A B G t * (diagonalCutoffSum t - mainDensity t) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hc1] at h1
    rw [hc2] at h2
    linarith
  change |(∫ t in (T₁ / 2)..(3 * T₁),
      gaussianWindow A B G t * ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
    (∫ t in (T₁ / 2)..(3 * T₁), gaussianWindow A B G t * mainDensity t)| ≤ _
  rw [hdecomp]
  -- 1. Pointwise decomposition error `≤ 6 * C_pt`
  have herr_pt : |∫ t in (T₁ / 2)..(3 * T₁),
      gaussianWindow A B G t *
        (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
          (diagonalCutoffSum t + 4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re))| ≤
      6 * C_pt := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hab
      (f := fun t ↦ gaussianWindow A B G t *
        (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 -
          (diagonalCutoffSum t + 4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re)))
      (g := fun _ ↦ 2 * C_pt / T₁)
      (Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianWindow_nonneg hAB hG_pos t)]
        have hw1 := gaussianWindow_le_one hAB hG_pos t
        have hp := hpt_bd t (by linarith [ht.1])
        have hdiv : C_pt / t ≤ 2 * C_pt / T₁ := by
          have ht_pos : 0 < t := by linarith [ht.1]
          rw [div_le_div_iff₀ ht_pos hT₁_pos]
          nlinarith [ht.1, hC_pt]
        calc gaussianWindow A B G t * _ ≤ 1 * (2 * C_pt / T₁) :=
              mul_le_mul hw1 (hp.trans hdiv) (abs_nonneg _) zero_le_one
          _ = 2 * C_pt / T₁ := one_mul _)
      (intervalIntegrable_const (μ := volume))
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : (3 * T₁ - T₁ / 2) * (2 * C_pt / T₁) ≤ 6 * C_pt := by
      have hsub : 3 * T₁ - T₁ / 2 ≤ 3 * T₁ := by linarith
      calc (3 * T₁ - T₁ / 2) * (2 * C_pt / T₁)
          ≤ (3 * T₁) * (2 * C_pt / T₁) :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = 6 * C_pt := by
            field_simp [hT₁_pos.ne']
            ring
    exact hle.trans hlen
  -- 2. Diagonal contour-shift error `≤ 6 * C_diag * T₁ ^ (1 / 4)`
  have herr_diag : |∫ t in (T₁ / 2)..(3 * T₁),
      gaussianWindow A B G t * (diagonalCutoffSum t - mainDensity t)| ≤
      6 * C_diag * T₁ ^ (1 / 4 : ℝ) := by
    let M_dg : ℝ := 2 * C_diag * T₁ ^ (-(3 / 4 : ℝ))
    have hle := intervalIntegral.norm_integral_le_of_norm_le hab
      (f := fun t ↦ gaussianWindow A B G t * (diagonalCutoffSum t - mainDensity t))
      (g := fun _ ↦ M_dg)
      (Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianWindow_nonneg hAB hG_pos t)]
        have hw1 := gaussianWindow_le_one hAB hG_pos t
        have hd := hdiag_bd t (by linarith [ht.1])
        have ht_rpow : t ^ (-(3 / 4 : ℝ)) ≤ 2 * T₁ ^ (-(3 / 4 : ℝ)) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) ht.1.le
            (by norm_num : -(3 / 4 : ℝ) ≤ 0)
          have h2 : (T₁ / 2) ^ (-(3 / 4 : ℝ)) = (2 : ℝ) ^ (3 / 4 : ℝ) * T₁ ^ (-(3 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hT₁_pos.le (by norm_num),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
          have h2_34 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              _ = 2 := Real.rpow_one 2
          exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h2_34 (by positivity)))
        calc gaussianWindow A B G t * |diagonalCutoffSum t - mainDensity t|
            ≤ 1 * (C_diag * (2 * T₁ ^ (-(3 / 4 : ℝ)))) :=
              mul_le_mul hw1
                (hd.trans (mul_le_mul_of_nonneg_left ht_rpow hC_diag.le))
                (abs_nonneg _) zero_le_one
          _ = M_dg := by
              dsimp only [M_dg]
              ring)
      (intervalIntegrable_const (μ := volume))
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at hle
    have hsub : 3 * T₁ - T₁ / 2 ≤ 3 * T₁ := by linarith
    have halg : (3 * T₁) * M_dg = 6 * C_diag * T₁ ^ (1 / 4 : ℝ) := by
      dsimp only [M_dg]
      have hrp : T₁ * T₁ ^ (-(3 / 4 : ℝ)) = T₁ ^ (1 / 4 : ℝ) := by
        calc T₁ * T₁ ^ (-(3 / 4 : ℝ))
            = T₁ ^ (1 : ℝ) * T₁ ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
          _ = T₁ ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add hT₁_pos]
              norm_num
      calc (3 * T₁) * (2 * C_diag * T₁ ^ (-(3 / 4 : ℝ)))
          = 6 * C_diag * (T₁ * T₁ ^ (-(3 / 4 : ℝ))) := by ring
        _ = 6 * C_diag * T₁ ^ (1 / 4 : ℝ) := by rw [hrp]
    have hM_dg_nn : 0 ≤ M_dg := by
      dsimp only [M_dg]
      positivity
    exact hle.trans ((mul_le_mul_of_nonneg_right hsub hM_dg_nn).trans_eq halg)
  -- 3. Off-diagonal integral `≤ 4 * C_win * (...)`
  have herr_off : |∫ t in (T₁ / 2)..(3 * T₁),
      gaussianWindow A B G t * (4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re)| ≤
      4 * C_win * (√(T₁ * L₁ / G) * Real.log T₁ +
        T₁ ^ (1 / 12 : ℝ) * Real.log T₁ +
        G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁) := by
    have hint_c : IntervalIntegrable
        (fun t : ℝ ↦ ((gaussianWindow A B G t : ℝ) : ℂ) * ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t)
        volume (T₁ / 2) (3 * T₁) :=
      ((Complex.continuous_ofReal.comp hc_win).continuousOn.mul hc_off_c).intervalIntegrable
    have hre_eq : (∫ t in (T₁ / 2)..(3 * T₁),
        gaussianWindow A B G t * (4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re)) =
        4 * (∫ t in (T₁ / 2)..(3 * T₁),
          ((gaussianWindow A B G t : ℝ) : ℂ) * ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re := by
      have hc : (fun t : ℝ ↦
          gaussianWindow A B G t * (4 * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re)) =
          fun t : ℝ ↦ 4 * (((gaussianWindow A B G t : ℝ) : ℂ) *
            ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t).re := by
        ext t
        rw [Complex.re_ofReal_mul]
        ring
      rw [intervalIntegral.integral_congr fun t _ ↦ congrFun hc t,
        intervalIntegral.integral_const_mul]
      congr 1
      simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hint_c
    rw [hre_eq, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
    have hbd := (Complex.abs_re_le_norm _).trans
      (hwin_bd T₁ A B G L₁ hT₁ hA_lo hAB hB_hi hG hL₁ hrat_q hGL hL₁_sq)
    exact (mul_le_mul_of_nonneg_left hbd (by norm_num)).trans_eq (by ring)
  -- Combine all three error pieces
  have htri_all := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add herr_pt herr_diag)) herr_off)
  refine htri_all.trans ?_
  set A₁ : ℝ := √(T₁ * L₁ / G) * Real.log T₁
  set A₂ : ℝ := T₁ ^ (1 / 4 : ℝ) * Real.log T₁
  set A₃ : ℝ := G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁
  set S : ℝ := A₁ + A₂ + A₃
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₃ : 0 ≤ A₃ := by positivity
  have ht14_ge1 : 1 ≤ T₁ ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith only [hT₁]) (by norm_num)
  have ht12_le_14 : T₁ ^ (1 / 12 : ℝ) ≤ T₁ ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hT₁]) (by norm_num)
  have ht14_le_A₂ : T₁ ^ (1 / 4 : ℝ) ≤ A₂ :=
    le_mul_of_one_le_right (by positivity) hlog_T₁_ge1
  have ht14_le_S : T₁ ^ (1 / 4 : ℝ) ≤ S := by
    dsimp only [S]
    linarith only [hA₁, hA₃, ht14_le_A₂]
  have h1_le_S : 1 ≤ S := ht14_ge1.trans ht14_le_S
  have ht12_log_le_A₂ : T₁ ^ (1 / 12 : ℝ) * Real.log T₁ ≤ A₂ :=
    mul_le_mul_of_nonneg_right ht12_le_14 (by linarith only [hlog_T₁_ge1])
  have hc_pt : 6 * C_pt ≤ 6 * C_pt * S :=
    le_mul_of_one_le_right (by positivity) h1_le_S
  have hc_dg : 6 * C_diag * T₁ ^ (1 / 4 : ℝ) ≤ 6 * C_diag * S :=
    mul_le_mul_of_nonneg_left ht14_le_S (by positivity)
  have hc_w12 : 4 * C_win * (A₁ + T₁ ^ (1 / 12 : ℝ) * Real.log T₁ + A₃) ≤ 4 * C_win * S :=
    mul_le_mul_of_nonneg_left (by
      dsimp only [S]
      linarith only [ht12_log_le_A₂]) (by positivity)
  have hexp_C : C_sm * S = 6 * C_pt * S + 6 * C_diag * S + 4 * C_win * S + S := by
    dsimp only [C_sm]
    ring
  change _ ≤ C_sm * S
  rw [hexp_C]
  linarith only [hc_pt, hc_dg, hc_w12, h1_le_S]

/-! ### 3. Main-Term Window Comparison and Sandwiching on `[T₁, 2 * T₁]` -/

private lemma abs_windowed_mainDensity_sub_hardyLittlewood_le
    {T₁ A B G L₁ : ℝ} (hT₁ : 400 ≤ T₁) (hG : 1 ≤ G) (hL₁ : 1 ≤ L₁)
    (hGL : G * L₁ ≤ T₁ / 8) (hL₁_sq : 16 * Real.log T₁ ≤ L₁ ^ 2)
    (hA_dist : |A - T₁| ≤ G * L₁) (hB_dist : |B - 2 * T₁| ≤ G * L₁) :
    |(∫ t in (T₁ / 2)..(3 * T₁), gaussianWindow A B G t * mainDensity t) -
      (hardyLittlewoodMain (2 * T₁) - hardyLittlewoodMain T₁)| ≤
      16 * (3 + |2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)|) *
        (1 + G * L₁ * Real.log T₁) := by
  set Δ : ℝ := G * L₁
  have hG_pos : 0 < G := by linarith
  have hT₁_pos : 0 < T₁ := by linarith
  have hΔ_nn : 0 ≤ Δ := by
    dsimp only [Δ]
    positivity
  have hA_bounds : T₁ - Δ ≤ A ∧ A ≤ T₁ + Δ :=
    ⟨by linarith [(abs_sub_le_iff.mp hA_dist).2], by linarith [(abs_sub_le_iff.mp hA_dist).1]⟩
  have hB_bounds : 2 * T₁ - Δ ≤ B ∧ B ≤ 2 * T₁ + Δ :=
    ⟨by linarith [(abs_sub_le_iff.mp hB_dist).2], by linarith [(abs_sub_le_iff.mp hB_dist).1]⟩
  have hAB : A ≤ B := by linarith [hA_bounds.2, hB_bounds.1]
  have hab : T₁ / 2 ≤ 3 * T₁ := by linarith
  have hlog_T₁_ge1 : 1 ≤ Real.log T₁ := by
    have he : Real.exp 1 ≤ T₁ := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T₁ := Real.log_le_log (Real.exp_pos 1) he
  -- Express `hardyLittlewoodMain (2 * T₁) - hardyLittlewoodMain T₁` as an indicator integral
  let ind : ℝ → ℝ := Set.indicator (Set.Ioc T₁ (2 * T₁)) 1
  have hc_main_Icc : ContinuousOn mainDensity (Set.Icc (T₁ / 2) (3 * T₁)) := by
    rw [show mainDensity =
      fun t ↦ Real.log t + 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi) from rfl]
    exact ((Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t)).add
      continuousOn_const).sub continuousOn_const
  have hHL_int : hardyLittlewoodMain (2 * T₁) - hardyLittlewoodMain T₁ =
      ∫ t in (T₁ / 2)..(3 * T₁), ind t * mainDensity t := by
    have hftc : (∫ t in T₁..(2 * T₁), mainDensity t) =
        hardyLittlewoodMain (2 * T₁) - hardyLittlewoodMain T₁ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ ?_)
        ((hc_main_Icc.mono ?_).intervalIntegrable)
      · rw [Set.uIcc_of_le (by linarith)] at ht
        exact hasDerivAt_hardyLittlewoodMain_of_pos (by linarith [ht.1])
      · rw [Set.uIcc_of_le (by linarith)]
        exact fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← hftc, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le hab]
    have hsub_Ioc : Set.Ioc T₁ (2 * T₁) ⊆ Set.Ioc (T₁ / 2) (3 * T₁) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq_ind : (∫ t in Set.Ioc (T₁ / 2) (3 * T₁), ind t * mainDensity t) =
        ∫ t in Set.Ioc (T₁ / 2) (3 * T₁),
          Set.indicator (Set.Ioc T₁ (2 * T₁)) mainDensity t := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [ind]
      by_cases ht : t ∈ Set.Ioc T₁ (2 * T₁)
      · simp [ht]
      · simp [ht]
    rw [heq_ind, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hsub_Ioc]
  -- Bound `|mainDensity t| ≤ M_dens * Real.log T₁` on `[T₁ / 2, 3 * T₁]`
  let C_γ : ℝ := |2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)|
  let M_dens : ℝ := 3 + C_γ
  have hmain_bd : ∀ t ∈ Set.Icc (T₁ / 2) (3 * T₁),
      |mainDensity t| ≤ M_dens * Real.log T₁ := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
    have hlog_le : Real.log t ≤ 2 * Real.log T₁ := by
      have ht_sq : t ≤ T₁ ^ 2 := by nlinarith [ht.2]
      calc Real.log t ≤ Real.log (T₁ ^ 2) := Real.log_le_log ht_pos ht_sq
        _ = 2 * Real.log T₁ := by
            rw [Real.log_pow]
            ring
    have heq : mainDensity t = Real.log t +
        (2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) := by
      dsimp only [mainDensity]
      ring
    rw [heq]
    have htri := abs_add_le (Real.log t)
      (2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi))
    rw [abs_of_nonneg hlog_nn] at htri
    have hc_mul : C_γ ≤ C_γ * Real.log T₁ :=
      le_mul_of_one_le_right (abs_nonneg _) hlog_T₁_ge1
    have hexp_M : M_dens * Real.log T₁ = 3 * Real.log T₁ + C_γ * Real.log T₁ := by
      dsimp only [M_dens]
      ring
    rw [hexp_M]
    dsimp only [C_γ] at hc_mul ⊢
    linarith only [htri, hlog_le, hlog_T₁_ge1, hc_mul]
  -- Pointwise majorant for `|gaussianWindow A B G t - ind t|` on `[T₁ / 2, 3 * T₁]`
  let J₁ : Set ℝ := Set.Icc (T₁ - 2 * Δ) (T₁ + 2 * Δ)
  let J₂ : Set ℝ := Set.Icc (2 * T₁ - 2 * Δ) (2 * T₁ + 2 * Δ)
  have hexp_tail : √2 * Real.exp (-(L₁ ^ 2 / 2)) ≤ 2 * T₁ ^ (-2 : ℝ) := by
    have hsqrt2 : √2 ≤ (2 : ℝ) := by
      rw [← Real.sqrt_sq zero_le_two]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hexp_le : Real.exp (-(L₁ ^ 2 / 2)) ≤ T₁ ^ (-2 : ℝ) := by
      have hlog_nn : 0 ≤ Real.log T₁ := Real.log_nonneg (by linarith only [hT₁])
      rw [Real.rpow_def_of_pos hT₁_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hL₁_sq, hlog_nn])
    exact mul_le_mul hsqrt2 hexp_le (Real.exp_pos _).le zero_le_two
  have hdiff_pt : ∀ t ∈ Set.Icc (T₁ / 2) (3 * T₁),
      |gaussianWindow A B G t - ind t| ≤
        2 * T₁ ^ (-2 : ℝ) + Set.indicator J₁ 1 t + Set.indicator J₂ 1 t := by
    intro t ht
    by_cases hJ1 : t ∈ J₁
    · have hind1 : Set.indicator J₁ (1 : ℝ → ℝ) t = 1 := Set.indicator_of_mem hJ1 1
      have hind2 : 0 ≤ Set.indicator J₂ (1 : ℝ → ℝ) t :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
      have hw0 := gaussianWindow_nonneg hAB hG_pos t
      have hw1 := gaussianWindow_le_one hAB hG_pos t
      have hi0 : 0 ≤ ind t := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
      have hi1 : ind t ≤ 1 := by
        dsimp only [ind]
        by_cases h : t ∈ Set.Ioc T₁ (2 * T₁)
        · simp [h]
        · simp [h]
      have habs1 : |gaussianWindow A B G t - ind t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have ht2_nn : 0 ≤ 2 * T₁ ^ (-2 : ℝ) := by positivity
      linarith
    · by_cases hJ2 : t ∈ J₂
      · have hind2 : Set.indicator J₂ (1 : ℝ → ℝ) t = 1 := Set.indicator_of_mem hJ2 1
        have hind1 : 0 ≤ Set.indicator J₁ (1 : ℝ → ℝ) t :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
        have hw0 := gaussianWindow_nonneg hAB hG_pos t
        have hw1 := gaussianWindow_le_one hAB hG_pos t
        have hi0 : 0 ≤ ind t := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
        have hi1 : ind t ≤ 1 := by
          dsimp only [ind]
          by_cases h : t ∈ Set.Ioc T₁ (2 * T₁)
          · simp [h]
          · simp [h]
        have habs1 : |gaussianWindow A B G t - ind t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have ht2_nn : 0 ≤ 2 * T₁ ^ (-2 : ℝ) := by positivity
        linarith
      · have hind1 : Set.indicator J₁ (1 : ℝ → ℝ) t = 0 := Set.indicator_of_notMem hJ1 1
        have hind2 : Set.indicator J₂ (1 : ℝ → ℝ) t = 0 := Set.indicator_of_notMem hJ2 1
        rw [hind1, hind2, add_zero, add_zero]
        dsimp only [J₁, J₂] at hJ1 hJ2
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hJ1 hJ2
        rcases hJ1 with hlt1 | hgt1
        · -- `t < T₁ - 2 * Δ`: exterior left tail
          have hnot_Ioc : t ∉ Set.Ioc T₁ (2 * T₁) := fun h ↦ by linarith [h.1]
          have hind0 : ind t = 0 := Set.indicator_of_notMem hnot_Ioc 1
          rw [hind0, sub_zero, abs_of_nonneg (gaussianWindow_nonneg hAB hG_pos t)]
          have hlt_A : t ≤ A - G * L₁ := by
            dsimp only [Δ] at hlt1 hA_bounds
            linarith
          exact (gaussianWindow_le_of_dist_ge hAB hG_pos (by linarith)
            (Or.inl hlt_A)).trans hexp_tail
        · rcases hJ2 with hlt2 | hgt2
          · -- `T₁ + 2 * Δ < t < 2 * T₁ - 2 * Δ`: interior plateau
            have hmem_Ioc : t ∈ Set.Ioc T₁ (2 * T₁) := ⟨by linarith, by linarith⟩
            have hind_one : ind t = 1 := Set.indicator_of_mem hmem_Ioc 1
            rw [hind_one]
            have hw1 := gaussianWindow_le_one hAB hG_pos t
            have hlo_A : A + G * L₁ ≤ t := by
              dsimp only [Δ] at hgt1 hA_bounds
              linarith
            have hhi_B : t ≤ B - G * L₁ := by
              dsimp only [Δ] at hlt2 hB_bounds
              linarith
            have hw_lo := one_sub_le_gaussianWindow (A := A) (B := B) hG_pos (L₀ := L₁)
              (by linarith) hlo_A hhi_B
            have htail_nn : 0 ≤ √2 * Real.exp (-(L₁ ^ 2 / 2)) := by positivity
            have habs_le : |gaussianWindow A B G t - 1| ≤ √2 * Real.exp (-(L₁ ^ 2 / 2)) :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            exact habs_le.trans hexp_tail
          · -- `2 * T₁ + 2 * Δ < t`: exterior right tail
            have hnot_Ioc : t ∉ Set.Ioc T₁ (2 * T₁) := fun h ↦ by linarith [h.2]
            have hind0 : ind t = 0 := Set.indicator_of_notMem hnot_Ioc 1
            rw [hind0, sub_zero, abs_of_nonneg (gaussianWindow_nonneg hAB hG_pos t)]
            have hgt_B : B + G * L₁ ≤ t := by
              dsimp only [Δ] at hgt2 hB_bounds
              linarith
            exact (gaussianWindow_le_of_dist_ge hAB hG_pos (by linarith)
              (Or.inr hgt_B)).trans hexp_tail
  -- Integrate the difference over `[T₁ / 2, 3 * T₁]`
  have hc_win : Continuous (gaussianWindow A B G) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_gaussianWindow A B hG_pos t).continuousAt
  have hint_wm : IntervalIntegrable (fun t ↦ gaussianWindow A B G t * mainDensity t)
      volume (T₁ / 2) (3 * T₁) := by
    refine (hc_win.continuousOn.mul ?_).intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hint_im : IntervalIntegrable (fun t ↦ ind t * mainDensity t)
      volume (T₁ / 2) (3 * T₁) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have heq : (fun t ↦ ind t * mainDensity t) =
        Set.indicator (Set.Ioc T₁ (2 * T₁)) mainDensity := by
      ext t
      dsimp only [ind]
      by_cases h : t ∈ Set.Ioc T₁ (2 * T₁)
      · simp [h]
      · simp [h]
    rw [heq]
    exact (hc_main_Icc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
      measurableSet_Ioc
  rw [hHL_int, ← intervalIntegral.integral_sub hint_wm hint_im,
    intervalIntegral.integral_of_le hab]
  let maj : ℝ → ℝ := fun t ↦
    (M_dens * Real.log T₁) *
      (2 * T₁ ^ (-2 : ℝ) + Set.indicator J₁ 1 t + Set.indicator J₂ 1 t)
  have hJ1_sub : J₁ ⊆ Set.Ioc (T₁ / 2) (3 * T₁) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ2_sub : J₂ ⊆ Set.Ioc (T₁ / 2) (3 * T₁) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hint_J1 : IntegrableOn (Set.indicator J₁ (1 : ℝ → ℝ))
      (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
    (integrableOn_const (hs := by simp)).indicator measurableSet_Icc
  have hint_J2 : IntegrableOn (Set.indicator J₂ (1 : ℝ → ℝ))
      (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
    (integrableOn_const (hs := by simp)).indicator measurableSet_Icc
  have hint_cJ1 : IntegrableOn (fun t ↦ 2 * T₁ ^ (-2 : ℝ) + Set.indicator J₁ 1 t)
      (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
    (integrableOn_const (hs := by simp)).add hint_J1
  have hint_sum3 : IntegrableOn
      (fun t ↦ 2 * T₁ ^ (-2 : ℝ) + Set.indicator J₁ 1 t + Set.indicator J₂ 1 t)
      (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
    hint_cJ1.add hint_J2
  have hint_maj : IntegrableOn maj (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
    hint_sum3.const_mul _
  have hdiff_int : IntegrableOn
      (fun t ↦ gaussianWindow A B G t * mainDensity t - ind t * mainDensity t)
      (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (hint_wm.sub hint_im)
  have hnorm_le := (Real.norm_eq_abs _).symm.trans_le
    ((norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hdiff_int.norm hint_maj measurableSet_Ioc fun t ht ↦ by
        have ht_Icc := Set.Ioc_subset_Icc_self ht
        rw [Real.norm_eq_abs, show gaussianWindow A B G t * mainDensity t -
          ind t * mainDensity t = (gaussianWindow A B G t - ind t) * mainDensity t by ring,
          abs_mul, mul_comm]
        exact mul_le_mul (hmain_bd t ht_Icc) (hdiff_pt t ht_Icc) (abs_nonneg _) (by positivity)))
  -- Evaluate `∫ t in Ioc (T₁ / 2) (3 * T₁), maj t`
  dsimp only [maj] at hnorm_le
  rw [integral_const_mul,
    integral_add (f := fun t ↦ 2 * T₁ ^ (-2 : ℝ) + Set.indicator J₁ 1 t)
      (g := Set.indicator J₂ 1) hint_cJ1 hint_J2,
    integral_add (f := fun _ ↦ 2 * T₁ ^ (-2 : ℝ))
      (g := Set.indicator J₁ 1) (integrableOn_const (hs := by simp)) hint_J1,
    setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul,
    setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hJ1_sub,
    setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hJ2_sub] at hnorm_le
  simp_rw [Pi.one_apply] at hnorm_le
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one,
    setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul, mul_one] at hnorm_le
  have htail_val : (M_dens * Real.log T₁) * ((3 * T₁ - T₁ / 2) * (2 * T₁ ^ (-2 : ℝ))) ≤
      6 * M_dens := by
    have hlog_le_T : Real.log T₁ ≤ T₁ := (Real.log_le_sub_one_of_pos hT₁_pos).trans (by linarith)
    have hlen : 3 * T₁ - T₁ / 2 ≤ 3 * T₁ := by linarith
    have halg : T₁ * (T₁ * T₁ ^ (-2 : ℝ)) = 1 := by
      rw [← mul_assoc, ← sq, ← Real.rpow_two, ← Real.rpow_add hT₁_pos]
      norm_num
    have hM_nn : 0 ≤ M_dens := by
      dsimp only [M_dens, C_γ]
      positivity
    calc (M_dens * Real.log T₁) * ((3 * T₁ - T₁ / 2) * (2 * T₁ ^ (-2 : ℝ)))
        ≤ (M_dens * T₁) * ((3 * T₁) * (2 * T₁ ^ (-2 : ℝ))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hlog_le_T hM_nn)
            (mul_le_mul_of_nonneg_right hlen (by positivity))
            (by positivity) (mul_nonneg hM_nn hT₁_pos.le)
      _ = 6 * M_dens * (T₁ * (T₁ * T₁ ^ (-2 : ℝ))) := by ring
      _ = 6 * M_dens := by rw [halg, mul_one]
  have hwidths : (T₁ + 2 * Δ - (T₁ - 2 * Δ)) + (2 * T₁ + 2 * Δ - (2 * T₁ - 2 * Δ)) = 8 * Δ := by
    ring
  refine hnorm_le.trans ?_
  have hsplit_m : (M_dens * Real.log T₁) *
      ((3 * T₁ - T₁ / 2) * (2 * T₁ ^ (-2 : ℝ)) + (T₁ + 2 * Δ - (T₁ - 2 * Δ)) +
        (2 * T₁ + 2 * Δ - (2 * T₁ - 2 * Δ))) =
      (M_dens * Real.log T₁) * ((3 * T₁ - T₁ / 2) * (2 * T₁ ^ (-2 : ℝ))) +
        8 * M_dens * (Δ * Real.log T₁) := by
    linear_combination (M_dens * Real.log T₁) * hwidths
  rw [hsplit_m]
  have hM_nn : 0 ≤ M_dens := by
    dsimp only [M_dens, C_γ]
    positivity
  have hΔlog_nn : 0 ≤ Δ * Real.log T₁ := by positivity
  have hprod_nn : 0 ≤ M_dens * (Δ * Real.log T₁) := mul_nonneg hM_nn hΔlog_nn
  have hrhs_eq : 16 * (3 + |2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)|) *
      (1 + G * L₁ * Real.log T₁) =
      16 * M_dens + 16 * (M_dens * (Δ * Real.log T₁)) := by
    dsimp only [M_dens, C_γ, Δ]
    ring
  rw [hrhs_eq]
  linarith only [htail_val, hM_nn, hprod_nn]

/-! ### 4. Dyadic Block Bound and Telescoping Proof of Balasubramanian's Theorem -/

private lemma exists_zetaMeanSq_le_mul_log_coarse :
    ∃ C_HL : ℝ, 0 < C_HL ∧ ∀ X : ℝ, 1200 ≤ X → zetaMeanSq X ≤ C_HL * (X * Real.log X) := by
  obtain ⟨C_hl_raw, hC_hl_ev⟩ := hardyLittlewood_ingham_secondMoment.bound
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hC_hl_ev
  let X_top : ℝ := max X₀ 1200
  have hcont_ms : Continuous zetaMeanSq := continuous_zetaMeanSq
  obtain ⟨M_init, hM_init⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) X_top) hcont_ms.continuousOn
  let C_HL : ℝ := max M_init 0 + max C_hl_raw 0 +
    (1 + |2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)|) + 1
  have hC_HL_pos : 0 < C_HL := by
    dsimp only [C_HL]
    positivity
  refine ⟨C_HL, hC_HL_pos, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have he : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) he
  have hXlog_ge1 : 1 ≤ X * Real.log X :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hX]) hlogX_ge1
  rcases le_or_gt X X_top with hle_top | hgt_top
  · have hb := hM_init X ⟨hX_pos.le, hle_top⟩
    rw [Real.norm_eq_abs] at hb
    have h1 : zetaMeanSq X ≤ max M_init 0 := (le_abs_self _).trans (hb.trans (le_max_left _ _))
    have h2 : max M_init 0 ≤ C_HL := by
      dsimp only [C_HL]
      have habs_nn := abs_nonneg (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi))
      linarith [le_max_right C_hl_raw 0, habs_nn]
    exact h1.trans (h2.trans (le_mul_of_one_le_right hC_HL_pos.le hXlog_ge1))
  · have hge_X₀ : X₀ ≤ X := (le_max_left _ _).trans hgt_top.le
    have hb := hX₀ X hge_X₀
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb
    have hdiff_le : zetaMeanSq X - hardyLittlewoodMain X ≤
        max C_hl_raw 0 * (X * Real.log X) := by
      have h1 : zetaMeanSq X - hardyLittlewoodMain X ≤
          C_hl_raw * (X ^ (1 / 2 : ℝ) * Real.log X) :=
        (le_abs_self _).trans hb
      have hxhalf : X ^ (1 / 2 : ℝ) ≤ X := by
        calc X ^ (1 / 2 : ℝ) ≤ X ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = X := Real.rpow_one X
      exact h1.trans (mul_le_mul (le_max_left _ _)
        (mul_le_mul_of_nonneg_right hxhalf (by linarith)) (by positivity) (le_max_right _ _))
    have hHL_le : hardyLittlewoodMain X ≤
        (1 + |2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)|) *
          (X * Real.log X) := by
      rw [hardyLittlewoodMain_def]
      have hc_abs := le_abs_self (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi))
      have hX_le_Xlog : X ≤ X * Real.log X := le_mul_of_one_le_right hX_pos.le hlogX_ge1
      have hm := (mul_le_mul_of_nonneg_right hc_abs hX_pos.le).trans
        (mul_le_mul_of_nonneg_left hX_le_Xlog (abs_nonneg _))
      linarith
    have hM_nn : 0 ≤ max M_init 0 * (X * Real.log X) :=
      mul_nonneg (le_max_right M_init 0) (by positivity)
    have hexp_HL : C_HL * (X * Real.log X) =
        max M_init 0 * (X * Real.log X) +
          max C_hl_raw 0 * (X * Real.log X) +
          (1 + |2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)|) *
            (X * Real.log X) +
          (X * Real.log X) := by
      dsimp only [C_HL]
      ring
    rw [hexp_HL]
    linarith only [hdiff_le, hHL_le, hM_nn, hXlog_ge1]

private lemma dyadic_window_scales_le {δ ε T₁ : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 48) (h4ε_le_δ : 4 * ε ≤ δ)
    (hT₁_cut : (192 : ℝ) ^ (4 : ℕ) ≤ T₁) :
    let G : ℝ := T₁ ^ ((1 / 3 : ℝ) + ε)
    let L₁ : ℝ := 4 * √(Real.log T₁)
    1 ≤ G ∧ 1 ≤ L₁ ∧ 16 * Real.log T₁ ≤ L₁ ^ 2 ∧ L₁ / G ≤ 1 / 4 ∧ G * L₁ ≤ T₁ / 8 ∧
      √(T₁ * L₁ / G) * Real.log T₁ +
        T₁ ^ (1 / 4 : ℝ) * Real.log T₁ +
        G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁ ≤
        (√(8 / ε) * (2 / ε) + 24) * T₁ ^ ((1 / 3 : ℝ) + δ) ∧
      1 + G * L₁ * Real.log T₁ ≤ (1 + 16 / ε ^ 2) * T₁ ^ ((1 / 3 : ℝ) + δ) := by
  have hT₁_400 : 400 ≤ T₁ := le_trans (by norm_num) hT₁_cut
  have hT₁_pos : 0 < T₁ := by linarith
  have hlog_T₁_ge1 : 1 ≤ Real.log T₁ := by
    have he : Real.exp 1 ≤ T₁ := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T₁ := Real.log_le_log (Real.exp_pos 1) he
  set G : ℝ := T₁ ^ ((1 / 3 : ℝ) + ε)
  set L₁ : ℝ := 4 * √(Real.log T₁)
  set Δ : ℝ := G * L₁
  have hG_ge1 : 1 ≤ G := Real.one_le_rpow (by linarith) (by positivity)
  have hL₁_ge1 : 1 ≤ L₁ := by
    dsimp only [L₁]
    have h1 : 1 ≤ √(Real.log T₁) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hlog_T₁_ge1
    linarith
  have hL₁_sq : 16 * Real.log T₁ ≤ L₁ ^ 2 := by
    dsimp only [L₁]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hlog_12 : Real.log T₁ ≤ 12 * T₁ ^ (1 / 12 : ℝ) := by
    have h := log_le_inv_mul_rpow hT₁_pos (by norm_num : (0 : ℝ) < 1 / 12)
    norm_num at h
    exact h
  have hsqrt_log_le : √(Real.log T₁) ≤ Real.log T₁ := by
    conv_rhs => rw [← Real.sqrt_sq (by linarith only [hlog_T₁_ge1] : 0 ≤ Real.log T₁)]
    exact Real.sqrt_le_sqrt (by
      rw [sq]
      exact le_mul_of_one_le_right (by linarith only [hlog_T₁_ge1]) hlog_T₁_ge1)
  have hL₁_12 : L₁ ≤ 48 * T₁ ^ (1 / 12 : ℝ) := by
    dsimp only [L₁]
    linarith
  have hLG_q : L₁ / G ≤ 1 / 4 := by
    have hG_lb : T₁ ^ (1 / 3 : ℝ) ≤ G :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h1 : L₁ / G ≤ (48 * T₁ ^ (1 / 12 : ℝ)) / T₁ ^ (1 / 3 : ℝ) :=
      div_le_div₀ (by positivity) hL₁_12 (by positivity) hG_lb
    have halg : (48 * T₁ ^ (1 / 12 : ℝ)) / T₁ ^ (1 / 3 : ℝ) = 48 * T₁ ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hT₁_pos.le, mul_assoc, ← Real.rpow_add hT₁_pos]
      norm_num
    have ht_14 : T₁ ^ (-(1 / 4 : ℝ)) ≤ (192 : ℝ)⁻¹ := by
      refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hT₁_cut (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast (192 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc L₁ / G ≤ 48 * T₁ ^ (-(1 / 4 : ℝ)) := h1.trans_eq halg
      _ ≤ 48 * (192 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left ht_14 (by norm_num)
      _ = 1 / 4 := by norm_num
  have hGL_8 : G * L₁ ≤ T₁ / 8 := by
    have hG_ub : G ≤ T₁ ^ (5 / 12 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h1 : G * L₁ ≤ T₁ ^ (5 / 12 : ℝ) * (48 * T₁ ^ (1 / 12 : ℝ)) :=
      mul_le_mul hG_ub hL₁_12 (by positivity) (by positivity)
    have halg : T₁ ^ (5 / 12 : ℝ) * (48 * T₁ ^ (1 / 12 : ℝ)) = 48 * T₁ ^ (1 / 2 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hT₁_pos]
      norm_num
    have h384 : (384 : ℝ) ^ (2 : ℕ) ≤ T₁ := le_trans (by norm_num) hT₁_cut
    have hsq_le : 384 ≤ T₁ ^ (1 / 2 : ℝ) := by
      calc (384 : ℝ) = ((384 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ T₁ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h384 (by norm_num)
    have hhalf : 48 * T₁ ^ (1 / 2 : ℝ) ≤ T₁ / 8 := by
      have ht_split : T₁ = T₁ ^ (1 / 2 : ℝ) * T₁ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hT₁_pos]
        norm_num
      have hmul : 384 * T₁ ^ (1 / 2 : ℝ) ≤ T₁ := by
        conv_rhs => rw [ht_split]
        exact mul_le_mul_of_nonneg_right hsq_le (by positivity)
      linarith only [hmul]
    exact (h1.trans_eq halg).trans hhalf
  have hlog_ε : Real.log T₁ ≤ (2 / ε) * T₁ ^ (ε / 2) := by
    have h := log_le_inv_mul_rpow hT₁_pos (half_pos hε_pos)
    rwa [inv_div] at h
  have hδ_pos : 0 < δ := by linarith
  have herr_scale : √(T₁ * L₁ / G) * Real.log T₁ +
      T₁ ^ (1 / 4 : ℝ) * Real.log T₁ +
      G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁ ≤
      (√(8 / ε) * (2 / ε) + 24) * T₁ ^ ((1 / 3 : ℝ) + δ) := by
    have hs1 : √(T₁ * L₁ / G) * Real.log T₁ ≤
        (√(8 / ε) * (2 / ε)) * T₁ ^ ((1 / 3 : ℝ) + δ) := by
      have hG_lb : T₁ ^ (1 / 3 : ℝ) ≤ G :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hL_ub : L₁ ≤ (8 / ε) * T₁ ^ (ε / 2) := by
        dsimp only [L₁]
        calc 4 * √(Real.log T₁) ≤ 4 * Real.log T₁ := by linarith
          _ ≤ 4 * ((2 / ε) * T₁ ^ (ε / 2)) := mul_le_mul_of_nonneg_left hlog_ε (by norm_num)
          _ = (8 / ε) * T₁ ^ (ε / 2) := by ring
      have hrad : T₁ * L₁ / G ≤ (8 / ε) * T₁ ^ ((2 / 3 : ℝ) + ε / 2) := by
        calc T₁ * L₁ / G ≤ (T₁ * ((8 / ε) * T₁ ^ (ε / 2))) / T₁ ^ (1 / 3 : ℝ) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hL_ub hT₁_pos.le) (by positivity) hG_lb
          _ = (8 / ε) * (T₁ ^ (1 : ℝ) * T₁ ^ (ε / 2) * T₁ ^ (-(1 / 3 : ℝ))) := by
              rw [Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hT₁_pos.le]
              ring
          _ = (8 / ε) * T₁ ^ ((2 / 3 : ℝ) + ε / 2) := by
              rw [← Real.rpow_add hT₁_pos, ← Real.rpow_add hT₁_pos]
              congr 2
              ring
      have hsq_rad : √(T₁ * L₁ / G) ≤ √(8 / ε) * T₁ ^ ((1 / 3 : ℝ) + ε / 4) := by
        calc √(T₁ * L₁ / G) ≤ √((8 / ε) * T₁ ^ ((2 / 3 : ℝ) + ε / 2)) := Real.sqrt_le_sqrt hrad
          _ = √(8 / ε) * T₁ ^ ((1 / 3 : ℝ) + ε / 4) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T₁ ^ _),
                ← Real.rpow_mul hT₁_pos.le]
              congr 2
              ring
      calc √(T₁ * L₁ / G) * Real.log T₁
          ≤ (√(8 / ε) * T₁ ^ ((1 / 3 : ℝ) + ε / 4)) * ((2 / ε) * T₁ ^ (ε / 2)) :=
            mul_le_mul hsq_rad hlog_ε (by linarith) (by positivity)
        _ = (√(8 / ε) * (2 / ε)) * (T₁ ^ ((1 / 3 : ℝ) + ε / 4) * T₁ ^ (ε / 2)) := by ring
        _ = (√(8 / ε) * (2 / ε)) * T₁ ^ ((1 / 3 : ℝ) + 3 * ε / 4) := by
            rw [← Real.rpow_add hT₁_pos]
            congr 2
            ring
        _ ≤ (√(8 / ε) * (2 / ε)) * T₁ ^ ((1 / 3 : ℝ) + δ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
    have hs2 : T₁ ^ (1 / 4 : ℝ) * Real.log T₁ ≤ 12 * T₁ ^ ((1 / 3 : ℝ) + δ) := by
      calc T₁ ^ (1 / 4 : ℝ) * Real.log T₁
          ≤ T₁ ^ (1 / 4 : ℝ) * (12 * T₁ ^ (1 / 12 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_12 (by positivity)
        _ = 12 * (T₁ ^ (1 / 4 : ℝ) * T₁ ^ (1 / 12 : ℝ)) := by ring
        _ = 12 * T₁ ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_add hT₁_pos]
            norm_num
        _ ≤ 12 * T₁ ^ ((1 / 3 : ℝ) + δ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num)
    have hs3 : G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁ ≤ 12 * T₁ ^ ((1 / 3 : ℝ) + δ) := by
      have hG_half : G * T₁ ^ (-(1 / 2 : ℝ)) ≤ T₁ ^ (-(1 / 12 : ℝ)) := by
        dsimp only [G]
        rw [← Real.rpow_add hT₁_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁
          ≤ T₁ ^ (-(1 / 12 : ℝ)) * (12 * T₁ ^ (1 / 12 : ℝ)) :=
            mul_le_mul hG_half hlog_12 (by linarith) (by positivity)
        _ = 12 * (T₁ ^ (-(1 / 12 : ℝ)) * T₁ ^ (1 / 12 : ℝ)) := by ring
        _ = 12 := by
            rw [← Real.rpow_add hT₁_pos]
            norm_num
        _ ≤ 12 * T₁ ^ ((1 / 3 : ℝ) + δ) :=
            le_mul_of_one_le_right (by norm_num)
              (Real.one_le_rpow (by linarith) (by positivity))
    linarith
  have hΔlog_scale : 1 + Δ * Real.log T₁ ≤ (1 + 16 / ε ^ 2) * T₁ ^ ((1 / 3 : ℝ) + δ) := by
    have h1_le : 1 ≤ T₁ ^ ((1 / 3 : ℝ) + δ) := Real.one_le_rpow (by linarith) (by positivity)
    have hL_ub : L₁ ≤ (8 / ε) * T₁ ^ (ε / 2) := by
      dsimp only [L₁]
      calc 4 * √(Real.log T₁) ≤ 4 * Real.log T₁ := by linarith
        _ ≤ 4 * ((2 / ε) * T₁ ^ (ε / 2)) := mul_le_mul_of_nonneg_left hlog_ε (by norm_num)
        _ = (8 / ε) * T₁ ^ (ε / 2) := by ring
    have hΔ_bd : Δ * Real.log T₁ ≤ (16 / ε ^ 2) * T₁ ^ ((1 / 3 : ℝ) + δ) := by
      dsimp only [Δ, G]
      calc T₁ ^ ((1 / 3 : ℝ) + ε) * L₁ * Real.log T₁
          ≤ T₁ ^ ((1 / 3 : ℝ) + ε) * ((8 / ε) * T₁ ^ (ε / 2)) * ((2 / ε) * T₁ ^ (ε / 2)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hL_ub (by positivity))
              hlog_ε (by linarith) (by positivity)
        _ = (16 / ε ^ 2) * (T₁ ^ ((1 / 3 : ℝ) + ε) * T₁ ^ (ε / 2) * T₁ ^ (ε / 2)) := by
            field_simp [hε_pos.ne']
            ring
        _ = (16 / ε ^ 2) * T₁ ^ ((1 / 3 : ℝ) + 2 * ε) := by
            rw [← Real.rpow_add hT₁_pos, ← Real.rpow_add hT₁_pos]
            congr 2
            ring
        _ ≤ (16 / ε ^ 2) * T₁ ^ ((1 / 3 : ℝ) + δ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
    linarith
  exact ⟨hG_ge1, hL₁_ge1, hL₁_sq, hLG_q, hGL_8, herr_scale, hΔlog_scale⟩

private lemma exists_dyadic_block_secondMoment_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C_blk : ℝ), 0 < C_blk ∧ ∀ T₁ : ℝ, (192 : ℝ) ^ (4 : ℕ) ≤ T₁ →
      |(zetaMeanSq (2 * T₁) - hardyLittlewoodMain (2 * T₁)) -
        (zetaMeanSq T₁ - hardyLittlewoodMain T₁)| ≤
        C_blk * T₁ ^ ((1 / 3 : ℝ) + δ) := by
  obtain ⟨C_sm, hC_sm, hsm_bd⟩ := exists_abs_windowed_zeta_sq_sub_mainDensity_le
  obtain ⟨C_HL, hC_HL_pos, hzetaMeanSq_coarse⟩ := exists_zetaMeanSq_le_mul_log_coarse
  let ε : ℝ := min δ (1 / 12) / 4
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    positivity
  have hε_le : ε ≤ 1 / 48 := by
    dsimp only [ε]
    have h1 : min δ (1 / 12) ≤ 1 / 12 := min_le_right _ _
    linarith
  have h4ε_le_δ : 4 * ε ≤ δ := by
    dsimp only [ε]
    have h1 : min δ (1 / 12) ≤ δ := min_le_left _ _
    linarith
  let C_γ : ℝ := 3 + |2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)|
  let C_blk : ℝ := C_sm * (√(8 / ε) * (2 / ε) + 24) +
    16 * C_γ * (1 + 16 / ε ^ 2) + 12 * C_HL + 1
  refine ⟨C_blk, by positivity, fun T₁ hT₁_cut ↦ ?_⟩
  have hT₁_400 : 400 ≤ T₁ := le_trans (by norm_num) hT₁_cut
  have hT₁_pos : 0 < T₁ := by linarith
  set G : ℝ := T₁ ^ ((1 / 3 : ℝ) + ε)
  set L₁ : ℝ := 4 * √(Real.log T₁)
  set Δ : ℝ := G * L₁
  obtain ⟨hG_ge1, hL₁_ge1, hL₁_sq, hLG_q, hGL_8, herr_scale, hΔlog_scale⟩ :=
    dyadic_window_scales_le hε_pos hε_le h4ε_le_δ hT₁_cut
  have hG_pos : 0 < G := by linarith
  -- Apply windowed asymptotic and main-term comparison to `W_-` and `W_+`
  let f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
  have hf_cont : Continuous f := continuous_norm_riemannZeta_half_add_mul_I_sq
  have hab : T₁ / 2 ≤ 3 * T₁ := by linarith
  -- Coarse tail bound `2 * T₁ ^ (-2) * ∫_{T₁/2}^{3*T₁} f ≤ 12 * C_HL`
  have htail_f : 2 * T₁ ^ (-2 : ℝ) * (∫ t in (T₁ / 2)..(3 * T₁), f t) ≤ 12 * C_HL := by
    have hf_sub : (∫ t in (T₁ / 2)..(3 * T₁), f t) ≤ zetaMeanSq (3 * T₁) := by
      rw [zetaMeanSq_def, intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_of_le (by linarith)]
      have hsub_set : Set.Ioc (T₁ / 2) (3 * T₁) ⊆ Set.Ioc 0 (3 * T₁) :=
        fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
      exact setIntegral_mono_set (hf_cont.integrableOn_Ioc)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (ae_of_all _ hsub_set)
    have hms_3 := hzetaMeanSq_coarse (3 * T₁) (by linarith)
    have hlog3 : Real.log (3 * T₁) ≤ 2 * T₁ := by
      have h1 : Real.log (3 * T₁) ≤ 2 * Real.log T₁ := by
        have h3 : 3 * T₁ ≤ T₁ ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by linarith only [hT₁_400]) hT₁_pos.le
        calc Real.log (3 * T₁) ≤ Real.log (T₁ ^ 2) := Real.log_le_log (by positivity) h3
          _ = 2 * Real.log T₁ := by
              rw [Real.log_pow]
              ring
      have h2 : Real.log T₁ ≤ T₁ := (Real.log_le_sub_one_of_pos hT₁_pos).trans (by linarith)
      linarith
    have hprod_le : (3 * T₁) * Real.log (3 * T₁) ≤ 6 * T₁ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hlog3 (by positivity : 0 ≤ 3 * T₁)
      linarith
    have halg : 2 * T₁ ^ (-2 : ℝ) * (C_HL * (6 * T₁ ^ 2)) = 12 * C_HL := by
      have ht2 : T₁ ^ (-2 : ℝ) * T₁ ^ 2 = 1 := by
        rw [← Real.rpow_two, ← Real.rpow_add hT₁_pos]
        norm_num
      calc 2 * T₁ ^ (-2 : ℝ) * (C_HL * (6 * T₁ ^ 2))
          = 12 * C_HL * (T₁ ^ (-2 : ℝ) * T₁ ^ 2) := by ring
        _ = 12 * C_HL := by rw [ht2, mul_one]
    calc 2 * T₁ ^ (-2 : ℝ) * (∫ t in (T₁ / 2)..(3 * T₁), f t)
        ≤ 2 * T₁ ^ (-2 : ℝ) * (C_HL * (6 * T₁ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hf_sub.trans (hms_3.trans (mul_le_mul_of_nonneg_left hprod_le hC_HL_pos.le)))
            (by positivity)
      _ = 12 * C_HL := halg
  have hexp_tail : √2 * Real.exp (-(L₁ ^ 2 / 2)) ≤ 2 * T₁ ^ (-2 : ℝ) := by
    have hsqrt2 : √2 ≤ (2 : ℝ) := by
      rw [← Real.sqrt_sq zero_le_two]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hexp_le : Real.exp (-(L₁ ^ 2 / 2)) ≤ T₁ ^ (-2 : ℝ) := by
      have hlog_nn : 0 ≤ Real.log T₁ := Real.log_nonneg (by linarith only [hT₁_400])
      rw [Real.rpow_def_of_pos hT₁_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hL₁_sq, hlog_nn])
    exact mul_le_mul hsqrt2 hexp_le (Real.exp_pos _).le zero_le_two
  -- Upper sandwich via `W_+ = gaussianWindow (T₁ - Δ) (2 * T₁ + Δ) G`
  let A_up : ℝ := T₁ - Δ
  let B_up : ℝ := 2 * T₁ + Δ
  have hAB_up : A_up ≤ B_up := by
    dsimp only [A_up, B_up, Δ]
    have hΔ0 : 0 ≤ G * L₁ := by positivity
    linarith only [hT₁_pos, hΔ0]
  have hA_up_lo : 3 * T₁ / 4 ≤ A_up := by
    dsimp only [A_up, Δ]
    linarith [hGL_8]
  have hB_up_hi : B_up ≤ 9 * T₁ / 4 := by
    dsimp only [B_up, Δ]
    linarith [hGL_8]
  have hsm_up := hsm_bd T₁ A_up B_up G L₁ hT₁_400 hA_up_lo hAB_up hB_up_hi
    hG_ge1 hL₁_ge1 hLG_q hGL_8 hL₁_sq
  have hA_up_dist : |A_up - T₁| ≤ G * L₁ := by
    dsimp only [A_up, Δ]
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  have hB_up_dist : |B_up - 2 * T₁| ≤ G * L₁ := by
    dsimp only [B_up, Δ]
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have hmain_up := abs_windowed_mainDensity_sub_hardyLittlewood_le hT₁_400 hG_ge1 hL₁_ge1
    hGL_8 hL₁_sq (A := A_up) (B := B_up) hA_up_dist hB_up_dist
  have hIoc_sub : Set.Ioc T₁ (2 * T₁) ⊆ Set.Ioc (T₁ / 2) (3 * T₁) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hint_f_sub_up : (∫ t in T₁..(2 * T₁), f t) ≤
      (∫ t in (T₁ / 2)..(3 * T₁), gaussianWindow A_up B_up G t * f t) + 12 * C_HL := by
    have hc_wup : Continuous (gaussianWindow A_up B_up G) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_gaussianWindow A_up B_up hG_pos t).continuousAt
    let ind : ℝ → ℝ := Set.indicator (Set.Ioc T₁ (2 * T₁)) f
    have hind_eq : (∫ t in T₁..(2 * T₁), f t) = ∫ t in (T₁ / 2)..(3 * T₁), ind t := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hab,
        setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hIoc_sub]
    rw [hind_eq]
    have hint_ind : IntegrableOn ind (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
      (hf_cont.integrableOn_Ioc).indicator measurableSet_Ioc
    have hint_wf : IntegrableOn (fun t ↦ gaussianWindow A_up B_up G t * f t)
        (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
      (hc_wup.mul hf_cont).integrableOn_Ioc
    have hint_cf : IntegrableOn (fun t ↦ 2 * T₁ ^ (-2 : ℝ) * f t)
        (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
      (hf_cont.const_mul _).integrableOn_Ioc
    have hint_rhs : IntegrableOn
        (fun t ↦ gaussianWindow A_up B_up G t * f t + 2 * T₁ ^ (-2 : ℝ) * f t)
        (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
      hint_wf.add hint_cf
    have hmono := setIntegral_mono_on hint_ind hint_rhs measurableSet_Ioc fun t _ ↦ by
      dsimp only [ind]
      by_cases ht_in : t ∈ Set.Ioc T₁ (2 * T₁)
      · rw [Set.indicator_of_mem ht_in]
        have hlo_t : A_up + G * L₁ ≤ t := by
          dsimp only [A_up, Δ]
          linarith [ht_in.1]
        have hhi_t : t ≤ B_up - G * L₁ := by
          dsimp only [B_up, Δ]
          linarith [ht_in.2]
        have hw_lo := one_sub_le_gaussianWindow (A := A_up) (B := B_up) hG_pos (L₀ := L₁)
          (by linarith) hlo_t hhi_t
        have hsum_w : 1 ≤ gaussianWindow A_up B_up G t + 2 * T₁ ^ (-2 : ℝ) := by
          linarith [hexp_tail]
        calc f t = 1 * f t := (one_mul _).symm
          _ ≤ (gaussianWindow A_up B_up G t + 2 * T₁ ^ (-2 : ℝ)) * f t :=
              mul_le_mul_of_nonneg_right hsum_w (sq_nonneg _)
          _ = gaussianWindow A_up B_up G t * f t + 2 * T₁ ^ (-2 : ℝ) * f t := add_mul _ _ _
      · rw [Set.indicator_of_notMem ht_in]
        exact add_nonneg
          (mul_nonneg (gaussianWindow_nonneg hAB_up hG_pos t) (sq_nonneg _))
          (mul_nonneg (by positivity) (sq_nonneg _))
    rw [integral_add (f := fun t ↦ gaussianWindow A_up B_up G t * f t)
      (g := fun t ↦ 2 * T₁ ^ (-2 : ℝ) * f t) hint_wf hint_cf, integral_const_mul,
      ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hab] at hmono
    linarith only [hmono, htail_f]
  -- Lower sandwich via `W_- = gaussianWindow (T₁ + Δ) (2 * T₁ - Δ) G`
  let A_dn : ℝ := T₁ + Δ
  let B_dn : ℝ := 2 * T₁ - Δ
  have hAB_dn : A_dn ≤ B_dn := by
    dsimp only [A_dn, B_dn, Δ]
    linarith [hGL_8]
  have hA_dn_lo : 3 * T₁ / 4 ≤ A_dn := by
    dsimp only [A_dn, Δ]
    have hΔ0 : 0 ≤ G * L₁ := by positivity
    linarith
  have hB_dn_hi : B_dn ≤ 9 * T₁ / 4 := by
    dsimp only [B_dn, Δ]
    have hΔ0 : 0 ≤ G * L₁ := by positivity
    linarith
  have hsm_dn := hsm_bd T₁ A_dn B_dn G L₁ hT₁_400 hA_dn_lo hAB_dn hB_dn_hi
    hG_ge1 hL₁_ge1 hLG_q hGL_8 hL₁_sq
  have hA_dn_dist : |A_dn - T₁| ≤ G * L₁ := by
    dsimp only [A_dn, Δ]
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have hB_dn_dist : |B_dn - 2 * T₁| ≤ G * L₁ := by
    dsimp only [B_dn, Δ]
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  have hmain_dn := abs_windowed_mainDensity_sub_hardyLittlewood_le hT₁_400 hG_ge1 hL₁_ge1
    hGL_8 hL₁_sq (A := A_dn) (B := B_dn) hA_dn_dist hB_dn_dist
  have hint_f_sub_dn : (∫ t in (T₁ / 2)..(3 * T₁), gaussianWindow A_dn B_dn G t * f t) ≤
      (∫ t in T₁..(2 * T₁), f t) + 12 * C_HL := by
    have hc_wdn : Continuous (gaussianWindow A_dn B_dn G) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_gaussianWindow A_dn B_dn hG_pos t).continuousAt
    let ind : ℝ → ℝ := Set.indicator (Set.Ioc T₁ (2 * T₁)) f
    have hind_eq : (∫ t in T₁..(2 * T₁), f t) = ∫ t in (T₁ / 2)..(3 * T₁), ind t := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hab,
        setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hIoc_sub]
    rw [hind_eq]
    have hint_lhs : IntegrableOn (fun t ↦ gaussianWindow A_dn B_dn G t * f t)
        (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
      (hc_wdn.mul hf_cont).integrableOn_Ioc
    have hint_ind : IntegrableOn ind (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
      (hf_cont.integrableOn_Ioc).indicator measurableSet_Ioc
    have hint_cf : IntegrableOn (fun t ↦ 2 * T₁ ^ (-2 : ℝ) * f t)
        (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
      (hf_cont.const_mul _).integrableOn_Ioc
    have hint_rhs : IntegrableOn (fun t ↦ ind t + 2 * T₁ ^ (-2 : ℝ) * f t)
        (Set.Ioc (T₁ / 2) (3 * T₁)) volume :=
      hint_ind.add hint_cf
    have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun t _ ↦ by
      dsimp only [ind]
      by_cases ht_in : t ∈ Set.Ioc T₁ (2 * T₁)
      · rw [Set.indicator_of_mem ht_in]
        have hw1 := gaussianWindow_le_one hAB_dn hG_pos t
        have hle_f : gaussianWindow A_dn B_dn G t * f t ≤ f t :=
          (mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)).trans_eq (one_mul _)
        exact hle_f.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))
      · rw [Set.indicator_of_notMem ht_in, zero_add]
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht_in
        have hw_ext : gaussianWindow A_dn B_dn G t ≤ 2 * T₁ ^ (-2 : ℝ) := by
          rcases ht_in with h1 | h2
          · have hle_a : t ≤ A_dn - G * L₁ := by
              dsimp only [A_dn, Δ]
              linarith
            exact (gaussianWindow_le_of_dist_ge hAB_dn hG_pos (by linarith)
              (Or.inl hle_a)).trans hexp_tail
          · have hge_b : B_dn + G * L₁ ≤ t := by
              dsimp only [B_dn, Δ]
              linarith
            exact (gaussianWindow_le_of_dist_ge hAB_dn hG_pos (by linarith)
              (Or.inr hge_b)).trans hexp_tail
        exact mul_le_mul_of_nonneg_right hw_ext (sq_nonneg _)
    rw [integral_add (f := ind) (g := fun t ↦ 2 * T₁ ^ (-2 : ℝ) * f t) hint_ind hint_cf,
      integral_const_mul, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab] at hmono
    linarith only [hmono, htail_f]
  -- Combine `zetaMeanSq (2 * T₁) - zetaMeanSq T₁ = ∫ t in T₁..(2 * T₁), f t` with both sandwiches
  have hms_diff : zetaMeanSq (2 * T₁) - zetaMeanSq T₁ = ∫ t in T₁..(2 * T₁), f t := by
    rw [zetaMeanSq_def, zetaMeanSq_def, sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable 0 T₁) (hf_cont.intervalIntegrable T₁ (2 * T₁))).symm
  have h1_le_pow : 1 ≤ T₁ ^ ((1 / 3 : ℝ) + δ) := Real.one_le_rpow (by linarith) (by positivity)
  have hC_γ_nn : 0 ≤ 16 * C_γ := by
    dsimp only [C_γ]
    positivity
  have hup_err1 := (le_abs_self _).trans
    (hsm_up.trans (mul_le_mul_of_nonneg_left herr_scale hC_sm.le))
  have hup_err2 := (le_abs_self _).trans
    (hmain_up.trans (mul_le_mul_of_nonneg_left hΔlog_scale hC_γ_nn))
  have hdn_err1 := (neg_le_of_abs_le hsm_dn)
  have hdn_err2 := (neg_le_of_abs_le hmain_dn)
  have hdn_sc1 := mul_le_mul_of_nonneg_left herr_scale hC_sm.le
  have hdn_sc2 := mul_le_mul_of_nonneg_left hΔlog_scale hC_γ_nn
  have hhl_pow : 12 * C_HL ≤ 12 * C_HL * T₁ ^ ((1 / 3 : ℝ) + δ) :=
    le_mul_of_one_le_right (by positivity) h1_le_pow
  dsimp only [mainDensity] at hup_err2 hdn_err2
  dsimp only [f] at hint_f_sub_up hint_f_sub_dn hms_diff
  rw [sub_sub_sub_comm, hms_diff]
  have hpow_pos : 0 < T₁ ^ ((1 / 3 : ℝ) + δ) := Real.rpow_pos_of_pos hT₁_pos _
  have hC_blk_mul : C_blk * T₁ ^ ((1 / 3 : ℝ) + δ) =
      C_sm * ((√(8 / ε) * (2 / ε) + 24) * T₁ ^ ((1 / 3 : ℝ) + δ)) +
        16 * (3 + |2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)|) *
          ((1 + 16 / ε ^ 2) * T₁ ^ ((1 / 3 : ℝ) + δ)) +
        12 * C_HL * T₁ ^ ((1 / 3 : ℝ) + δ) +
        T₁ ^ ((1 / 3 : ℝ) + δ) := by
    dsimp only [C_blk, C_γ]
    rw [add_mul, add_mul, add_mul, one_mul, mul_assoc, mul_assoc]
  rw [hC_blk_mul]
  dsimp only [C_γ] at hup_err2 hdn_sc2
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hint_f_sub_dn, hdn_err1, hdn_err2, hdn_sc1, hdn_sc2, hhl_pow, hpow_pos]
  · linarith only [hint_f_sub_up, hup_err1, hup_err2, hhl_pow, hpow_pos]

/-- Unconditional Balasubramanian `O(T ^ (1 / 3 + δ))` asymptotic for the critical-line mean square
of the Riemann zeta function, for every `δ > 0`. -/
theorem zetaMeanSq_sub_hardyLittlewoodMain_isBigO_one_third_add {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦ zetaMeanSq T - hardyLittlewoodMain T) =O[Filter.atTop]
      fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) := by
  obtain ⟨C_blk, hC_blk, hblk⟩ := exists_dyadic_block_secondMoment_le hδ
  let T_base : ℝ := (192 : ℝ) ^ (4 : ℕ)
  let E : ℝ → ℝ := fun T ↦ zetaMeanSq T - hardyLittlewoodMain T
  have hT_base_ge1 : 1 ≤ T_base := by
    dsimp only [T_base]
    norm_num
  have hE_cont : ContinuousOn E (Set.Icc T_base (2 * T_base)) := by
    refine continuous_zetaMeanSq.continuousOn.sub ?_
    have hfun : hardyLittlewoodMain = fun T ↦
        T * Real.log T + (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) * T :=
      funext hardyLittlewoodMain_def
    rw [hfun]
    exact (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦
      ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t))).add
      (continuousOn_const.mul continuousOn_id)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc T_base (2 * T_base)) hE_cont
  let α : ℝ := (1 / 3 : ℝ) + δ
  have hα_pos : 0 < α := by
    dsimp only [α]
    positivity
  let r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := by
    dsimp only [r]
    positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom_sum : ∀ k : ℕ, ∑ m ∈ Finset.range k, r ^ m ≤ (1 - r)⁻¹ := by
    intro k
    have hind : ∀ n : ℕ, ∑ m ∈ Finset.range n, r ^ m = (1 - r ^ n) / (1 - r) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have hne : 1 - r ≠ 0 := by linarith
        field_simp [hne]
        ring
    rw [hind k, div_eq_mul_inv]
    have hrn : 0 ≤ r ^ k := pow_nonneg hr_pos.le k
    exact (mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (by linarith))
  let C_tot : ℝ := max M₀ 0 + C_blk * (1 - r)⁻¹ + 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, ?_⟩
  filter_upwards [eventually_ge_atTop T_base] with T hT
  have hT_ge1 : 1 ≤ T := hT_base_ge1.trans hT
  have hT_pos : 0 < T := by linarith
  have hT_base_pos : 0 < T_base := by
    dsimp only [T_base]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k : ℕ := ⌊Real.log (T / T_base) / Real.log 2⌋₊
  have hpow_k_le : (2 : ℝ) ^ k ≤ T / T_base := by
    have hq_nn : 0 ≤ Real.log (T / T_base) / Real.log 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div hT_base_pos).mpr hT)) hlog2.le
    have hfl := Nat.floor_le hq_nn
    have hmul := (le_div_iff₀ hlog2).mp hfl
    have hexp := Real.exp_le_exp.mpr hmul
    rwa [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast,
      Real.exp_log (div_pos hT_pos hT_base_pos)] at hexp
  have hlt_pow_succ : T / T_base < (2 : ℝ) ^ (k + 1) := by
    have hlt := Nat.lt_floor_add_one (Real.log (T / T_base) / Real.log 2)
    have hmul := (div_lt_iff₀ hlog2).mp hlt
    have hexp := Real.exp_lt_exp.mpr hmul
    rwa [mul_comm, ← Real.rpow_def_of_pos two_pos, ← Nat.cast_add_one, Real.rpow_natCast,
      Real.exp_log (div_pos hT_pos hT_base_pos)] at hexp
  set u₀ : ℝ := T / (2 : ℝ) ^ k
  have hu₀_Icc : u₀ ∈ Set.Icc T_base (2 * T_base) := by
    dsimp only [u₀]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      exact (le_div_iff₀ hT_base_pos).mp hpow_k_le |> fun h ↦ by linarith
    · rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hT_base_pos).mp hlt_pow_succ
      rw [pow_succ] at h1
      linarith only [h1]
  have htele : E T - E u₀ =
      ∑ m ∈ Finset.range k, (E (2 * (T / (2 : ℝ) ^ (m + 1))) - E (T / (2 : ℝ) ^ (m + 1))) := by
    have hind : ∀ n : ℕ,
        ∑ m ∈ Finset.range n,
          (E (2 * (T / (2 : ℝ) ^ (m + 1))) - E (T / (2 : ℝ) ^ (m + 1))) =
          E T - E (T / (2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : 2 * (T / (2 : ℝ) ^ (n + 1)) = T / (2 : ℝ) ^ n := by
          rw [pow_succ']
          field_simp [ne_of_gt (pow_pos (zero_lt_two' ℝ) n)]
        rw [hstep]
        ring
    exact (hind k).symm
  have hterm_bd : ∀ m ∈ Finset.range k,
      |E (2 * (T / (2 : ℝ) ^ (m + 1))) - E (T / (2 : ℝ) ^ (m + 1))| ≤
        (C_blk * T ^ α) * r ^ m := by
    intro m hm
    have hm1_le : m + 1 ≤ k := Finset.mem_range.mp hm
    have hpow_le : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ one_le_two hm1_le
    have harg_ge : T_base ≤ T / (2 : ℝ) ^ (m + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h := (le_div_iff₀ hT_base_pos).mp (hpow_le.trans hpow_k_le)
      linarith
    have hb := hblk (T / (2 : ℝ) ^ (m + 1)) harg_ge
    have hrpow_div : (T / (2 : ℝ) ^ (m + 1)) ^ α = T ^ α * r ^ (m + 1) := by
      dsimp only [r]
      rw [div_eq_mul_inv, Real.mul_rpow hT_pos.le (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) (m + 1),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
        ← Real.rpow_natCast (_ ^ (-α)) (m + 1), ← Real.rpow_mul zero_le_two]
      congr 2
      ring
    have hr_step : r ^ (m + 1) ≤ r ^ m := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr_pos.le m) hr_lt1.le
    calc |E (2 * (T / (2 : ℝ) ^ (m + 1))) - E (T / (2 : ℝ) ^ (m + 1))|
        ≤ C_blk * (T / (2 : ℝ) ^ (m + 1)) ^ α := hb
      _ = (C_blk * T ^ α) * r ^ (m + 1) := by
          dsimp only [α] at hrpow_div ⊢
          rw [hrpow_div]
          ring
      _ ≤ (C_blk * T ^ α) * r ^ m := mul_le_mul_of_nonneg_left hr_step (by positivity)
  have hsum_bd : |E T - E u₀| ≤ C_blk * (1 - r)⁻¹ * T ^ α := by
    rw [htele]
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd)
    rw [← Finset.mul_sum] at h1
    calc |∑ m ∈ Finset.range k,
            (E (2 * (T / (2 : ℝ) ^ (m + 1))) - E (T / (2 : ℝ) ^ (m + 1)))|
        ≤ (C_blk * T ^ α) * (1 - r)⁻¹ :=
          h1.trans (mul_le_mul_of_nonneg_left (hgeom_sum k) (by positivity))
      _ = C_blk * (1 - r)⁻¹ * T ^ α := by ring
  have hu₀_bd : |E u₀| ≤ max M₀ 0 * T ^ α := by
    have h1 := hM₀ u₀ hu₀_Icc
    rw [Real.norm_eq_abs] at h1
    have hpow_ge1 : 1 ≤ T ^ α := Real.one_le_rpow hT_ge1 hα_pos.le
    calc |E u₀| ≤ max M₀ 0 * 1 := (h1.trans (le_max_left _ _)).trans_eq (mul_one _).symm
      _ ≤ max M₀ 0 * T ^ α := mul_le_mul_of_nonneg_left hpow_ge1 (le_max_right _ _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _)]
  have htri : |E T| ≤ |E T - E u₀| + |E u₀| := by
    have h := abs_add_le (E T - E u₀) (E u₀)
    rwa [sub_add_cancel] at h
  have hTα_nn : 0 ≤ T ^ α := Real.rpow_nonneg hT_pos.le α
  dsimp only [C_tot, E, α] at hsum_bd hu₀_bd htri hTα_nn ⊢
  linarith only [hsum_bd, hu₀_bd, htri, hTα_nn]

end RiemannZeta
