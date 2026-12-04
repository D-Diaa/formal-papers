module

public import PaperLib.NumberTheory.Multiplicative.SelbergDelange.KoukoulopoulosEuler
public import PaperLib.NumberTheory.Multiplicative.SelbergDelange.KoukoulopoulosRiesz

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Level-`m` Perron--Keyhole--Hankel Bounds for `fTrunc` and `divisorPow`

This module establishes the level-$m$ Riesz-mean Perron--keyhole--Hankel bounds for both the smooth
truncation `PaperLib.fTrunc` and the majorant `ArithmeticFunction.divisorPow`, together with
uniform contour bounds for `PaperLib.zetaFactor`, Dirichlet-series tail bounds, $\log Q$ transfer
inequalities, and the large-$X$ analytic threshold lemma.

## Main declarations

- `PaperLib.rpow_log_Q_transfer`
- `PaperLib.rpow_log_Q_unified`
- `PaperLib.one_le_inv_log2_mul_log_Q`
- `PaperLib.exists_X_large_transfer`
- `PaperLib.riesz_level_m_fTrunc_bound`
- `PaperLib.riesz_level_m_divisorPow_bound`
-/

public section

open Filter Finset Complex
open scoped Topology

namespace PaperLib

/-! ### Complex Power and Zeta-Factor Contour Bounds -/

private lemma norm_cpow_neg_le_of_bounds {α w : ℂ} {B_α lo hi : ℝ}
    (_hB : 0 ≤ B_α) (hα : ‖α‖ ≤ B_α) (hlo_pos : 0 < lo) (hlo_le1 : lo ≤ 1)
    (hhi_ge1 : 1 ≤ hi) (hlo : lo ≤ ‖w‖) (hhi : ‖w‖ ≤ hi) :
    ‖w ^ (-α)‖ ≤ Real.exp (B_α * Real.pi) * hi ^ B_α * (1 / lo) ^ B_α := by
  have hw_pos : 0 < ‖w‖ := hlo_pos.trans_le hlo
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp]
  have hre : (Complex.log w * -α).re ≤ B_α * (Real.log hi + Real.log (1 / lo) + Real.pi) := by
    have h1 : (Complex.log w * -α).re ≤ ‖Complex.log w * -α‖ := Complex.re_le_norm _
    have hlog_re : |Real.log ‖w‖| ≤ Real.log hi + Real.log (1 / lo) := by
      have hlog_hi_nn : 0 ≤ Real.log hi := Real.log_nonneg hhi_ge1
      have hlog_lo_nn : 0 ≤ Real.log (1 / lo) :=
        Real.log_nonneg ((one_le_div hlo_pos).mpr hlo_le1)
      rw [abs_le]
      constructor
      · have h2 : Real.log lo ≤ Real.log ‖w‖ := Real.log_le_log hlo_pos hlo
        rw [one_div, Real.log_inv] at hlog_lo_nn ⊢
        linarith
      · exact (Real.log_le_log hw_pos hhi).trans (by linarith)
    have hlog_norm : ‖Complex.log w‖ ≤ Real.log hi + Real.log (1 / lo) + Real.pi := by
      calc ‖Complex.log w‖
        _ ≤ |(Complex.log w).re| + |(Complex.log w).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |Real.log ‖w‖| + |Complex.arg w| := by rw [Complex.log_re, Complex.log_im]
        _ ≤ (Real.log hi + Real.log (1 / lo)) + Real.pi :=
            add_le_add hlog_re (Complex.abs_arg_le_pi w)
    calc (Complex.log w * -α).re
      _ ≤ ‖Complex.log w * -α‖ := h1
      _ = ‖Complex.log w‖ * ‖α‖ := by rw [norm_mul, norm_neg]
      _ ≤ (Real.log hi + Real.log (1 / lo) + Real.pi) * B_α :=
          mul_le_mul hlog_norm hα (norm_nonneg _) (by
            have : 0 ≤ Real.log hi := Real.log_nonneg hhi_ge1
            have : 0 ≤ Real.log (1 / lo) := Real.log_nonneg ((one_le_div hlo_pos).mpr hlo_le1)
            linarith [Real.pi_pos])
      _ = B_α * (Real.log hi + Real.log (1 / lo) + Real.pi) := mul_comm _ _
  calc Real.exp (Complex.log w * -α).re
    _ ≤ Real.exp (B_α * (Real.log hi + Real.log (1 / lo) + Real.pi)) := Real.exp_le_exp.mpr hre
    _ = Real.exp (B_α * Real.pi) * Real.exp (Real.log hi * B_α) *
          Real.exp (Real.log (1 / lo) * B_α) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = Real.exp (B_α * Real.pi) * hi ^ B_α * (1 / lo) ^ B_α := by
        rw [← Real.rpow_def_of_pos (zero_lt_one.trans_le hhi_ge1),
          ← Real.rpow_def_of_pos (div_pos zero_lt_one hlo_pos)]

private lemma norm_zetaFactor_mul_cpow_horiz_le {α s : ℂ} {B_α C_ζ T : ℝ} {m : ℕ}
    (hB : 0 ≤ B_α) (hCζ : 0 < C_ζ) (hα : ‖α‖ ≤ B_α)
    (hm : B_α * C_ζ + B_α + 2 ≤ (m : ℝ)) (hT : 5 ≤ T)
    (hre_lo : (1 / 2 : ℝ) ≤ s.re) (hre_hi : s.re ≤ 2) (him : |s.im| = T)
    (hlog : ‖logZetaOne s‖ ≤ C_ζ * Real.log (T + 5)) :
    ‖zetaFactor α m s * (s - 1) ^ (-α)‖ ≤
      Real.exp (B_α * Real.pi) * (2 : ℝ) ^ (B_α * C_ζ + B_α) / T ^ 2 := by
  have hT_pos : 0 < T := by linarith
  have hT5_pos : 0 < T + 5 := by linarith
  have hT5_ge1 : (1 : ℝ) ≤ T + 5 := by linarith
  have hT5_le : T + 5 ≤ 2 * T := by linarith
  have hexp_bd : ‖Complex.exp (α * logZetaOne s)‖ ≤ (T + 5) ^ (B_α * C_ζ) := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos hT5_pos]
    refine Real.exp_le_exp.mpr ?_
    calc (α * logZetaOne s).re
      _ ≤ ‖α * logZetaOne s‖ := Complex.re_le_norm _
      _ = ‖α‖ * ‖logZetaOne s‖ := norm_mul _ _
      _ ≤ B_α * (C_ζ * Real.log (T + 5)) := mul_le_mul hα hlog (norm_nonneg _) hB
      _ = Real.log (T + 5) * (B_α * C_ζ) := by ring
  have hcpow_bd : ‖(s - 1) ^ (-α)‖ ≤ Real.exp (B_α * Real.pi) * (T + 5) ^ B_α := by
    have hlo : (1 : ℝ) ≤ ‖s - 1‖ := by
      have him1 : |(s - 1).im| = T := by simp [him]
      calc (1 : ℝ) ≤ T := by linarith
        _ = |(s - 1).im| := him1.symm
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    have hhi : ‖s - 1‖ ≤ T + 5 := by
      calc ‖s - 1‖
        _ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |s.re - 1| + |s.im| := by simp
        _ ≤ 1 + T := by
            have habs : |s.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
        _ ≤ T + 5 := by linarith
    have h1 := norm_cpow_neg_le_of_bounds hB hα zero_lt_one le_rfl hT5_ge1 hlo hhi
    simpa [div_one, Real.one_rpow, mul_one] using h1
  have hden_ge : T ^ (m + 1) ≤ ‖∏ j ∈ Finset.range (m + 1), (s + (j : ℂ))‖ := by
    rw [norm_prod]
    have hstep : ∀ n : ℕ, T ^ n ≤ ∏ j ∈ Finset.range n, ‖s + (j : ℂ)‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Finset.prod_range_succ]
        have hj : T ≤ ‖s + (n : ℂ)‖ := by
          have him' : |(s + (n : ℂ)).im| = T := by simp [him]
          exact him' ▸ Complex.abs_im_le_norm _
        exact mul_le_mul ih hj hT_pos.le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    exact hstep (m + 1)
  have hpow_le : (T + 5) ^ (B_α * C_ζ + B_α) / T ^ (m + 1) ≤
      (2 : ℝ) ^ (B_α * C_ζ + B_α) / T ^ 2 := by
    have h1 : (T + 5) ^ (B_α * C_ζ + B_α) ≤ (2 * T) ^ (B_α * C_ζ + B_α) :=
      Real.rpow_le_rpow hT5_pos.le hT5_le (by positivity)
    rw [Real.mul_rpow (by norm_num) hT_pos.le] at h1
    have h2 : T ^ (B_α * C_ζ + B_α) * T ^ 2 ≤ T ^ (m + 1) := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_natCast T (m + 1), ← Real.rpow_add hT_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      push_cast; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (T + 5) ^ (B_α * C_ζ + B_α) * T ^ 2
      _ ≤ (2 : ℝ) ^ (B_α * C_ζ + B_α) * T ^ (B_α * C_ζ + B_α) * T ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ (B_α * C_ζ + B_α) * (T ^ (B_α * C_ζ + B_α) * T ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ (B_α * C_ζ + B_α) * T ^ (m + 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [zetaFactor_def, norm_mul, norm_div]
  calc ‖Complex.exp (α * logZetaOne s)‖ / ‖∏ j ∈ Finset.range (m + 1), (s + (j : ℂ))‖ *
        ‖(s - 1) ^ (-α)‖
    _ ≤ (T + 5) ^ (B_α * C_ζ) / T ^ (m + 1) *
        (Real.exp (B_α * Real.pi) * (T + 5) ^ B_α) :=
        mul_le_mul (div_le_div₀ (by positivity) hexp_bd (by positivity) hden_ge)
          hcpow_bd (norm_nonneg _) (by positivity)
    _ = Real.exp (B_α * Real.pi) *
        (((T + 5) ^ (B_α * C_ζ) * (T + 5) ^ B_α) / T ^ (m + 1)) := by ring
    _ = Real.exp (B_α * Real.pi) * ((T + 5) ^ (B_α * C_ζ + B_α) / T ^ (m + 1)) := by
        rw [← Real.rpow_add hT5_pos]
    _ ≤ Real.exp (B_α * Real.pi) * ((2 : ℝ) ^ (B_α * C_ζ + B_α) / T ^ 2) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ = Real.exp (B_α * Real.pi) * (2 : ℝ) ^ (B_α * C_ζ + B_α) / T ^ 2 := by ring

private lemma norm_zetaFactor_mul_cpow_vert_le {α : ℂ} {B_α C_ζ T δ t : ℝ} {m : ℕ}
    (hB : 0 ≤ B_α) (hCζ : 0 < C_ζ) (hα : ‖α‖ ≤ B_α)
    (hT : 5 ≤ T) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (ht : |t| ≤ T)
    (hlog : ‖logZetaOne (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C_ζ * Real.log (T + 5)) :
    ‖zetaFactor α m (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I) *
        ((((1 - δ : ℝ) : ℂ) + (t : ℂ) * I) - 1) ^ (-α)‖ ≤
      (2 : ℝ) ^ (m + 1) * Real.exp (B_α * Real.pi) * (2 : ℝ) ^ (B_α * C_ζ + B_α) *
        T ^ (B_α * C_ζ + B_α) * (1 / δ) ^ B_α := by
  set s : ℂ := ((1 - δ : ℝ) : ℂ) + (t : ℂ) * I
  have hT_pos : 0 < T := by linarith
  have hT5_pos : 0 < T + 5 := by linarith
  have hT5_ge1 : (1 : ℝ) ≤ T + 5 := by linarith
  have hexp_bd : ‖Complex.exp (α * logZetaOne s)‖ ≤ (T + 5) ^ (B_α * C_ζ) := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos hT5_pos]
    refine Real.exp_le_exp.mpr ?_
    calc (α * logZetaOne s).re
      _ ≤ ‖α * logZetaOne s‖ := Complex.re_le_norm _
      _ = ‖α‖ * ‖logZetaOne s‖ := norm_mul _ _
      _ ≤ B_α * (C_ζ * Real.log (T + 5)) := mul_le_mul hα hlog (norm_nonneg _) hB
      _ = Real.log (T + 5) * (B_α * C_ζ) := by ring
  have hcpow_bd : ‖(s - 1) ^ (-α)‖ ≤
      Real.exp (B_α * Real.pi) * (T + 5) ^ B_α * (1 / δ) ^ B_α := by
    have hlo : δ ≤ ‖s - 1‖ := by
      have hre : |(s - 1).re| = δ := by
        simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.one_re, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      exact hre ▸ Complex.abs_re_le_norm _
    have hhi : ‖s - 1‖ ≤ T + 5 := by
      calc ‖s - 1‖
        _ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = δ + |t| := by
            simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
              Complex.one_re, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos, Complex.sub_im,
              Complex.add_im, Complex.mul_im, zero_add, Complex.one_im, sub_zero]
        _ ≤ T + 5 := by linarith
    exact norm_cpow_neg_le_of_bounds hB hα hδ_pos (by linarith) hT5_ge1 hlo hhi
  have hden_ge : (1 / 2 : ℝ) ^ (m + 1) ≤ ‖∏ j ∈ Finset.range (m + 1), (s + (j : ℂ))‖ := by
    rw [norm_prod]
    have hstep : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ ∏ j ∈ Finset.range n, ‖s + (j : ℂ)‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Finset.prod_range_succ]
        have hj : (1 / 2 : ℝ) ≤ ‖s + (n : ℂ)‖ := by
          have hre : (1 / 2 : ℝ) ≤ (s + (n : ℂ)).re := by
            simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.natCast_re]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          exact (hre.trans (le_abs_self _)).trans (Complex.abs_re_le_norm _)
        exact mul_le_mul ih hj (by norm_num) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    exact hstep (m + 1)
  have hT5_pow : (T + 5) ^ (B_α * C_ζ + B_α) ≤
      (2 : ℝ) ^ (B_α * C_ζ + B_α) * T ^ (B_α * C_ζ + B_α) := by
    rw [← Real.mul_rpow (by norm_num) hT_pos.le]
    exact Real.rpow_le_rpow hT5_pos.le (by linarith) (by positivity)
  rw [zetaFactor_def, norm_mul, norm_div]
  calc ‖Complex.exp (α * logZetaOne s)‖ / ‖∏ j ∈ Finset.range (m + 1), (s + (j : ℂ))‖ *
        ‖(s - 1) ^ (-α)‖
    _ ≤ (T + 5) ^ (B_α * C_ζ) / (1 / 2 : ℝ) ^ (m + 1) *
        (Real.exp (B_α * Real.pi) * (T + 5) ^ B_α * (1 / δ) ^ B_α) :=
        mul_le_mul (div_le_div₀ (by positivity) hexp_bd (by positivity) hden_ge)
          hcpow_bd (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (m + 1) * Real.exp (B_α * Real.pi) *
        ((T + 5) ^ (B_α * C_ζ) * (T + 5) ^ B_α) * (1 / δ) ^ B_α := by
        rw [one_div, inv_pow, div_inv_eq_mul]; ring
    _ = (2 : ℝ) ^ (m + 1) * Real.exp (B_α * Real.pi) *
        (T + 5) ^ (B_α * C_ζ + B_α) * (1 / δ) ^ B_α := by rw [← Real.rpow_add hT5_pos]
    _ ≤ (2 : ℝ) ^ (m + 1) * Real.exp (B_α * Real.pi) *
        ((2 : ℝ) ^ (B_α * C_ζ + B_α) * T ^ (B_α * C_ζ + B_α)) * (1 / δ) ^ B_α := by gcongr
    _ = (2 : ℝ) ^ (m + 1) * Real.exp (B_α * Real.pi) * (2 : ℝ) ^ (B_α * C_ζ + B_α) *
        T ^ (B_α * C_ζ + B_α) * (1 / δ) ^ B_α := by ring

private lemma zetaFactor_mul_cpow_eq_riemannZetaPow_div (α : ℂ) (m : ℕ) {s : ℂ}
    (hs1 : 1 < s.re) (hs2 : s.re < 5 / 2) :
    zetaFactor α m s * (s - 1) ^ (-α) =
      Complex.riemannZetaPow α s / ∏ j ∈ Finset.range (m + 1), (s + (j : ℂ)) := by
  have hs_ne : s - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  rw [zetaFactor_def, logZetaOne_eq hs1 hs2, Complex.cpow_def_of_ne_zero hs_ne,
    div_mul_eq_mul_div, ← Complex.exp_add, Complex.riemannZetaPow_def]
  congr 2; ring

private lemma differentiableOn_zetaFactor_strip (α : ℂ) (m : ℕ) {δ T : ℝ}
    (h4δ_le : 4 * δ ≤ 1 / 4)
    (hlog_diff : DifferentiableOn ℂ logZetaOne
      (Set.Ioo (1 - 2 * δ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1))) :
    DifferentiableOn ℂ (zetaFactor α m)
      (Set.Ioo (1 - 2 * δ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) := by
  let U : Set ℂ := Set.Ioo (1 - 2 * δ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)
  have hnum : DifferentiableOn ℂ (fun s ↦ Complex.exp (α * logZetaOne s)) U :=
    (hlog_diff.const_mul α).cexp
  have hden : ∀ n : ℕ, DifferentiableOn ℂ (fun s ↦ ∏ j ∈ Finset.range n, (s + (j : ℂ))) U := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (differentiableOn_id.add (differentiableOn_const _))
  have hne : ∀ s ∈ U, (∏ j ∈ Finset.range (m + 1), (s + (j : ℂ))) ≠ 0 := by
    intro s hs
    rw [Finset.prod_ne_zero_iff]
    intro j _ h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [hs.1.1, Nat.cast_nonneg (α := ℝ) j]
  have heq : zetaFactor α m =
      fun s ↦ Complex.exp (α * logZetaOne s) / ∏ j ∈ Finset.range (m + 1), (s + (j : ℂ)) :=
    funext fun s ↦ zetaFactor_def α m s
  rw [heq]
  exact hnum.div (hden (m + 1)) hne

private lemma LSeries_term_norm_tsum_le_of_le_divisorPow {a : ℕ → ℂ} {K : ℕ}
    (_hK : 1 ≤ K) (ha : ∀ n : ℕ, ‖a n‖ ≤ ArithmeticFunction.divisorPow (K : ℝ) n)
    {y : ℝ} (hy : Real.exp 4 ≤ y) :
    let c : ℝ := 1 + 2 / Real.log y
    LSeriesSummable a (c : ℂ) ∧ ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ (Real.log y) ^ K := by
  intro c
  have hlog4 : (4 : ℝ) ≤ Real.log y := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hy
  have hlog_pos : 0 < Real.log y := by linarith
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hlog_pos]
  have hc_re : 1 < (c : ℂ).re := by simpa using hc_gt1
  have hdom := (ArithmeticFunction.LSeriesSummable_divisorPow ((K : ℝ) : ℂ) hc_re).norm
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term a (c : ℂ) n‖ ≤
        ‖LSeries.term (ArithmeticFunction.divisorPow ((K : ℝ) : ℂ) ·) (c : ℂ) n‖ := by
    intro n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs
    · exact le_rfl
    · rw [← ArithmeticFunction.ofReal_divisorPow, Complex.norm_real,
        Real.norm_of_nonneg (ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg K) n)]
      exact div_le_div_of_nonneg_right (ha n) (by positivity)
  have hsum_norm : Summable (fun n ↦ ‖LSeries.term a (c : ℂ) n‖) :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hLsum : LSeriesSummable a (c : ℂ) := by
    rw [LSeriesSummable, ← summable_norm_iff]; exact hsum_norm
  refine ⟨hLsum, ?_⟩
  have hterm_re : ∀ n : ℕ,
      ‖LSeries.term (ArithmeticFunction.divisorPow ((K : ℝ) : ℂ) ·) (c : ℂ) n‖ =
        (LSeries.term (ArithmeticFunction.divisorPow ((K : ℝ) : ℂ) ·) (c : ℂ) n).re := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hterm_eq : LSeries.term (ArithmeticFunction.divisorPow ((K : ℝ) : ℂ) ·) (c : ℂ) n =
          ((ArithmeticFunction.divisorPow (K : ℝ) n / (n : ℝ) ^ c : ℝ) : ℂ) := by
        rw [LSeries.term_of_ne_zero hn, ← ArithmeticFunction.ofReal_divisorPow,
          Complex.ofReal_div, Complex.ofReal_cpow hn_pos.le, Complex.ofReal_natCast]
      rw [hterm_eq, Complex.norm_real, Complex.ofReal_re,
        Real.norm_of_nonneg (div_nonneg (ArithmeticFunction.divisorPow_nonneg
          (Nat.cast_nonneg K) n) (Real.rpow_nonneg hn_pos.le c))]
  have htsum_eq :
      ∑' n : ℕ, ‖LSeries.term (ArithmeticFunction.divisorPow ((K : ℝ) : ℂ) ·) (c : ℂ) n‖ =
        (riemannZeta (c : ℂ)).re ^ (K : ℝ) := by
    simp_rw [hterm_re]
    rw [← Complex.re_tsum (ArithmeticFunction.LSeriesSummable_divisorPow ((K : ℝ) : ℂ) hc_re)]
    exact ArithmeticFunction.re_LSeries_divisorPow_ofReal (K : ℝ) hc_gt1
  have hζ_le : ‖riemannZeta (c : ℂ)‖ ≤ (c - 1)⁻¹ + 2 := by
    have h1 := MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₁_le (s := (c : ℂ))
      (by simp; linarith)
    have hne : (c : ℂ) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have heq := riemannZeta_eq_inv_sub_mul hne
    rw [heq, norm_mul, norm_inv, show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by linarith : 0 ≤ c - 1)]
    have hnorm : ‖(c : ℂ)‖ = c := Complex.norm_of_nonneg (by linarith)
    have hre1 : ‖riemannZeta₁ (c : ℂ)‖ ≤ 1 + (c - 1) * 2 := by
      have h0 : ‖riemannZeta₁ (c : ℂ)‖ ≤ 1 + ‖(c : ℂ) - 1‖ * (1 + ‖(c : ℂ)‖ / c) := by
        simpa [hnorm] using h1
      rw [show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by linarith : 0 ≤ c - 1), hnorm,
        div_self (by linarith : c ≠ 0)] at h0
      linarith
    have hmul := mul_le_mul_of_nonneg_left hre1 (inv_nonneg.mpr (by linarith : 0 ≤ c - 1))
    rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ (by linarith : c - 1 ≠ 0), one_mul] at hmul
    exact hmul
  have hre_ζ_nn : 0 ≤ (riemannZeta (c : ℂ)).re := by
    have h1 := ArithmeticFunction.re_LSeries_divisorPow_ofReal 1 hc_gt1
    rw [Real.rpow_one] at h1
    rw [← h1]
    have hre_tsum : (LSeries (ArithmeticFunction.divisorPow ((1 : ℝ) : ℂ) ·) (c : ℂ)).re =
        ∑' n : ℕ, (LSeries.term (ArithmeticFunction.divisorPow ((1 : ℝ) : ℂ) ·) (c : ℂ) n).re :=
      Complex.re_tsum (ArithmeticFunction.LSeriesSummable_divisorPow 1 hc_re)
    rw [hre_tsum]
    refine tsum_nonneg fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hterm_eq : LSeries.term (ArithmeticFunction.divisorPow ((1 : ℝ) : ℂ) ·) (c : ℂ) n =
          ((ArithmeticFunction.divisorPow (1 : ℝ) n / (n : ℝ) ^ c : ℝ) : ℂ) := by
        rw [LSeries.term_of_ne_zero hn, ← ArithmeticFunction.ofReal_divisorPow,
          Complex.ofReal_div, Complex.ofReal_cpow hn_pos.le, Complex.ofReal_natCast]
      rw [hterm_eq, Complex.ofReal_re]
      exact div_nonneg (ArithmeticFunction.divisorPow_nonneg zero_le_one n)
        (Real.rpow_nonneg hn_pos.le c)
  have hre_le_log : (riemannZeta (c : ℂ)).re ≤ Real.log y := by
    have hc_sub : (c - 1)⁻¹ = Real.log y / 2 := by
      dsimp only [c]; rw [add_sub_cancel_left, inv_div]
    calc (riemannZeta (c : ℂ)).re
      _ ≤ ‖riemannZeta (c : ℂ)‖ := Complex.re_le_norm _
      _ ≤ (c - 1)⁻¹ + 2 := hζ_le
      _ = Real.log y / 2 + 2 := by rw [hc_sub]
      _ ≤ Real.log y := by linarith
  calc ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖
    _ ≤ ∑' n : ℕ, ‖LSeries.term (ArithmeticFunction.divisorPow ((K : ℝ) : ℂ) ·) (c : ℂ) n‖ :=
        hsum_norm.tsum_le_tsum hterm_le hdom
    _ = (riemannZeta (c : ℂ)).re ^ (K : ℝ) := htsum_eq
    _ ≤ (Real.log y) ^ (K : ℝ) :=
        Real.rpow_le_rpow hre_ζ_nn hre_le_log (Nat.cast_nonneg K)
    _ = (Real.log y) ^ K := Real.rpow_natCast _ _

/-! ### `log Q` Transfer and Large-`X` Analytic Thresholds -/

/-- Transfers a nonnegative real power of $\log Q$ into a power of $L \ge 1$ under
$(\log Q)^{1 + \varepsilon} \le L$. -/
theorem rpow_log_Q_transfer {Q ε L d : ℝ} (hQ : 2 < Q) (hε : 0 < ε) (hL : 1 ≤ L)
    (hQ_le : (Real.log Q) ^ (1 + ε) ≤ L) (hd : 0 ≤ d) :
    (Real.log Q) ^ d ≤ L ^ (d / (1 + ε)) := by
  have hlogQ_pos : 0 < Real.log Q :=
    (Real.log_pos one_lt_two).trans (Real.log_lt_log zero_lt_two hQ)
  rcases le_total (Real.log Q) 1 with h1 | h1
  · calc (Real.log Q) ^ d
      _ ≤ (1 : ℝ) ^ d := Real.rpow_le_rpow hlogQ_pos.le h1 hd
      _ = 1 := Real.one_rpow d
      _ ≤ L ^ (d / (1 + ε)) := Real.one_le_rpow hL (by positivity)
  · have heq : (Real.log Q) ^ d = ((Real.log Q) ^ (1 + ε)) ^ (d / (1 + ε)) := by
      rw [← Real.rpow_mul hlogQ_pos.le, mul_div_cancel₀ _ (by linarith)]
    rw [heq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hlogQ_pos.le _) hQ_le (by positivity)

/-- Unified $\log Q$ exponent comparison for both $j \le J$ and $j > J$. -/
theorem rpow_log_Q_unified {k Q ε L : ℝ} {J j : ℕ} (hQ : 2 < Q) (hε : 0 < ε) (hL : 1 ≤ L)
    (hQ_le : (Real.log Q) ^ (1 + ε) ≤ L) :
    (Real.log Q) ^ (2 * k + (j : ℝ)) ≤
      (1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ)) *
        L ^ (max 0 ((j : ℝ) - (J : ℝ)) / (1 + ε)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogQ : 0 < Real.log Q := hlog2.trans (Real.log_lt_log zero_lt_two hQ)
  have hL2_ge1 : (1 : ℝ) ≤ 1 / Real.log 2 := by
    rw [one_le_div hlog2]
    have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact ((Real.log_lt_log zero_lt_two this).trans_eq (Real.log_exp 1)).le
  rcases le_or_gt j J with hj | hj
  · have hup := rpow_log_Q_mono_up (k := k) hQ hj
    rw [← one_div, max_eq_right hL2_ge1] at hup
    have hmax : max 0 ((j : ℝ) - (J : ℝ)) = 0 :=
      max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr hj))
    rw [hmax, zero_div, Real.rpow_zero, mul_one]
    exact hup
  · have hmax : max 0 ((j : ℝ) - (J : ℝ)) = (j : ℝ) - (J : ℝ) :=
      max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hj.le))
    rw [hmax]
    have hsplit : (Real.log Q) ^ (2 * k + (j : ℝ)) =
        (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log Q) ^ ((j : ℝ) - (J : ℝ)) := by
      rw [← Real.rpow_add hlogQ]; congr 1; ring
    have htr := rpow_log_Q_transfer hQ hε hL hQ_le (sub_nonneg.mpr (Nat.cast_le.mpr hj.le))
    have h1le : (1 : ℝ) ≤ (1 / Real.log 2) ^ J := one_le_pow₀ hL2_ge1
    rw [hsplit]
    calc (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log Q) ^ ((j : ℝ) - (J : ℝ))
      _ ≤ ((1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ))) *
          L ^ (((j : ℝ) - (J : ℝ)) / (1 + ε)) :=
          mul_le_mul (le_mul_of_one_le_left (Real.rpow_nonneg hlogQ.le _) h1le) htr
            (Real.rpow_nonneg hlogQ.le _) (by positivity)

/-- Lower bound $1 \le (\log 2)^{-(2k + J)} (\log Q)^{2k + J}$ for $Q > 2$ and $k > 0$. -/
theorem one_le_inv_log2_mul_log_Q {k Q : ℝ} {J : ℕ} (hk : 0 < k) (hQ : 2 < Q) :
    (1 : ℝ) ≤ (1 / Real.log 2) ^ (2 * k + (J : ℝ)) * (Real.log Q) ^ (2 * k + (J : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogQ : Real.log 2 < Real.log Q := Real.log_lt_log zero_lt_two hQ
  rw [← Real.mul_rpow (by positivity) (hlog2.trans hlogQ).le]
  exact Real.one_le_rpow (by rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogQ.le)
    (by positivity)

/-- Produces a uniform threshold $X_{\mathrm{tr}} \ge e^8$ above which all analytic contour
width, height, and Riesz-differencing radius inequalities hold simultaneously. -/
theorem exists_X_large_transfer {ρ₀ c₀ C₀ B D₀ : ℝ} (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀)
    (hC₀ : 1 ≤ C₀) (hB : 1 ≤ B) (hD₀ : 1 ≤ D₀) (m : ℕ) :
    ∃ X_tr : ℝ, Real.exp 8 ≤ X_tr ∧
      ∀ X : ℝ, X_tr ≤ X →
        let δ := C₀ * Real.log (Real.log X) / Real.log X
        let T := (Real.log X) ^ B
        5 ≤ T ∧ 1 ≤ Real.log (Real.log X) ∧ C₀ ≤ Real.log X ∧
        δ ≤ min (ρ₀ / 2) (c₀ / Real.log (T + 5)) ∧
        4 / (Real.log X / 2) < δ ∧
        ((m : ℝ) + 1) / (Real.log X / 2) ^ D₀ ≤ 1 / 4 := by
  have hlim_u : Tendsto (fun u : ℝ ↦ u ^ 2 / Real.exp u) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (Real.isLittleO_pow_exp_atTop (n := 2)).tendsto_div_nhds_zero
  have hlim_X : Tendsto (fun X : ℝ ↦
      (Real.log (Real.log X)) ^ 2 / Real.log X) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun X : ℝ ↦
        (Real.log (Real.log X)) ^ 2 / Real.exp (Real.log (Real.log X))) atTop (𝓝 0) :=
      hlim_u.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    have hlog_pos : 0 < Real.log X :=
      Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hX)
    rw [Real.exp_log hlog_pos]
  let η : ℝ := min (ρ₀ / (2 * C₀)) (c₀ / (C₀ * (B + 1)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hlim_X) η hη_pos
  let L₀ : ℝ := max (max (max 8 C₀) (Real.exp (max 1 (9 / C₀))))
    (max 5 (2 * (4 * ((m : ℝ) + 1))))
  let X_tr : ℝ := max (max (Real.exp 8) X₁) (Real.exp L₀)
  refine ⟨X_tr, le_trans (le_max_left _ _) (le_max_left _ _), fun X hX ↦ ?_⟩
  have hX_X₁ : X₁ ≤ X := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hX
  have hX_L₀ : Real.exp L₀ ≤ X := (le_max_right _ _).trans hX
  have hlogX_ge_L₀ : L₀ ≤ Real.log X := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos L₀) hX_L₀
  have hlogX_ge8 : (8 : ℝ) ≤ Real.log X :=
    ((le_max_left 8 C₀).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hlogX_ge_L₀)
  have hlogX_geC₀ : C₀ ≤ Real.log X :=
    ((le_max_right 8 C₀).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hlogX_ge_L₀)
  have hlogX_ge5 : (5 : ℝ) ≤ Real.log X :=
    (le_max_left 5 _).trans ((le_max_right _ _).trans hlogX_ge_L₀)
  have hlogX_pos : 0 < Real.log X := by linarith
  have hll_ge : max 1 (9 / C₀) ≤ Real.log (Real.log X) := by
    have h1 : Real.exp (max 1 (9 / C₀)) ≤ Real.log X :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hlogX_ge_L₀)
    rw [← Real.log_exp (max 1 (9 / C₀))]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log X) := (le_max_left 1 _).trans hll_ge
  have hll_gt8 : 8 / C₀ < Real.log (Real.log X) := by
    have h1 : 9 / C₀ ≤ Real.log (Real.log X) := (le_max_right 1 _).trans hll_ge
    have h2 : 8 / C₀ < 9 / C₀ := div_lt_div_of_pos_right (by norm_num) (by linarith)
    linarith
  have hT_ge5 : (5 : ℝ) ≤ (Real.log X) ^ B := by
    calc (5 : ℝ) ≤ Real.log X := hlogX_ge5
      _ = (Real.log X) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Real.log X) ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) hB
  have hratio_lt : (Real.log (Real.log X)) ^ 2 / Real.log X < η := by
    have h1 := hX₁ X hX_X₁
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  have hδ_le_ρ : C₀ * Real.log (Real.log X) / Real.log X ≤ ρ₀ / 2 := by
    have h1 : Real.log (Real.log X) / Real.log X ≤ (Real.log (Real.log X)) ^ 2 / Real.log X :=
      div_le_div_of_nonneg_right (by nlinarith) hlogX_pos.le
    have h2 : (Real.log (Real.log X)) ^ 2 / Real.log X ≤ ρ₀ / (2 * C₀) :=
      hratio_lt.le.trans (min_le_left _ _)
    calc C₀ * Real.log (Real.log X) / Real.log X
      _ = C₀ * (Real.log (Real.log X) / Real.log X) := by ring
      _ ≤ C₀ * (ρ₀ / (2 * C₀)) := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
      _ = ρ₀ / 2 := by field_simp [show C₀ ≠ 0 by linarith]
  have hδ_le_c : C₀ * Real.log (Real.log X) / Real.log X ≤
      c₀ / Real.log ((Real.log X) ^ B + 5) := by
    have hlogT5_pos : 0 < Real.log ((Real.log X) ^ B + 5) := Real.log_pos (by linarith)
    have hlogT5_le : Real.log ((Real.log X) ^ B + 5) ≤ (B + 1) * Real.log (Real.log X) := by
      have h1 : (Real.log X) ^ B + 5 ≤ 2 * (Real.log X) ^ B := by linarith
      have h2 : Real.log ((Real.log X) ^ B + 5) ≤ Real.log (2 * (Real.log X) ^ B) :=
        Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hlogX_pos B).ne',
        Real.log_rpow hlogX_pos] at h2
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact ((Real.log_lt_log zero_lt_two this).trans_eq (Real.log_exp 1)).le
      nlinarith
    rw [le_div_iff₀ hlogT5_pos]
    have h3 : (Real.log (Real.log X)) ^ 2 / Real.log X ≤ c₀ / (C₀ * (B + 1)) :=
      hratio_lt.le.trans (min_le_right _ _)
    calc C₀ * Real.log (Real.log X) / Real.log X * Real.log ((Real.log X) ^ B + 5)
      _ ≤ C₀ * Real.log (Real.log X) / Real.log X * ((B + 1) * Real.log (Real.log X)) :=
          mul_le_mul_of_nonneg_left hlogT5_le (by positivity)
      _ = C₀ * (B + 1) * ((Real.log (Real.log X)) ^ 2 / Real.log X) := by ring
      _ ≤ C₀ * (B + 1) * (c₀ / (C₀ * (B + 1))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = c₀ := by field_simp [show C₀ ≠ 0 by linarith, show B + 1 ≠ 0 by linarith]
  have h4log_lt : 4 / (Real.log X / 2) < C₀ * Real.log (Real.log X) / Real.log X := by
    rw [show 4 / (Real.log X / 2) = 8 / Real.log X by ring]
    refine div_lt_div_of_pos_right ?_ hlogX_pos
    have := (div_lt_iff₀ (by linarith : 0 < C₀)).mp hll_gt8
    linarith
  have hrad_bd : ((m : ℝ) + 1) / (Real.log X / 2) ^ D₀ ≤ 1 / 4 := by
    have h1 : 4 * ((m : ℝ) + 1) ≤ Real.log X / 2 := by
      have := (le_max_right 5 (2 * (4 * ((m : ℝ) + 1)))).trans
        ((le_max_right _ _).trans hlogX_ge_L₀)
      linarith
    have h2 : Real.log X / 2 ≤ (Real.log X / 2) ^ D₀ := by
      calc Real.log X / 2 = (Real.log X / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Real.log X / 2) ^ D₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) hD₀
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) D₀) (by norm_num)]
    linarith
  exact ⟨hT_ge5, hll_ge1, hlogX_geC₀, le_min hδ_le_ρ hδ_le_c, h4log_lt, hrad_bd⟩

/-! ### Level-`m` Perron Bounds for `fTrunc` and `divisorPow` -/

private lemma riesz_level_m_fTrunc_T1 {k ε C_H C_rem E_need Q X y : ℝ} {α : ℂ} {N J K : ℕ}
    (hε : 0 < ε) (hCH : 0 < C_H) (hCrem : 0 < C_rem) (hEneed : 0 < E_need)
    (hN_ge : J ≤ N) (hN_eps : E_need + (K : ℝ) + 2 ≤ ((N - J : ℕ) : ℝ) * ε / (1 + ε))
    (hQ : 2 < Q) (hα_re_le : α.re ≤ (K : ℝ)) (hlogX_ge1 : (1 : ℝ) ≤ Real.log X)
    (hlogy_ge_half : Real.log X / 2 ≤ Real.log y) (hlogy_ge4 : (4 : ℝ) ≤ Real.log y)
    (hQ_logX : (Real.log Q) ^ (1 + ε) ≤ Real.log X) :
    C_rem * (C_H * (Real.log Q) ^ (2 * k + ((N + 1 : ℕ) : ℝ))) *
        (Real.log y) ^ (α.re - (N : ℝ) - 2) ≤
      C_rem * C_H * (2 : ℝ) ^ (N + 2) * (Real.log Q) ^ (2 * k + (J : ℝ)) *
        (Real.log X) ^ (-E_need) := by
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogQ_pos : 0 < Real.log Q :=
    (Real.log_pos one_lt_two).trans (Real.log_lt_log zero_lt_two hQ)
  have hMJ_bd : C_H * (Real.log Q) ^ (2 * k + ((N + 1 : ℕ) : ℝ)) ≤
      C_H * (Real.log Q) ^ (2 * k + (J : ℝ)) *
        (Real.log X) ^ ((((N + 1 : ℕ) : ℝ) - (J : ℝ)) / (1 + ε)) := by
    have hsplit : (Real.log Q) ^ (2 * k + ((N + 1 : ℕ) : ℝ)) =
        (Real.log Q) ^ (2 * k + (J : ℝ)) *
          (Real.log Q) ^ (((N + 1 : ℕ) : ℝ) - (J : ℝ)) := by
      rw [← Real.rpow_add hlogQ_pos]; congr 1; ring
    have hd : 0 ≤ ((N + 1 : ℕ) : ℝ) - (J : ℝ) := by
      have : (J : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge; push_cast; linarith
    rw [hsplit, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rpow_log_Q_transfer hQ hε hlogX_ge1 hQ_logX hd)
        (Real.rpow_nonneg hlogQ_pos.le _)) hCH.le
  have hN_ge_K : (K : ℝ) ≤ (N : ℝ) := by
    have h1 : E_need + (K : ℝ) + 2 ≤ ((N - J : ℕ) : ℝ) := by
      have hlt : ε / (1 + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h2 : ((N - J : ℕ) : ℝ) * (ε / (1 + ε)) ≤ ((N - J : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg _)
      rw [mul_div_assoc] at hN_eps; linarith
    have h2 : ((N - J : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N J)
    linarith
  have hlogy_bd : (Real.log y) ^ (α.re - (N : ℝ) - 2) ≤
      (2 : ℝ) ^ (N + 2) * (Real.log X) ^ ((K : ℝ) - (N : ℝ) - 2) := by
    have h1 : (Real.log y) ^ (α.re - (N : ℝ) - 2) ≤
        (Real.log y) ^ ((K : ℝ) - (N : ℝ) - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (Real.log y) ^ ((K : ℝ) - (N : ℝ) - 2) ≤
        (Real.log X / 2) ^ ((K : ℝ) - (N : ℝ) - 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hlogy_ge_half (by linarith)
    rw [Real.div_rpow hlogX_pos.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at h2
    have h3 : (2 : ℝ) ^ (-((K : ℝ) - (N : ℝ) - 2)) ≤ (2 : ℝ) ^ (N + 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) (N + 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; linarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hlogX_pos.le _)))
  have hexp_le : (((N + 1 : ℕ) : ℝ) - (J : ℝ)) / (1 + ε) +
      ((K : ℝ) - (N : ℝ) - 2) ≤ -E_need := by
    have hsub : ((N - J : ℕ) : ℝ) = (N : ℝ) - (J : ℝ) := Nat.cast_sub hN_ge
    have h1 : (((N + 1 : ℕ) : ℝ) - (J : ℝ)) / (1 + ε) - ((N : ℝ) - (J : ℝ)) =
        (1 - ((N - J : ℕ) : ℝ) * ε) / (1 + ε) := by
      rw [hsub]; push_cast; field_simp [show (1 : ℝ) + ε ≠ 0 by linarith]; ring
    have h2 : (1 : ℝ) / (1 + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h3 : (((N + 1 : ℕ) : ℝ) - (J : ℝ)) / (1 + ε) + ((K : ℝ) - (N : ℝ) - 2) =
        (1 : ℝ) / (1 + ε) - ((N - J : ℕ) : ℝ) * ε / (1 + ε) + ((K : ℝ) - (J : ℝ) - 2) := by
      rw [sub_div (1 : ℝ)] at h1; linarith
    rw [h3]; linarith [Nat.cast_nonneg (α := ℝ) J]
  calc C_rem * (C_H * (Real.log Q) ^ (2 * k + ((N + 1 : ℕ) : ℝ))) *
        (Real.log y) ^ (α.re - (N : ℝ) - 2)
    _ ≤ C_rem * (C_H * (Real.log Q) ^ (2 * k + (J : ℝ)) *
          (Real.log X) ^ ((((N + 1 : ℕ) : ℝ) - (J : ℝ)) / (1 + ε))) *
          ((2 : ℝ) ^ (N + 2) * (Real.log X) ^ ((K : ℝ) - (N : ℝ) - 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMJ_bd hCrem.le) hlogy_bd
          (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = C_rem * C_H * (2 : ℝ) ^ (N + 2) * (Real.log Q) ^ (2 * k + (J : ℝ)) *
          ((Real.log X) ^ ((((N + 1 : ℕ) : ℝ) - (J : ℝ)) / (1 + ε)) *
            (Real.log X) ^ ((K : ℝ) - (N : ℝ) - 2)) := by ring
    _ = C_rem * C_H * (2 : ℝ) ^ (N + 2) * (Real.log Q) ^ (2 * k + (J : ℝ)) *
          (Real.log X) ^ ((((N + 1 : ℕ) : ℝ) - (J : ℝ)) / (1 + ε) +
            ((K : ℝ) - (N : ℝ) - 2)) := by rw [← Real.rpow_add hlogX_pos]
    _ ≤ C_rem * C_H * (2 : ℝ) ^ (N + 2) * (Real.log Q) ^ (2 * k + (J : ℝ)) *
          (Real.log X) ^ (-E_need) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 hexp_le)
          (by positivity)

private lemma riesz_level_m_fTrunc_T2 {k ε B C₀ C_ζ C_H C_trunc E_need Q X y δ : ℝ}
    {f : ArithmeticFunction ℂ} {α : ℂ} {m N J K : ℕ}
    (hk : 0 < k) (hε : 0 < ε) (hB : 1 ≤ B) (hCζ : 0 < C_ζ) (hCH : 0 < C_H)
    (hCtrunc : 0 < C_trunc) (hQ : 2 < Q) (hδ_pos : 0 < δ)
    (hα_re_le : α.re ≤ (K : ℝ)) (hlogX_ge1 : (1 : ℝ) ≤ Real.log X)
    (hlogy_ge4 : (4 : ℝ) ≤ Real.log y) (hlogy_le : Real.log y ≤ Real.log X)
    (hQ_logX : (Real.log Q) ^ (1 + ε) ≤ Real.log X)
    (hexp_δ_half : Real.exp (-(δ * Real.log y) / 2) ≤ (Real.log X) ^ (-C₀ / 4))
    (hC₀_ge : 4 * (2 * Real.exp 1 * k + B * ((K : ℝ) * C_ζ + (K : ℝ) + 1) + (K : ℝ) +
      E_need + (K : ℝ) + (N : ℝ) + 2) ≤ C₀)
    (hH_deriv : ∀ s ∈ Metric.closedBall (1 : ℂ) δ,
      ∀ j ≤ N + 1,
        ‖iteratedDeriv j (hTrunc α f m X) s‖ ≤ C_H * (Real.log Q) ^ (2 * k + (j : ℝ))) :
    C_trunc * Real.exp (-(δ * Real.log y) / 2) *
        ∑ j ∈ Finset.range (N + 1),
          ‖taylorCoeff (hTrunc α f m X) j‖ * (Real.log y) ^ (α.re - 1 - (j : ℝ)) ≤
      C_trunc * ((N : ℝ) + 1) * C_H * (1 / Real.log 2) ^ J *
        (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need) := by
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogQ_pos : 0 < Real.log Q := hlog2.trans (Real.log_lt_log zero_lt_two hQ)
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hsum_bd : ∑ j ∈ Finset.range (N + 1),
        ‖taylorCoeff (hTrunc α f m X) j‖ * (Real.log y) ^ (α.re - 1 - (j : ℝ)) ≤
      ((N : ℝ) + 1) * C_H * (1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ)) *
        (Real.log X) ^ ((N : ℝ) + (K : ℝ)) := by
    calc ∑ j ∈ Finset.range (N + 1),
          ‖taylorCoeff (hTrunc α f m X) j‖ * (Real.log y) ^ (α.re - 1 - (j : ℝ))
      _ ≤ ∑ _j ∈ Finset.range (N + 1),
            (C_H * (1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ)) *
              (Real.log X) ^ ((N : ℝ) + (K : ℝ))) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have htc : ‖taylorCoeff (hTrunc α f m X) j‖ ≤
              C_H * (Real.log Q) ^ (2 * k + (j : ℝ)) := by
            rw [taylorCoeff_def, norm_div, Complex.norm_natCast]
            have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
            exact (div_le_self (norm_nonneg _) hfac1).trans
              (hH_deriv 1 (Metric.mem_closedBall_self hδ_pos.le) j (by omega))
          have hQ_u := rpow_log_Q_unified (k := k) (J := J) (j := j) hQ hε hlogX_ge1 hQ_logX
          have hL_N : (Real.log X) ^ (max 0 ((j : ℝ) - (J : ℝ)) / (1 + ε)) ≤
              (Real.log X) ^ (N : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hlogX_ge1 ?_
            have hmax_le : max 0 ((j : ℝ) - (J : ℝ)) ≤ (N : ℝ) := by
              refine max_le (Nat.cast_nonneg N) ?_
              have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj_le
              linarith [Nat.cast_nonneg (α := ℝ) J]
            exact (div_le_self (le_max_left _ _) (by linarith)).trans hmax_le
          have hlogy_K : (Real.log y) ^ (α.re - 1 - (j : ℝ)) ≤ (Real.log X) ^ (K : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by linarith [Nat.cast_nonneg (α := ℝ) j])).trans
              (Real.rpow_le_rpow (by linarith) hlogy_le hK_nn)
          calc ‖taylorCoeff (hTrunc α f m X) j‖ * (Real.log y) ^ (α.re - 1 - (j : ℝ))
            _ ≤ (C_H * ((1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ)) *
                  (Real.log X) ^ (N : ℝ))) * (Real.log X) ^ (K : ℝ) :=
                mul_le_mul (htc.trans (mul_le_mul_of_nonneg_left
                  (hQ_u.trans (mul_le_mul_of_nonneg_left hL_N (by positivity))) hCH.le))
                  hlogy_K (Real.rpow_nonneg (by linarith) _) (by positivity)
            _ = C_H * (1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ)) *
                  ((Real.log X) ^ (N : ℝ) * (Real.log X) ^ (K : ℝ)) := by ring
            _ = C_H * (1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ)) *
                  (Real.log X) ^ ((N : ℝ) + (K : ℝ)) := by rw [← Real.rpow_add hlogX_pos]
      _ = ((N : ℝ) + 1) * C_H * (1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ)) *
            (Real.log X) ^ ((N : ℝ) + (K : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc C_trunc * Real.exp (-(δ * Real.log y) / 2) * _
    _ ≤ C_trunc * (Real.log X) ^ (-C₀ / 4) *
          (((N : ℝ) + 1) * C_H * (1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ)) *
            (Real.log X) ^ ((N : ℝ) + (K : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_δ_half hCtrunc.le) hsum_bd
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = C_trunc * ((N : ℝ) + 1) * C_H * (1 / Real.log 2) ^ J *
          (Real.log Q) ^ (2 * k + (J : ℝ)) *
          (Real.log X) ^ (-C₀ / 4 + ((N : ℝ) + (K : ℝ))) := by
        rw [Real.rpow_add hlogX_pos (-C₀ / 4) ((N : ℝ) + (K : ℝ))]; ring
    _ ≤ C_trunc * ((N : ℝ) + 1) * C_H * (1 / Real.log 2) ^ J *
          (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by
            have : 0 ≤ 2 * Real.exp 1 * k + B * ((K : ℝ) * C_ζ + (K : ℝ) + 1) + (K : ℝ) := by
              positivity
            linarith)) (by positivity)

/-- Level-$m$ Perron--keyhole--Hankel Riesz-mean bound for the smooth truncation
`PaperLib.fTrunc f α X` on $y \in [X / 4, X]$. -/
theorem riesz_level_m_fTrunc_bound {k ε B C₀ ρ₀ c₀ C_ζ C_H C_strip C_rem C_trunc E_need : ℝ}
    {m N J K : ℕ} (hk : 0 < k) (hε : 0 < ε) (hC₀ : 1 ≤ C₀) (hB : 1 ≤ B)
    (hCζ : 0 < C_ζ) (hCH : 0 < C_H) (hCstrip : 0 < C_strip)
    (hCrem : 0 < C_rem) (hCtrunc : 0 < C_trunc) (hEneed : 0 < E_need)
    (hK : 1 ≤ K) (h3k_le : 3 * k ≤ (K : ℝ)) (hm_ge2 : 2 ≤ m)
    (hm_bd : (K : ℝ) * C_ζ + (K : ℝ) + 2 ≤ (m : ℝ))
    (hN_ge : J ≤ N) (hN_eps : E_need + (K : ℝ) + 2 ≤ ((N - J : ℕ) : ℝ) * ε / (1 + ε))
    (hB_ge : E_need + (K : ℝ) + 2 * Real.exp 1 * k + 2 ≤ B)
    (hC₀_ge : 4 * (2 * Real.exp 1 * k + B * ((K : ℝ) * C_ζ + (K : ℝ) + 1) + (K : ℝ) +
      E_need + (K : ℝ) + (N : ℝ) + 2) ≤ C₀)
    (hlogζ_strip : ∀ T : ℝ, 2 ≤ T →
      let r_T := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
      DifferentiableOn ℂ logZetaOne
        (Set.Ioo (1 - 4 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 2)) (T + 2)) ∧
      (∀ s ∈ Set.Icc (1 - r_T) 2 ×ℂ Set.Icc (-T) T, ‖logZetaOne s‖ ≤ C_ζ * Real.log (T + 5)))
    (hPerron : ∀ {a : ℕ → ℂ} {H : ℂ → ℂ} {α : ℂ} {y δ T M_tail M_J M_horiz M_vert : ℝ},
      ‖α‖ ≤ (K : ℝ) → Real.exp 4 ≤ y →
      0 < δ → 4 * δ < 1 → 4 / Real.log y < δ → 2 ≤ T →
      0 ≤ M_tail → 0 ≤ M_J → 0 ≤ M_horiz → 0 ≤ M_vert →
      let c : ℝ := 1 + 2 / Real.log y
      LSeriesSummable a (c : ℂ) →
      (∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ M_tail) →
      (∀ t : ℝ, LSeries a ((c : ℂ) + t * I) /
          (∏ j ∈ Finset.range (m + 1), (((c : ℂ) + t * I) + (j : ℂ))) =
        H ((c : ℂ) + t * I) * (((c : ℂ) + t * I) - 1) ^ (-α)) →
      DifferentiableOn ℂ H (Set.Ioo (1 - 2 * δ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) →
      AnalyticOnNhd ℂ H (Metric.closedBall (1 : ℂ) δ) →
      (∀ w ∈ Metric.closedBall (1 : ℂ) δ, ‖iteratedDeriv (N + 1) H w‖ ≤ M_J) →
      (∀ σ ∈ Set.Icc (1 - δ) c,
        ‖H ((σ : ℂ) + T * I) * (((σ : ℂ) + T * I) - 1) ^ (-α)‖ ≤ M_horiz ∧
        ‖H ((σ : ℂ) - T * I) * (((σ : ℂ) - T * I) - 1) ^ (-α)‖ ≤ M_horiz) →
      (∀ t ∈ Set.Icc (-T) T,
        ‖H (((1 - δ : ℝ) : ℂ) + t * I) * ((((1 - δ : ℝ) : ℂ) + t * I) - 1) ^ (-α)‖ ≤ M_vert) →
      ‖rieszMeanC a m y - sdMainTerm (taylorCoeff H) α m N y‖ ≤
        y ^ (m + 1) * (
          C_rem * M_J * (Real.log y) ^ (α.re - (N : ℝ) - 2) +
          C_trunc * Real.exp (-(δ * Real.log y) / 2) *
            ∑ j ∈ Finset.range (N + 1),
              ‖taylorCoeff H j‖ * (Real.log y) ^ (α.re - 1 - (j : ℝ)) +
          Real.exp 2 * M_tail / T ^ m +
          Real.exp 2 * M_horiz +
          Real.exp (-(δ * Real.log y)) * T * M_vert))
    {Q X y : ℝ} {f : ArithmeticFunction ℂ} {α : ℂ}
    (hQ : 2 < Q) (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    (hX_exp8 : Real.exp 8 ≤ X) (hQ_X : Real.exp ((Real.log Q) ^ (1 + ε)) ≤ X)
    (hy_lo : X / 4 ≤ y) (hy_hi : y ≤ X)
    (hT_ge5 : 5 ≤ (Real.log X) ^ B) (hll_ge1 : 1 ≤ Real.log (Real.log X))
    (hδ_pos : 0 < C₀ * Real.log (Real.log X) / Real.log X)
    (h4δ_le : 4 * (C₀ * Real.log (Real.log X) / Real.log X) ≤ 1 / 4)
    (hδ_le_rT : C₀ * Real.log (Real.log X) / Real.log X ≤
      min (ρ₀ / 2) (c₀ / Real.log ((Real.log X) ^ B + 5)))
    (h4log_lt : 4 / (Real.log X / 2) < C₀ * Real.log (Real.log X) / Real.log X)
    (hH_anal : AnalyticOnNhd ℂ (hTrunc α f m X)
      (Metric.closedBall (1 : ℂ) (C₀ * Real.log (Real.log X) / Real.log X)))
    (hH_deriv : ∀ s ∈ Metric.closedBall (1 : ℂ) (C₀ * Real.log (Real.log X) / Real.log X),
      ∀ j ≤ N + 1,
        ‖iteratedDeriv j (hTrunc α f m X) s‖ ≤ C_H * (Real.log Q) ^ (2 * k + (j : ℝ)))
    (hstrip : ∀ s ∈ Set.Icc (1 - C₀ * Real.log (Real.log X) / Real.log X) 2 ×ℂ
      Set.Icc (-((Real.log X) ^ B)) ((Real.log X) ^ B),
      ‖eulerProdSmall α f ⌊X⌋₊ s‖ ≤
        C_strip * (Real.log Q) ^ (2 * k) * (Real.log X) ^ (2 * Real.exp 1 * k)) :
    ‖rieszMeanC (fTrunc f α X ·) m y -
        sdMainTerm (taylorCoeff (hTrunc α f m X)) α m N y‖ ≤
      (C_rem * C_H * (2 : ℝ) ^ (N + 2) +
        C_trunc * ((N : ℝ) + 1) * C_H * (1 / Real.log 2) ^ J +
        Real.exp 2 * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) +
        Real.exp 2 * C_strip * Real.exp ((K : ℝ) * Real.pi) *
          (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / Real.log 2) ^ J +
        C_strip * (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
          (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / Real.log 2) ^ J) *
      X ^ (m + 1) * (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need) := by
  set δ := C₀ * Real.log (Real.log X) / Real.log X
  set T := (Real.log X) ^ B
  have hlogX_ge8 : (8 : ℝ) ≤ Real.log X := by
    rw [← Real.log_exp 8]; exact Real.log_le_log (Real.exp_pos 8) hX_exp8
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log X := by linarith
  have hX_pos : 0 < X := (Real.exp_pos 8).trans_le hX_exp8
  have hy_pos : 0 < y := (by positivity : (0 : ℝ) < X / 4).trans_le hy_lo
  have hlog4_lt2 : Real.log 4 < 2 := by
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [he]
    exact (Real.log_lt_log (by norm_num) h4).trans_eq (Real.log_exp 2)
  have hlogy_ge_half : Real.log X / 2 ≤ Real.log y := by
    have h1 : Real.log (X / 4) ≤ Real.log y := Real.log_le_log (by positivity) hy_lo
    rw [Real.log_div hX_pos.ne' (by norm_num)] at h1; linarith
  have hlogy_ge4 : (4 : ℝ) ≤ Real.log y := by linarith
  have hlogy_le : Real.log y ≤ Real.log X := Real.log_le_log hy_pos hy_hi
  have hy_exp4 : Real.exp 4 ≤ y := by
    rw [← Real.exp_log hy_pos]; exact Real.exp_le_exp.mpr hlogy_ge4
  have hQ_logX : (Real.log Q) ^ (1 + ε) ≤ Real.log X := by
    rw [← Real.log_exp ((Real.log Q) ^ (1 + ε))]
    exact Real.log_le_log (Real.exp_pos _) hQ_X
  have hα_K : ‖α‖ ≤ (K : ℝ) := hα.trans (by linarith)
  have hα_re_le : α.re ≤ (K : ℝ) := (Complex.re_le_norm α).trans hα_K
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogQ_pos : 0 < Real.log Q := hlog2.trans (Real.log_lt_log zero_lt_two hQ)
  have h4log_y : 4 / Real.log y < δ :=
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) hlogy_ge_half).trans_lt h4log_lt
  have hδ_le_q : δ ≤ 1 / 4 := by linarith
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hLtail := LSeries_term_norm_tsum_le_of_le_divisorPow (a := (fTrunc f α X ·)) hK
    (fun n ↦ (norm_fTrunc_le hk hf hα X n).trans
      (ArithmeticFunction.divisorPow_mono_left (by positivity) h3k_le n)) hy_exp4
  set c : ℝ := 1 + 2 / Real.log y
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < Real.log y)]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]
    have : 2 / Real.log y ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hfac : ∀ t : ℝ, LSeries (fTrunc f α X ·) ((c : ℂ) + t * I) /
      (∏ j ∈ Finset.range (m + 1), (((c : ℂ) + t * I) + (j : ℂ))) =
      hTrunc α f m X ((c : ℂ) + t * I) * (((c : ℂ) + t * I) - 1) ^ (-α) := by
    intro t
    have hre1 : 1 < ((c : ℂ) + t * I).re := by simpa using hc_gt1
    have hre2 : ((c : ℂ) + t * I).re < 5 / 2 := by simp; linarith
    rw [hTrunc_def, mul_assoc, zetaFactor_mul_cpow_eq_riemannZetaPow_div α m hre1 hre2,
      ← mul_div_assoc, eulerProdSmall_def,
      LSeries_fTrunc_eq_mul_riemannZetaPow hk hmul hf hα hX_pos.le hre1]
  have hstrip_T := hlogζ_strip T (by linarith)
  have hH_diff : DifferentiableOn ℂ (hTrunc α f m X)
      (Set.Ioo (1 - 2 * δ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) := by
    have hsub1 : Set.Ioo (1 - 2 * δ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1) ⊆
        {s : ℂ | (1 / 2 : ℝ) < s.re} := fun s hs ↦ by
      change (1 / 2 : ℝ) < s.re; linarith [hs.1.1]
    have hsub2 : Set.Ioo (1 - 2 * δ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1) ⊆
        Set.Ioo (1 - 4 * min (ρ₀ / 2) (c₀ / Real.log (T + 5))) (5 / 2) ×ℂ
          Set.Ioo (-(T + 2)) (T + 2) := fun s hs ↦
      ⟨⟨by linarith [hs.1.1, hδ_le_rT], hs.1.2⟩, ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    have hE := (differentiableOn_eulerProdSmall hk hf hα ⌊X⌋₊).mono hsub1
    have hZ := differentiableOn_zetaFactor_strip α m h4δ_le (hstrip_T.1.mono hsub2)
    have heq : hTrunc α f m X = fun s ↦ eulerProdSmall α f ⌊X⌋₊ s * zetaFactor α m s :=
      funext fun s ↦ hTrunc_def α f m X s
    rw [heq]; exact hE.mul hZ
  let M_J : ℝ := C_H * (Real.log Q) ^ (2 * k + ((N + 1 : ℕ) : ℝ))
  let M_horiz : ℝ := C_strip * (Real.log Q) ^ (2 * k) * (Real.log X) ^ (2 * Real.exp 1 * k) *
    (Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) / T ^ 2)
  let M_vert : ℝ := C_strip * (Real.log Q) ^ (2 * k) * (Real.log X) ^ (2 * Real.exp 1 * k) *
    ((2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
      T ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / δ) ^ (K : ℝ))
  have hH_horiz : ∀ σ ∈ Set.Icc (1 - δ) c,
      ‖hTrunc α f m X ((σ : ℂ) + T * I) * (((σ : ℂ) + T * I) - 1) ^ (-α)‖ ≤ M_horiz ∧
      ‖hTrunc α f m X ((σ : ℂ) - T * I) * (((σ : ℂ) - T * I) - 1) ^ (-α)‖ ≤ M_horiz := by
    intro σ hσ
    constructor
    · have hs_mem : (σ : ℂ) + T * I ∈ Set.Icc (1 - δ) 2 ×ℂ Set.Icc (-T) T :=
        ⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩, ⟨by simp; linarith, by simp⟩⟩
      have hs_rT : (σ : ℂ) + T * I ∈
          Set.Icc (1 - min (ρ₀ / 2) (c₀ / Real.log (T + 5))) 2 ×ℂ Set.Icc (-T) T :=
        ⟨⟨by simp; linarith [hσ.1, hδ_le_rT], by simp; linarith [hσ.2]⟩, hs_mem.2⟩
      rw [hTrunc_def, mul_assoc, norm_mul]
      exact mul_le_mul (hstrip ((σ : ℂ) + T * I) hs_mem)
        (norm_zetaFactor_mul_cpow_horiz_le hK_nn hCζ hα_K hm_bd hT_ge5
          (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2])
          (by simp [abs_of_pos (by linarith : 0 < T)]) (hstrip_T.2 ((σ : ℂ) + T * I) hs_rT))
        (norm_nonneg _) (by positivity)
    · have hs_mem : (σ : ℂ) - T * I ∈ Set.Icc (1 - δ) 2 ×ℂ Set.Icc (-T) T :=
        ⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩, ⟨by simp, by simp; linarith⟩⟩
      have hs_rT : (σ : ℂ) - T * I ∈
          Set.Icc (1 - min (ρ₀ / 2) (c₀ / Real.log (T + 5))) 2 ×ℂ Set.Icc (-T) T :=
        ⟨⟨by simp; linarith [hσ.1, hδ_le_rT], by simp; linarith [hσ.2]⟩, hs_mem.2⟩
      rw [hTrunc_def, mul_assoc, norm_mul]
      exact mul_le_mul (hstrip ((σ : ℂ) - T * I) hs_mem)
        (norm_zetaFactor_mul_cpow_horiz_le hK_nn hCζ hα_K hm_bd hT_ge5
          (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2])
          (by simp [abs_of_pos (by linarith : 0 < T)]) (hstrip_T.2 ((σ : ℂ) - T * I) hs_rT))
        (norm_nonneg _) (by positivity)
  have hH_vert : ∀ t ∈ Set.Icc (-T) T,
      ‖hTrunc α f m X (((1 - δ : ℝ) : ℂ) + t * I) *
        ((((1 - δ : ℝ) : ℂ) + t * I) - 1) ^ (-α)‖ ≤ M_vert := by
    intro t ht
    have hs_mem : ((1 - δ : ℝ) : ℂ) + t * I ∈ Set.Icc (1 - δ) 2 ×ℂ Set.Icc (-T) T :=
      ⟨⟨by simp, by simp; linarith⟩, ⟨by simp [ht.1], by simp [ht.2]⟩⟩
    have hs_rT : ((1 - δ : ℝ) : ℂ) + t * I ∈
        Set.Icc (1 - min (ρ₀ / 2) (c₀ / Real.log (T + 5))) 2 ×ℂ Set.Icc (-T) T :=
      ⟨⟨by simp; linarith [hδ_le_rT], by simp; linarith⟩, hs_mem.2⟩
    rw [hTrunc_def, mul_assoc, norm_mul]
    exact mul_le_mul (hstrip (((1 - δ : ℝ) : ℂ) + t * I) hs_mem)
      (norm_zetaFactor_mul_cpow_vert_le hK_nn hCζ hα_K hT_ge5 hδ_pos hδ_le_q
        (abs_le.mpr ht) (hstrip_T.2 (((1 - δ : ℝ) : ℂ) + t * I) hs_rT))
      (norm_nonneg _) (by positivity)
  have hmain := hPerron hα_K hy_exp4 hδ_pos (by linarith) h4log_y (by linarith)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hLtail.1 hLtail.2 hfac hH_diff hH_anal
    (fun w hw ↦ hH_deriv w hw (N + 1) le_rfl) hH_horiz hH_vert
  have hexp_δ : Real.exp (-(δ * Real.log y)) ≤ (Real.log X) ^ (-C₀ / 2) := by
    have h1 : (C₀ / 2) * Real.log (Real.log X) ≤ δ * Real.log y := by
      have h2 : δ * (Real.log X / 2) = (C₀ / 2) * Real.log (Real.log X) := by
        dsimp only [δ]; field_simp [hlogX_pos.ne']
      rw [← h2]; exact mul_le_mul_of_nonneg_left hlogy_ge_half hδ_pos.le
    rw [Real.rpow_def_of_pos hlogX_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp_δ_half : Real.exp (-(δ * Real.log y) / 2) ≤ (Real.log X) ^ (-C₀ / 4) := by
    have h1 : (C₀ / 4) * Real.log (Real.log X) ≤ δ * Real.log y / 2 := by
      have h2 : δ * (Real.log X / 2) / 2 = (C₀ / 4) * Real.log (Real.log X) := by
        dsimp only [δ]; field_simp [hlogX_pos.ne']; ring
      rw [← h2]; exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogy_ge_half hδ_pos.le) (by norm_num)
    rw [Real.rpow_def_of_pos hlogX_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have h1_δ_le : 1 / δ ≤ Real.log X := by
    dsimp only [δ]
    rw [one_div, inv_div, div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ C₀ * Real.log (Real.log X) :=
      one_le_mul_of_one_le_of_one_le hC₀ hll_ge1
    exact le_mul_of_one_le_right hlogX_pos.le h1
  have hL2_ge1 : (1 : ℝ) ≤ 1 / Real.log 2 := by
    rw [one_le_div hlog2]
    have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact ((Real.log_lt_log zero_lt_two this).trans_eq (Real.log_exp 1)).le
  have hQ_mono_J : (Real.log Q) ^ (2 * k) ≤
      (1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ)) := by
    have hup := rpow_log_Q_mono_up (k := k) hQ (Nat.zero_le J)
    rw [← one_div, max_eq_right hL2_ge1] at hup
    simpa [Nat.cast_zero, add_zero] using hup
  have hT1 : C_rem * M_J * (Real.log y) ^ (α.re - (N : ℝ) - 2) ≤
      C_rem * C_H * (2 : ℝ) ^ (N + 2) * (Real.log Q) ^ (2 * k + (J : ℝ)) *
        (Real.log X) ^ (-E_need) :=
    riesz_level_m_fTrunc_T1 hε hCH hCrem hEneed hN_ge hN_eps hQ hα_re_le hlogX_ge1
      hlogy_ge_half hlogy_ge4 hQ_logX
  have hT2 : C_trunc * Real.exp (-(δ * Real.log y) / 2) *
      ∑ j ∈ Finset.range (N + 1),
        ‖taylorCoeff (hTrunc α f m X) j‖ * (Real.log y) ^ (α.re - 1 - (j : ℝ)) ≤
      C_trunc * ((N : ℝ) + 1) * C_H * (1 / Real.log 2) ^ J *
        (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need) :=
    riesz_level_m_fTrunc_T2 hk hε hB hCζ hCH hCtrunc hQ hδ_pos hα_re_le hlogX_ge1
      hlogy_ge4 hlogy_le hQ_logX hexp_δ_half hC₀_ge hH_deriv
  have hT3 : Real.exp 2 * (Real.log y) ^ K / T ^ m ≤
      Real.exp 2 * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) *
        (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need) := by
    have hpow : (Real.log y) ^ K / T ^ m ≤ (Real.log X) ^ (-E_need) := by
      have h1 : (Real.log y) ^ K ≤ (Real.log X) ^ (K : ℝ) := by
        rw [← Real.rpow_natCast (Real.log y) K]
        exact Real.rpow_le_rpow (by linarith) hlogy_le hK_nn
      have h2 : T ^ m = (Real.log X) ^ (B * (m : ℝ)) := by
        dsimp only [T]; rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hlogX_pos.le]
      rw [h2]
      calc (Real.log y) ^ K / (Real.log X) ^ (B * (m : ℝ))
        _ ≤ (Real.log X) ^ (K : ℝ) / (Real.log X) ^ (B * (m : ℝ)) :=
            div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hlogX_pos.le _)
        _ = (Real.log X) ^ ((K : ℝ) - B * (m : ℝ)) := (Real.rpow_sub hlogX_pos _ _).symm
        _ ≤ (Real.log X) ^ (-E_need) := Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
            have hBm : B ≤ B * (m : ℝ) :=
              le_mul_of_one_le_right (by linarith only [hB]) (by linarith only [hm2])
            have hpos : 0 ≤ 2 * Real.exp 1 * k := by positivity
            linarith only [hB_ge, hBm, hpos])
    have h1Q := one_le_inv_log2_mul_log_Q (J := J) hk hQ
    calc Real.exp 2 * (Real.log y) ^ K / T ^ m
      _ = Real.exp 2 * 1 * ((Real.log y) ^ K / T ^ m) := by ring
      _ ≤ Real.exp 2 * ((1 / Real.log 2) ^ (2 * k + (J : ℝ)) *
            (Real.log Q) ^ (2 * k + (J : ℝ))) * (Real.log X) ^ (-E_need) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1Q (Real.exp_pos 2).le) hpow (by positivity)
            (by positivity)
      _ = Real.exp 2 * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) *
            (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need) := by ring
  have hT4 : Real.exp 2 * M_horiz ≤
      Real.exp 2 * C_strip * Real.exp ((K : ℝ) * Real.pi) *
        (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / Real.log 2) ^ J *
        (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need) := by
    have hpow : (Real.log X) ^ (2 * Real.exp 1 * k) / T ^ 2 ≤ (Real.log X) ^ (-E_need) := by
      have hT2_eq : T ^ 2 = (Real.log X) ^ (2 * B) := by
        dsimp only [T]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogX_pos.le]; congr 1; ring
      rw [hT2_eq, ← Real.rpow_sub hlogX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
    dsimp only [M_horiz]
    calc Real.exp 2 * (C_strip * (Real.log Q) ^ (2 * k) * (Real.log X) ^ (2 * Real.exp 1 * k) *
          (Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) / T ^ 2))
      _ = Real.exp 2 * C_strip * Real.exp ((K : ℝ) * Real.pi) *
          (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (Real.log Q) ^ (2 * k) *
          ((Real.log X) ^ (2 * Real.exp 1 * k) / T ^ 2) := by ring
      _ ≤ Real.exp 2 * C_strip * Real.exp ((K : ℝ) * Real.pi) *
          (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
          ((1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ))) *
          (Real.log X) ^ (-E_need) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ_mono_J (by positivity)) hpow
            (by positivity) (by positivity)
      _ = Real.exp 2 * C_strip * Real.exp ((K : ℝ) * Real.pi) *
          (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / Real.log 2) ^ J *
          (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need) := by ring
  have hT5 : Real.exp (-(δ * Real.log y)) * T * M_vert ≤
      C_strip * (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
        (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / Real.log 2) ^ J *
        (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need) := by
    have hpow : (Real.log X) ^ (-C₀ / 2) * T * (Real.log X) ^ (2 * Real.exp 1 * k) *
        T ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / δ) ^ (K : ℝ) ≤ (Real.log X) ^ (-E_need) := by
      have h1 : (1 / δ) ^ (K : ℝ) ≤ (Real.log X) ^ (K : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1_δ_le hK_nn
      have hT_pow : T * T ^ ((K : ℝ) * C_ζ + (K : ℝ)) =
          (Real.log X) ^ (B * ((K : ℝ) * C_ζ + (K : ℝ) + 1)) := by
        dsimp only [T]; rw [← Real.rpow_mul hlogX_pos.le, ← Real.rpow_add hlogX_pos]; congr 1; ring
      calc (Real.log X) ^ (-C₀ / 2) * T * (Real.log X) ^ (2 * Real.exp 1 * k) *
            T ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / δ) ^ (K : ℝ)
        _ ≤ (Real.log X) ^ (-C₀ / 2) * (Real.log X) ^ (2 * Real.exp 1 * k) *
            (T * T ^ ((K : ℝ) * C_ζ + (K : ℝ))) * (Real.log X) ^ (K : ℝ) := by
            have heq : (Real.log X) ^ (-C₀ / 2) * T * (Real.log X) ^ (2 * Real.exp 1 * k) *
                T ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / δ) ^ (K : ℝ) =
                ((Real.log X) ^ (-C₀ / 2) * (Real.log X) ^ (2 * Real.exp 1 * k) *
                  (T * T ^ ((K : ℝ) * C_ζ + (K : ℝ)))) * (1 / δ) ^ (K : ℝ) := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Real.log X) ^ (-C₀ / 2 + 2 * Real.exp 1 * k +
              B * ((K : ℝ) * C_ζ + (K : ℝ) + 1) + (K : ℝ)) := by
            rw [hT_pow, ← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos,
              ← Real.rpow_add hlogX_pos]
        _ ≤ (Real.log X) ^ (-E_need) := Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by
            have : 0 ≤ (K : ℝ) + (N : ℝ) + 2 := by positivity
            linarith)
    dsimp only [M_vert]
    calc Real.exp (-(δ * Real.log y)) * T *
          (C_strip * (Real.log Q) ^ (2 * k) * (Real.log X) ^ (2 * Real.exp 1 * k) *
            ((2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
              (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * T ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
              (1 / δ) ^ (K : ℝ)))
      _ = C_strip * (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
            (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (Real.log Q) ^ (2 * k) *
            (Real.exp (-(δ * Real.log y)) * T * (Real.log X) ^ (2 * Real.exp 1 * k) *
              T ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / δ) ^ (K : ℝ)) := by ring
      _ ≤ C_strip * (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
            (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
            ((1 / Real.log 2) ^ J * (Real.log Q) ^ (2 * k + (J : ℝ))) *
            (Real.log X) ^ (-E_need) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hQ_mono_J (by positivity)) ?_
            (by positivity) (by positivity)
          refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_δ (by positivity))
              (by positivity)) (by positivity)) (by positivity)).trans hpow
      _ = C_strip * (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
            (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / Real.log 2) ^ J *
            (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need) := by ring
  have hy_pow : y ^ (m + 1) ≤ X ^ (m + 1) := pow_le_pow_left₀ hy_pos.le hy_hi (m + 1)
  refine hmain.trans ?_
  calc y ^ (m + 1) * _
    _ ≤ X ^ (m + 1) *
        ((C_rem * C_H * (2 : ℝ) ^ (N + 2) +
          C_trunc * ((N : ℝ) + 1) * C_H * (1 / Real.log 2) ^ J +
          Real.exp 2 * (1 / Real.log 2) ^ (2 * k + (J : ℝ)) +
          Real.exp 2 * C_strip * Real.exp ((K : ℝ) * Real.pi) *
            (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / Real.log 2) ^ J +
          C_strip * (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
            (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / Real.log 2) ^ J) *
          (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need)) := by
        refine mul_le_mul hy_pow ?_ (by positivity) (by positivity)
        linarith [hT1, hT2, hT3, hT4, hT5]
    _ = _ := by ring

/-- Level-$m$ Perron--keyhole--Hankel Riesz-mean bound for the divisor-power majorant
`ArithmeticFunction.divisorPow (K : ℂ)` on $y \in [X / 4, X]$. -/
theorem riesz_level_m_divisorPow_bound {k B C₀ ρ₀ c₀ C_ζ C_zK C_rem C_trunc E_need : ℝ}
    {m N J K : ℕ} (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hB : 1 ≤ B)
    (hCζ : 0 < C_ζ) (hCzK : 0 < C_zK) (hCrem : 0 < C_rem) (hCtrunc : 0 < C_trunc)
    (hEneed : 0 < E_need) (hK : 1 ≤ K) (hm_ge2 : 2 ≤ m)
    (hm_bd : (K : ℝ) * C_ζ + (K : ℝ) + 2 ≤ (m : ℝ))
    (hN_ge_EK : E_need + (K : ℝ) ≤ (N : ℝ))
    (hB_ge : E_need + (K : ℝ) + 2 * Real.exp 1 * k + 2 ≤ B)
    (hC₀_ge : 4 * (2 * Real.exp 1 * k + B * ((K : ℝ) * C_ζ + (K : ℝ) + 1) + (K : ℝ) +
      E_need + (K : ℝ) + (N : ℝ) + 2) ≤ C₀)
    (hlogζ_strip : ∀ T : ℝ, 2 ≤ T →
      let r_T := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
      DifferentiableOn ℂ logZetaOne
        (Set.Ioo (1 - 4 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 2)) (T + 2)) ∧
      (∀ s ∈ Set.Icc (1 - r_T) 2 ×ℂ Set.Icc (-T) T, ‖logZetaOne s‖ ≤ C_ζ * Real.log (T + 5)))
    (hPerron : ∀ {a : ℕ → ℂ} {H : ℂ → ℂ} {α : ℂ} {y δ T M_tail M_J M_horiz M_vert : ℝ},
      ‖α‖ ≤ (K : ℝ) → Real.exp 4 ≤ y →
      0 < δ → 4 * δ < 1 → 4 / Real.log y < δ → 2 ≤ T →
      0 ≤ M_tail → 0 ≤ M_J → 0 ≤ M_horiz → 0 ≤ M_vert →
      let c : ℝ := 1 + 2 / Real.log y
      LSeriesSummable a (c : ℂ) →
      (∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ M_tail) →
      (∀ t : ℝ, LSeries a ((c : ℂ) + t * I) /
          (∏ j ∈ Finset.range (m + 1), (((c : ℂ) + t * I) + (j : ℂ))) =
        H ((c : ℂ) + t * I) * (((c : ℂ) + t * I) - 1) ^ (-α)) →
      DifferentiableOn ℂ H (Set.Ioo (1 - 2 * δ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) →
      AnalyticOnNhd ℂ H (Metric.closedBall (1 : ℂ) δ) →
      (∀ w ∈ Metric.closedBall (1 : ℂ) δ, ‖iteratedDeriv (N + 1) H w‖ ≤ M_J) →
      (∀ σ ∈ Set.Icc (1 - δ) c,
        ‖H ((σ : ℂ) + T * I) * (((σ : ℂ) + T * I) - 1) ^ (-α)‖ ≤ M_horiz ∧
        ‖H ((σ : ℂ) - T * I) * (((σ : ℂ) - T * I) - 1) ^ (-α)‖ ≤ M_horiz) →
      (∀ t ∈ Set.Icc (-T) T,
        ‖H (((1 - δ : ℝ) : ℂ) + t * I) * ((((1 - δ : ℝ) : ℂ) + t * I) - 1) ^ (-α)‖ ≤ M_vert) →
      ‖rieszMeanC a m y - sdMainTerm (taylorCoeff H) α m N y‖ ≤
        y ^ (m + 1) * (
          C_rem * M_J * (Real.log y) ^ (α.re - (N : ℝ) - 2) +
          C_trunc * Real.exp (-(δ * Real.log y) / 2) *
            ∑ j ∈ Finset.range (N + 1),
              ‖taylorCoeff H j‖ * (Real.log y) ^ (α.re - 1 - (j : ℝ)) +
          Real.exp 2 * M_tail / T ^ m +
          Real.exp 2 * M_horiz +
          Real.exp (-(δ * Real.log y)) * T * M_vert))
    {Q X y : ℝ} (hQ : 2 < Q) (hX_exp8 : Real.exp 8 ≤ X)
    (hy_lo : X / 4 ≤ y) (hy_hi : y ≤ X)
    (hT_ge5 : 5 ≤ (Real.log X) ^ B) (hll_ge1 : 1 ≤ Real.log (Real.log X))
    (hδ_pos : 0 < C₀ * Real.log (Real.log X) / Real.log X)
    (h4δ_le : 4 * (C₀ * Real.log (Real.log X) / Real.log X) ≤ 1 / 4)
    (hδ_le_rT : C₀ * Real.log (Real.log X) / Real.log X ≤
      min (ρ₀ / 2) (c₀ / Real.log ((Real.log X) ^ B + 5)))
    (h4log_lt : 4 / (Real.log X / 2) < C₀ * Real.log (Real.log X) / Real.log X)
    (hZ_anal : AnalyticOnNhd ℂ (zetaFactor (K : ℂ) m)
      (Metric.closedBall (1 : ℂ) (C₀ * Real.log (Real.log X) / Real.log X)))
    (hZ_deriv : ∀ s ∈ Metric.closedBall (1 : ℂ) (C₀ * Real.log (Real.log X) / Real.log X),
      ∀ j ≤ N + 1, ‖iteratedDeriv j (zetaFactor (K : ℂ) m) s‖ ≤ C_zK) :
    ‖rieszMeanC (ArithmeticFunction.divisorPow (K : ℂ) ·) m y -
        sdMainTerm (taylorCoeff (zetaFactor (K : ℂ) m)) (K : ℂ) m N y‖ ≤
      ((C_rem * C_zK * (2 : ℝ) ^ (N + 2) +
        C_trunc * ((N : ℝ) + 1) * C_zK +
        Real.exp 2 +
        Real.exp 2 * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) +
        (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ))) *
        (1 / Real.log 2) ^ (2 * k + (J : ℝ))) *
      X ^ (m + 1) * (Real.log Q) ^ (2 * k + (J : ℝ)) * (Real.log X) ^ (-E_need) := by
  set δ := C₀ * Real.log (Real.log X) / Real.log X
  set T := (Real.log X) ^ B
  have hlogX_ge8 : (8 : ℝ) ≤ Real.log X := by
    rw [← Real.log_exp 8]; exact Real.log_le_log (Real.exp_pos 8) hX_exp8
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log X := by linarith
  have hX_pos : 0 < X := (Real.exp_pos 8).trans_le hX_exp8
  have hy_pos : 0 < y := (by positivity : (0 : ℝ) < X / 4).trans_le hy_lo
  have hlog4_lt2 : Real.log 4 < 2 := by
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [he]
    exact (Real.log_lt_log (by norm_num) h4).trans_eq (Real.log_exp 2)
  have hlogy_ge_half : Real.log X / 2 ≤ Real.log y := by
    have h1 : Real.log (X / 4) ≤ Real.log y := Real.log_le_log (by positivity) hy_lo
    rw [Real.log_div hX_pos.ne' (by norm_num)] at h1; linarith
  have hlogy_ge4 : (4 : ℝ) ≤ Real.log y := by linarith
  have hlogy_le : Real.log y ≤ Real.log X := Real.log_le_log hy_pos hy_hi
  have hy_exp4 : Real.exp 4 ≤ y := by
    rw [← Real.exp_log hy_pos]; exact Real.exp_le_exp.mpr hlogy_ge4
  have hK_norm : ‖(K : ℂ)‖ ≤ (K : ℝ) := by rw [Complex.norm_natCast]
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have h4log_y : 4 / Real.log y < δ :=
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) hlogy_ge_half).trans_lt h4log_lt
  have hδ_le_q : δ ≤ 1 / 4 := by linarith
  have hLtail := LSeries_term_norm_tsum_le_of_le_divisorPow
    (a := (ArithmeticFunction.divisorPow (K : ℂ) ·)) hK (fun n ↦ by
      rw [show (K : ℂ) = ((K : ℝ) : ℂ) by simp, ← ArithmeticFunction.ofReal_divisorPow,
        Complex.norm_real,
        Real.norm_of_nonneg (ArithmeticFunction.divisorPow_nonneg hK_nn n)]) hy_exp4
  set c : ℝ := 1 + 2 / Real.log y
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < Real.log y)]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]
    have : 2 / Real.log y ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hfac : ∀ t : ℝ, LSeries (ArithmeticFunction.divisorPow (K : ℂ) ·) ((c : ℂ) + t * I) /
      (∏ j ∈ Finset.range (m + 1), (((c : ℂ) + t * I) + (j : ℂ))) =
      zetaFactor (K : ℂ) m ((c : ℂ) + t * I) * (((c : ℂ) + t * I) - 1) ^ (-(K : ℂ)) := by
    intro t
    have hre1 : 1 < ((c : ℂ) + t * I).re := by simpa using hc_gt1
    have hre2 : ((c : ℂ) + t * I).re < 5 / 2 := by simp; linarith
    rw [zetaFactor_mul_cpow_eq_riemannZetaPow_div (K : ℂ) m hre1 hre2,
      ArithmeticFunction.LSeries_divisorPow_eq_riemannZetaPow (K : ℂ) hre1]
  have hstrip_T := hlogζ_strip T (by linarith)
  have hZ_diff : DifferentiableOn ℂ (zetaFactor (K : ℂ) m)
      (Set.Ioo (1 - 2 * δ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) := by
    have hsub2 : Set.Ioo (1 - 2 * δ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1) ⊆
        Set.Ioo (1 - 4 * min (ρ₀ / 2) (c₀ / Real.log (T + 5))) (5 / 2) ×ℂ
          Set.Ioo (-(T + 2)) (T + 2) := fun s hs ↦
      ⟨⟨by linarith [hs.1.1, hδ_le_rT], hs.1.2⟩, ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    exact differentiableOn_zetaFactor_strip (K : ℂ) m h4δ_le (hstrip_T.1.mono hsub2)
  let M_horiz : ℝ := Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) / T ^ 2
  let M_vert : ℝ := (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
    (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * T ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / δ) ^ (K : ℝ)
  have hZ_horiz : ∀ σ ∈ Set.Icc (1 - δ) c,
      ‖zetaFactor (K : ℂ) m ((σ : ℂ) + T * I) *
        (((σ : ℂ) + T * I) - 1) ^ (-(K : ℂ))‖ ≤ M_horiz ∧
      ‖zetaFactor (K : ℂ) m ((σ : ℂ) - T * I) *
        (((σ : ℂ) - T * I) - 1) ^ (-(K : ℂ))‖ ≤ M_horiz := by
    intro σ hσ
    constructor
    · exact norm_zetaFactor_mul_cpow_horiz_le hK_nn hCζ hK_norm hm_bd hT_ge5
        (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2])
        (by simp [abs_of_pos (by linarith : 0 < T)])
        (hstrip_T.2 ((σ : ℂ) + T * I)
          ⟨⟨by simp; linarith [hσ.1, hδ_le_rT], by simp; linarith [hσ.2]⟩,
           ⟨by simp; linarith, by simp⟩⟩)
    · exact norm_zetaFactor_mul_cpow_horiz_le hK_nn hCζ hK_norm hm_bd hT_ge5
        (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2])
        (by simp [abs_of_pos (by linarith : 0 < T)])
        (hstrip_T.2 ((σ : ℂ) - T * I)
          ⟨⟨by simp; linarith [hσ.1, hδ_le_rT], by simp; linarith [hσ.2]⟩,
           ⟨by simp, by simp; linarith⟩⟩)
  have hZ_vert : ∀ t ∈ Set.Icc (-T) T,
      ‖zetaFactor (K : ℂ) m (((1 - δ : ℝ) : ℂ) + t * I) *
        ((((1 - δ : ℝ) : ℂ) + t * I) - 1) ^ (-(K : ℂ))‖ ≤ M_vert := by
    intro t ht
    exact norm_zetaFactor_mul_cpow_vert_le hK_nn hCζ hK_norm hT_ge5 hδ_pos hδ_le_q
      (abs_le.mpr ht)
      (hstrip_T.2 (((1 - δ : ℝ) : ℂ) + t * I)
        ⟨⟨by simp; linarith [hδ_le_rT], by simp; linarith⟩, ⟨by simp [ht.1], by simp [ht.2]⟩⟩)
  have hmain := hPerron hK_norm hy_exp4 hδ_pos (by linarith) h4log_y (by linarith)
    (by positivity) hCzK.le (by positivity) (by positivity)
    hLtail.1 hLtail.2 hfac hZ_diff hZ_anal
    (fun w hw ↦ hZ_deriv w hw (N + 1) le_rfl) hZ_horiz hZ_vert
  have hexp_δ : Real.exp (-(δ * Real.log y)) ≤ (Real.log X) ^ (-C₀ / 2) := by
    have h1 : (C₀ / 2) * Real.log (Real.log X) ≤ δ * Real.log y := by
      have h2 : δ * (Real.log X / 2) = (C₀ / 2) * Real.log (Real.log X) := by
        dsimp only [δ]; field_simp [hlogX_pos.ne']
      rw [← h2]; exact mul_le_mul_of_nonneg_left hlogy_ge_half hδ_pos.le
    rw [Real.rpow_def_of_pos hlogX_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp_δ_half : Real.exp (-(δ * Real.log y) / 2) ≤ (Real.log X) ^ (-C₀ / 4) := by
    have h1 : (C₀ / 4) * Real.log (Real.log X) ≤ δ * Real.log y / 2 := by
      have h2 : δ * (Real.log X / 2) / 2 = (C₀ / 4) * Real.log (Real.log X) := by
        dsimp only [δ]; field_simp [hlogX_pos.ne']; ring
      rw [← h2]; exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogy_ge_half hδ_pos.le) (by norm_num)
    rw [Real.rpow_def_of_pos hlogX_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have h1_δ_le : 1 / δ ≤ Real.log X := by
    dsimp only [δ]
    rw [one_div, inv_div, div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ C₀ * Real.log (Real.log X) :=
      one_le_mul_of_one_le_of_one_le hC₀ hll_ge1
    exact le_mul_of_one_le_right hlogX_pos.le h1
  have hT1 : C_rem * C_zK * (Real.log y) ^ (((K : ℂ)).re - (N : ℝ) - 2) ≤
      C_rem * C_zK * (2 : ℝ) ^ (N + 2) * (Real.log X) ^ (-E_need) := by
    rw [Complex.natCast_re]
    have h2 : (Real.log y) ^ ((K : ℝ) - (N : ℝ) - 2) ≤
        (Real.log X / 2) ^ ((K : ℝ) - (N : ℝ) - 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hlogy_ge_half (by linarith)
    rw [Real.div_rpow hlogX_pos.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at h2
    have h3 : (2 : ℝ) ^ (-((K : ℝ) - (N : ℝ) - 2)) ≤ (2 : ℝ) ^ (N + 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) (N + 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; linarith
    have h4 : (Real.log X) ^ ((K : ℝ) - (N : ℝ) - 2) ≤ (Real.log X) ^ (-E_need) :=
      Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
    calc C_rem * C_zK * (Real.log y) ^ ((K : ℝ) - (N : ℝ) - 2)
      _ ≤ C_rem * C_zK * ((2 : ℝ) ^ (N + 2) * (Real.log X) ^ (-E_need)) :=
          mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul h3 h4 (Real.rpow_nonneg hlogX_pos.le _) (by positivity)))
            (by positivity)
      _ = C_rem * C_zK * (2 : ℝ) ^ (N + 2) * (Real.log X) ^ (-E_need) := by ring
  have hT2 : C_trunc * Real.exp (-(δ * Real.log y) / 2) *
      ∑ j ∈ Finset.range (N + 1),
        ‖taylorCoeff (zetaFactor (K : ℂ) m) j‖ * (Real.log y) ^ (((K : ℂ)).re - 1 - (j : ℝ)) ≤
      C_trunc * ((N : ℝ) + 1) * C_zK * (Real.log X) ^ (-E_need) := by
    have hsum : ∑ j ∈ Finset.range (N + 1),
          ‖taylorCoeff (zetaFactor (K : ℂ) m) j‖ * (Real.log y) ^ (((K : ℂ)).re - 1 - (j : ℝ)) ≤
        ((N : ℝ) + 1) * C_zK * (Real.log X) ^ (K : ℝ) := by
      calc ∑ j ∈ Finset.range (N + 1),
            ‖taylorCoeff (zetaFactor (K : ℂ) m) j‖ * (Real.log y) ^ (((K : ℂ)).re - 1 - (j : ℝ))
        _ ≤ ∑ _j ∈ Finset.range (N + 1), (C_zK * (Real.log X) ^ (K : ℝ)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have htc : ‖taylorCoeff (zetaFactor (K : ℂ) m) j‖ ≤ C_zK := by
              rw [taylorCoeff_def, norm_div, Complex.norm_natCast]
              have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
              exact (div_le_self (norm_nonneg _) hfac1).trans
                (hZ_deriv 1 (Metric.mem_closedBall_self hδ_pos.le) j (by omega))
            have hlogy_K : (Real.log y) ^ (((K : ℂ)).re - 1 - (j : ℝ)) ≤
                (Real.log X) ^ (K : ℝ) := by
              rw [Complex.natCast_re]
              exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
                (by linarith [Nat.cast_nonneg (α := ℝ) j])).trans
                (Real.rpow_le_rpow (by linarith) hlogy_le hK_nn)
            exact mul_le_mul htc hlogy_K (Real.rpow_nonneg (by linarith) _) hCzK.le
        _ = ((N : ℝ) + 1) * C_zK * (Real.log X) ^ (K : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    calc C_trunc * Real.exp (-(δ * Real.log y) / 2) * _
      _ ≤ C_trunc * (Real.log X) ^ (-C₀ / 4) * (((N : ℝ) + 1) * C_zK * (Real.log X) ^ (K : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_δ_half hCtrunc.le) hsum
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = C_trunc * ((N : ℝ) + 1) * C_zK * ((Real.log X) ^ (-C₀ / 4 + (K : ℝ))) := by
          rw [Real.rpow_add hlogX_pos]; ring
      _ ≤ C_trunc * ((N : ℝ) + 1) * C_zK * (Real.log X) ^ (-E_need) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by
            have : 0 ≤ 2 * Real.exp 1 * k + B * ((K : ℝ) * C_ζ + (K : ℝ) + 1) + (K : ℝ) +
                (N : ℝ) := by positivity
            linarith)) (by positivity)
  have hT3 : Real.exp 2 * (Real.log y) ^ K / T ^ m ≤ Real.exp 2 * (Real.log X) ^ (-E_need) := by
    have h1 : (Real.log y) ^ K ≤ (Real.log X) ^ (K : ℝ) := by
      rw [← Real.rpow_natCast (Real.log y) K]
      exact Real.rpow_le_rpow (by linarith) hlogy_le hK_nn
    have h2 : T ^ m = (Real.log X) ^ (B * (m : ℝ)) := by
      dsimp only [T]; rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hlogX_pos.le]
    rw [mul_div_assoc, h2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 2).le
    calc (Real.log y) ^ K / (Real.log X) ^ (B * (m : ℝ))
      _ ≤ (Real.log X) ^ (K : ℝ) / (Real.log X) ^ (B * (m : ℝ)) :=
          div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hlogX_pos.le _)
      _ = (Real.log X) ^ ((K : ℝ) - B * (m : ℝ)) := (Real.rpow_sub hlogX_pos _ _).symm
      _ ≤ (Real.log X) ^ (-E_need) := Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
          have hBm : B ≤ B * (m : ℝ) :=
            le_mul_of_one_le_right (by linarith only [hB]) (by linarith only [hm2])
          have hpos : 0 ≤ 2 * Real.exp 1 * k := by positivity
          linarith only [hB_ge, hBm, hpos])
  have hT4 : Real.exp 2 * M_horiz ≤
      Real.exp 2 * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
        (Real.log X) ^ (-E_need) := by
    have hpow : (1 : ℝ) / T ^ 2 ≤ (Real.log X) ^ (-E_need) := by
      have hT2_eq : T ^ 2 = (Real.log X) ^ (2 * B) := by
        dsimp only [T]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogX_pos.le]; congr 1; ring
      rw [hT2_eq, one_div, ← Real.rpow_neg hlogX_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by
        have : 0 ≤ (K : ℝ) + 2 * Real.exp 1 * k := by positivity
        linarith)
    dsimp only [M_horiz]
    calc Real.exp 2 * (Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) / T ^ 2)
      _ = Real.exp 2 * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
          (1 / T ^ 2) := by ring
      _ ≤ Real.exp 2 * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
          (Real.log X) ^ (-E_need) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hT5 : Real.exp (-(δ * Real.log y)) * T * M_vert ≤
      (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
        (Real.log X) ^ (-E_need) := by
    have hpow : (Real.log X) ^ (-C₀ / 2) * T * T ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
        (1 / δ) ^ (K : ℝ) ≤ (Real.log X) ^ (-E_need) := by
      have h1 : (1 / δ) ^ (K : ℝ) ≤ (Real.log X) ^ (K : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1_δ_le hK_nn
      have hT_pow : T * T ^ ((K : ℝ) * C_ζ + (K : ℝ)) =
          (Real.log X) ^ (B * ((K : ℝ) * C_ζ + (K : ℝ) + 1)) := by
        dsimp only [T]; rw [← Real.rpow_mul hlogX_pos.le, ← Real.rpow_add hlogX_pos]; congr 1; ring
      calc (Real.log X) ^ (-C₀ / 2) * T * T ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (1 / δ) ^ (K : ℝ)
        _ = (Real.log X) ^ (-C₀ / 2) * (T * T ^ ((K : ℝ) * C_ζ + (K : ℝ))) * (1 / δ) ^ (K : ℝ) := by
            ring
        _ ≤ (Real.log X) ^ (-C₀ / 2) * (T * T ^ ((K : ℝ) * C_ζ + (K : ℝ))) *
            (Real.log X) ^ (K : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Real.log X) ^ (-C₀ / 2 + B * ((K : ℝ) * C_ζ + (K : ℝ) + 1) + (K : ℝ)) := by
            rw [hT_pow, ← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]
        _ ≤ (Real.log X) ^ (-E_need) := Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by
            have : 0 ≤ 2 * Real.exp 1 * k + (K : ℝ) + (N : ℝ) + 2 := by positivity
            linarith)
    dsimp only [M_vert]
    calc Real.exp (-(δ * Real.log y)) * T *
          ((2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
            (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * T ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
            (1 / δ) ^ (K : ℝ))
      _ = (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
          (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
          (Real.exp (-(δ * Real.log y)) * T * T ^ ((K : ℝ) * C_ζ + (K : ℝ)) *
            (1 / δ) ^ (K : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) *
          (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) * (Real.log X) ^ (-E_need) :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hexp_δ (by positivity)) (by positivity))
              (by positivity)).trans hpow) (by positivity)
  have h1Q := one_le_inv_log2_mul_log_Q (J := J) hk hQ
  have hy_pow : y ^ (m + 1) ≤ X ^ (m + 1) := pow_le_pow_left₀ hy_pos.le hy_hi (m + 1)
  refine hmain.trans ?_
  calc y ^ (m + 1) * _
    _ ≤ X ^ (m + 1) *
        ((C_rem * C_zK * (2 : ℝ) ^ (N + 2) + C_trunc * ((N : ℝ) + 1) * C_zK + Real.exp 2 +
          Real.exp 2 * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) +
          (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ))) *
          1 * (Real.log X) ^ (-E_need)) := by
        refine mul_le_mul hy_pow ?_ (by positivity) (by positivity)
        linarith [hT1, hT2, hT3, hT4, hT5]
    _ ≤ X ^ (m + 1) *
        ((C_rem * C_zK * (2 : ℝ) ^ (N + 2) + C_trunc * ((N : ℝ) + 1) * C_zK + Real.exp 2 +
          Real.exp 2 * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ)) +
          (2 : ℝ) ^ (m + 1) * Real.exp ((K : ℝ) * Real.pi) * (2 : ℝ) ^ ((K : ℝ) * C_ζ + (K : ℝ))) *
          ((1 / Real.log 2) ^ (2 * k + (J : ℝ)) * (Real.log Q) ^ (2 * k + (J : ℝ))) *
          (Real.log X) ^ (-E_need)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1Q (by positivity))
            (Real.rpow_nonneg hlogX_pos.le _)) (by positivity)
    _ = _ := by ring

end PaperLib
