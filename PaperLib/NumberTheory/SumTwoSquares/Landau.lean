module

public import PaperLib.NumberTheory.SumTwoSquares.Counting
public import PaperLib.NumberTheory.SumTwoSquares.KeyholeContour
public import PaperLib.NumberTheory.SumTwoSquares.SqrtBranch
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Landau's Asymptotic Formula for Sums of Two Squares

Combines the truncated Perron approximation (`PaperLib.NumberTheory.SumTwoSquares.Counting`),
the fixed-ball holomorphic square-root bridge (`PaperLib.NumberTheory.SumTwoSquares.SqrtBranch`),
and the keyhole contour shift (`PaperLib.NumberTheory.SumTwoSquares.KeyholeContour`) to prove
Landau's asymptotic formula (1908) for the number of sums of two squares up to $x$, together with
uniform dyadic and full lower bounds of order $R / \sqrt{\log R}$, under standard Lean axioms.

## Main declarations

- `SumTwoSquares.sumTwoSquaresCount_asymptotic`,
  `SumTwoSquares.sumTwoSquaresCountNonneg_asymptotic`: Landau's asymptotic formula with error
  $O(x / (\log x)^{3/2})$.
- `SumTwoSquares.exists_sumTwoSquaresCount_Icc_ge`: dyadic and full lower bounds of order
  $R / \sqrt{\log R}$.
-/

public section

open Complex Real Filter Set MeasureTheory Metric Asymptotics
open scoped Interval Topology

namespace SumTwoSquares

/-! ### Contour bounds and Landau's asymptotic formula -/

private lemma norm_cpow_neg_half_eq {w : ℂ} (hw : w ≠ 0) :
    ‖w ^ (-(1 / 2 : ℂ))‖ = ‖w‖ ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_cpow_of_ne_zero hw]; simp

private lemma norm_horz_integrals_le {c σ₀ T y M_H : ℝ} {H : ℂ → ℂ}
    (hc : 0 < c) (h1σ₀ : 1 < σ₀) (hT : 1 ≤ T) (hy : 1 ≤ y) (hM_H : 0 ≤ M_H)
    (hbd : ∀ σ ∈ Icc (1 - c) σ₀, ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖H ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ M_H) :
    ‖(2 * Real.pi * I)⁻¹ *
      ((∫ σ in (1 - c)..σ₀,
          H ((σ : ℂ) + (T : ℂ) * I) * (((σ : ℂ) + (T : ℂ) * I) - 1) ^ (-(1 / 2 : ℂ)) *
            (y : ℂ) ^ ((σ : ℂ) + (T : ℂ) * I)) -
        (∫ σ in (1 - c)..σ₀,
          H ((σ : ℂ) - (T : ℂ) * I) * (((σ : ℂ) - (T : ℂ) * I) - 1) ^ (-(1 / 2 : ℂ)) *
            (y : ℂ) ^ ((σ : ℂ) - (T : ℂ) * I)))‖ ≤
      Real.pi⁻¹ * (σ₀ - (1 - c)) * M_H * T ^ (-(1 / 2 : ℝ)) * y ^ σ₀ := by
  have hy_pos : 0 < y := by linarith
  have hT_pos : 0 < T := by linarith
  have hle : 1 - c ≤ σ₀ := by linarith
  let B : ℝ := M_H * T ^ (-(1 / 2 : ℝ)) * y ^ σ₀
  have h_one : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖∫ σ in (1 - c)..σ₀,
          H ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I) *
            (((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I) - 1) ^ (-(1 / 2 : ℂ)) *
            (y : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        B * (σ₀ - (1 - c)) := by
    intro sgn hsgn
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hle)])
    rw [uIoc_of_le hle] at hσ
    have hσ_cc : σ ∈ Icc (1 - c) σ₀ := Ioc_subset_Icc_self hσ
    set w : ℂ := (σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 1
    have hw_im : |w.im| = T := by
      have : w.im = sgn * T := by simp [w]
      rw [this, abs_mul]; rcases hsgn with rfl | rfl <;> simp [abs_of_pos hT_pos]
    have hw_norm_ge : T ≤ ‖w‖ := hw_im ▸ Complex.abs_im_le_norm w
    have hw_pow : ‖w ^ (-(1 / 2 : ℂ))‖ ≤ T ^ (-(1 / 2 : ℝ)) := by
      rw [norm_cpow_neg_half_eq (fun h0 ↦ by rw [h0, norm_zero] at hw_norm_ge; linarith)]
      exact Real.rpow_le_rpow_of_nonpos hT_pos hw_norm_ge (by norm_num)
    have hy_pow : ‖(y : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ y ^ σ₀ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      simpa using Real.rpow_le_rpow_of_exponent_le hy hσ_cc.2
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hbd σ hσ_cc sgn hsgn) hw_pow (norm_nonneg _) hM_H) hy_pow
      (norm_nonneg _) (by positivity)
  have hpos' := h_one 1 (Or.inl rfl)
  simp only [one_mul] at hpos'
  have hneg' := h_one (-1) (Or.inr rfl)
  simp only [neg_mul, one_mul, Complex.ofReal_neg, ← sub_eq_add_neg] at hneg'
  have hpre : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
  have hsub := (norm_sub_le _ _).trans (add_le_add hpos' hneg')
  rw [norm_mul, hpre]
  exact (mul_le_mul_of_nonneg_left hsub
    (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)).trans_eq (by dsimp only [B]; ring)

private lemma norm_leftVert_integral_le {c T y M_L : ℝ} {H : ℂ → ℂ}
    (hc : 0 < c) (hT : 0 < T) (hy : 0 < y) (hM_L : 0 ≤ M_L)
    (hbd : ∀ t ∈ Icc (-T) T, ‖H (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L) :
    ‖(2 * Real.pi : ℂ)⁻¹ *
      ∫ t in (-T)..T,
        H (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
          ((((1 - c : ℝ) : ℂ) + (t : ℂ) * I) - 1) ^ (-(1 / 2 : ℂ)) *
          (y : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * Real.pi)⁻¹ * (2 * T) * M_L * c ^ (-(1 / 2 : ℝ)) * y ^ (1 - c) := by
  have hint_bd :
      ‖∫ t in (-T)..T,
        H (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
          ((((1 - c : ℝ) : ℂ) + (t : ℂ) * I) - 1) ^ (-(1 / 2 : ℂ)) *
          (y : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        (M_L * c ^ (-(1 / 2 : ℝ)) * y ^ (1 - c)) * |T - (-T)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le (by linarith : -T ≤ T)] at ht
    set w : ℂ := ((1 - c : ℝ) : ℂ) + (t : ℂ) * I - 1
    have hw_re : |w.re| = c := by
      have hw' : w.re = -c := by simp [w]
      rw [hw', abs_neg, abs_of_pos hc]
    have hw_norm_ge : c ≤ ‖w‖ := hw_re ▸ Complex.abs_re_le_norm w
    have hw_pow : ‖w ^ (-(1 / 2 : ℂ))‖ ≤ c ^ (-(1 / 2 : ℝ)) := by
      rw [norm_cpow_neg_half_eq (fun h0 ↦ by rw [h0, norm_zero] at hw_norm_ge; linarith)]
      exact Real.rpow_le_rpow_of_nonpos hc hw_norm_ge (by norm_num)
    have hy_pow : ‖(y : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ = y ^ (1 - c) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
    rw [norm_mul, norm_mul, hy_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hbd t (Ioc_subset_Icc_self ht)) hw_pow (norm_nonneg _) hM_L)
      (Real.rpow_nonneg hy.le _)
  have hpre : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]
  have hlen : |T - (-T)| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [norm_mul, hpre]
  exact (mul_le_mul_of_nonneg_left (hint_bd.trans_eq (by rw [hlen])) (by positivity)).trans_eq
    (by ring)

private lemma abs_log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : x / 2 ≤ y) (hyx : |y - x| ≤ 1) :
    |Real.log y - Real.log x| ≤ 2 / x := by
  have hy_pos : 0 < y := by linarith
  rcases le_or_gt x y with hxy | hyx'
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx)
    rw [Real.log_div hy_pos.ne' hx.ne', show y / x - 1 = (y - x) / x by field_simp] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx hxy))]
    exact h1.trans ((div_le_div_of_nonneg_right (abs_le.mp hyx).2 hx.le).trans
      (div_le_div_of_nonneg_right (by norm_num) hx.le))
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy_pos)
    rw [Real.log_div hx.ne' hy_pos.ne', show x / y - 1 = (x - y) / y by field_simp] at h1
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hy_pos hyx'.le))]
    exact (by linarith : -(Real.log y - Real.log x) ≤ (x - y) / y).trans
      ((div_le_div₀ zero_le_one (by linarith [(abs_le.mp hyx).1] : x - y ≤ 1)
        (by positivity) hy).trans_eq (by ring))

private lemma y_half_params (x L y : ℝ) (hx_exp10 : Real.exp 10 ≤ x)
    (hL : L = Real.log x) (hy : y = (⌊x⌋₊ : ℝ) + 1 / 2) :
    0 < x ∧ 10 ≤ L ∧ |y - x| ≤ 1 ∧ x / 2 ≤ y ∧ y ≤ 2 * x ∧
      L / 2 ≤ Real.log y ∧ y ^ (1 + 1 / L) ≤ 4 * Real.exp 1 * x := by
  have hx_pos : 0 < x := (Real.exp_pos 10).trans_le hx_exp10
  have hL_ge10 : 10 ≤ L := by
    simpa [hL, Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hx_exp10
  have hL_pos : 0 < L := by linarith
  have hy_x_diff : |y - x| ≤ 1 := abs_le.mpr
    ⟨by rw [hy]; linarith [Nat.lt_floor_add_one x], by rw [hy]; linarith [Nat.floor_le hx_pos.le]⟩
  have hy_lo : x / 2 ≤ y := by
    linarith [Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0), hx_exp10, (abs_le.mp hy_x_diff).1]
  have hy_hi : y ≤ 2 * x := by
    linarith [Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0), hx_exp10, (abs_le.mp hy_x_diff).2]
  have hy_pos : 0 < y := by linarith
  have hLy_ge : L / 2 ≤ Real.log y := by
    have h1 : L - Real.log 2 ≤ Real.log y := by
      rw [hL, ← Real.log_div hx_pos.ne' two_ne_zero]; exact Real.log_le_log (by positivity) hy_lo
    linarith [Real.log_two_lt_d9]
  have hy_σ₀_le : y ^ (1 + 1 / L) ≤ 4 * Real.exp 1 * x := by
    have h2_rpow : (2 : ℝ) ^ (1 / L) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (div_le_one_of_le₀ (by linarith) hL_pos.le)).trans_eq (Real.rpow_one 2)
    have hx_rpow : x ^ (1 / L) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hx_pos, ← hL, mul_one_div_cancel hL_pos.ne']
    rw [Real.rpow_add hy_pos, Real.rpow_one]
    have h2x_le : y ^ (1 / L) ≤ 2 * Real.exp 1 := by
      refine (Real.rpow_le_rpow hy_pos.le hy_hi (by positivity)).trans ?_
      rw [Real.mul_rpow (by norm_num) hx_pos.le, hx_rpow]; gcongr
    exact (mul_le_mul hy_hi h2x_le (by positivity) (by positivity)).trans_eq (by ring)
  exact ⟨hx_pos, hL_ge10, hy_x_diff, hy_lo, hy_hi, hLy_ge, hy_σ₀_le⟩

private lemma log_rpow_three_halves_le {x : ℝ} (hx : Real.exp 10 ≤ x) :
    (Real.log x) ^ (3 / 2 : ℝ) ≤ x := by
  have hx_pos : 0 < x := (Real.exp_pos 10).trans_le hx
  have hL10 : 10 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hx
  have h1 : (Real.log x) ^ (3 / 2 : ℝ) ≤ (Real.log x) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 / (Nat.factorial 3 : ℝ) := by
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num]; nlinarith [sq_nonneg (Real.log x)]
  have h3 := Real.pow_div_factorial_le_exp (Real.log x) (by linarith : 0 ≤ Real.log x) 3
  rw [← Real.rpow_two (Real.log x)] at h2
  linarith [Real.exp_log hx_pos]

private lemma sqrt_strip_growth_bound {c₁ C_strip C_cof : ℝ} {h : ℂ → ℂ}
    (hC_strip : 0 < C_strip) (hC_cof : 0 < C_cof)
    (h_cof : ∀ s : ℂ, 3 / 4 ≤ s.re → ‖eulerCofactor s‖ ≤ C_cof)
    (h_strip : ∀ s : ℂ, 1 - c₁ / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤ s.re →
      s.re ≤ 2 →
      ‖riemannZeta₁ s‖ ≤ C_strip * (|s.im| + 3) * Real.log (|s.im| + 3) ∧
        ‖chi4.LFunction s‖ ≤ C_strip * (|s.im| + 3) ^ (1 / 4 : ℝ) * Real.log (|s.im| + 3))
    {s : ℂ} (hs34 : 3 / 4 ≤ s.re)
    (hs_lo : 1 - c₁ / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤ s.re) (hs_hi : s.re ≤ 2)
    (hh_sq : h s ^ 2 = riemannZeta₁ s * chi4.LFunction s) :
    ‖eulerCofactor s * h s / s‖ ≤
      2 * C_cof * C_strip * (|s.im| + 3) ^ (9 / 8 : ℝ) / ‖s‖ := by
  set u : ℝ := |s.im| + 3
  have hu_pos : 0 < u := by dsimp only [u]; linarith [abs_nonneg s.im]
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (by dsimp only [u]; linarith [abs_nonneg s.im])
  obtain ⟨hζ_bd, hL_bd⟩ := h_strip s hs_lo hs_hi
  have hsq_u : (u ^ (5 / 8 : ℝ)) ^ 2 = u * u ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (u ^ (5 / 8 : ℝ)) 2, ← Real.rpow_mul hu_pos.le]
    nth_rw 2 [← Real.rpow_one u]; rw [← Real.rpow_add hu_pos]; congr 1; norm_num
  have hh_sq_bd : ‖h s‖ ^ 2 ≤ (C_strip * Real.log u * u ^ (5 / 8 : ℝ)) ^ 2 := by
    rw [← norm_pow (h s) 2, hh_sq, norm_mul]
    exact (mul_le_mul hζ_bd hL_bd (norm_nonneg _) (by positivity)).trans_eq
      (by calc (C_strip * u * Real.log u) * (C_strip * u ^ (1 / 4 : ℝ) * Real.log u)
              = (C_strip * Real.log u) ^ 2 * (u * u ^ (1 / 4 : ℝ)) := by ring
            _ = (C_strip * Real.log u * u ^ (5 / 8 : ℝ)) ^ 2 := by rw [← hsq_u]; ring)
  have hh_bd1 : ‖h s‖ ≤ C_strip * Real.log u * u ^ (5 / 8 : ℝ) := by
    nlinarith [norm_nonneg (h s), show 0 ≤ C_strip * Real.log u * u ^ (5 / 8 : ℝ) by positivity]
  have hlog_le : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
    rw [show Real.log u = 2 * Real.log (Real.sqrt u) by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hu_pos]; ring, Real.sqrt_eq_rpow] at *; linarith
  have hh_bd : ‖h s‖ ≤ 2 * C_strip * u ^ (9 / 8 : ℝ) := by
    have h1 : C_strip * Real.log u * u ^ (5 / 8 : ℝ) ≤
        C_strip * (2 * u ^ (1 / 2 : ℝ)) * u ^ (5 / 8 : ℝ) := by gcongr
    have heq : u ^ (1 / 2 : ℝ) * u ^ (5 / 8 : ℝ) = u ^ (9 / 8 : ℝ) := by
      rw [← Real.rpow_add hu_pos]; norm_num
    exact hh_bd1.trans (h1.trans_eq (by linear_combination 2 * C_strip * heq))
  rw [norm_div, norm_mul]
  exact (div_le_div_of_nonneg_right (mul_le_mul (h_cof s hs34) hh_bd (norm_nonneg _) hC_cof.le)
    (norm_nonneg _)).trans_eq (by ring)

private lemma contour_params_estimates (ρ₀ c₂ α' c₅ C₆ L y T c' c : ℝ)
    (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 4) (hc₂_pos : 0 < c₂) (hα'_lt1 : α' < 1)
    (hc₅_eq : c₅ = min (ρ₀ / 4) (c₂ / 192)) (hC₆_eq : C₆ = 2 / ρ₀ + 96 / c₂ + 1)
    (hL10 : 10 ≤ L) (hy_pos : 0 < y) (hLy_ge : L / 2 ≤ Real.log y)
    (hL_decay : 25 * Real.log L ≤ c₅ * L ^ (3 / 4 : ℝ))
    (hT_eq : T = L ^ 6) (hc'_eq : c' = min ρ₀ (c₂ / (Real.log (T + 4)) ^ α'))
    (hc_eq : c = c' / 2) :
    0 < c ∧ c < c' ∧ c ≤ ρ₀ ∧ 3 / 4 ≤ 1 - c' ∧ 1 ≤ Real.log (T + 4) ∧
      c ^ (-(1 / 2 : ℝ)) ≤ C₆ * L ∧ y ^ (-c) ≤ L ^ (-25 : ℝ) ∧
      Real.exp (1 / c) < y ∧ (Real.log y)⁻¹ < c ∧ (Real.log y)⁻¹ < T := by
  have hL_pos : 0 < L := by linarith
  have h1L : 1 ≤ L := by linarith
  have hLy_pos : 0 < Real.log y := by linarith
  have hT_ge : 10 ^ 6 ≤ T := by rw [hT_eq]; gcongr
  have hlogT4_ge1 : 1 ≤ Real.log (T + 4) := by
    simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < T + 4)).le
  have hlogT4_ub : Real.log (T + 4) ≤ 48 * L ^ (1 / 4 : ℝ) := by
    have hT4_le : T + 4 ≤ (L + 2) ^ 6 := by
      rw [hT_eq]; nlinarith [sq_nonneg L, pow_nonneg hL_pos.le 3, pow_nonneg hL_pos.le 4,
        pow_nonneg hL_pos.le 5]
    have hlog_le1 : Real.log (T + 4) ≤ 6 * Real.log (L + 2) :=
      (Real.log_le_log (by positivity) hT4_le).trans_eq (by rw [Real.log_pow]; norm_num)
    have hL2_pos : 0 < L + 2 := by linarith
    have hlog_le2 : Real.log (L + 2) ≤ 4 * (L + 2) ^ (1 / 4 : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL2_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hL2_pos] at hsub; linarith
    have h2_le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
    have hrpow_le : (L + 2) ^ (1 / 4 : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) :=
      (Real.rpow_le_rpow hL2_pos.le (by linarith : L + 2 ≤ 2 * L) (by norm_num)).trans
        ((Real.mul_rpow (by norm_num) hL_pos.le).trans_le (by gcongr))
    linarith
  have hc'_pos : 0 < c' := by
    rw [hc'_eq]; exact lt_min hρ₀_pos (div_pos hc₂_pos (Real.rpow_pos_of_pos (by linarith) _))
  have hc'_le_ρ₀ : c' ≤ ρ₀ := hc'_eq ▸ min_le_left _ _
  have hc_pos : 0 < c := by rw [hc_eq]; exact half_pos hc'_pos
  have hc_lt_c' : c < c' := by rw [hc_eq]; exact half_lt_self hc'_pos
  have hc_ge_lb : min (ρ₀ / 2) (c₂ / 96 * L ^ (-(1 / 4 : ℝ))) ≤ c := by
    have hpow_le : (Real.log (T + 4)) ^ α' ≤ 48 * L ^ (1 / 4 : ℝ) :=
      ((Real.rpow_le_rpow_of_exponent_le hlogT4_ge1 hα'_lt1.le).trans_eq
        (Real.rpow_one _)).trans hlogT4_ub
    have hdiv_ge : c₂ / (48 * L ^ (1 / 4 : ℝ)) ≤ c₂ / (Real.log (T + 4)) ^ α' :=
      div_le_div_of_nonneg_left hc₂_pos.le (Real.rpow_pos_of_pos (by linarith) _) hpow_le
    have hdiv_eq : c₂ / (48 * L ^ (1 / 4 : ℝ)) / 2 = c₂ / 96 * L ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hL_pos.le]; ring
    rw [hc_eq, hc'_eq]
    rcases le_total ρ₀ (c₂ / (Real.log (T + 4)) ^ α') with hmin | hmin
    · rw [min_eq_left hmin]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right hmin]; exact (min_le_right _ _).trans (by rw [← hdiv_eq]; linarith)
  have hcLy_ge : 25 * Real.log L ≤ c * Real.log y := by
    have hcLy_lb : c₅ * L ^ (3 / 4 : ℝ) ≤ c * Real.log y := by
      rw [hc₅_eq]
      rcases le_total (ρ₀ / 2) (c₂ / 96 * L ^ (-(1 / 4 : ℝ))) with hmin | hmin
      · have hL_split : L ^ (3 / 4 : ℝ) ≤ L :=
          (Real.rpow_le_rpow_of_exponent_le h1L (by norm_num)).trans_eq (Real.rpow_one L)
        exact ((mul_le_mul (min_le_left _ _) hL_split (by positivity) (by positivity)).trans_eq
          (by ring)).trans (mul_le_mul ((min_eq_left hmin).symm.trans_le hc_ge_lb) hLy_ge
            (by positivity) hc_pos.le)
      · have hL_split : L ^ (-(1 / 4 : ℝ)) * L = L ^ (3 / 4 : ℝ) := by
          nth_rw 2 [← Real.rpow_one L]; rw [← Real.rpow_add hL_pos]; norm_num
        exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
          (by rw [← hL_split]; ring)).trans (mul_le_mul
            ((min_eq_right hmin).symm.trans_le hc_ge_lb) hLy_ge (by positivity) hc_pos.le)
    linarith
  have hc_neg_half_le : c ^ (-(1 / 2 : ℝ)) ≤ C₆ * L := by
    have hinv1 : c⁻¹ ≤ max (2 / ρ₀) ((96 / c₂) * L ^ (1 / 4 : ℝ)) := by
      rcases le_total (ρ₀ / 2) (c₂ / 96 * L ^ (-(1 / 4 : ℝ))) with hmin | hmin
      · exact ((inv_anti₀ (by positivity) ((min_eq_left hmin).symm.trans_le hc_ge_lb)).trans_eq
          (by ring)).trans (le_max_left _ _)
      · have heq : (c₂ / 96 * L ^ (-(1 / 4 : ℝ)))⁻¹ = (96 / c₂) * L ^ (1 / 4 : ℝ) := by
          rw [mul_inv, inv_div, ← Real.rpow_neg hL_pos.le, neg_neg]
        exact ((inv_anti₀ (by positivity) ((min_eq_right hmin).symm.trans_le hc_ge_lb)).trans_eq
          heq).trans (le_max_right _ _)
    have hL14 : L ^ (1 / 4 : ℝ) ≤ L :=
      (Real.rpow_le_rpow_of_exponent_le h1L (by norm_num)).trans_eq (Real.rpow_one L)
    have hinv_le2 : c⁻¹ ≤ C₆ * L := by
      have h1 := hinv1.trans (max_le_add_of_nonneg (by positivity) (by positivity))
      have h2 : 2 / ρ₀ + (96 / c₂) * L ^ (1 / 4 : ℝ) ≤ (2 / ρ₀) * L + (96 / c₂) * L := by
        gcongr; exact le_mul_of_one_le_right (by positivity) h1L
      rw [hC₆_eq]; nlinarith [hL_pos]
    have hC6_ge1 : 1 ≤ C₆ := by
      rw [hC₆_eq]
      linarith [div_pos zero_lt_two hρ₀_pos, div_pos (by norm_num : (0 : ℝ) < 96) hc₂_pos]
    rw [Real.rpow_neg hc_pos.le, ← Real.inv_rpow hc_pos.le]
    exact (Real.rpow_le_rpow (inv_nonneg.mpr hc_pos.le) hinv_le2 (by norm_num)).trans
      ((Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hC6_ge1 h1L)
        (by norm_num)).trans_eq (Real.rpow_one _))
  have hy_neg_c_le : y ^ (-c) ≤ L ^ (-25 : ℝ) := by
    rw [Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hL_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have h1c_lt_Ly : 1 / c < Real.log y := by
    have hlogL_pos : 1 < Real.log L := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < L)
    exact (div_lt_iff₀' hc_pos).mpr (by linarith)
  have hy_exp_c : Real.exp (1 / c) < y :=
    (Real.log_lt_log_iff (Real.exp_pos (1 / c)) hy_pos).mp
      (by simpa [Real.log_exp] using h1c_lt_Ly)
  have hry_lt_c : (Real.log y)⁻¹ < c := by
    simpa using (inv_lt_inv₀ hLy_pos (one_div_pos.mpr hc_pos)).mpr h1c_lt_Ly
  exact ⟨hc_pos, hc_lt_c', hc_lt_c'.le.trans hc'_le_ρ₀, by linarith, hlogT4_ge1,
    hc_neg_half_le, hy_neg_c_le, hy_exp_c, hry_lt_c, hry_lt_c.trans (by linarith)⟩

private lemma contour_horz_bound {c₁ C_strip C_cof x L y σ₀ T c' c : ℝ} {h H : ℂ → ℂ}
    (hC_strip : 0 < C_strip) (hC_cof : 0 < C_cof)
    (h_cof : ∀ s : ℂ, 3 / 4 ≤ s.re → ‖eulerCofactor s‖ ≤ C_cof)
    (h_strip : ∀ s : ℂ, 1 - c₁ / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤ s.re →
      s.re ≤ 2 →
      ‖riemannZeta₁ s‖ ≤ C_strip * (|s.im| + 3) * Real.log (|s.im| + 3) ∧
        ‖chi4.LFunction s‖ ≤ C_strip * (|s.im| + 3) ^ (1 / 4 : ℝ) * Real.log (|s.im| + 3))
    (hH_eq : ∀ s, H s = eulerCofactor s * h s / s)
    (hh_sq : ∀ s ∈ openRect (1 - c') 3 (T + 1), h s ^ 2 = riemannZeta₁ s * chi4.LFunction s)
    (hL10 : 10 ≤ L) (hT_eq : T = L ^ 6) (hσ₀_eq : σ₀ = 1 + 1 / L)
    (hc_pos : 0 < c) (hc_lt_c' : c < c') (hc14 : c ≤ 1 / 4) (hy1 : 1 ≤ y)
    (hy_σ₀ : y ^ σ₀ ≤ 4 * Real.exp 1 * x)
    (hc_strip : c ≤ c₁ / (Real.log (T + 3)) ^ (9 / 10 : ℝ)) :
    ‖(2 * Real.pi * I)⁻¹ *
      ((∫ σ in (1 - c)..σ₀, H ((σ : ℂ) + (T : ℂ) * I) *
          (((σ : ℂ) + (T : ℂ) * I) - 1) ^ (-(1 / 2 : ℂ)) *
          (y : ℂ) ^ ((σ : ℂ) + (T : ℂ) * I)) -
        (∫ σ in (1 - c)..σ₀, H ((σ : ℂ) - (T : ℂ) * I) *
          (((σ : ℂ) - (T : ℂ) * I) - 1) ^ (-(1 / 2 : ℂ)) *
          (y : ℂ) ^ ((σ : ℂ) - (T : ℂ) * I)))‖ ≤
      (32 * Real.exp 1 * C_cof * C_strip / Real.pi) * (x / L ^ (3 / 2 : ℝ)) := by
  have hL_pos : 0 < L := by linarith
  have h1L : 1 ≤ L := by linarith
  have hT_ge : 10 ^ 6 ≤ T := by rw [hT_eq]; gcongr
  have hT_pos : 0 < T := by positivity
  have h1σ₀ : 1 < σ₀ := by rw [hσ₀_eq]; linarith [one_div_pos.mpr hL_pos]
  let M_H : ℝ := 8 * C_cof * C_strip * T ^ (1 / 8 : ℝ)
  have h1L_inv : 1 / L ≤ 1 / 10 := div_le_div_of_nonneg_left zero_le_one (by positivity) hL10
  have hbd_H : ∀ σ ∈ Icc (1 - c) σ₀, ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖H ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ M_H := by
    intro σ hσ sgn hsgn
    set s : ℂ := (σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : |s.im| = T := by
      have hs' : s.im = sgn * T := by simp [s]
      rw [hs', abs_mul]; rcases hsgn with rfl | rfl <;> simp [abs_of_pos hT_pos]
    have hs_mem : s ∈ openRect (1 - c') 3 (T + 1) :=
      mem_openRect.mpr ⟨by linarith [hσ.1], by linarith [hσ.2, h1L_inv], by linarith⟩
    have h_raw := sqrt_strip_growth_bound hC_strip hC_cof h_cof h_strip
      (by linarith [hσ.1]) (by rw [hs_im, hs_re]; linarith [hσ.1])
      (by linarith [hσ.2, h1L_inv]) (hh_sq s hs_mem)
    have hnorm_s : T ≤ ‖s‖ := hs_im ▸ Complex.abs_im_le_norm s
    have hT3_le : (T + 3) ^ (9 / 8 : ℝ) ≤ 4 * T ^ (9 / 8 : ℝ) := by
      have h1 : (T + 3) ^ (9 / 8 : ℝ) ≤ (2 * T) ^ (9 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2 : (2 : ℝ) ^ (9 / 8 : ℝ) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two
          (by norm_num : (9 / 8 : ℝ) ≤ 2)).trans_eq (by norm_num : (2 : ℝ) ^ (2 : ℝ) = 4)
      rw [Real.mul_rpow (by norm_num) hT_pos.le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hT_split : T ^ (9 / 8 : ℝ) / T = T ^ (1 / 8 : ℝ) := by
      nth_rw 2 [← Real.rpow_one T]; rw [← Real.rpow_sub hT_pos]; norm_num
    rw [hH_eq]; refine h_raw.trans ?_; rw [hs_im]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hT3_le (by positivity))
      hT_pos hnorm_s).trans_eq (by dsimp only [M_H]; rw [← hT_split]; ring)
  have h_raw := norm_horz_integrals_le hc_pos h1σ₀ (by linarith) hy1 (by positivity) hbd_H
  have hdiff_le : σ₀ - (1 - c) ≤ 1 := by rw [hσ₀_eq]; linarith
  have hT_exp : T ^ (1 / 8 : ℝ) * T ^ (-(1 / 2 : ℝ)) ≤ L ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hT_pos, show (1 / 8 : ℝ) + -(1 / 2 : ℝ) = -(3 / 8 : ℝ) by norm_num,
      show T = L ^ (6 : ℝ) from hT_eq ▸ (Real.rpow_natCast L 6).symm,
      ← Real.rpow_mul hL_pos.le, show (6 : ℝ) * -(3 / 8 : ℝ) = -(9 / 4 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le h1L (by norm_num : -(9 / 4 : ℝ) ≤ -(3 / 2 : ℝ))
  have hprod : Real.pi⁻¹ * (σ₀ - (1 - c)) * M_H * T ^ (-(1 / 2 : ℝ)) * y ^ σ₀ ≤
      Real.pi⁻¹ * (8 * C_cof * C_strip) * (1 * L ^ (-(3 / 2 : ℝ)) * (4 * Real.exp 1 * x)) := by
    rw [show Real.pi⁻¹ * (σ₀ - (1 - c)) * M_H * T ^ (-(1 / 2 : ℝ)) * y ^ σ₀ =
        Real.pi⁻¹ * (8 * C_cof * C_strip) *
          ((σ₀ - (1 - c)) * (T ^ (1 / 8 : ℝ) * T ^ (-(1 / 2 : ℝ))) * y ^ σ₀) by
        dsimp only [M_H]; ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hdiff_le hT_exp (by positivity) zero_le_one) hy_σ₀
        (by positivity) (by positivity)) (by positivity)
  exact h_raw.trans (hprod.trans_eq (by simp only [Real.rpow_neg hL_pos.le, div_eq_mul_inv]; ring))

private lemma contour_left_bound {c₁ C_strip C_cof x L y T c' c C₆ : ℝ} {h H : ℂ → ℂ}
    (hC_strip : 0 < C_strip) (hC_cof : 0 < C_cof)
    (h_cof : ∀ s : ℂ, 3 / 4 ≤ s.re → ‖eulerCofactor s‖ ≤ C_cof)
    (h_strip : ∀ s : ℂ, 1 - c₁ / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤ s.re →
      s.re ≤ 2 →
      ‖riemannZeta₁ s‖ ≤ C_strip * (|s.im| + 3) * Real.log (|s.im| + 3) ∧
        ‖chi4.LFunction s‖ ≤ C_strip * (|s.im| + 3) ^ (1 / 4 : ℝ) * Real.log (|s.im| + 3))
    (hH_eq : ∀ s, H s = eulerCofactor s * h s / s)
    (hh_sq : ∀ s ∈ openRect (1 - c') 3 (T + 1), h s ^ 2 = riemannZeta₁ s * chi4.LFunction s)
    (hx_pos : 0 < x) (hL10 : 10 ≤ L) (hT_eq : T = L ^ 6)
    (hc_pos : 0 < c) (hc_lt_c' : c < c') (hc14 : c ≤ 1 / 4)
    (hy_pos : 0 < y) (hy_hi : y ≤ 2 * x)
    (hc_neg_half : c ^ (-(1 / 2 : ℝ)) ≤ C₆ * L) (hy_neg_c : y ^ (-c) ≤ L ^ (-25 : ℝ))
    (hc_strip : ∀ t : ℝ, |t| ≤ T → c ≤ c₁ / (Real.log (|t| + 3)) ^ (9 / 10 : ℝ)) :
    ‖(2 * Real.pi : ℂ)⁻¹ *
      ∫ t in (-T)..T, H (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
        ((((1 - c : ℝ) : ℂ) + (t : ℂ) * I) - 1) ^ (-(1 / 2 : ℂ)) *
        (y : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (64 / (3 * Real.pi) * C_cof * C_strip * C₆) * (x / L ^ (3 / 2 : ℝ)) := by
  have hL_pos : 0 < L := by linarith
  have h1L : 1 ≤ L := by linarith
  have hT_ge : 10 ^ 6 ≤ T := by rw [hT_eq]; gcongr
  have hT_pos : 0 < T := by positivity
  let M_L : ℝ := 32 / 3 * C_cof * C_strip * T ^ 2
  have hbd_L : ∀ t ∈ Icc (-T) T, ‖H (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
    intro t ht
    set s : ℂ := ((1 - c : ℝ) : ℂ) + (t : ℂ) * I
    have hs_re : s.re = 1 - c := by simp [s]
    have hs_im : |s.im| = |t| := by simp [s]
    have hs_mem : s ∈ openRect (1 - c') 3 (T + 1) :=
      mem_openRect.mpr ⟨by linarith, by linarith, by linarith [abs_le.mpr ht]⟩
    have h_strip_t := hc_strip t (abs_le.mpr ht)
    have h_raw := sqrt_strip_growth_bound hC_strip hC_cof h_cof h_strip
      (by linarith) (by rw [hs_im, hs_re]; linarith) (by linarith) (hh_sq s hs_mem)
    have hnorm_s : 3 / 4 ≤ ‖s‖ :=
      (by linarith : (3 / 4 : ℝ) ≤ s.re).trans
        (by simpa [Complex.norm_real] using Complex.re_le_norm s)
    have hT3_le : (|s.im| + 3) ^ (9 / 8 : ℝ) ≤ 4 * T ^ 2 :=
      ((Real.rpow_le_rpow (by positivity) (by linarith [abs_le.mpr ht]) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * T)
          (by norm_num : (9 / 8 : ℝ) ≤ 2))).trans_eq (by norm_num; ring)
    rw [hH_eq]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hT3_le (by positivity))
      (by norm_num) hnorm_s).trans_eq (by dsimp only [M_L]; ring) |> fun h1 ↦ h_raw.trans h1
  have h_raw := norm_leftVert_integral_le hc_pos hT_pos hy_pos (by positivity) hbd_L
  have hy1c : y ^ (1 - c) = y * y ^ (-c) := by
    rw [sub_eq_add_neg, Real.rpow_add hy_pos, Real.rpow_one]
  have hL_comb : T ^ 3 * L * L ^ (-25 : ℝ) ≤ L ^ (-(3 / 2 : ℝ)) := by
    have hT3_eq : T ^ 3 = L ^ (18 : ℝ) := by
      rw [show T = L ^ (6 : ℝ) from hT_eq ▸ (Real.rpow_natCast L 6).symm,
        ← Real.rpow_natCast (L ^ (6 : ℝ)) 3, ← Real.rpow_mul hL_pos.le]; norm_num
    have hcomb : L ^ (18 : ℝ) * L * L ^ (-25 : ℝ) = L ^ (-6 : ℝ) := by
      nth_rw 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; norm_num
    rw [hT3_eq, hcomb]
    exact Real.rpow_le_rpow_of_exponent_le h1L (by norm_num : (-6 : ℝ) ≤ -(3 / 2 : ℝ))
  have hC6_nn : 0 ≤ C₆ := nonneg_of_mul_nonneg_left (hc_neg_half.trans' (by positivity)) hL_pos
  have hprod : (2 * Real.pi)⁻¹ * (2 * T) * M_L * c ^ (-(1 / 2 : ℝ)) * y ^ (1 - c) ≤
      (32 / (3 * Real.pi) * C_cof * C_strip) * (2 * C₆ * (x * L ^ (-(3 / 2 : ℝ)))) := by
    rw [show (2 * Real.pi)⁻¹ * (2 * T) * M_L * c ^ (-(1 / 2 : ℝ)) * y ^ (1 - c) =
        (32 / (3 * Real.pi) * C_cof * C_strip) *
          (T ^ 3 * c ^ (-(1 / 2 : ℝ)) * (y * y ^ (-c))) by dsimp only [M_L]; rw [hy1c]; ring]
    have h2 : T ^ 3 * c ^ (-(1 / 2 : ℝ)) * (y * y ^ (-c)) ≤
        2 * C₆ * (x * (T ^ 3 * L * L ^ (-25 : ℝ))) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hc_neg_half (by positivity))
        (mul_le_mul hy_hi hy_neg_c (by positivity) (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hL_comb hx_pos.le) (by positivity))) (by positivity)
  exact h_raw.trans (hprod.trans_eq (by simp only [Real.rpow_neg hL_pos.le, div_eq_mul_inv]; ring))

private lemma contour_hankel_bound {H₀ : ℂ → ℂ} {ρ₀ C_hankel x L y c C₆ : ℝ}
    (hL10 : 10 ≤ L) (hy_pos : 0 < y) (hy_hi : y ≤ 2 * x) (hLy_ge : L / 2 ≤ Real.log y)
    (hc_pos : 0 < c) (hc_le_ρ₀ : c ≤ ρ₀)
    (hy_hankel : max 2 (Real.exp (2 / ρ₀)) ≤ y) (hy_exp_c : Real.exp (1 / c) < y)
    (hc_neg_half : c ^ (-(1 / 2 : ℝ)) ≤ C₆ * L) (hy_neg_c : y ^ (-c) ≤ L ^ (-25 : ℝ))
    (h_hankel : ∀ c y : ℝ, 0 < c → c ≤ ρ₀ → max 2 (Real.exp (2 / ρ₀)) ≤ y →
      Real.exp (1 / c) < y →
      ‖Complex.hankelSingularityIntegral c H₀ (1 / 2) y -
          H₀ 1 / ↑(Real.sqrt (Real.pi * Real.log y))‖ ≤
        C_hankel * ((Real.log y) ^ (-(3 / 2 : ℝ)) +
          c ^ (-(1 / 2 : ℝ)) * (Real.log y)⁻¹ * y ^ (-c))) :
    ‖(y : ℂ) * (Complex.hankelSingularityIntegral c H₀ (1 / 2) y -
        H₀ 1 / ↑(Real.sqrt (Real.pi * Real.log y)))‖ ≤
      (2 * C_hankel * (4 + 2 * C₆)) * (x / L ^ (3 / 2 : ℝ)) := by
  have hL_pos : 0 < L := by linarith
  have h1L : 1 ≤ L := by linarith
  have hLy_pos : 0 < Real.log y := by linarith
  have hx_pos : 0 < x := by linarith
  have hC6_nn : 0 ≤ C₆ := nonneg_of_mul_nonneg_left (hc_neg_half.trans' (by positivity)) hL_pos
  have h_hk := h_hankel c y hc_pos hc_le_ρ₀ hy_hankel hy_exp_c
  have hC_hankel_nn : 0 ≤ C_hankel :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h_hk) (by positivity)
  have hLy_pow : (Real.log y) ^ (-(3 / 2 : ℝ)) ≤ 4 * L ^ (-(3 / 2 : ℝ)) := by
    have h1 : (Real.log y) ^ (-(3 / 2 : ℝ)) ≤ (L / 2) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hLy_ge (by norm_num)
    have h2 : (L / 2) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) * L ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hL_pos.le (by norm_num),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]; ring
    have h3 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq (by norm_num : (2 : ℝ) ^ (2 : ℝ) = 4)
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hLy_inv : (Real.log y)⁻¹ ≤ 2 * L⁻¹ :=
    (inv_anti₀ (div_pos hL_pos zero_lt_two) hLy_ge).trans_eq (by ring)
  have h_tail_pow : c ^ (-(1 / 2 : ℝ)) * (Real.log y)⁻¹ * y ^ (-c) ≤
      2 * C₆ * L ^ (-(3 / 2 : ℝ)) := by
    have h1 := mul_le_mul (mul_le_mul hc_neg_half hLy_inv (by positivity) (by positivity))
      hy_neg_c (by positivity) (by positivity)
    have h2 : (C₆ * L) * (2 * L⁻¹) * L ^ (-25 : ℝ) = 2 * C₆ * L ^ (-25 : ℝ) := by
      rw [show (C₆ * L) * (2 * L⁻¹) * L ^ (-25 : ℝ) =
        2 * C₆ * ((L * L⁻¹) * L ^ (-25 : ℝ)) by ring, mul_inv_cancel₀ hL_pos.ne', one_mul]
    have h3 : L ^ (-25 : ℝ) ≤ L ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1L (by norm_num : (-25 : ℝ) ≤ -(3 / 2 : ℝ))
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h_inner :=
    h_hk.trans (mul_le_mul_of_nonneg_left (add_le_add hLy_pow h_tail_pow) hC_hankel_nn)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos]
  exact (mul_le_mul hy_hi h_inner (norm_nonneg _) (by positivity)).trans_eq
    (by simp only [Real.rpow_neg hL_pos.le, div_eq_mul_inv]; ring)

private lemma contour_tail_bound
    {ρ₀ c₀ α c₁ C_strip C_cof C_hankel x : ℝ} {h₀ H₀ : ℂ → ℂ}
    (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 4)
    (hc₀_pos : 0 < c₀) (hα_lt1 : α < 1)
    (hc₁_pos : 0 < c₁) (hC_strip_pos : 0 < C_strip) (hC_cof_pos : 0 < C_cof)
    (h_sqrt : ∀ T : ℝ, 2 ≤ T → ∀ c : ℝ, 0 < c → c ≤ c₀ / (Real.log (T + 4)) ^ α →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (openRect (1 - c) 3 (T + 1)) ∧
        (∀ s ∈ openRect (1 - c) 3 (T + 1), h s ^ 2 = riemannZeta₁ s * chi4.LFunction s) ∧
        0 < (h 2).re ∧ (h 2).im = 0)
    (h_bridge : ∀ (T c : ℝ) (h : ℂ → ℂ), 2 ≤ T → 0 < c →
      DifferentiableOn ℂ h (openRect (1 - c) 3 (T + 1)) →
      (∀ s ∈ openRect (1 - c) 3 (T + 1), h s ^ 2 = riemannZeta₁ s * chi4.LFunction s) →
      0 < (h 2).re → (h 2).im = 0 →
      EqOn h h₀ (openRect (1 - c) 3 (T + 1) ∩ Metric.ball 1 (2 * ρ₀)) ∧
        ∀ s ∈ openRect 1 3 (T + 1),
          LSeries sumTwoSquaresInd s = eulerCofactor s * h s * (s - 1) ^ (-(1 / 2 : ℂ)))
    (h_strip : ∀ s : ℂ, 1 - c₁ / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤ s.re →
      s.re ≤ 2 →
      ‖riemannZeta₁ s‖ ≤ C_strip * (|s.im| + 3) * Real.log (|s.im| + 3) ∧
        ‖chi4.LFunction s‖ ≤ C_strip * (|s.im| + 3) ^ (1 / 4 : ℝ) * Real.log (|s.im| + 3))
    (h_cof : ∀ s : ℂ, 3 / 4 ≤ s.re → ‖eulerCofactor s‖ ≤ C_cof)
    (h_hankel : ∀ c y : ℝ, 0 < c → c ≤ ρ₀ → max 2 (Real.exp (2 / ρ₀)) ≤ y →
      Real.exp (1 / c) < y →
      ‖Complex.hankelSingularityIntegral c H₀ (1 / 2) y -
          H₀ 1 / ↑(Real.sqrt (Real.pi * Real.log y))‖ ≤
        C_hankel * ((Real.log y) ^ (-(3 / 2 : ℝ)) +
          c ^ (-(1 / 2 : ℝ)) * (Real.log y)⁻¹ * y ^ (-c)))
    (hH₀_eq : ∀ s, H₀ s = eulerCofactor s * h₀ s / s)
    (hx_exp10 : Real.exp 10 ≤ x)
    (hy_hankel : max 2 (Real.exp (2 / ρ₀)) ≤ (⌊x⌋₊ : ℝ) + 1 / 2)
    (hL_decay : 25 * Real.log (Real.log x) ≤
      min (ρ₀ / 4) (min c₀ c₁ / 192) * (Real.log x) ^ (3 / 4 : ℝ)) :
    let L : ℝ := Real.log x
    let y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let σ₀ : ℝ := 1 + 1 / L
    let T : ℝ := L ^ 6
    let C₆ : ℝ := 2 / ρ₀ + 96 / min c₀ c₁ + 1
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in (-T)..T, LSeries sumTwoSquaresInd ((σ₀ : ℂ) + (t : ℂ) * I) *
          TauCeti.perronIntegrand y σ₀ t) -
        ((y : ℂ) * (H₀ 1 / ↑(Real.sqrt (Real.pi * Real.log y))))‖ ≤
      (2 * C_hankel * (4 + 2 * C₆) +
        32 * Real.exp 1 * C_cof * C_strip / Real.pi +
        64 / (3 * Real.pi) * C_cof * C_strip * C₆) * (x / L ^ (3 / 2 : ℝ)) := by
  intro L y σ₀ T C₆
  obtain ⟨hx_pos, hL_ge10, _, _, hy_hi, hLy_ge, hy_σ₀_le⟩ :=
    y_half_params x L y hx_exp10 rfl rfl
  have hL_pos : 0 < L := by linarith
  have hy_pos : 0 < y := by linarith
  have hy_ge1 : 1 ≤ y := by
    dsimp only [y]; linarith [le_max_left (2 : ℝ) (Real.exp (2 / ρ₀)), hy_hankel]
  have hLy_pos : 0 < Real.log y := by linarith
  have h1σ₀ : 1 < σ₀ := by dsimp only [σ₀]; linarith [one_div_pos.mpr hL_pos]
  have hT_ge : 10 ^ 6 ≤ T := by dsimp only [T]; gcongr
  have hT_pos : 0 < T := by positivity
  have hT_ge2 : 2 ≤ T := by linarith
  let c₂ : ℝ := min c₀ c₁
  let α' : ℝ := max α (9 / 10 : ℝ)
  let c' : ℝ := min ρ₀ (c₂ / (Real.log (T + 4)) ^ α')
  let c : ℝ := c' / 2
  obtain ⟨hc_pos, hc_lt_c', hc_le_ρ₀, _, hlogT4_ge1,
    hc_neg_half_le, hy_neg_c_le, hy_exp_c, hry_lt_c, hry_lt_T⟩ :=
    contour_params_estimates ρ₀ c₂ α' (min (ρ₀ / 4) (c₂ / 192)) C₆ L y T c' c
      hρ₀_pos hρ₀_le (lt_min hc₀_pos hc₁_pos) (max_lt hα_lt1 (by norm_num)) rfl rfl
      hL_ge10 hy_pos hLy_ge hL_decay rfl rfl rfl
  have hc'_pos : 0 < c' := by linarith
  have hc'_le_c₀ : c' ≤ c₀ / (Real.log (T + 4)) ^ α :=
    (min_le_right _ _).trans (div_le_div₀ hc₀_pos.le (min_le_left _ _)
      (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le hlogT4_ge1 (le_max_left _ _)))
  have hc'_le_c₁ : c' ≤ c₁ / (Real.log (T + 4)) ^ (9 / 10 : ℝ) :=
    (min_le_right _ _).trans (div_le_div₀ hc₁_pos.le (min_le_right _ _)
      (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le hlogT4_ge1 (le_max_right _ _)))
  obtain ⟨h, hh_diff, hh_sq, hh2_re, hh2_im⟩ := h_sqrt T hT_ge2 c' hc'_pos hc'_le_c₀
  obtain ⟨hEq_ball, h_fact⟩ := h_bridge T c' h hT_ge2 hc'_pos hh_diff hh_sq hh2_re hh2_im
  let H : ℂ → ℂ := fun s ↦ eulerCofactor s * h s / s
  have hH_diff : DifferentiableOn ℂ H (openRect (1 - c') 3 (T + 1)) := by
    intro s hs
    have hs_half : 1 / 2 < s.re := by linarith [(mem_openRect.mp hs).1, hc_le_ρ₀, hρ₀_le]
    have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hs_half; linarith
    have hcof_s := (differentiableOn_eulerCofactor.mono fun w hw ↦ by
      change 1 / 2 < w.re; linarith [(mem_openRect.mp hw).1, hc_le_ρ₀, hρ₀_le]) s hs
    exact (hcof_s.mul (hh_diff s hs)).div differentiableWithinAt_id hs0
  have h1L_inv : 1 / L ≤ 1 / 10 := div_le_div_of_nonneg_left zero_le_one (by positivity) hL_ge10
  have hint_eq :
      (∫ t in (-T)..T, LSeries sumTwoSquaresInd ((σ₀ : ℂ) + (t : ℂ) * I) *
          TauCeti.perronIntegrand y σ₀ t) =
        ∫ t in (-T)..T, H ((σ₀ : ℂ) + (t : ℂ) * I) *
          (((σ₀ : ℂ) + (t : ℂ) * I) - 1) ^ (-(1 / 2 : ℂ)) *
          (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
    set w : ℂ := (σ₀ : ℂ) + (t : ℂ) * I
    have hw_re : w.re = σ₀ := by simp [w]
    have hw_mem : w ∈ openRect 1 3 (T + 1) :=
      mem_openRect.mpr ⟨by linarith, by rw [hw_re]; dsimp only [σ₀]; linarith,
        by simpa [w] using (abs_le.mpr ht).trans_lt (by linarith)⟩
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; linarith
    rw [h_fact w hw_mem, TauCeti.perronIntegrand_def]; dsimp only [H, w]; field_simp [hw0]
  have h_shift := keyhole_contour_shift (1 / 2 : ℂ)
    (by linarith : 1 - c' < 1 - c) hc_pos h1σ₀ (by dsimp only [σ₀]; linarith : σ₀ < 3) hT_pos
    (by linarith : T < T + 1) hy_exp_c (by linarith : 1 + (Real.log y)⁻¹ < 3) hry_lt_T hH_diff
  have hhankel_eq : Complex.hankelSingularityIntegral c H (1 / 2) y =
      Complex.hankelSingularityIntegral c H₀ (1 / 2) y := by
    have h_ball_eq : ∀ z : ℂ, ‖z - 1‖ ≤ c → H z = H₀ z := fun z hz ↦ by
      have hre : |z.re - 1| ≤ c := by
        simpa [Complex.sub_re, Complex.one_re] using (Complex.abs_re_le_norm (z - 1)).trans hz
      have him : |z.im| ≤ c := by
        simpa [Complex.sub_im, Complex.one_im] using (Complex.abs_im_le_norm (z - 1)).trans hz
      have hz1 : z ∈ openRect (1 - c') 3 (T + 1) := mem_openRect.mpr
        ⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2, hc_le_ρ₀, hρ₀_le],
          by linarith [(abs_le.mp him).1, (abs_le.mp him).2, hc_le_ρ₀, hρ₀_le]⟩
      have hz2 : z ∈ Metric.ball (1 : ℂ) (2 * ρ₀) := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith
      dsimp only [H]; rw [hH₀_eq, hEq_ball ⟨hz1, hz2⟩]
    rw [Complex.hankelSingularityIntegral_def, Complex.hankelSingularityIntegral_def]
    congr 1
    · congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hry_lt_c.le] at hu
      rw [h_ball_eq _ (by
        rw [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ((inv_pos.mpr hLy_pos).trans_le hu.1)]; exact hu.2)]
    · congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [h_ball_eq _ (by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hLy_pos), mul_comm I (θ : ℂ),
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hry_lt_c.le)]
  have h_c_strip : ∀ t : ℝ, |t| ≤ T → c ≤ c₁ / (Real.log (|t| + 3)) ^ (9 / 10 : ℝ) := by
    intro t ht
    have hlog3_gt1 : 1 < Real.log (|t| + 3) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
        (by linarith [Real.exp_one_lt_d9, abs_nonneg t] : Real.exp 1 < |t| + 3)
    have hpow_le : (Real.log (|t| + 3)) ^ (9 / 10 : ℝ) ≤ (Real.log (T + 4)) ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow (by linarith)
        (Real.log_le_log (by positivity) (by linarith)) (by norm_num)
    exact (hc_lt_c'.le.trans hc'_le_c₁).trans
      (div_le_div_of_nonneg_left hc₁_pos.le (Real.rpow_pos_of_pos (by linarith) _) hpow_le)
  have h_horz_bd := contour_horz_bound hC_strip_pos hC_cof_pos h_cof h_strip (fun _ ↦ rfl) hh_sq
    hL_ge10 rfl rfl hc_pos hc_lt_c' (hc_le_ρ₀.trans hρ₀_le) hy_ge1 hy_σ₀_le
    (by simpa [abs_of_pos hT_pos] using h_c_strip T (by rw [abs_of_pos hT_pos]))
  have h_left_bd := contour_left_bound hC_strip_pos hC_cof_pos h_cof h_strip (fun _ ↦ rfl) hh_sq
    hx_pos hL_ge10 rfl hc_pos hc_lt_c' (hc_le_ρ₀.trans hρ₀_le) hy_pos hy_hi
    hc_neg_half_le hy_neg_c_le h_c_strip
  have h_hankel_bd := contour_hankel_bound hL_ge10 hy_pos hy_hi hLy_ge hc_pos hc_le_ρ₀
    hy_hankel hy_exp_c hc_neg_half_le hy_neg_c_le h_hankel
  have h_rearr (a b c' d e : ℂ) : a * b + c' + d - a * e = a * (b - e) + c' + d := by ring
  rw [hint_eq, show ((2 * Real.pi : ℝ) : ℂ)⁻¹ = (2 * Real.pi : ℂ)⁻¹ from by push_cast; rfl,
    h_shift, hhankel_eq, h_rearr]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith [h_hankel_bd, h_left_bd, h_horz_bd]

private lemma main_term_approx_bound {x : ℝ} {H₀ : ℂ → ℂ}
    (hx_exp10 : Real.exp 10 ≤ x)
    (hH₀_one : H₀ 1 = ((landauRamanujanConst * Real.sqrt Real.pi : ℝ) : ℂ)) :
    let L : ℝ := Real.log x
    let y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    ‖(y : ℂ) * (H₀ 1 / ↑(Real.sqrt (Real.pi * Real.log y))) -
        ((landauRamanujanConst * x / Real.sqrt L : ℝ) : ℂ)‖ ≤
      (6 * landauRamanujanConst) * (x / L ^ (3 / 2 : ℝ)) := by
  intro L y
  obtain ⟨hx_pos, hL_ge10, hy_x_diff, hy_lo, _, hLy_ge, _⟩ :=
    y_half_params x L y hx_exp10 rfl rfl
  have hL_pos : 0 < L := by linarith
  have hLy_pos : 0 < Real.log y := by linarith
  have h_real_eq : (y : ℂ) * (H₀ 1 / ↑(Real.sqrt (Real.pi * Real.log y))) =
      ((landauRamanujanConst * y / Real.sqrt (Real.log y) : ℝ) : ℂ) := by
    rw [hH₀_one, Real.sqrt_mul Real.pi_pos.le]; push_cast
    have hsπ : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    field_simp [hsπ]
  rw [h_real_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let K : ℝ := landauRamanujanConst
  have hK_pos : 0 < K := landauRamanujanConst_pos
  rw [show K * y / Real.sqrt (Real.log y) - K * x / Real.sqrt L =
      K * (y - x) / Real.sqrt (Real.log y) +
        K * x * ((Real.sqrt (Real.log y))⁻¹ - (Real.sqrt L)⁻¹) by ring]
  have h1_term : |K * (y - x) / Real.sqrt (Real.log y)| ≤ 2 * K * (x / L ^ (3 / 2 : ℝ)) := by
    have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log y) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hnum : |K * (y - x)| ≤ K := by
      rw [abs_mul, abs_of_pos hK_pos]; exact mul_le_of_le_one_right hK_pos.le hy_x_diff
    have hx_ge : 1 ≤ x / L ^ (3 / 2 : ℝ) :=
      (one_le_div (by positivity)).mpr (log_rpow_three_halves_le hx_exp10)
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ((div_le_div₀ hK_pos.le hnum zero_lt_one hsqrt_ge1).trans_eq (div_one K)).trans
      (by nlinarith [hK_pos])
  have h2_term : |K * x * ((Real.sqrt (Real.log y))⁻¹ - (Real.sqrt L)⁻¹)| ≤
      4 * K * (x / L ^ (3 / 2 : ℝ)) := by
    have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hsLy_pos : 0 < Real.sqrt (Real.log y) := Real.sqrt_pos.mpr hLy_pos
    have hdiff_id : (Real.sqrt (Real.log y))⁻¹ - (Real.sqrt L)⁻¹ =
        (L - Real.log y) / (Real.sqrt (Real.log y) * Real.sqrt L *
          (Real.sqrt (Real.log y) + Real.sqrt L)) := by
      have hsq_diff : (Real.sqrt L - Real.sqrt (Real.log y)) *
          (Real.sqrt (Real.log y) + Real.sqrt L) = L - Real.log y := by
        nlinarith [Real.sq_sqrt hL_pos.le, Real.sq_sqrt hLy_pos.le]
      field_simp; linarith
    have h_log_diff : |L - Real.log y| ≤ 2 / x := by
      simpa [abs_sub_comm, L] using abs_log_sub_log_le hx_pos hy_lo hy_x_diff
    have h_denom : (1 / 2 : ℝ) * L ^ (3 / 2 : ℝ) ≤
        Real.sqrt (Real.log y) * Real.sqrt L * (Real.sqrt (Real.log y) + Real.sqrt L) := by
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hsLy_ge2 : (1 / 2 : ℝ) * Real.sqrt L ≤ Real.sqrt (Real.log y) := by
        calc (1 / 2 : ℝ) * Real.sqrt L ≤ (Real.sqrt 2)⁻¹ * Real.sqrt L := by
              gcongr; rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr two_pos) hsqrt2
          _ = Real.sqrt (L / 2) := by rw [Real.sqrt_div hL_pos.le, div_eq_inv_mul]
          _ ≤ Real.sqrt (Real.log y) := Real.sqrt_le_sqrt hLy_ge
      have hL32_eq : Real.sqrt L * Real.sqrt L * Real.sqrt L = L ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
        congr 1; norm_num
      rw [show (1 / 2 : ℝ) * L ^ (3 / 2 : ℝ) = ((1 / 2 : ℝ) * Real.sqrt L) *
          Real.sqrt L * Real.sqrt L by rw [← hL32_eq]; ring]
      gcongr; linarith [hsLy_pos]
    have hden2_pos : 0 < Real.sqrt (Real.log y) * Real.sqrt L *
        (Real.sqrt (Real.log y) + Real.sqrt L) := by positivity
    rw [hdiff_id, abs_mul, abs_mul, abs_of_pos hK_pos, abs_of_pos hx_pos, abs_div,
      abs_of_pos hden2_pos]
    have h_step : K * x * (|L - Real.log y| / (Real.sqrt (Real.log y) * Real.sqrt L *
        (Real.sqrt (Real.log y) + Real.sqrt L))) ≤
        4 * K / L ^ (3 / 2 : ℝ) := by
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hL32_ne : L ^ (3 / 2 : ℝ) ≠ 0 := by positivity
      exact (show K * x * (|L - Real.log y| / (Real.sqrt (Real.log y) * Real.sqrt L *
          (Real.sqrt (Real.log y) + Real.sqrt L))) ≤
          K * x * ((2 / x) / ((1 / 2 : ℝ) * L ^ (3 / 2 : ℝ))) by gcongr).trans_eq
        (by field_simp; ring)
    have hx1 : 1 ≤ x := by linarith [Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0), hx_exp10]
    exact h_step.trans (by
      calc 4 * K / L ^ (3 / 2 : ℝ) = 1 * (4 * K / L ^ (3 / 2 : ℝ)) := (one_mul _).symm
        _ ≤ x * (4 * K / L ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = 4 * K * (x / L ^ (3 / 2 : ℝ)) := by ring)
  exact (abs_add_le _ _).trans (by linarith)

/-- **Landau's asymptotic formula (1908)** for the number of positive sums of two squares
`n ≤ x`:
`sumTwoSquaresCount x = K * x / √(log x) + O(x / (log x) ^ (3 / 2))`. -/
theorem sumTwoSquaresCount_asymptotic :
    (fun x : ℝ ↦ (sumTwoSquaresCount x : ℝ) -
        landauRamanujanConst * x / Real.sqrt (Real.log x)) =O[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ (3 / 2 : ℝ)) := by
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_le, h₀, hh₀_an, _, hh₀_one, h_bridge⟩ :=
    exists_fixed_ball_sqrt_zeta_chi4
  let H₀ : ℂ → ℂ := fun s ↦ eulerCofactor s * h₀ s / s
  have hH₀_an : AnalyticOnNhd ℂ H₀ (Metric.closedBall 1 ρ₀) := fun s hs ↦ by
    have hd : ‖1 - s‖ ≤ ρ₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hs
    have hs_re : 1 / 2 < s.re := by
      have hre : 1 - s.re ≤ ‖1 - s‖ := by
        simpa [Complex.sub_re, Complex.one_re] using Complex.re_le_norm (1 - s)
      linarith
    have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hs_re; linarith
    exact (((differentiableOn_eulerCofactor.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)) s hs_re).mul
      (hh₀_an s hs)).div analyticAt_id hs0
  have hH₀_one : H₀ 1 = ((landauRamanujanConst * Real.sqrt Real.pi : ℝ) : ℂ) := by
    dsimp only [H₀]; rw [eulerCofactor_one, hh₀_one, div_one, ← Complex.ofReal_mul]; congr 1; ring
  obtain ⟨C_hankel, _, h_hankel⟩ := norm_hankelSingularityIntegral_sub_le hρ₀_pos hH₀_an
  obtain ⟨c₀, hc₀_pos, α, _, hα_lt1, h_sqrt⟩ := exists_holomorphic_sqrt_zeta_chi4
  obtain ⟨c₁, hc₁_pos, _, C_strip, hC_strip_pos, h_strip⟩ := exists_norm_zeta₁_chi4_le_strip
  obtain ⟨C_cof, hC_cof_pos, h_cof⟩ := exists_norm_eulerCofactor_le (σ₀ := 3 / 4) (by norm_num)
  let c₂ : ℝ := min c₀ c₁
  let c₅ : ℝ := min (ρ₀ / 4) (c₂ / 192)
  have hev_L_decay : ∀ᶠ L : ℝ in atTop, 25 * Real.log L ≤ c₅ * L ^ (3 / 4 : ℝ) := by
    have hbound := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).bound
      (by positivity : 0 < c₅ / 25)
    filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hL
    linarith
  have hev_x : ∀ᶠ x : ℝ in atTop,
      Real.exp 10 ≤ x ∧ max 2 (Real.exp (2 / ρ₀)) ≤ (⌊x⌋₊ : ℝ) + 1 / 2 ∧
        25 * Real.log (Real.log x) ≤ c₅ * (Real.log x) ^ (3 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop (Real.exp 10),
      eventually_ge_atTop (max 2 (Real.exp (2 / ρ₀)) + 1),
      Real.tendsto_log_atTop.eventually hev_L_decay] with x h1 h2 h3
    exact ⟨h1, by linarith [Nat.lt_floor_add_one x], h3⟩
  let C₆ : ℝ := 2 / ρ₀ + 96 / c₂ + 1
  let C_total : ℝ :=
    ((4 * Real.exp 1) / (Real.pi * Real.log 2) * 2 + 48 * 2 / Real.pi) +
    (2 * C_hankel * (4 + 2 * C₆) + 32 * Real.exp 1 * C_cof * C_strip / Real.pi +
      64 / (3 * Real.pi) * C_cof * C_strip * C₆) + 6 * landauRamanujanConst
  refine IsBigO.of_bound C_total ?_
  filter_upwards [hev_x] with x ⟨hx_exp10, hy_hankel, hL_decay⟩
  have h_perron := norm_sumTwoSquaresInd_perron_sub_count_le hx_exp10
  have h_contour := contour_tail_bound hρ₀_pos hρ₀_le hc₀_pos hα_lt1 hc₁_pos
    hC_strip_pos hC_cof_pos h_sqrt h_bridge h_strip h_cof h_hankel (fun _ ↦ rfl)
    hx_exp10 hy_hankel hL_decay
  have h_main := main_term_approx_bound hx_exp10 hH₀_one
  set L : ℝ := Real.log x
  set y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
  set σ₀ : ℝ := 1 + 1 / L
  set T : ℝ := L ^ 6
  set P : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ t in (-T)..T, LSeries sumTwoSquaresInd ((σ₀ : ℂ) + (t : ℂ) * I) *
      TauCeti.perronIntegrand y σ₀ t)
  set M : ℂ := (y : ℂ) * (H₀ 1 / ↑(Real.sqrt (Real.pi * Real.log y)))
  have h_tri : ‖(sumTwoSquaresCount x : ℂ) -
      ((landauRamanujanConst * x / Real.sqrt L : ℝ) : ℂ)‖ ≤
      ‖P - (sumTwoSquaresCount x : ℂ)‖ + ‖P - M‖ +
        ‖M - ((landauRamanujanConst * x / Real.sqrt L : ℝ) : ℂ)‖ := by
    rw [show (sumTwoSquaresCount x : ℂ) - ((landauRamanujanConst * x / Real.sqrt L : ℝ) : ℂ) =
        -(P - (sumTwoSquaresCount x : ℂ)) + (P - M) +
          (M - ((landauRamanujanConst * x / Real.sqrt L : ℝ) : ℂ)) by ring]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
    rw [norm_neg]
  have h_re_le : ‖(sumTwoSquaresCount x : ℝ) - landauRamanujanConst * x / Real.sqrt L‖ ≤
      C_total * (x / L ^ (3 / 2 : ℝ)) := by
    rw [Real.norm_eq_abs, show (sumTwoSquaresCount x : ℝ) -
        landauRamanujanConst * x / Real.sqrt L =
      (((sumTwoSquaresCount x : ℂ) -
        ((landauRamanujanConst * x / Real.sqrt L : ℝ) : ℂ))).re by simp]
    refine (Complex.abs_re_le_norm _).trans ?_
    dsimp only [C_total]; linarith [h_tri, h_perron, h_contour, h_main]
  have h_rhs_nn : 0 ≤ x / L ^ (3 / 2 : ℝ) := by
    have hx_pos : 0 < x := (Real.exp_pos 10).trans_le hx_exp10
    have hL_ge : 10 ≤ L := by
      simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hx_exp10
    positivity
  simpa only [Real.norm_of_nonneg h_rhs_nn] using h_re_le

/-- **Landau's asymptotic formula (1908)** for the number of nonnegative sums of two squares
`n ≤ x`:
`sumTwoSquaresCountNonneg x = K * x / √(log x) + O(x / (log x) ^ (3 / 2))`. -/
theorem sumTwoSquaresCountNonneg_asymptotic :
    (fun x : ℝ ↦ (sumTwoSquaresCountNonneg x : ℝ) -
        landauRamanujanConst * x / Real.sqrt (Real.log x)) =O[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ (3 / 2 : ℝ)) := by
  have h_one : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ (3 / 2 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (Real.exp 10)] with x hx
    have hx_pos : 0 < x := (Real.exp_pos 10).trans_le hx
    have hL10 : 10 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hx
    have h_ge : 1 ≤ x / (Real.log x) ^ (3 / 2 : ℝ) :=
      (one_le_div (by positivity)).mpr (log_rpow_three_halves_le hx)
    simpa [Real.norm_of_nonneg (by linarith : 0 ≤ x / (Real.log x) ^ (3 / 2 : ℝ))] using h_ge
  have h_eq : (fun x : ℝ ↦ (sumTwoSquaresCountNonneg x : ℝ) -
      landauRamanujanConst * x / Real.sqrt (Real.log x)) =
      (fun x : ℝ ↦ ((sumTwoSquaresCount x : ℝ) -
        landauRamanujanConst * x / Real.sqrt (Real.log x)) + 1) := by
    ext x; rw [← sumTwoSquaresCount_add_one_eq_nonneg x]; push_cast; ring
  rw [h_eq]; exact sumTwoSquaresCount_asymptotic.add h_one

/-- Dyadic and full lower bounds of order `R / √(log R)` for the number of positive sums of two
squares in `[R, 2R]` and `[1, R]`. -/
theorem exists_sumTwoSquaresCount_Icc_ge [DecidablePred (· ∈ posSumTwoSquaresSet)] :
    ∃ R₀ ≥ (4 : ℝ), ∃ c > 0, ∀ R : ℝ, R₀ ≤ R →
      c * R / Real.sqrt (Real.log R) ≤
        (((Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter (· ∈ posSumTwoSquaresSet)).card : ℝ) ∧
      c * R / Real.sqrt (Real.log R) ≤ (sumTwoSquaresCount R : ℝ) := by
  obtain ⟨C, hC_pos, hbd⟩ := sumTwoSquaresCount_asymptotic.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hbd
  obtain ⟨R₁, hR₁⟩ := hbd
  let K : ℝ := landauRamanujanConst
  have hK_pos : 0 < K := landauRamanujanConst_pos
  refine ⟨max 4 (max R₁ (Real.exp (max 4 (12 * C / K)))), le_max_left _ _,
    K / 4, by positivity, fun R hR ↦ ?_⟩
  have hR4 : 4 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hR_R₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hL_ge : max 4 (12 * C / K) ≤ Real.log R := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
  have hL_ge4 : 4 ≤ Real.log R := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < Real.log R := by linarith
  have hCK : 3 * C / Real.log R ≤ K / 4 := by
    rw [div_le_div_iff₀ hL_pos (by norm_num)]
    have h1 : 12 * C ≤ K * Real.log R :=
      (div_le_iff₀ hK_pos).mp ((le_max_right _ _).trans hL_ge) |>.trans_eq (mul_comm _ _)
    linarith
  have h_asymp_R : |(sumTwoSquaresCount R : ℝ) - K * R / Real.sqrt (Real.log R)| ≤
      C * R / (Real.log R) ^ (3 / 2 : ℝ) := by
    have hrhs_nn : 0 ≤ R / (Real.log R) ^ (3 / 2 : ℝ) := by positivity
    simpa only [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn, mul_div_assoc'] using hR₁ R hR_R₁
  have h_asymp_2R :
      |(sumTwoSquaresCount (2 * R) : ℝ) - K * (2 * R) / Real.sqrt (Real.log (2 * R))| ≤
        C * (2 * R) / (Real.log (2 * R)) ^ (3 / 2 : ℝ) := by
    have hlog2R_pos : 0 < Real.log (2 * R) := Real.log_pos (by linarith)
    have hrhs_nn : 0 ≤ 2 * R / (Real.log (2 * R)) ^ (3 / 2 : ℝ) := by positivity
    simpa only [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn, mul_div_assoc'] using
      hR₁ (2 * R) (by linarith)
  have hL32_eq : (Real.log R) ^ (3 / 2 : ℝ) = Real.log R * Real.sqrt (Real.log R) := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 2 [← Real.rpow_one (Real.log R)]; rw [← Real.rpow_add hL_pos]; congr 1; norm_num
  have h_err_tot : 3 * C * R / (Real.log R) ^ (3 / 2 : ℝ) ≤
      (K / 4) * R / Real.sqrt (Real.log R) := by
    rw [hL32_eq, show 3 * C * R / (Real.log R * Real.sqrt (Real.log R)) =
        (3 * C / Real.log R) * (R / Real.sqrt (Real.log R)) by ring,
      show (K / 4) * R / Real.sqrt (Real.log R) = (K / 4) * (R / Real.sqrt (Real.log R)) by ring]
    exact mul_le_mul_of_nonneg_right hCK (by positivity)
  have hR_lb : K / 4 * R / Real.sqrt (Real.log R) ≤ (sumTwoSquaresCount R : ℝ) := by
    have h1 := (abs_le.mp h_asymp_R).1
    have h_err : C * R / (Real.log R) ^ (3 / 2 : ℝ) ≤ 3 * C * R / (Real.log R) ^ (3 / 2 : ℝ) := by
      have hC_nn : 0 ≤ C := hC_pos.le; gcongr; linarith
    have h_k : K / 4 * R / Real.sqrt (Real.log R) ≤
        K * R / Real.sqrt (Real.log R) - (K / 4) * R / Real.sqrt (Real.log R) := by
      have : 0 ≤ R / Real.sqrt (Real.log R) := by positivity
      nlinarith [hK_pos,
        show K / 4 * R / Real.sqrt (Real.log R) = (K / 4) * (R / Real.sqrt (Real.log R)) by ring,
        show K * R / Real.sqrt (Real.log R) - (K / 4) * R / Real.sqrt (Real.log R) =
          (3 / 4 * K) * (R / Real.sqrt (Real.log R)) by ring]
    linarith
  have h_dyadic_lb : K / 4 * R / Real.sqrt (Real.log R) ≤
      (((Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter (· ∈ posSumTwoSquaresSet)).card : ℝ) := by
    have hcard_rel : sumTwoSquaresCount (2 * R) ≤ sumTwoSquaresCount R +
        ((Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter (· ∈ posSumTwoSquaresSet)).card := by
      rw [sumTwoSquaresCount_eq_filter_pos (2 * R), sumTwoSquaresCount_eq_filter_pos R]
      have hsub : (Finset.Icc 1 ⌊2 * R⌋₊).filter (· ∈ posSumTwoSquaresSet) ⊆
          (Finset.Icc 1 ⌊R⌋₊).filter (· ∈ posSumTwoSquaresSet) ∪
            (Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter (· ∈ posSumTwoSquaresSet) := by
        intro n hn
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        rcases le_or_gt n ⌊R⌋₊ with hle | hgt
        · exact Or.inl ⟨⟨hn.1.1, hle⟩, hn.2⟩
        · have hceil_le : ⌈R⌉₊ ≤ ⌊R⌋₊ + 1 :=
            Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one R).le)
          exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h_diff_real : (sumTwoSquaresCount (2 * R) : ℝ) - (sumTwoSquaresCount R : ℝ) ≤
        (((Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter (· ∈ posSumTwoSquaresSet)).card : ℝ) := by
      have hcast : (sumTwoSquaresCount (2 * R) : ℝ) ≤ (sumTwoSquaresCount R : ℝ) +
          (((Finset.Icc ⌈R⌉₊ ⌊2 * R⌋₊).filter (· ∈ posSumTwoSquaresSet)).card : ℝ) := by
        exact_mod_cast hcard_rel
      linarith
    have hsqrt2R_le : Real.sqrt (Real.log (2 * R)) ≤ (4 / 3 : ℝ) * Real.sqrt (Real.log R) := by
      have hlog2R_le : Real.log (2 * R) ≤ (16 / 9 : ℝ) * Real.log R := by
        rw [Real.log_mul two_ne_zero hR_pos.ne']; linarith [Real.log_two_lt_d9]
      exact (Real.sqrt_le_sqrt hlog2R_le).trans_eq (by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt (16 / 9 : ℝ) = 4 / 3 by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num])
    have h_main_2R : (3 / 2 : ℝ) * (K * R / Real.sqrt (Real.log R)) ≤
        K * (2 * R) / Real.sqrt (Real.log (2 * R)) := by
      rw [show (3 / 2 : ℝ) * (K * R / Real.sqrt (Real.log R)) =
          K * (2 * R) / ((4 / 3 : ℝ) * Real.sqrt (Real.log R)) by ring]
      exact div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos.mpr (Real.log_pos (by linarith))) hsqrt2R_le
    have h_err_2R : C * (2 * R) / (Real.log (2 * R)) ^ (3 / 2 : ℝ) ≤
        2 * C * R / (Real.log R) ^ (3 / 2 : ℝ) := by
      rw [show C * (2 * R) = 2 * C * R by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow hL_pos.le (Real.log_le_log hR_pos (by linarith)) (by norm_num))
    have h_2R_lb := (abs_le.mp h_asymp_2R).1
    have h_R_ub := (abs_le.mp h_asymp_R).2
    have h3err : 3 * C * R / (Real.log R) ^ (3 / 2 : ℝ) =
        2 * C * R / (Real.log R) ^ (3 / 2 : ℝ) + C * R / (Real.log R) ^ (3 / 2 : ℝ) := by ring
    have hk4 : K / 4 * R / Real.sqrt (Real.log R) =
        (3 / 2 : ℝ) * (K * R / Real.sqrt (Real.log R)) - K * R / Real.sqrt (Real.log R) -
          (K / 4) * R / Real.sqrt (Real.log R) := by ring
    linarith
  exact ⟨h_dyadic_lb, hR_lb⟩

end SumTwoSquares
