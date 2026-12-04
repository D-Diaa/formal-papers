/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.TruncatedPerronHadamard

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cubic-Smoothed Perron Formula and Critical-Line Taylor Domination

Integrating the quadratic-kernel truncated Perron difference formula from `TruncatedPerronHadamard`
with respect to the scale exponent `r ∈ [1, 3 / 2]` promotes the zero-sum decay from
`(ρ - s)⁻² (log x)⁻¹` to `(ρ - s)⁻³ (log x)⁻²`. This module defines `selbergCubicWeight` and
`selbergCubicTaylorPoly` and proves `exists_cubic_perron_logDeriv_diff` together with horizontal
Taylor domination (`norm_sum_selbergCubicWeight_div_cpow_le`).

## Main definitions

- `PaperLib.LSeries.selbergCubicWeight`: Selberg's cubic-smoothed von Mangoldt cutoff on `[1, x^3]`.
- `PaperLib.LSeries.selbergCubicTaylorPoly`: `k`-th critical-line Taylor Dirichlet polynomial for
  `selbergCubicWeight`.

## Main results

- `PaperLib.LSeries.exists_cubic_perron_logDeriv_diff`: cubic-kernel truncated Perron formula.
- `PaperLib.LSeries.norm_sum_selbergCubicWeight_div_cpow_le`: horizontal Taylor domination.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, §§4–6 (Lemmas 12–13).
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §§14.20–14.21.
-/

public section

open ArithmeticFunction Complex Filter Finset MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace PaperLib.LSeries

/-! ### 1. Cubic-Smoothed Cutoff Weight `selbergCubicWeight` and Properties -/

private noncomputable def cubicWeightIntegrand (x : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  min (r * Real.log x) (max 0 (2 * r * Real.log x - Real.log (n : ℝ)))

private lemma continuous_cubicWeightIntegrand (x : ℝ) (n : ℕ) :
    Continuous (cubicWeightIntegrand x n) := by
  unfold cubicWeightIntegrand
  exact Continuous.min (by fun_prop) (Continuous.max continuous_const (by fun_prop))

/-- Selberg's cubic-smoothed von Mangoldt cutoff weight on `[1, x ^ 3]`, obtained by averaging
`(r * log x) * selbergLambdaWeight (x ^ r) n` over `r ∈ [1, 3 / 2]`. -/
@[expose] noncomputable def selbergCubicWeight (x : ℝ) (n : ℕ) : ℝ :=
  (8 / (5 * Real.log x)) * ∫ r in (1 : ℝ)..(3 / 2),
    min (r * Real.log x) (max 0 (2 * r * Real.log x - Real.log (n : ℝ)))

/-- Definitional unfolding of `selbergCubicWeight`. -/
theorem selbergCubicWeight_def (x : ℝ) (n : ℕ) :
    selbergCubicWeight x n =
      (8 / (5 * Real.log x)) * ∫ r in (1 : ℝ)..(3 / 2),
        min (r * Real.log x) (max 0 (2 * r * Real.log x - Real.log (n : ℝ))) :=
  rfl

private lemma selbergCubicWeight_eq_cubicWeightIntegrand (x : ℝ) (n : ℕ) :
    selbergCubicWeight x n =
      (8 / (5 * Real.log x)) * ∫ r in (1 : ℝ)..(3 / 2), cubicWeightIntegrand x n r :=
  rfl

private lemma integral_id_mul_const_one_three_halves (c : ℝ) :
    (∫ r in (1 : ℝ)..(3 / 2), r * c) = (5 / 8 : ℝ) * c := by
  have hd : ∀ r ∈ Set.uIcc (1 : ℝ) (3 / 2),
      HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 * c) (r * c) r := fun r _ ↦ by
    refine ((((hasDerivAt_id' r).pow 2).div_const 2).mul_const c).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun r : ℝ ↦ r * c).intervalIntegrable (μ := volume) _ _)]
  ring

/-- Non-negativity of `selbergCubicWeight x n` for `1 < x`. -/
theorem selbergCubicWeight_nonneg {x : ℝ} (hx : 1 < x) (n : ℕ) :
    0 ≤ selbergCubicWeight x n := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  rw [selbergCubicWeight_eq_cubicWeightIntegrand]
  refine mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by norm_num) fun r hr ↦ ?_)
  exact le_min (mul_nonneg (by linarith [hr.1]) hlogx.le) (le_max_left 0 _)

/-- Upper bound `selbergCubicWeight x n ≤ 1` for `1 < x`. -/
theorem selbergCubicWeight_le_one {x : ℝ} (hx : 1 < x) (n : ℕ) :
    selbergCubicWeight x n ≤ 1 := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  rw [selbergCubicWeight_eq_cubicWeightIntegrand]
  have hint : (∫ r in (1 : ℝ)..(3 / 2), cubicWeightIntegrand x n r) ≤
      (5 / 8 : ℝ) * Real.log x := by
    calc (∫ r in (1 : ℝ)..(3 / 2), cubicWeightIntegrand x n r)
        ≤ ∫ r in (1 : ℝ)..(3 / 2), r * Real.log x :=
          intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
            ((continuous_cubicWeightIntegrand x n).intervalIntegrable (μ := volume) _ _)
            ((by fun_prop : Continuous fun r : ℝ ↦ r * Real.log x).intervalIntegrable
              (μ := volume) _ _)
            fun r _ ↦ min_le_left _ _
      _ = (5 / 8 : ℝ) * Real.log x := integral_id_mul_const_one_three_halves (Real.log x)
  calc (8 / (5 * Real.log x)) * ∫ r in (1 : ℝ)..(3 / 2), cubicWeightIntegrand x n r
      ≤ (8 / (5 * Real.log x)) * ((5 / 8 : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 1 := by field_simp [hlogx.ne']

/-- For `1 < x`, `1 ≤ n`, and `(n : ℝ) ≤ x`, `selbergCubicWeight x n = 1`. -/
theorem selbergCubicWeight_of_le {x : ℝ} {n : ℕ} (hx : 1 < x) (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) :
    selbergCubicWeight x n = 1 := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hnx
  have hcongr : ∀ r ∈ Set.uIcc (1 : ℝ) (3 / 2),
      cubicWeightIntegrand x n r = r * Real.log x := fun r hr ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at hr
    have hr_log : Real.log x ≤ r * Real.log x := le_mul_of_one_le_left hlogx.le hr.1
    have hdiff_ge : r * Real.log x ≤ 2 * r * Real.log x - Real.log (n : ℝ) := by linarith
    dsimp [cubicWeightIntegrand]
    rw [max_eq_right (by linarith), min_eq_left hdiff_ge]
  rw [selbergCubicWeight_eq_cubicWeightIntegrand, intervalIntegral.integral_congr hcongr,
    integral_id_mul_const_one_three_halves]
  field_simp [hlogx.ne']

private lemma cubicWeightIntegrand_eq_scaled_selbergLambdaWeight {x r : ℝ} (hx : 2 ≤ x)
    (hr : r ∈ Set.Icc (1 : ℝ) (3 / 2)) {n : ℕ} (hn : 2 ≤ n) :
    cubicWeightIntegrand x n r =
      if n ≤ ⌊(x ^ r) ^ 2⌋₊ then (r * Real.log x) * selbergLambdaWeight (x ^ r) n else 0 := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set y : ℝ := x ^ r
  have hy_ge2 : 2 ≤ y := by
    calc (2 : ℝ) ≤ x ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hx
      _ ≤ x ^ r := Real.rpow_le_rpow_of_exponent_le (by linarith) hr.1
  have hy_pos : 0 < y := by linarith
  have hlogy : Real.log y = r * Real.log x := Real.log_rpow hx_pos r
  have hrlog_pos : 0 < r * Real.log x := by nlinarith [hr.1, hlogx]
  by_cases hny2 : (n : ℝ) ≤ y ^ 2
  · have hn_fl : n ≤ ⌊y ^ 2⌋₊ := Nat.le_floor hny2
    simp only [hn_fl, ↓reduceIte]
    by_cases hny : (n : ℝ) ≤ y
    · rw [selbergLambdaWeight_of_le hny, mul_one]
      have hln : Real.log (n : ℝ) ≤ r * Real.log x :=
        hlogy ▸ Real.log_le_log hn_pos hny
      dsimp [cubicWeightIntegrand]
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    · have hgt_y : y < (n : ℝ) := lt_of_not_ge hny
      have hln_gt : r * Real.log x < Real.log (n : ℝ) :=
        hlogy ▸ Real.log_lt_log hy_pos hgt_y
      have hln_le : Real.log (n : ℝ) ≤ 2 * r * Real.log x := by
        have := Real.log_le_log hn_pos hny2
        rwa [Real.log_pow, Nat.cast_ofNat, hlogy, ← mul_assoc] at this
      rw [selbergLambdaWeight_def]
      simp only [hny, hny2, ↓reduceIte]
      have hdiv : (r * Real.log x) * (Real.log (y ^ 2 / (n : ℝ)) / Real.log y) =
          2 * r * Real.log x - Real.log (n : ℝ) := by
        rw [hlogy, mul_div_cancel₀ _ hrlog_pos.ne', Real.log_div (by positivity) hn_pos.ne',
          Real.log_pow, Nat.cast_ofNat, hlogy]
        ring
      rw [hdiv]
      dsimp [cubicWeightIntegrand]
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  · have hn_nfl : ¬(n ≤ ⌊y ^ 2⌋₊) := fun h ↦
      hny2 ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity)))
    simp only [hn_nfl, ↓reduceIte]
    have hgt_y2 : y ^ 2 < (n : ℝ) := lt_of_not_ge hny2
    have hln_gt : 2 * r * Real.log x < Real.log (n : ℝ) := by
      have := Real.log_lt_log (by positivity) hgt_y2
      rwa [Real.log_pow, Nat.cast_ofNat, hlogy, ← mul_assoc] at this
    dsimp [cubicWeightIntegrand]
    rw [max_eq_left (by linarith), min_eq_right hrlog_pos.le]

/-! ### 2. Cubic-Kernel Truncated Perron Difference Formula -/

private noncomputable def cubicPerronZeroNumer (x : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ) ^ ((3 : ℂ) * z) - (x : ℂ) ^ ((2 : ℂ) * z) -
    2 * (x : ℂ) ^ ((3 / 2 : ℂ) * z) + 2 * (x : ℂ) ^ z

private lemma integral_rpow_quad_zero_kernel {x : ℝ} (hx : 2 ≤ x) {z : ℂ} (hz : z ≠ 0) :
    (∫ r in (1 : ℝ)..(3 / 2),
        ((((x ^ r : ℝ) : ℂ) ^ (2 * z) - ((x ^ r : ℝ) : ℂ) ^ z) / z ^ 2)) =
      cubicPerronZeroNumer x z / (2 * (Real.log x : ℂ) * z ^ 3) := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_c_ne : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogx.ne'
  let a : ℂ := (Real.log x : ℂ) * z
  have ha_ne : a ≠ 0 := mul_ne_zero hlog_c_ne hz
  have hrpow_exp : ∀ (r : ℝ) (_hr : 0 ≤ r) (k : ℂ),
      ((x ^ r : ℝ) : ℂ) ^ (k * z) = Complex.exp ((r : ℂ) * (k * a)) := fun r _ k ↦ by
    have hy_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx_pos r
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
      ← Complex.ofReal_log hy_pos.le, Real.log_rpow hx_pos]
    dsimp [a]; push_cast; congr 1; ring
  have hcpow_exp : ∀ c : ℂ, (x : ℂ) ^ (c * z) = Complex.exp (c * a) := fun c ↦ by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_log hx_pos.le]
    dsimp [a]; congr 1; ring
  let F : ℝ → ℂ := fun r ↦
    (Complex.exp ((r : ℂ) * (2 * a)) - 2 * Complex.exp ((r : ℂ) * a)) / (2 * a * z ^ 2)
  have hF_deriv : ∀ r ∈ Set.uIcc (1 : ℝ) (3 / 2),
      HasDerivAt F
        ((Complex.exp ((r : ℂ) * (2 * a)) - Complex.exp ((r : ℂ) * a)) / z ^ 2) r := by
    intro r _
    have hd1 : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * (2 * a)))
        ((2 * a) * Complex.exp ((r : ℂ) * (2 * a))) r := by
      refine (((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (2 * a)).cexp).congr_deriv ?_
      simp [mul_comm]
    have hd2 : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * a))
        (a * Complex.exp ((r : ℂ) * a)) r := by
      refine (((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const a).cexp).congr_deriv ?_
      simp [mul_comm]
    refine ((hd1.sub (hd2.const_mul 2)).div_const (2 * a * z ^ 2)).congr_deriv ?_
    field_simp [ha_ne, hz]
  have hcongr : ∀ r ∈ Set.uIcc (1 : ℝ) (3 / 2),
      ((((x ^ r : ℝ) : ℂ) ^ (2 * z) - ((x ^ r : ℝ) : ℂ) ^ z) / z ^ 2) =
        (Complex.exp ((r : ℂ) * (2 * a)) - Complex.exp ((r : ℂ) * a)) / z ^ 2 := by
    intro r hr
    rw [Set.uIcc_of_le (by norm_num)] at hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have h2 := hrpow_exp r hr0 2
    have h1 := hrpow_exp r hr0 1
    simp only [one_mul] at h1
    rw [h2, h1]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)]
  dsimp [F, cubicPerronZeroNumer]
  have hc3 := hcpow_exp 3
  have hc2 := hcpow_exp 2
  have hc32 := hcpow_exp (3 / 2)
  have hc1 := hcpow_exp 1
  simp only [one_mul] at hc1
  rw [hc3, hc2, hc32, hc1]
  have hexp_eq1 : ((3 / 2 : ℝ) : ℂ) * (2 * a) = 3 * a := by push_cast; ring
  have hexp_eq2 : ((3 / 2 : ℝ) : ℂ) * a = (3 / 2 : ℂ) * a := by push_cast; ring
  rw [hexp_eq1, hexp_eq2, one_mul, one_mul]
  dsimp [a]
  field_simp [hlog_c_ne, hz]
  ring

/-- **Cubic-kernel truncated Perron formula**: averaging the quadratic truncated Perron formula
over `y = x ^ r` (`r ∈ [1, 3 / 2]`) yields a truncated Perron representation for `-ζ'/ζ(s)` with
`selbergCubicWeight` up to `⌊x ^ 3⌋₊` and cubic zero-sum decay `(ρ - s)⁻³ (log x)⁻²`, uniformly for
`T ≥ 100`, `x ∈ [2, T ^ (1 / 6)]`, `1 / 2 < Re s ≤ 2`, and `T - 1 ≤ Im s ≤ 2 * T + 1`. -/
theorem exists_cubic_perron_logDeriv_diff :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 100 ≤ T → ∀ x ∈ Set.Icc (2 : ℝ) (T ^ (1 / 6 : ℝ)),
      ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 2 → T - 1 ≤ s.im → s.im ≤ 2 * T + 1 →
        riemannZeta s ≠ 0 →
        ‖(-logDeriv riemannZeta s) -
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
            ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ s) -
          ((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
            ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
              (RiemannZeta.zetaZeroOrder ρ : ℂ) *
                ((x : ℂ) ^ ((3 : ℂ) * (ρ - s)) - (x : ℂ) ^ ((2 : ℂ) * (ρ - s)) -
                  2 * (x : ℂ) ^ ((3 / 2 : ℂ) * (ρ - s)) + 2 * (x : ℂ) ^ (ρ - s)) /
                (ρ - s) ^ 3‖ ≤
          C / Real.log x := by
  obtain ⟨C_p, hC_p, hperron⟩ := exists_truncated_perron_logDeriv_diff
  refine ⟨C_p, hC_p, fun T hT x ⟨hx2, hxT6⟩ s hs_lo hs_hi him_lo him_hi hζs ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set Z := RiemannZeta.zetaZerosInBox 0 (8 * T)
  have hZ_ne : ∀ ρ ∈ Z, ρ - s ≠ 0 := fun ρ hρ h0 ↦
    hζs (sub_eq_zero.mp h0 ▸ (RiemannZeta.mem_zetaZerosInBox.mp hρ).1)
  let E : ℝ → ℂ := fun r ↦
    (-logDeriv riemannZeta s) * ((r * Real.log x : ℝ) : ℂ) -
      (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
        ((cubicWeightIntegrand x n r * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ s) -
      ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        ((((x ^ r : ℝ) : ℂ) ^ (2 * (ρ - s)) - ((x ^ r : ℝ) : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2)
  have hc_z : ∀ ρ ∈ Z, Continuous (fun r : ℝ ↦
      (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        ((((x ^ r : ℝ) : ℂ) ^ (2 * (ρ - s)) - ((x ^ r : ℝ) : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2)) := by
    intro ρ _
    have h1 : (fun r : ℝ ↦ ((x ^ r : ℝ) : ℂ) ^ (2 * (ρ - s))) =
        fun r : ℝ ↦ Complex.exp ((r : ℂ) * (2 * (Real.log x : ℂ) * (ρ - s))) := by
      ext r
      have hy_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx_pos r
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
        ← Complex.ofReal_log hy_pos.le, Real.log_rpow hx_pos]
      push_cast; congr 1; ring
    have h2 : (fun r : ℝ ↦ ((x ^ r : ℝ) : ℂ) ^ (ρ - s)) =
        fun r : ℝ ↦ Complex.exp ((r : ℂ) * ((Real.log x : ℂ) * (ρ - s))) := by
      ext r
      have hy_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx_pos r
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
        ← Complex.ofReal_log hy_pos.le, Real.log_rpow hx_pos]
      push_cast; congr 1; ring
    have heq_fn : (fun r : ℝ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((((x ^ r : ℝ) : ℂ) ^ (2 * (ρ - s)) - ((x ^ r : ℝ) : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2)) =
        fun r : ℝ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((Complex.exp ((r : ℂ) * (2 * (Real.log x : ℂ) * (ρ - s))) -
              Complex.exp ((r : ℂ) * ((Real.log x : ℂ) * (ρ - s)))) / (ρ - s) ^ 2) := by
      ext r; rw [congrFun h1 r, congrFun h2 r]
    rw [heq_fn]
    exact continuous_const.mul (((by fun_prop : Continuous _).sub (by fun_prop)).div_const _)
  have hc_d : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
      ((cubicWeightIntegrand x n r * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ s) :=
    continuous_finsetSum _ fun n _ ↦
      ((Complex.continuous_ofReal.comp
        ((continuous_cubicWeightIntegrand x n).mul continuous_const)).div_const _)
  have hc_1 : Continuous (fun r : ℝ ↦ (-logDeriv riemannZeta s) * ((r * Real.log x : ℝ) : ℂ)) :=
    by fun_prop
  have hc_zsum : Continuous (fun r : ℝ ↦ ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
      ((((x ^ r : ℝ) : ℂ) ^ (2 * (ρ - s)) - ((x ^ r : ℝ) : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2)) :=
    continuous_finsetSum _ hc_z
  have hc_E : Continuous E := (hc_1.sub hc_d).sub hc_zsum
  have hE_bd : ∀ r ∈ Set.Icc (1 : ℝ) (3 / 2), ‖E r‖ ≤ C_p := by
    intro r hr
    set y : ℝ := x ^ r
    have hy2 : 2 ≤ y := by
      calc (2 : ℝ) ≤ x ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hx2
        _ ≤ x ^ r := Real.rpow_le_rpow_of_exponent_le (by linarith) hr.1
    have hyT4 : y ≤ T ^ (1 / 4 : ℝ) := by
      calc x ^ r ≤ x ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hr.2
        _ ≤ (T ^ (1 / 6 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hx_pos.le hxT6 (by norm_num)
        _ = T ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hT_pos.le]; norm_num
    have hlogy : Real.log y = r * Real.log x := Real.log_rpow hx_pos r
    have hlogy_pos : 0 < Real.log y := by rw [hlogy]; nlinarith [hr.1, hlogx]
    have hp := hperron T hT y ⟨hy2, hyT4⟩ s hs_lo hs_hi him_lo him_hi hζs
    have hy2_x3 : y ^ 2 ≤ x ^ 3 := by
      calc (x ^ r) ^ (2 : ℕ) = x ^ (r * (2 : ℕ)) := (Real.rpow_mul_natCast hx_pos.le r 2).symm
        _ ≤ x ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by push_cast; linarith [hr.2])
        _ = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    have hsum_d_eq : (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
          ((cubicWeightIntegrand x n r * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
            (n : ℂ) ^ s) =
        ((Real.log y : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 2 ⌊y ^ 2⌋₊,
          ((selbergLambdaWeight y n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ s := by
      have hext : (∑ n ∈ Finset.Icc 2 ⌊y ^ 2⌋₊,
            ((selbergLambdaWeight y n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ s) =
          ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
            if n ≤ ⌊y ^ 2⌋₊ then
              ((selbergLambdaWeight y n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ s
            else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
        have := Nat.floor_mono hy2_x3
        omega
      rw [hext, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [cubicWeightIntegrand_eq_scaled_selbergLambdaWeight hx2 hr (Finset.mem_Icc.mp hn).1]
      split_ifs with hle
      · rw [hlogy]; push_cast; ring
      · simp
    have hEr_eq : E r = ((Real.log y : ℝ) : ℂ) *
        ((-logDeriv riemannZeta s) -
          (∑ n ∈ Finset.Icc 2 ⌊y ^ 2⌋₊,
            ((selbergLambdaWeight y n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ s) -
          ((1 / Real.log y : ℝ) : ℂ) *
            ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
              (((y : ℂ) ^ (2 * (ρ - s)) - (y : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2)) := by
      have hinv : ((Real.log y : ℝ) : ℂ) * ((1 / Real.log y : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_one_div_cancel hlogy_pos.ne', Complex.ofReal_one]
      dsimp only [E]
      rw [hsum_d_eq, ← hlogy, show x ^ r = y from rfl]
      linear_combination (∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        (((y : ℂ) ^ (2 * (ρ - s)) - (y : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2)) * hinv
    have hdiv_ass : (∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          (((y : ℂ) ^ (2 * (ρ - s)) - (y : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2)) =
        ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((y : ℂ) ^ (2 * (ρ - s)) - (y : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc _ _ _).symm
    rw [hEr_eq, hdiv_ass, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogy_pos.le]
    calc Real.log y * ‖_‖ ≤ Real.log y * (C_p / Real.log y) :=
          mul_le_mul_of_nonneg_left hp hlogy_pos.le
      _ = C_p := mul_div_cancel₀ C_p hlogy_pos.ne'
  have hint_norm : ‖∫ r in (1 : ℝ)..(3 / 2), E r‖ ≤ (1 / 2 : ℝ) * C_p := by
    calc ‖∫ r in (1 : ℝ)..(3 / 2), E r‖
        ≤ ∫ r in (1 : ℝ)..(3 / 2), ‖E r‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ _r in (1 : ℝ)..(3 / 2), C_p :=
          intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
            (hc_E.norm.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const hE_bd
      _ = (1 / 2 : ℝ) * C_p := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hint_1 : (∫ r in (1 : ℝ)..(3 / 2),
      (-logDeriv riemannZeta s) * ((r * Real.log x : ℝ) : ℂ)) =
      (((5 / 8 : ℝ) * Real.log x : ℝ) : ℂ) * (-logDeriv riemannZeta s) := by
    rw [intervalIntegral.integral_const_mul]
    have hclm := Complex.ofRealCLM.intervalIntegral_comp_comm
      ((by fun_prop : Continuous fun r : ℝ ↦ r * Real.log x).intervalIntegrable
        (μ := volume) (1 : ℝ) (3 / 2))
    dsimp only [Complex.ofRealCLM_apply] at hclm
    rw [hclm, integral_id_mul_const_one_three_halves, mul_comm]
  have hint_d : (∫ r in (1 : ℝ)..(3 / 2), ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
        ((cubicWeightIntegrand x n r * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ s) =
      (((5 / 8 : ℝ) * Real.log x : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
        ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ s := by
    have hc_n : ∀ n : ℕ, Continuous (fun r : ℝ ↦
        ((cubicWeightIntegrand x n r * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          (n : ℂ) ^ s) := fun n ↦
      ((Complex.continuous_ofReal.comp
        ((continuous_cubicWeightIntegrand x n).mul continuous_const)).div_const _)
    rw [intervalIntegral.integral_finsetSum fun n _ ↦
      (hc_n n).intervalIntegrable (μ := volume) (1 : ℝ) (3 / 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hrw : (fun r : ℝ ↦
          ((cubicWeightIntegrand x n r * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ s) =
        fun r : ℝ ↦ ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s) *
          (cubicWeightIntegrand x n r : ℂ) := by
      ext r; push_cast; ring
    rw [intervalIntegral.integral_congr fun r _ ↦ congrFun hrw r,
      intervalIntegral.integral_const_mul]
    have hclm := Complex.ofRealCLM.intervalIntegral_comp_comm
      ((continuous_cubicWeightIntegrand x n).intervalIntegrable (μ := volume) (1 : ℝ) (3 / 2))
    dsimp only [Complex.ofRealCLM_apply] at hclm
    rw [hclm, selbergCubicWeight_eq_cubicWeightIntegrand]
    push_cast
    field_simp [(Complex.ofReal_ne_zero.mpr hlogx.ne')]
  have hint_z : (∫ r in (1 : ℝ)..(3 / 2), ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        ((((x ^ r : ℝ) : ℂ) ^ (2 * (ρ - s)) - ((x ^ r : ℝ) : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2)) =
      (((5 / 8 : ℝ) * Real.log x : ℝ) : ℂ) *
        (((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
          ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            cubicPerronZeroNumer x (ρ - s) / (ρ - s) ^ 3) := by
    rw [intervalIntegral.integral_finsetSum fun ρ hρ ↦
      (hc_z ρ hρ).intervalIntegrable (μ := volume) (1 : ℝ) (3 / 2),
      ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow_quad_zero_kernel hx2 (hZ_ne ρ hρ)]
    push_cast
    field_simp [(Complex.ofReal_ne_zero.mpr hlogx.ne'), hZ_ne ρ hρ]
    ring
  have hint_E : (∫ r in (1 : ℝ)..(3 / 2), E r) =
      (((5 / 8 : ℝ) * Real.log x : ℝ) : ℂ) *
        ((-logDeriv riemannZeta s) -
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
            ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ s) -
          ((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
            ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
              cubicPerronZeroNumer x (ρ - s) / (ρ - s) ^ 3) := by
    have hsub1 : (∫ r in (1 : ℝ)..(3 / 2), E r) =
        (∫ r in (1 : ℝ)..(3 / 2),
          ((-logDeriv riemannZeta s) * ((r * Real.log x : ℝ) : ℂ) -
            ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
              ((cubicWeightIntegrand x n r * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
                (n : ℂ) ^ s)) -
          ∫ r in (1 : ℝ)..(3 / 2), ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ((((x ^ r : ℝ) : ℂ) ^ (2 * (ρ - s)) - ((x ^ r : ℝ) : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2) :=
      intervalIntegral.integral_sub
        ((hc_1.sub hc_d).intervalIntegrable (μ := volume) (1 : ℝ) (3 / 2))
        (hc_zsum.intervalIntegrable (μ := volume) (1 : ℝ) (3 / 2))
    have hsub2 := intervalIntegral.integral_sub
      (hc_1.intervalIntegrable (μ := volume) (1 : ℝ) (3 / 2))
      (hc_d.intervalIntegrable (μ := volume) (1 : ℝ) (3 / 2))
    rw [hsub1, hsub2, hint_1, hint_d, hint_z]
    ring
  rw [hint_E, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hint_norm
  dsimp only [cubicPerronZeroNumer, Z] at hint_norm ⊢
  rw [le_div_iff₀ hlogx]
  linarith [hint_norm, mul_pos hC_p hlogx]

/-! ### 3. Cubic Taylor Dirichlet Polynomials and Horizontal Domination -/

/-- `k`-th critical-line Taylor Dirichlet polynomial for `selbergCubicWeight` up to `⌊x ^ 3⌋₊`. -/
@[expose] noncomputable def selbergCubicTaylorPoly (x : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
    ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
        (Real.log (n : ℝ) / (3 * Real.log x)) ^ k / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (n : ℂ) ^ (-(Complex.I * (t : ℂ)))

/-- Definitional unfolding of `selbergCubicTaylorPoly`. -/
theorem selbergCubicTaylorPoly_def (x : ℝ) (k : ℕ) (t : ℝ) :
    selbergCubicTaylorPoly x k t =
      ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
        ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
            (Real.log (n : ℝ) / (3 * Real.log x)) ^ k / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) :=
  rfl

private lemma norm_selbergCubicTaylorPoly_le_sum {x : ℝ} (hx : 2 ≤ x) (k : ℕ) (t : ℝ) :
    ‖selbergCubicTaylorPoly x k t‖ ≤
      ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [selbergCubicTaylorPoly_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_le : (n : ℝ) ≤ x ^ 3 :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
  have hx1 : 1 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hratio_nn : 0 ≤ Real.log (n : ℝ) / (3 * Real.log x) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  have hratio_le : Real.log (n : ℝ) / (3 * Real.log x) ≤ 1 := by
    rw [div_le_one (by positivity), show 3 * Real.log x = Real.log (x ^ 3) by
      rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log hn_pos hn_le
  have hw_nn := selbergCubicWeight_nonneg hx1 n
  have hw_le := selbergCubicWeight_le_one hx1 n
  have hsqrt_ge : 1 ≤ Real.sqrt (n : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have hcpow_norm : ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      show (-(Complex.I * (t : ℂ))).re = 0 by simp, Real.rpow_zero]
  rw [norm_mul, hcpow_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
        (Real.log (n : ℝ) / (3 * Real.log x)) ^ k / Real.sqrt (n : ℝ)
      ≤ selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
          (Real.log (n : ℝ) / (3 * Real.log x)) ^ k / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt_ge
    _ ≤ 1 * ArithmeticFunction.vonMangoldt n * 1 := by
        rw [div_one]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hw_le ArithmeticFunction.vonMangoldt_nonneg)
          (pow_le_one₀ hratio_nn hratio_le) (by positivity)
          (mul_nonneg zero_le_one ArithmeticFunction.vonMangoldt_nonneg)
    _ = ArithmeticFunction.vonMangoldt n := by ring

/-- Summability of `k ↦ (1 / 2) ^ k * ‖selbergCubicTaylorPoly x k t‖` for `2 ≤ x`. -/
theorem summable_half_pow_mul_norm_selbergCubicTaylorPoly {x : ℝ} (hx : 2 ≤ x) (t : ℝ) :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖ := by
  refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_right
      (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊, ArithmeticFunction.vonMangoldt n)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
  exact mul_le_mul_of_nonneg_left (norm_selbergCubicTaylorPoly_le_sum hx k t) (by positivity)

/-- **Pointwise horizontal Taylor domination for `selbergCubicWeight`**: for `2 ≤ x`, `1 / 2 ≤ σ`,
and `t : ℝ`, the cubic-smoothed Dirichlet sum at `σ + t * I` is bounded by
`x ^ (6 * (σ - 1 / 2))` times `∑' k, (1 / 2) ^ k * ‖selbergCubicTaylorPoly x k t‖`. -/
theorem norm_sum_selbergCubicWeight_div_cpow_le {x σ : ℝ} (hx : 2 ≤ x) (hσ : 1 / 2 ≤ σ)
    (t : ℝ) :
    ‖∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
        ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      x ^ (6 * (σ - 1 / 2)) *
        ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖ := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set u : ℝ := σ - 1 / 2
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hsumm_z : ∀ z : ℝ, Summable fun k : ℕ ↦ z ^ k / (k.factorial : ℝ) := fun z ↦ by
    refine Summable.of_norm ?_
    refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (Real.exp (2 * |z|))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hfac_abs : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)
    have hhalf_eq : |z| ^ k / (k.factorial : ℝ) =
        (1 / 2 : ℝ) ^ k * ((2 * |z|) ^ k / (k.factorial : ℝ)) := by
      rw [← mul_div_assoc, ← mul_pow]; congr 1; congr 1; ring
    rw [Real.norm_eq_abs, abs_div, abs_pow, hfac_abs, hhalf_eq]
    exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) k)
      (by positivity)
  have hexp_hs : ∀ z : ℝ, HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℝ)) (Real.exp z) := fun z ↦ by
    have hts := (hsumm_z z).hasSum
    rwa [← congrFun NormedSpace.exp_eq_tsum_div z, ← Real.exp_eq_exp_ℝ] at hts
  let c_k : ℕ → ℂ := fun k ↦ (((-3 * u * Real.log x) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)
  have hterm_hs : ∀ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
      HasSum (fun k : ℕ ↦ c_k k *
        (((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
            (Real.log (n : ℝ) / (3 * Real.log x)) ^ k / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ)))))
        (((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_exp : (1 / Real.sqrt (n : ℝ) : ℝ) =
        Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos,
        mul_comm]
    have hlog_c : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    have hpow_eq :
        ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
            (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
          (((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n /
              Real.sqrt (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) *
            (Real.exp (-u * Real.log (n : ℝ)) : ℂ) := by
      rw [div_eq_mul_inv,
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)),
        hlog_c, ← Complex.exp_neg,
        show selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) =
          selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
            (1 / Real.sqrt (n : ℝ)) by ring,
        hsqrt_exp]
      simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, mul_assoc, ← Complex.exp_add]
      congr 3; dsimp [u]; push_cast; ring
    rw [hpow_eq]
    have h1 := ((Complex.ofRealCLM.hasSum (hexp_hs (-u * Real.log (n : ℝ)))).mul_left
      (((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n /
          Real.sqrt (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))))
    refine h1.congr_fun fun k ↦ ?_
    dsimp only [c_k, Complex.ofRealCLM_apply]
    have halg : (-u * Real.log (n : ℝ)) ^ k =
        (-3 * u * Real.log x) ^ k * (Real.log (n : ℝ) / (3 * Real.log x)) ^ k := by
      rw [← mul_pow]; congr 1; field_simp [hlogx.ne']
    rw [halg]; push_cast; ring
  have hsum_all := hasSum_sum hterm_hs
  have hsum_congr : (fun k : ℕ ↦ ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
      c_k k * (((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
          (Real.log (n : ℝ) / (3 * Real.log x)) ^ k / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (n : ℂ) ^ (-(Complex.I * (t : ℂ))))) =
      fun k : ℕ ↦ c_k k * selbergCubicTaylorPoly x k t := by
    ext k; rw [selbergCubicTaylorPoly_def, Finset.mul_sum]
  rw [hsum_congr] at hsum_all
  have hck_le : ∀ k : ℕ, ‖c_k k‖ ≤ x ^ (6 * u) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hfac_abs : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)
    dsimp [c_k]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, hfac_abs,
      show |-3 * u * Real.log x| = (1 / 2 : ℝ) * (6 * u * Real.log x) by
        rw [show -3 * u * Real.log x = -(3 * u * Real.log x) by ring, abs_neg,
          abs_of_nonneg (by positivity)]; ring,
      mul_pow, mul_div_assoc]
    calc (1 / 2 : ℝ) ^ k * ((6 * u * Real.log x) ^ k / (k.factorial : ℝ))
        ≤ (1 / 2 : ℝ) ^ k * Real.exp (6 * u * Real.log x) :=
          mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) k)
            (by positivity)
      _ = x ^ (6 * u) * (1 / 2 : ℝ) ^ k := by
          rw [Real.rpow_def_of_pos hx_pos, show Real.log x * (6 * u) = 6 * u * Real.log x by ring,
            mul_comm]
  have hs_dom := (summable_half_pow_mul_norm_selbergCubicTaylorPoly hx t).mul_left (x ^ (6 * u))
  have hs_norm : Summable fun k : ℕ ↦ ‖c_k k * selbergCubicTaylorPoly x k t‖ :=
    hs_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul]
      calc ‖c_k k‖ * ‖selbergCubicTaylorPoly x k t‖
          ≤ (x ^ (6 * u) * (1 / 2 : ℝ) ^ k) * ‖selbergCubicTaylorPoly x k t‖ :=
            mul_le_mul_of_nonneg_right (hck_le k) (norm_nonneg _)
        _ = x ^ (6 * u) * ((1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖) := by ring
  rw [← hsum_all.tsum_eq]
  calc ‖∑' k : ℕ, c_k k * selbergCubicTaylorPoly x k t‖
      ≤ ∑' k : ℕ, ‖c_k k * selbergCubicTaylorPoly x k t‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' k : ℕ, x ^ (6 * u) * ((1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖) :=
        hs_norm.tsum_le_tsum (fun k ↦ by
          rw [norm_mul]
          calc ‖c_k k‖ * ‖selbergCubicTaylorPoly x k t‖
              ≤ (x ^ (6 * u) * (1 / 2 : ℝ) ^ k) * ‖selbergCubicTaylorPoly x k t‖ :=
                mul_le_mul_of_nonneg_right (hck_le k) (norm_nonneg _)
            _ = _ := by ring) hs_dom
    _ = x ^ (6 * u) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖ := tsum_mul_left

end PaperLib.LSeries
