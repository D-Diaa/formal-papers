/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.SelbergArgument

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.LSeries.RectLogDeriv
import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import all PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount

/-!
# Exact Critical-Strip and Dirichlet-Tail Representation of Selberg's `S₁(t)`

This module establishes the unconditional contour-and-Fubini representation of Selberg's integrated
argument function `Complex.selbergS1` in `namespace PaperLib.LSeries`:

1. **Euler-logarithm boundary series `selbergTailSeries`**:
   on `Re s = 2`, the Euler-product logarithm `LSeries χ₁.eulerLogCoeff (2 + u * I)` has norm at
   most `1 < π` and therefore coincides with the principal branch `Complex.log (ζ(2 + u * I))`.
   Combining its integrated imaginary part with `(3/2) * Real.log ‖ζ(2 + t * I)‖` produces an
   absolutely convergent cosine series `selbergTailSeries t` uniformly bounded by `4` and
   continuous on `ℝ`.
2. **Exact representation of `Complex.selbergS1 t`**:
   integrating `Complex.backlundS u` from a fixed zero-free height `t₀ ∈ [10, 11]` to `t ≥ 11`,
   swapping the double integral of `Im (logDeriv riemannZeta)` on `[1/2, 2] × [t₀, t]` via
   `PaperLib.LSeries.integrable_re_im_logDeriv_rect`, and integrating `log ‖ζ(σ + t * I)‖` by
   parts in `σ` gives
   `Complex.selbergS1 t = selbergConstOffset + (1 / π) * ∫ σ in (1/2)..2, (σ - 1/2) *
   (-logDeriv riemannZeta (σ + t * I)).re + (1 / π) * selbergTailSeries t`
   at every zero-free ordinate `t ≥ 11`, together with the `[1/2, 2]` + `[2, ∞)` weight
   cancellation identity `integral_weight_rpow_add_tail_coeff`.

## Main definitions

- `PaperLib.LSeries.selbergTailSeries`: absolutely convergent `n⁻²` cosine tail series canceling
  the `σ = 2` boundary terms in `Complex.selbergS1`.
- `PaperLib.LSeries.selbergConstOffset`: constant integration offset matching `Complex.selbergS1`
  at a fixed zero-free reference height in `[10, 11]`.

## Main results

- `PaperLib.LSeries.abs_selbergTailSeries_le`, `PaperLib.LSeries.continuous_selbergTailSeries`:
  summability, uniform bound `|selbergTailSeries t| ≤ 4`, and continuity (`@[fun_prop]`).
- `PaperLib.LSeries.selbergS1_eq_offset_add_integral_add_tail`: exact representation of
  `Complex.selbergS1 t` for `11 ≤ t` avoiding zero ordinates of `riemannZeta`.
- `PaperLib.LSeries.integral_weight_rpow_add_tail_coeff`: exact identity
  `(∫ σ in (1/2)..2, (σ - 1/2) * n ^ (-σ)) + n ^ (-2) * (3 / (2 * log n) + 1 / (log n)^2) =
  1 / ((log n)^2 * √n)` for `2 ≤ n`.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (rev. D. R. Heath-Brown),
  Oxford University Press, 1986, ISBN 978-0-19-853369-6, §14.12.
-/

public section

open ArithmeticFunction Complex Filter MeasureTheory Metric Real Set Topology
open scoped Interval

namespace PaperLib.LSeries

/-- Absolutely convergent `n⁻²` cosine tail series canceling the `σ = 2` boundary terms in
`Complex.selbergS1`. -/
@[expose] noncomputable def selbergTailSeries (t : ℝ) : ℝ :=
  ∑' n : ℕ,
    if 2 ≤ n then
      ArithmeticFunction.vonMangoldt n *
        (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
        (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ))
    else 0

private lemma hasSum_inv_mul_succ :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  have h1 : ∀ k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := fun k ↦ by
    have ha : (k : ℝ) + 1 ≠ 0 := by positivity
    have hb : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [h1]
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by rw [← h1 k]; positivity) 1).mpr ?_
  have hpar : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  simp_rw [hpar]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma summable_inv_nat_add_two_sq :
    Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
    hasSum_inv_mul_succ.summable

private lemma tsum_inv_nat_add_two_sq_le_one :
    (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2) ≤ 1 := by
  have htele := hasSum_inv_mul_succ
  have hle := summable_inv_nat_add_two_sq.tsum_le_tsum
    (fun k ↦ one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
    htele.summable
  rwa [htele.tsum_eq] at hle

private lemma summable_inv_nat_sq_two :
    Summable fun n : ℕ ↦ if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
  rw [← summable_nat_add_iff 2]
  refine summable_inv_nat_add_two_sq.congr fun k ↦ ?_
  have hk : 2 ≤ k + 2 := by omega
  simp only [hk, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]

private lemma tsum_inv_nat_sq_two_le_one :
    (∑' n : ℕ, (if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0)) ≤ 1 := by
  rw [← summable_inv_nat_sq_two.sum_add_tsum_nat_add 2]
  have h01 : ∑ i ∈ Finset.range 2, (if 2 ≤ i then (1 : ℝ) / (i : ℝ) ^ 2 else 0) = 0 := by
    simp [Finset.sum_range_succ]
  rw [h01, zero_add]
  exact (tsum_congr fun k ↦ by
    have hk : 2 ≤ k + 2 := by omega
    simp [hk]).trans_le tsum_inv_nat_add_two_sq_le_one

private lemma abs_selbergTailSeries_term_le (t : ℝ) (n : ℕ) :
    |if 2 ≤ n then
        ArithmeticFunction.vonMangoldt n *
          (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
          (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ))
      else 0| ≤
      4 * (if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  split_ifs with hn
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
      hlog2.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hn))
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hcoeff : ArithmeticFunction.vonMangoldt n *
        (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) ≤ 4 := by
      calc ArithmeticFunction.vonMangoldt n *
            (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2)
          ≤ Real.log (n : ℝ) *
              (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
        _ = 3 / 2 + 1 / Real.log (n : ℝ) := by field_simp [hlog_pos.ne']
        _ ≤ 3 / 2 + 1 / (1 / 2) := add_le_add le_rfl
            (one_div_le_one_div_of_le (by norm_num) hlog_ge)
        _ ≤ 4 := by norm_num
    have hrpow : (n : ℝ) ^ (-2 : ℝ) = (1 : ℝ) / (n : ℝ) ^ 2 := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_two, one_div]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      abs_of_nonneg (by positivity), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), hrpow]
    calc ArithmeticFunction.vonMangoldt n *
          (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
          (1 / (n : ℝ) ^ 2) * |Real.cos (t * Real.log (n : ℝ))|
        ≤ 4 * (1 / (n : ℝ) ^ 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (by positivity))
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = 4 * (1 / (n : ℝ) ^ 2) := mul_one _
  · simp

/-- Uniform convergence and explicit bound `|selbergTailSeries t| ≤ 4` for all `t : ℝ`. -/
theorem abs_selbergTailSeries_le (t : ℝ) :
    Summable (fun n : ℕ ↦
      if 2 ≤ n then
        ArithmeticFunction.vonMangoldt n *
          (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
          (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ))
      else 0) ∧
      |selbergTailSeries t| ≤ 4 := by
  have hsum_dom := summable_inv_nat_sq_two.mul_left 4
  have hsum : Summable (fun n : ℕ ↦
      if 2 ≤ n then
        ArithmeticFunction.vonMangoldt n *
          (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
          (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ))
      else 0) :=
    Summable.of_norm_bounded hsum_dom fun n ↦ by
      simpa [Real.norm_eq_abs] using abs_selbergTailSeries_term_le t n
  refine ⟨hsum, ?_⟩
  rw [selbergTailSeries, ← Real.norm_eq_abs]
  calc ‖∑' n : ℕ, _‖
      ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, 4 * (if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) :=
        hsum.norm.tsum_le_tsum
          (fun n ↦ by simpa [Real.norm_eq_abs] using abs_selbergTailSeries_term_le t n) hsum_dom
    _ = 4 * ∑' n : ℕ, (if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := tsum_mul_left
    _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left tsum_inv_nat_sq_two_le_one (by norm_num)
    _ = 4 := mul_one 4

/-- `selbergTailSeries` is continuous on `ℝ` by uniform Weierstrass M-test convergence. -/
@[fun_prop]
theorem continuous_selbergTailSeries : Continuous selbergTailSeries := by
  refine continuous_tsum (fun n ↦ ?_) (summable_inv_nat_sq_two.mul_left 4) (fun n t ↦ ?_)
  · split_ifs
    · fun_prop
    · exact continuous_const
  · simpa [Real.norm_eq_abs] using abs_selbergTailSeries_term_le t n

private lemma clog_riemannZeta_two_add_mul_I (u : ℝ) :
    Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I)) =
      LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff ((2 : ℂ) + (u : ℂ) * I) := by
  let χ₁ : DirichletCharacter ℂ 1 := 1
  set s : ℂ := (2 : ℂ) + (u : ℂ) * I
  have hs1 : 1 < s.re := by simp [s]
  have hexp : Complex.exp (LSeries χ₁.eulerLogCoeff s) = riemannZeta s := by
    rw [DirichletCharacter.exp_LSeries_eulerLogCoeff χ₁ hs1,
      DirichletCharacter.LFunction_modOne_eq]
  have hsum := χ₁.LSeriesSummable_eulerLogCoeff hs1
  have hbd_term : ∀ n : ℕ, ‖LSeries.term χ₁.eulerLogCoeff s n‖ ≤
      if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
    intro n
    rcases le_or_gt 2 n with hn | hn
    · have hn0 : n ≠ 0 := by omega
      have hn_pos : 0 < n := by omega
      simp only [hn, ↓reduceIte]
      rw [LSeries.term_of_ne_zero hn0, norm_div,
        Complex.norm_natCast_cpow_of_pos hn_pos, show s.re = 2 by simp [s], Real.rpow_two]
      exact div_le_div_of_nonneg_right (χ₁.norm_eulerLogCoeff_le_one n) (by positivity)
    · interval_cases n <;> simp [LSeries.term]
  have hnorm_le : ‖LSeries χ₁.eulerLogCoeff s‖ ≤ 1 :=
    (norm_tsum_le_tsum_norm hsum.norm).trans
      ((hsum.norm.tsum_le_tsum hbd_term summable_inv_nat_sq_two).trans tsum_inv_nat_sq_two_le_one)
  have him_abs : |(LSeries χ₁.eulerLogCoeff s).im| < Real.pi :=
    ((Complex.abs_im_le_norm _).trans hnorm_le).trans_lt (by linarith [Real.two_le_pi])
  rw [← hexp]
  exact Complex.log_exp (neg_lt_of_abs_lt him_abs) (le_of_lt (lt_of_abs_lt him_abs))

private lemma eulerLog_term_two_add_mul_I (u : ℝ) (n : ℕ) :
    LSeries.term (1 : DirichletCharacter ℂ 1).eulerLogCoeff ((2 : ℂ) + (u : ℂ) * I) n =
      if 2 ≤ n then
        (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
          ((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          Complex.exp (((-(u * Real.log (n : ℝ)) : ℝ) : ℂ) * I)
      else 0 := by
  rcases le_or_gt 2 n with hn | hn
  · have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    simp only [hn, ↓reduceIte]
    rw [LSeries.term_of_ne_zero hn0, DirichletCharacter.eulerLogCoeff_apply,
      MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
    have hpow : (n : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) =
        (((n : ℝ) ^ 2 : ℝ) : ℂ) * Complex.exp (((u * Real.log (n : ℝ) : ℝ) : ℂ) * I) := by
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [Complex.cpow_add _ _ hn_c, Complex.cpow_ofNat, ← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le]
      push_cast
      congr 1
      ring_nf
    rw [hpow, div_mul_eq_div_mul_one_div, one_div, ← Complex.exp_neg]
    push_cast
    ring_nf
  · interval_cases n <;> simp [LSeries.term]

private noncomputable def selbergBaseHeight : ℝ :=
  Classical.choose
    (Classical.choose_spec RiemannZeta.exists_good_height_and_logDeriv_bound |>.2 10
      (by norm_num))

private lemma selbergBaseHeight_spec :
    10 ≤ selbergBaseHeight ∧ selbergBaseHeight ≤ 11 ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ selbergBaseHeight) := by
  have h := Classical.choose_spec
    (Classical.choose_spec RiemannZeta.exists_good_height_and_logDeriv_bound |>.2 10
      (by norm_num))
  have h1 : selbergBaseHeight ≤ 10 + 1 := h.2.1
  exact ⟨h.1, by linarith, h.2.2.1⟩

/-- Constant integration offset matching `Complex.selbergS1` at a fixed zero-free height in
`[10, 11]`. -/
noncomputable def selbergConstOffset : ℝ :=
  Complex.selbergS1 selbergBaseHeight -
    (1 / Real.pi) *
      ((∫ σ in (1 / 2 : ℝ)..2,
          Real.log ‖riemannZeta ((σ : ℂ) + (selbergBaseHeight : ℂ) * I)‖) +
        ∑' n : ℕ,
          if 2 ≤ n then
            (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ)) ^ 2) *
              (n : ℝ) ^ (-2 : ℝ) * Real.cos (selbergBaseHeight * Real.log (n : ℝ))
          else 0)

private lemma summable_eulerLog_cos_div_pow_succ (m : ℕ) (w : ℝ) :
    Summable fun n : ℕ ↦
      if 2 ≤ n then
        (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ)) ^ (m + 1)) *
          (n : ℝ) ^ (-2 : ℝ) * Real.cos (w * Real.log (n : ℝ))
      else 0 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Summable.of_norm_bounded (summable_inv_nat_sq_two.mul_left ((2 : ℝ) ^ m)) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  split_ifs with hn
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
      hlog2.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hn))
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have h1 : ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ)) ^ (m + 1) ≤ (2 : ℝ) ^ m := by
      rw [pow_succ', ← div_div]
      have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
        (div_le_one hlog_pos).mpr ArithmeticFunction.vonMangoldt_le_log
      have hm_ge : (1 / 2 : ℝ) ^ m ≤ (Real.log (n : ℝ)) ^ m :=
        pow_le_pow_left₀ (by norm_num) hlog_ge m
      calc (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ m
          ≤ 1 / (1 / 2 : ℝ) ^ m := div_le_div₀ zero_le_one hvm (by positivity) hm_ge
        _ = (2 : ℝ) ^ m := by rw [one_div, ← inv_pow]; norm_num
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.rpow_neg hn_pos.le,
      Real.rpow_two, ← one_div]
    calc (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ)) ^ (m + 1)) * (1 / (n : ℝ) ^ 2) *
          |Real.cos (w * Real.log (n : ℝ))|
        ≤ (2 : ℝ) ^ m * (1 / (n : ℝ) ^ 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity))
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ m * (1 / (n : ℝ) ^ 2) := mul_one _
  · simp

private lemma mem_rect_half_two {t₀ t x y : ℝ} (ht : t₀ ≤ t)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 2) (hy : y ∈ Set.Icc t₀ t) :
    (x : ℂ) + (y : ℂ) * I ∈
      Complex.Rectangle (((1 / 2 : ℝ) : ℂ) + (t₀ : ℂ) * I) ((2 : ℂ) + (t : ℂ) * I) := by
  rw [Complex.Rectangle, Complex.mem_reProdIm]
  have hre₁ : (((1 / 2 : ℝ) : ℂ) + (t₀ : ℂ) * I).re = 1 / 2 := by simp
  have hre₂ : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by simp
  have him₁ : (((1 / 2 : ℝ) : ℂ) + (t₀ : ℂ) * I).im = t₀ := by simp
  have him₂ : ((2 : ℂ) + (t : ℂ) * I).im = t := by simp
  have hrex : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have himy : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  rw [hre₁, hre₂, him₁, him₂, hrex, himy,
    Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2), Set.uIcc_of_le ht]
  exact ⟨hx, hy⟩

/-- **Exact critical-strip + Dirichlet-tail representation of `Complex.selbergS1`.**
For every `t ≥ 11` avoiding all zero ordinates of `riemannZeta`, `Complex.selbergS1 t` equals
`selbergConstOffset + (1 / π) * ∫ σ in (1/2)..2, (σ - 1/2) * (-logDeriv ζ (σ + t * I)).re +
(1 / π) * selbergTailSeries t`. -/
theorem selbergS1_eq_offset_add_integral_add_tail {t : ℝ} (ht : 11 ≤ t)
    (havoid : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ t) :
    Complex.selbergS1 t =
      selbergConstOffset +
        (1 / Real.pi) *
          (∫ σ in (1 / 2 : ℝ)..2,
            (σ - 1 / 2) * (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re) +
        (1 / Real.pi) * selbergTailSeries t := by
  classical
  set t₀ : ℝ := selbergBaseHeight
  obtain ⟨ht₀_lo, ht₀_hi, ht₀_no⟩ := selbergBaseHeight_spec
  have ht₀_le : t₀ ≤ t := ht₀_hi.trans ht
  have hs1_diff : Complex.selbergS1 t - Complex.selbergS1 t₀ =
      ∫ u in t₀..t, Complex.backlundS u :=
    Complex.selbergS1_sub_selbergS1 (by linarith) (by linarith)
  -- Step 1: Almost-everywhere decomposition of `Complex.backlundS u` on `[t₀, t]`.
  have havoid_ae : ∀ᵐ u : ℝ ∂volume, ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ u := by
    have hU : (Set.univ : Set ZetaZeroIdx).Countable := by
      have hunion : (Set.univ : Set ZetaZeroIdx) =
          ⋃ n : ℕ, {i : ZetaZeroIdx | (zetaZeroVal i).im ∈ Set.Icc (-(n : ℝ)) (n : ℝ)} := by
        ext i
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc, true_iff]
        obtain ⟨n, hn⟩ := exists_nat_ge |(zetaZeroVal i).im|
        exact ⟨n, neg_le_of_abs_le hn, (le_abs_self _).trans hn⟩
      rw [hunion]
      exact Set.countable_iUnion fun n ↦ (finite_zetaZeroIdx_im_mem_Icc (-(n : ℝ)) n).countable
    have hZ_null : volume ((fun i : ZetaZeroIdx ↦ (zetaZeroVal i).im) '' Set.univ) = 0 :=
      (hU.image _).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hZ_null] with u hu i hi
    exact hu ⟨i, Set.mem_univ i, hi⟩
  have hbacklund_ae : ∀ᵐ u : ℝ ∂volume.restrict (Set.uIoc t₀ t),
      Complex.backlundS u =
        (1 / Real.pi) *
          ((Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I))).im -
            ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae havoid_ae]
      with u hu hu_avoid
    rw [Set.uIoc_of_le ht₀_le] at hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hre_pos : ∀ y ∈ Set.uIcc (0 : ℝ) u,
        0 < (riemannZeta ((2 : ℂ) + (y : ℂ) * I)).re := fun y _ ↦
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) (re_riemannZeta_ge_one_third (by simp))
    have hne1_v : ∀ y ∈ Set.uIcc (0 : ℝ) u, (2 : ℂ) + (y : ℂ) * I ≠ 1 := fun y _ h ↦ by
      have := congrArg Complex.re h; simp at this
    have hcont_v : ContinuousOn
        (fun y : ℝ ↦ logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I)) (Set.uIcc 0 u) := by
      intro y hy
      have hnz : riemannZeta ((2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun h0 ↦ by
        have := hre_pos y hy; rw [h0, zero_re] at this; linarith
      have han : AnalyticAt ℂ riemannZeta ((2 : ℂ) + (y : ℂ) * I) :=
        (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _ (hne1_v y hy)
      have hld : ContinuousAt (logDeriv riemannZeta) ((2 : ℂ) + (y : ℂ) * I) :=
        han.deriv.continuousAt.div han.continuousAt hnz
      have hpath : Continuous fun w : ℝ ↦ (2 : ℂ) + (w : ℂ) * I := by fun_prop
      exact (ContinuousAt.comp (g := logDeriv riemannZeta)
        (f := fun w : ℝ ↦ (2 : ℂ) + (w : ℂ) * I) hld hpath.continuousAt).continuousWithinAt
    have hderiv_v : ∀ y ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun w : ℝ ↦ Complex.log (riemannZeta ((2 : ℂ) + (w : ℂ) * I)))
          (I * logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I)) y := by
      intro y hy
      have hline : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) + w * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (2 : ℂ)
      have hcomp : HasDerivAt (fun w : ℝ ↦ riemannZeta ((2 : ℂ) + (w : ℂ) * I))
          (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * I) * I) y :=
        ((differentiableAt_riemannZeta (hne1_v y hy)).hasDerivAt.comp (y : ℂ) hline).comp_ofReal
      have hlog := hcomp.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos y hy)))
      rwa [show deriv riemannZeta ((2 : ℂ) + (y : ℂ) * I) * I /
          riemannZeta ((2 : ℂ) + (y : ℂ) * I) =
          I * logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I) by rw [logDeriv_apply]; ring] at hlog
    have hint_v := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_v
      ((continuousOn_const.mul hcont_v).intervalIntegrable)
    rw [intervalIntegral.integral_const_mul] at hint_v
    simp only [ofReal_zero, zero_mul, add_zero] at hint_v
    have harg2 : (Complex.log (riemannZeta 2)).im = 0 := by
      rw [Complex.log_im]
      have hconj : starRingEnd ℂ (riemannZeta 2) = riemannZeta 2 := by
        have h := (riemannZeta_conj 2).symm
        rwa [map_ofNat] at h
      have him2 : (riemannZeta 2).im = 0 := by
        have := congrArg Complex.im hconj; simp at this; linarith
      exact Complex.arg_eq_zero_iff.mpr
        ⟨le_trans (by norm_num) (re_riemannZeta_ge_one_third (by norm_num)), him2⟩
    have him_v : (I * ∫ y in (0 : ℝ)..u, logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I)).im =
        (Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I))).im := by
      have h := congrArg Complex.im hint_v
      simpa [Complex.sub_im, harg2] using h
    have hne1_h : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, (x : ℂ) + (u : ℂ) * I ≠ 1 := fun x _ h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hnz_h : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2,
        riemannZeta ((x : ℂ) + (u : ℂ) * I) ≠ 0 := by
      intro x hx h0
      have hre_x : 0 < ((x : ℂ) + (u : ℂ) * I).re := by simp; linarith [hx.1]
      have hξ0 : TauCeti.LFunctions.zetaEntireCompletion ((x : ℂ) + (u : ℂ) * I) = 0 :=
        (zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hre_x (hne1_h x hx)).mpr h0
      have hdiv : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ
          ((x : ℂ) + (u : ℂ) * I) ≠ 0 :=
        (divisor_zetaEntireCompletion_ne_zero_iff _).mpr hξ0
      let s₀ : ZetaZeroSupport := ⟨(x : ℂ) + (u : ℂ) * I, hdiv⟩
      let idx : ZetaZeroIdx := ⟨s₀, ⟨0, zetaZeroMult_pos s₀⟩⟩
      exact hu_avoid idx (by rw [zetaZeroVal_def]; dsimp only [idx, s₀]; simp)
    have hcont_h : ContinuousOn
        (fun x : ℝ ↦ logDeriv riemannZeta ((x : ℂ) + (u : ℂ) * I)) (Set.Icc (1 / 2) 2) := by
      intro x hx
      have han : AnalyticAt ℂ riemannZeta ((x : ℂ) + (u : ℂ) * I) :=
        (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _ (hne1_h x hx)
      have hld : ContinuousAt (logDeriv riemannZeta) ((x : ℂ) + (u : ℂ) * I) :=
        han.deriv.continuousAt.div han.continuousAt (hnz_h x hx)
      have hpath : Continuous fun w : ℝ ↦ (w : ℂ) + (u : ℂ) * I := by fun_prop
      exact (ContinuousAt.comp (g := logDeriv riemannZeta)
        (f := fun w : ℝ ↦ (w : ℂ) + (u : ℂ) * I) hld hpath.continuousAt).continuousWithinAt
    have him_h :
        (∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im =
          -∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (u : ℂ) * I)).im := by
      rw [intervalIntegral.integral_symm (1 / 2) 2, Complex.neg_im, ← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm
          (hcont_h.intervalIntegrable_of_Icc (by norm_num))]
      rfl
    have hdef : Complex.backlundS u = (1 / Real.pi) *
        (I * (∫ y in (0 : ℝ)..u, logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I)) +
          ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im := rfl
    rw [hdef, Complex.add_im, him_v, him_h, sub_eq_add_neg]
  -- Step 2: Integrate `(Complex.log (riemannZeta (2 + u * I))).im` termwise over `[t₀, t]`.
  have hlog_im_cont : Continuous
      (fun u : ℝ ↦ (Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I))).im) := by
    refine Complex.continuous_im.comp (continuous_iff_continuousAt.mpr fun u ↦ ?_)
    have hslit : riemannZeta ((2 : ℂ) + (u : ℂ) * I) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr
        (Or.inl (lt_of_lt_of_le (by norm_num) (re_riemannZeta_ge_one_third (by simp))))
    have hne1 : (2 : ℂ) + (u : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    have hline : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) + w * I) I (u : ℂ) := by
      simpa using ((hasDerivAt_id (u : ℂ)).mul_const I).const_add (2 : ℂ)
    have hcomp : HasDerivAt (fun w : ℝ ↦ riemannZeta ((2 : ℂ) + (w : ℂ) * I))
        (deriv riemannZeta ((2 : ℂ) + (u : ℂ) * I) * I) u :=
      ((differentiableAt_riemannZeta hne1).hasDerivAt.comp (u : ℂ) hline).comp_ofReal
    exact (hcomp.clog_real hslit).continuousAt
  let fnIm : ℕ → ℝ → ℝ := fun n u ↦
    if 2 ≤ n then
      -(ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        (n : ℝ) ^ (-2 : ℝ) * Real.sin (u * Real.log (n : ℝ))
    else 0
  have hlog_im_eq : ∀ u : ℝ,
      (Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I))).im = ∑' n : ℕ, fnIm n u := by
    intro u
    rw [clog_riemannZeta_two_add_mul_I u, LSeries]
    have hsum := (1 : DirichletCharacter ℂ 1).LSeriesSummable_eulerLogCoeff
      (s := (2 : ℂ) + (u : ℂ) * I) (by simp)
    rw [← Complex.imCLM_apply, Complex.imCLM.map_tsum hsum]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.imCLM_apply, eulerLog_term_two_add_mul_I u n]
    dsimp only [fnIm]
    split_ifs with hn
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.rpow_neg hn_pos.le, Real.rpow_two]
      ring
    · simp
  have hfnIm_cont : ∀ n : ℕ, Continuous (fnIm n) := fun n ↦ by
    dsimp only [fnIm]
    split_ifs
    · fun_prop
    · exact continuous_const
  have hfnIm_l1 : (∑' n : ℕ, ∫⁻ u in Set.Ioc t₀ t, ‖fnIm n u‖ₑ) ≠ ⊤ := by
    have hstep : ∀ n : ℕ, ∫⁻ u in Set.Ioc t₀ t, ‖fnIm n u‖ₑ ≤
        ENNReal.ofReal (if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) *
          ENNReal.ofReal (t - t₀) := by
      intro n
      have hbd : ∀ u : ℝ, ‖fnIm n u‖ₑ ≤
          ENNReal.ofReal (if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := fun u ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [fnIm]
        split_ifs with hn
        · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hlog_pos : 0 < Real.log (n : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hdiv1 : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
            (div_le_one hlog_pos).mpr ArithmeticFunction.vonMangoldt_le_log
          rw [abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le),
            abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.rpow_neg hn_pos.le, Real.rpow_two,
            one_div]
          calc (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * ((n : ℝ) ^ 2)⁻¹ *
                |Real.sin (u * Real.log (n : ℝ))|
              ≤ 1 * ((n : ℝ) ^ 2)⁻¹ * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hdiv1 (by positivity))
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            _ = ((n : ℝ) ^ 2)⁻¹ := by ring
        · simp
      calc ∫⁻ u in Set.Ioc t₀ t, ‖fnIm n u‖ₑ
          ≤ ∫⁻ _ in Set.Ioc t₀ t,
              ENNReal.ofReal (if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) :=
            lintegral_mono hbd
        _ = _ := by rw [setLIntegral_const, Real.volume_Ioc]
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ by split_ifs <;> positivity) summable_inv_nat_sq_two]
    exact ENNReal.ofReal_lt_top
  have hint_log_im :
      (∫ u in t₀..t, (Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I))).im) =
        (∑' n : ℕ, if 2 ≤ n then
          (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ)) ^ 2) *
            (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ)) else 0) -
        (∑' n : ℕ, if 2 ≤ n then
          (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ)) ^ 2) *
            (n : ℝ) ^ (-2 : ℝ) * Real.cos (t₀ * Real.log (n : ℝ)) else 0) := by
    rw [intervalIntegral.integral_of_le ht₀_le]
    have hcongr : (∫ u in Set.Ioc t₀ t, (Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I))).im) =
        ∫ u in Set.Ioc t₀ t, ∑' n : ℕ, fnIm n u :=
      setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ hlog_im_eq u
    rw [hcongr, MeasureTheory.integral_tsum (fun n ↦ (hfnIm_cont n).aestronglyMeasurable) hfnIm_l1]
    have hsum_t := summable_eulerLog_cos_div_pow_succ 1 t
    have hsum_t₀ := summable_eulerLog_cos_div_pow_succ 1 t₀
    rw [← hsum_t.tsum_sub hsum_t₀]
    refine tsum_congr fun n ↦ ?_
    rw [← intervalIntegral.integral_of_le ht₀_le]
    dsimp only [fnIm]
    split_ifs with hn
    · have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hd : ∀ u ∈ Set.uIcc t₀ t,
          HasDerivAt (fun w : ℝ ↦
              (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ)) ^ 2) *
                (n : ℝ) ^ (-2 : ℝ) * Real.cos (w * Real.log (n : ℝ)))
            (-(ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
              (n : ℝ) ^ (-2 : ℝ) * Real.sin (u * Real.log (n : ℝ))) u := by
        intro u _
        have hc : HasDerivAt (fun w : ℝ ↦ Real.cos (w * Real.log (n : ℝ)))
            (-Real.sin (u * Real.log (n : ℝ)) * Real.log (n : ℝ)) u := by
          simpa using ((hasDerivAt_id u).mul_const (Real.log (n : ℝ))).cos
        refine (hc.const_mul
          ((ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ)) ^ 2) *
            (n : ℝ) ^ (-2 : ℝ))).congr_deriv ?_
        field_simp [hlog_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) t₀ t)]
    · simp
  -- Step 3: Swap the `[1/2, 2] × [t₀, t]` integral of `Im (logDeriv ζ)` via Fubini.
  set U_up : Set ℂ := {z : ℂ | 1 < z.im}
  have hU_up : IsOpen U_up := isOpen_lt continuous_const Complex.continuous_im
  have hRU_up : Complex.Rectangle (((1 / 2 : ℝ) : ℂ) + (t₀ : ℂ) * I) ((2 : ℂ) + (t : ℂ) * I) ⊆
      U_up := by
    intro z hz
    rw [Complex.Rectangle, Complex.mem_reProdIm] at hz
    have him₁ : (((1 / 2 : ℝ) : ℂ) + (t₀ : ℂ) * I).im = t₀ := by simp
    have him₂ : ((2 : ℂ) + (t : ℂ) * I).im = t := by simp
    rw [him₁, him₂, Set.uIcc_of_le ht₀_le] at hz
    change 1 < z.im
    linarith [hz.2.1]
  have hf_up : AnalyticOnNhd ℂ riemannZeta U_up := fun z hz ↦ by
    have hz1 : z ≠ 1 := fun h ↦ by
      have : (1 : ℝ) < z.im := hz
      rw [h, one_im] at this
      linarith
    exact (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) z hz1
  have hnz_up : ∃ z₀ ∈
      Complex.Rectangle (((1 / 2 : ℝ) : ℂ) + (t₀ : ℂ) * I) ((2 : ℂ) + (t : ℂ) * I),
      riemannZeta z₀ ≠ 0 := by
    refine ⟨(2 : ℂ) + (t : ℂ) * I,
      mem_rect_half_two ht₀_le ⟨by norm_num, le_rfl⟩ ⟨ht₀_le, le_rfl⟩, fun h0 ↦ ?_⟩
    have hre := re_riemannZeta_ge_one_third (s := (2 : ℂ) + (t : ℂ) * I) (by simp)
    rw [h0, zero_re] at hre
    linarith
  have hprod_im := (integrable_re_im_logDeriv_rect (by norm_num : (1 / 2 : ℝ) ≤ 2) ht₀_le
    hU_up hRU_up hf_up hnz_up).2
  obtain ⟨Z_box, _, _, hZ_box_all, _, _⟩ :=
    exists_logDeriv_decomp_rect hU_up hRU_up hf_up hnz_up
  set μ_σ := volume.restrict (Set.Ioc (1 / 2 : ℝ) 2)
  set μ_u := volume.restrict (Set.Ioc t₀ t)
  have hZre_null : volume ((Z_box.image Complex.re : Finset ℝ) : Set ℝ) = 0 :=
    (Z_box.image Complex.re).finite_toSet.countable.measure_zero volume
  have havoid_σ_ae : ∀ᵐ σ : ℝ ∂volume, σ ∉ (Z_box.image Complex.re : Finset ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr hZre_null] with σ hσ hm
    exact hσ hm
  have hftc_σ : ∀ᵐ σ : ℝ ∂μ_σ,
      (∫ u in t₀..t, -(logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im) =
        Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ -
          Real.log ‖riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae havoid_σ_ae]
      with σ hσ hσZ
    have hσ_icc : σ ∈ Set.Icc (1 / 2 : ℝ) 2 := Set.Ioc_subset_Icc_self hσ
    have hnz_vert : ∀ u ∈ Set.Icc t₀ t, riemannZeta ((σ : ℂ) + (u : ℂ) * I) ≠ 0 := by
      intro u hu h0
      exact hσZ (Finset.mem_image.mpr
        ⟨_, hZ_box_all _ (mem_rect_half_two ht₀_le hσ_icc hu) h0, by simp⟩)
    have hcont_vert : ContinuousOn
        (fun u : ℝ ↦ -(logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im) (Set.uIcc t₀ t) := by
      rw [Set.uIcc_of_le ht₀_le]
      intro u hu
      have hne1 : (σ : ℂ) + (u : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith [hu.1]
      have han := (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _ hne1
      have hld : ContinuousAt (logDeriv riemannZeta) ((σ : ℂ) + (u : ℂ) * I) :=
        han.deriv.continuousAt.div han.continuousAt (hnz_vert u hu)
      have hpath : Continuous fun w : ℝ ↦ (σ : ℂ) + (w : ℂ) * I := by fun_prop
      have hld_w : ContinuousAt (fun w : ℝ ↦ logDeriv riemannZeta ((σ : ℂ) + (w : ℂ) * I)) u :=
        ContinuousAt.comp (g := logDeriv riemannZeta) (f := fun w : ℝ ↦ (σ : ℂ) + (w : ℂ) * I)
          hld hpath.continuousAt
      exact ((Complex.continuous_im.continuousAt.comp hld_w).neg).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ by
        rw [Set.uIcc_of_le ht₀_le] at hu
        have hne1 : (σ : ℂ) + (u : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith [hu.1]
        exact hasDerivAt_log_norm_vert (differentiableAt_riemannZeta hne1) (hnz_vert u hu))
      hcont_vert.intervalIntegrable
  have hlog_horiz_cont : ∀ w : ℝ, 10 ≤ w →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ w) →
      ContinuousOn (fun σ : ℝ ↦ Real.log ‖riemannZeta ((σ : ℂ) + (w : ℂ) * I)‖)
        (Set.uIcc (1 / 2 : ℝ) 2) := by
    intro w hw hno_w
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
    intro σ _
    have hne1 : (σ : ℂ) + (w : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hnz_w : riemannZeta ((σ : ℂ) + (w : ℂ) * I) ≠ 0 := fun h0 ↦
      hno_w _ h0 (by simp [abs_of_pos (by linarith : 0 < w)])
    have hpath : Continuous fun x : ℝ ↦ (x : ℂ) + (w : ℂ) * I := by fun_prop
    have hcont_f : ContinuousAt (fun x : ℝ ↦ ‖riemannZeta ((x : ℂ) + (w : ℂ) * I)‖) σ :=
      (ContinuousAt.comp (g := riemannZeta) (f := fun x : ℝ ↦ (x : ℂ) + (w : ℂ) * I)
        (differentiableAt_riemannZeta hne1).continuousAt hpath.continuousAt).norm
    exact (ContinuousAt.comp (g := Real.log)
      (f := fun x : ℝ ↦ ‖riemannZeta ((x : ℂ) + (w : ℂ) * I)‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hnz_w)) hcont_f).continuousWithinAt
  have hlog_t_int := (hlog_horiz_cont t (by linarith) havoid).intervalIntegrable (μ := volume)
  have hlog_t₀_int := (hlog_horiz_cont t₀ ht₀_lo ht₀_no).intervalIntegrable (μ := volume)
  have hfub_im :
      (∫ u in t₀..t, -∫ σ in (1 / 2 : ℝ)..2,
          (logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im) =
        (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖) -
          (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I)‖) := by
    simp_rw [← intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_of_le ht₀_le]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
    change (∫ u, (∫ σ, -(logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im ∂μ_σ) ∂μ_u) = _
    rw [← MeasureTheory.integral_integral_swap hprod_im.neg]
    have h1 : (∫ σ, (∫ u, -(logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im ∂μ_u) ∂μ_σ) =
        ∫ σ, (Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ -
          Real.log ‖riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I)‖) ∂μ_σ := by
      refine integral_congr_ae ?_
      filter_upwards [hftc_σ] with σ hσ
      rwa [← intervalIntegral.integral_of_le ht₀_le]
    dsimp only [μ_σ] at h1
    rw [h1, ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2),
      intervalIntegral.integral_sub hlog_t_int hlog_t₀_int]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
  -- Step 4: Integrate `∫ σ in (1/2)..2, log ‖ζ(σ + t * I)‖` by parts in `σ`.
  have hibp_t :
      (∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖) =
        (3 / 2 : ℝ) *
          (∑' n : ℕ, if 2 ≤ n then
            (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
              (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ)) else 0) +
          ∫ σ in (1 / 2 : ℝ)..2,
            (σ - 1 / 2) * (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re := by
    have hld_re_cont : ContinuousOn
        (fun σ : ℝ ↦ (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re)
        (Set.uIcc (1 / 2 : ℝ) 2) := by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
      intro σ _
      have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      have hnz_t : riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun h0 ↦
        havoid _ h0 (by simp [abs_of_pos (by linarith : 0 < t)])
      have han := (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _ hne1
      have hld : ContinuousAt (logDeriv riemannZeta) ((σ : ℂ) + (t : ℂ) * I) :=
        han.deriv.continuousAt.div han.continuousAt hnz_t
      have hpath : Continuous fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I := by fun_prop
      have hld_x : ContinuousAt (fun x : ℝ ↦ logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)) σ :=
        ContinuousAt.comp (g := logDeriv riemannZeta) (f := fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I)
          hld hpath.continuousAt
      exact (Complex.continuous_re.continuousAt.comp hld_x).continuousWithinAt
    have hprod_deriv : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2,
        HasDerivAt
          (fun x : ℝ ↦ (x - 1 / 2) * Real.log ‖riemannZeta ((x : ℂ) + (t : ℂ) * I)‖)
          (Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ +
            (σ - 1 / 2) * (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re) σ := by
      intro σ _
      have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      have hnz_t : riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun h0 ↦
        havoid _ h0 (by simp [abs_of_pos (by linarith : 0 < t)])
      have hd1 : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 σ := (hasDerivAt_id σ).sub_const (1 / 2)
      have hd2 := hasDerivAt_log_norm_horiz (differentiableAt_riemannZeta hne1) hnz_t
      exact ((hd1.mul hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have hw_int : IntervalIntegrable
        (fun σ : ℝ ↦ (σ - 1 / 2) * (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re)
        volume (1 / 2) 2 :=
      ((Continuous.continuousOn (by fun_prop)).mul hld_re_cont).intervalIntegrable
    have hftc_ibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
      (hlog_t_int.add hw_int)
    rw [intervalIntegral.integral_add hlog_t_int hw_int] at hftc_ibp
    simp only [sub_self, zero_mul, sub_zero, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      ofReal_ofNat] at hftc_ibp
    -- Identify `Real.log ‖riemannZeta (2 + t * I)‖` with `(Complex.log (ζ(2 + t * I))).re`.
    have hlog2_re : Real.log ‖riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ =
        ∑' n : ℕ, if 2 ≤ n then
          (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
            (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ)) else 0 := by
      rw [← Complex.log_re, clog_riemannZeta_two_add_mul_I t, LSeries]
      have hsum := (1 : DirichletCharacter ℂ 1).LSeriesSummable_eulerLogCoeff
        (s := (2 : ℂ) + (t : ℂ) * I) (by simp)
      rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum]
      refine tsum_congr fun n ↦ ?_
      rw [Complex.reCLM_apply, eulerLog_term_two_add_mul_I t n]
      split_ifs with hn
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.rpow_neg hn_pos.le, Real.rpow_two]
      · simp
    have hneg_int :
        (∫ σ in (1 / 2 : ℝ)..2,
            (σ - 1 / 2) * (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re) =
          -∫ σ in (1 / 2 : ℝ)..2,
            (σ - 1 / 2) * (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun σ _ ↦ by simp [Complex.neg_re]
    rw [hlog2_re] at hftc_ibp
    linarith
  -- Step 5: Assemble all terms and combine the `σ = 2` Dirichlet series into `selbergTailSeries t`.
  have hslice_u_int : IntervalIntegrable
      (fun u : ℝ ↦ -∫ σ in (1 / 2 : ℝ)..2,
        (logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im) volume t₀ t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_le]
    have h1 : IntegrableOn
        (fun u : ℝ ↦ -∫ σ, (logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im ∂μ_σ)
        (Set.Ioc t₀ t) volume := hprod_im.integral_prod_right.neg
    simpa only [μ_σ, intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] using h1
  have hs1_eval :
      Complex.selbergS1 t - Complex.selbergS1 t₀ =
        (1 / Real.pi) *
          ((∫ u in t₀..t, (Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I))).im) +
            (∫ u in t₀..t, -∫ σ in (1 / 2 : ℝ)..2,
              (logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im)) := by
    have hcongr_b :
        (∫ u in t₀..t, Complex.backlundS u) =
          ∫ u in t₀..t, (1 / Real.pi) *
            ((Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I))).im -
              ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im) := by
      rw [intervalIntegral.integral_of_le ht₀_le, intervalIntegral.integral_of_le ht₀_le]
      exact integral_congr_ae (by rwa [Set.uIoc_of_le ht₀_le] at hbacklund_ae)
    rw [hs1_diff, hcongr_b, intervalIntegral.integral_const_mul]
    congr 1
    have hsub_eq :
        (∫ u in t₀..t,
            (Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I))).im -
              ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im) =
          ∫ u in t₀..t,
            ((Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I))).im +
              -∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I)).im) :=
      intervalIntegral.integral_congr fun _ _ ↦ sub_eq_add_neg _ _
    rw [hsub_eq, intervalIntegral.integral_add (hlog_im_cont.intervalIntegrable t₀ t) hslice_u_int]
  have htail_comb :
      (3 / 2 : ℝ) *
          (∑' n : ℕ, if 2 ≤ n then
            (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
              (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ)) else 0) +
        (∑' n : ℕ, if 2 ≤ n then
          (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ)) ^ 2) *
            (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ)) else 0) =
        selbergTailSeries t := by
    have hsA : Summable (fun n : ℕ ↦
        if 2 ≤ n then
          (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
            (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ)) else 0) := by
      simpa only [zero_add, pow_one] using summable_eulerLog_cos_div_pow_succ 0 t
    have hsB := summable_eulerLog_cos_div_pow_succ 1 t
    rw [← tsum_mul_left, ← (hsA.mul_left (3 / 2)).tsum_add hsB, selbergTailSeries]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      field_simp [hlog_ne]
      ring
    · ring
  rw [hint_log_im, hfub_im, hibp_t] at hs1_eval
  dsimp only [selbergConstOffset]
  rw [show selbergBaseHeight = t₀ from rfl]
  linear_combination hs1_eval + (1 / Real.pi) * htail_comb

/-- **Exact `[1/2, 2]` + `[2, ∞)` cancellation identity** for Dirichlet polynomial weights:
for every natural number `n ≥ 2`,
`(∫ σ in (1/2)..2, (σ - 1/2) * n ^ (-σ)) + n ^ (-2) * (3 / (2 * log n) + 1 / (log n)^2) =
1 / ((log n)^2 * √n)`. -/
theorem integral_weight_rpow_add_tail_coeff {n : ℕ} (hn : 2 ≤ n) :
    (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) +
        (n : ℝ) ^ (-2 : ℝ) * (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) =
      1 / ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set L : ℝ := Real.log (n : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let G : ℝ → ℝ := fun σ ↦ -(n : ℝ) ^ (-σ) * ((σ - 1 / 2) / L + 1 / L ^ 2)
  have hG_deriv : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2,
      HasDerivAt G ((σ - 1 / 2) * (n : ℝ) ^ (-σ)) σ := by
    intro σ _
    have hexp : HasDerivAt (fun x : ℝ ↦ (n : ℝ) ^ (-x)) (-L * (n : ℝ) ^ (-σ)) σ := by
      have h1 : (fun x : ℝ ↦ (n : ℝ) ^ (-x)) = fun x : ℝ ↦ Real.exp (-x * L) := by
        ext x
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      rw [h1]
      refine (((hasDerivAt_id σ).neg.mul_const L).exp).congr_deriv ?_
      rw [Real.rpow_def_of_pos hn_pos]
      dsimp only [Pi.neg_apply, id, L]
      ring_nf
    have hlin : HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) / L + 1 / L ^ 2) (1 / L) σ :=
      ((((hasDerivAt_id σ).sub_const (1 / 2)).div_const L).add_const (1 / L ^ 2)).congr_deriv
        (by ring)
    refine ((hexp.neg.mul hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [Pi.neg_apply]
    field_simp [hL_pos.ne']
    ring
  have hcont : Continuous fun σ : ℝ ↦ (σ - 1 / 2) * (n : ℝ) ^ (-σ) := by
    have h1 : (fun σ : ℝ ↦ (n : ℝ) ^ (-σ)) = fun σ : ℝ ↦ Real.exp (-σ * L) := by
      ext σ
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    exact (by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul (by rw [h1]; fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont.intervalIntegrable _ _)]
  dsimp only [G]
  have hsqrt : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le]
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [hsqrt]
  field_simp [hL_pos.ne', hsqrt_ne]
  ring

end PaperLib.LSeries

