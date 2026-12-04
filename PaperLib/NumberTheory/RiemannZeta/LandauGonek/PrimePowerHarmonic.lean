/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import PaperLib.NumberTheory.Sieve.BrunTitchmarshBound
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Prime-Power Harmonic Sums and the Right-Line Integral for Gonek's Formula

This module proves the arithmetic prime-power harmonic sum bound needed on the right vertical line
`Re s = 1 + 1 / log (3 * x)` in Gonek's (1993, Theorem 1) uniform explicit formula for
`∑_{0 < γ ≤ T} x^ρ`, using the unconditional Brun–Titchmarsh prime bound in short intervals from
`PaperLib.NumberTheory.Sieve.BrunTitchmarshBound` and the pole estimate for `-ζ'/ζ` near `s = 1`.

## Main results

* `PaperLib.RiemannZeta.LandauGonek.exists_primePower_harmonic_sum_le`: uniform upper bound on
  `∑'_{n ≠ x} Λ(n) * (x / n)^c * min T (1 / |log (x / n)|)` at `c = 1 + 1 / log (3 * x)`.
* `PaperLib.RiemannZeta.LandauGonek.exists_right_line_gonek_integral_sub_le`: evaluation and error
  bound for `(2 * π)⁻¹ * ∫ t in t₀..T', (-logDeriv riemannZeta (c + t * I)) * x^(c + t * I)` minus
  the main term `(T / (2 * π)) * Λ_ℝ(x)`.

## References

* S. M. Gonek, *An explicit formula of Landau and its applications to the theory of the
  zeta-function*, Contemp. Math. **143**, Amer. Math. Soc., Providence, RI, 1993, pp. 395–413.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, 2006.
-/

public section

open Complex Real Filter Set Finset MeasureTheory
open scoped ArithmeticFunction

namespace PaperLib.RiemannZeta.LandauGonek

/-! ### Elementary logarithm, abscissa, and harmonic-sum bounds -/

private lemma thirteen_div_twelve_lt_log_three : (13 : ℝ) / 12 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (1 / 12 : ℝ) ≤ 209 / 192 := by
    have hb := Real.exp_bound (x := (1 / 12 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hb
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12)] at hb
    have hle := (abs_sub_le_iff.mp hb).1
    norm_num at hle ⊢; linarith
  have h2 : Real.exp ((13 : ℝ) / 12) = Real.exp 1 * Real.exp (1 / 12 : ℝ) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

private lemma one_lt_log_three_mul {x : ℝ} (hx : 1 < x) : 1 < Real.log (3 * x) :=
  lt_trans (by norm_num : (1 : ℝ) < 13 / 12)
    (lt_trans thirteen_div_twelve_lt_log_three (Real.log_lt_log (by norm_num) (by linarith)))

private lemma one_lt_log_of_four_lt {x : ℝ} (hx : 4 < x) : 1 < Real.log x := by
  have h4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith)

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact (Real.log_le_log (by norm_num) h).trans_eq (Real.log_exp 1)

private lemma one_div_sixteen_le_log_log_three_mul {x : ℝ} (hx : 1 < x) :
    (1 : ℝ) / 16 ≤ Real.log (Real.log (3 * x)) := by
  have hlog3 : (13 : ℝ) / 12 < Real.log 3 := thirteen_div_twelve_lt_log_three
  have hlog3x : Real.log 3 < Real.log (3 * x) := Real.log_lt_log (by norm_num) (by linarith)
  have hexp16 : Real.exp (1 / 16 : ℝ) ≤ 1091 / 1024 := by
    have hb := Real.exp_bound (x := (1 / 16 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hb
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)] at hb
    have hle := (abs_sub_le_iff.mp hb).1
    norm_num at hle ⊢; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

private lemma log_log_three_mul_nonneg {x : ℝ} (hx : 1 < x) :
    0 ≤ Real.log (Real.log (3 * x)) := by
  linarith [one_div_sixteen_le_log_log_three_mul hx]

private lemma log_three_mul_le_mul {x T : ℝ} (hx : 1 < x) (hT : 1 < T) :
    Real.log (3 * x) ≤ 32 * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by
  have hlog3x_le : Real.log (3 * x) ≤ 2 * Real.log (2 * x * T) := by
    have h1 : 1 < x * T := by nlinarith
    have hsq : 3 * x ≤ (2 * x * T) ^ 2 := by nlinarith
    calc Real.log (3 * x) ≤ Real.log ((2 * x * T) ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log (2 * x * T) := by rw [Real.log_pow]; norm_num
  have hll := one_div_sixteen_le_log_log_three_mul hx
  have hlog2xT : 0 ≤ Real.log (2 * x * T) := Real.log_nonneg (by nlinarith)
  nlinarith

private lemma abs_sub_div_le_abs_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hhi : y ≤ 2 * x) : |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  rcases le_or_gt y x with hle | hgt
  · have h1 : 1 ≤ x / y := (one_le_div hy).mpr hle
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [inv_div] at hlog
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (x - y) / (2 * x) ≤ 1 - y / x := by
      rw [show 1 - y / x = (x - y) / x by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hx (by linarith)
    linarith
  · have h1 : 1 ≤ y / x := (one_le_div hx).mpr hgt.le
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
    rw [inv_div] at hlog
    have hlog_neg : Real.log (x / y) = -Real.log (y / x) := by rw [← Real.log_inv, inv_div]
    rw [abs_of_neg (by linarith), hlog_neg, abs_neg, abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (y - x) / (2 * x) ≤ 1 - x / y := by
      rw [show 1 - x / y = (y - x) / y by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hy hhi
    have hneg_eq : -(x - y) / (2 * x) = (y - x) / (2 * x) := by ring
    linarith

private lemma harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hih := ih hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
        rw [inv_div] at h1
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

private lemma sum_inv_image_le {S : Finset ℕ} {g : ℕ → ℕ} {N : ℕ}
    (hmap : ∀ n ∈ S, g n ∈ Finset.Icc 1 N) (hinj : Set.InjOn g (S : Set ℕ)) :
    ∑ n ∈ S, (1 : ℝ) / ((g n : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
  rw [← Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
    (fun _ _ _ ↦ by positivity)

private lemma pow_sub_pow_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    (b - a) * (k : ℝ) * a ^ (k - 1) ≤ b ^ k - a ^ k := by
  rw [← geom_sum₂_mul b a k]
  have hsum : (k : ℝ) * a ^ (k - 1) ≤ ∑ i ∈ Finset.range k, b ^ i * a ^ (k - 1 - i) := by
    rw [show (k : ℝ) * a ^ (k - 1) = ∑ _i ∈ Finset.range k, a ^ (k - 1) by simp]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show a ^ (k - 1) = a ^ i * a ^ (k - 1 - i) by
      rw [← pow_add, show i + (k - 1 - i) = k - 1 by omega]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab i) (pow_nonneg ha _)
  nlinarith [sub_nonneg.mpr hab]

private lemma rpow_abscissa_le {x : ℝ} (hx : 1 < x) :
    x ^ (1 + 1 / Real.log (3 * x)) ≤ Real.exp 1 * x := by
  have hx_pos : 0 < x := by linarith
  have hlog3x := one_lt_log_three_mul hx
  rw [Real.rpow_add hx_pos, Real.rpow_one]
  have h1 : x ^ (1 / Real.log (3 * x)) ≤ (3 * x) ^ (1 / Real.log (3 * x)) :=
    Real.rpow_le_rpow hx_pos.le (by linarith) (div_pos one_pos (by linarith)).le
  have h2 : (3 * x) ^ (1 / Real.log (3 * x)) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by linarith), mul_one_div_cancel (by linarith)]
  nlinarith

private lemma LSeriesSummable_vonMangoldt_ofReal {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Λ n : ℂ)) s := by
  simpa only [LSeriesSummable, LSeries.term] using ArithmeticFunction.LSeriesSummable_vonMangoldt hs

private lemma LSeries_vonMangoldt_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s := by
  rw [logDeriv_apply, ← neg_div]
  simpa only [LSeries] using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

private lemma summable_vonMangoldt_div_rpow {c : ℝ} (hc : 1 < c) :
    Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c := by
  refine (LSeriesSummable_vonMangoldt_ofReal (s := (c : ℂ)) (by simpa using hc)).norm.congr
    fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.ofReal_re]

private lemma exists_tsum_vonMangoldt_div_rpow_abscissa_le :
    ∃ C > 0, ∀ x : ℝ, 1 < x →
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (1 + 1 / Real.log (3 * x)) ≤ C * Real.log (3 * x) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  refine ⟨1 + |C₀|, by positivity, fun x hx ↦ ?_⟩
  have hlog3x := one_lt_log_three_mul hx
  set η : ℝ := 1 / Real.log (3 * x)
  have hη_pos : 0 < η := div_pos one_pos (by linarith)
  have hη_le : η ≤ 1 := by dsimp only [η]; rw [div_le_one (by linarith)]; exact hlog3x.le
  set c : ℝ := 1 + η
  have hL_eq : LSeries (fun n ↦ (Λ n : ℂ)) (c : ℂ) =
      ((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]; congr 1 with n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, ArithmeticFunction.map_zero]
    · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div]
      congr 1; rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hre : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c = (-logDeriv riemannZeta (c : ℂ)).re := by
    have h := congrArg Complex.re
      (LSeries_vonMangoldt_eq_neg_logDeriv (s := (c : ℂ)) (by dsimp only [c]; simpa using hη_pos))
    rwa [hL_eq, Complex.ofReal_re] at h
  rw [hre, show (c : ℂ) = 1 + (η : ℂ) by dsimp only [c]; push_cast; rfl]
  have hbd := hC₀ η hη_pos hη_le
  have htri : ‖-logDeriv riemannZeta (1 + (η : ℂ))‖ ≤ ‖(η : ℂ)⁻¹‖ + C₀ := by
    have h := norm_add_le (-logDeriv riemannZeta (1 + (η : ℂ)) - (η : ℂ)⁻¹) (η : ℂ)⁻¹
    rw [sub_add_cancel] at h; linarith
  have hnorm_inv : ‖(η : ℂ)⁻¹‖ = Real.log (3 * x) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
    dsimp only [η]; rw [one_div, inv_inv]
  have hre_le : (-logDeriv riemannZeta (1 + (η : ℂ))).re ≤ Real.log (3 * x) + C₀ :=
    (Complex.re_le_norm _).trans (by linarith)
  have hC0_le : C₀ ≤ |C₀| * Real.log (3 * x) := by nlinarith [le_abs_self C₀, abs_nonneg C₀]
  linarith

/-! ### Short-interval prime, mid-range, and higher prime-power bounds -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s₁ ∪ s₂, f a ≤ (∑ a ∈ s₁, f a) + ∑ a ∈ s₂, f a := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  linarith [Finset.sum_nonneg (s := s₁ ∩ s₂) fun a _ ↦ hf a]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    exact (sum_union_le_of_nonneg _ _ f hf).trans (by gcongr)

private lemma card_primes_Ioc_lt {a y : ℝ} (ha : 0 ≤ a) (hy : 1 < y) :
    (((Finset.Ioc ⌊a⌋₊ ⌊a + y⌋₊).filter Nat.Prime).card : ℝ) < 2 * y / Real.log y := by
  have hbt := (PaperLib.NumberTheory.Sieve.ProgressionSieve.chebyshevShortInterval_prime_bound
    ha hy).2.2
  have hle : ⌊a⌋₊ ≤ ⌊a + y⌋₊ := Nat.floor_mono (by linarith)
  have hunion : (Finset.Icc 1 ⌊a + y⌋₊).filter Nat.Prime =
      (Finset.Icc 1 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊a + y⌋₊).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hdisj : Disjoint ((Finset.Icc 1 ⌊a⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊a⌋₊ ⌊a + y⌋₊).filter Nat.Prime) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hcard : (((Finset.Icc 1 ⌊a + y⌋₊).filter Nat.Prime).card : ℝ) =
      (((Finset.Icc 1 ⌊a⌋₊).filter Nat.Prime).card : ℝ) +
      (((Finset.Ioc ⌊a⌋₊ ⌊a + y⌋₊).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast (by rw [hunion, Finset.card_union_of_disjoint hdisj])
  linarith

private lemma min_mul_two_le {T y : ℝ} (hT : 0 ≤ T) : min T (2 * y) ≤ 2 * min T y := by
  rcases le_total T y with h | h
  · rw [min_eq_left h]; exact (min_le_left T (2 * y)).trans (by linarith)
  · rw [min_eq_right h]; exact min_le_right T (2 * y)

private lemma near_term_le {x T : ℝ} (hx : 1 < x) (hT : 1 < T) {n : ℕ}
    (hlo : x / 2 < (n : ℝ)) (hhi : (n : ℝ) < 2 * x) (hne : (n : ℝ) ≠ x) :
    let c : ℝ := 1 + 1 / Real.log (3 * x)
    (Λ n : ℝ) * (x / (n : ℝ)) ^ c * min T (1 / |Real.log (x / (n : ℝ))|) ≤
      8 * (Λ n : ℝ) * min T (x / |x - (n : ℝ)|) := by
  intro c
  have hx_pos : 0 < x := by linarith
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hlog3x := one_lt_log_three_mul hx
  have hc_pos : 0 < c := by
    dsimp only [c]; linarith [div_pos one_pos (by linarith : 0 < Real.log (3 * x))]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]
    have : 1 / Real.log (3 * x) ≤ 1 := by rw [div_le_one (by linarith)]; exact hlog3x.le
    linarith
  have hxn_le : (x / (n : ℝ)) ^ c ≤ 4 := by
    calc (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
            Real.rpow_le_rpow (div_nonneg hx_pos.le hn_pos.le)
              ((div_le_iff₀ hn_pos).mpr (by linarith)) hc_pos.le
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hc_le2
      _ = 4 := by norm_num
  have : 0 < |x - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hinv_le : 1 / |Real.log (x / (n : ℝ))| ≤ 2 * (x / |x - (n : ℝ)|) := by
    calc 1 / |Real.log (x / (n : ℝ))| ≤ 1 / (|x - (n : ℝ)| / (2 * x)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (abs_sub_div_le_abs_log_div hx_pos hn_pos hhi.le)
      _ = 2 * (x / |x - (n : ℝ)|) := by field_simp
  have hmin_le : min T (1 / |Real.log (x / (n : ℝ))|) ≤ 2 * min T (x / |x - (n : ℝ)|) :=
    (min_le_min_left T hinv_le).trans (min_mul_two_le (by linarith))
  have hΛ_nn : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  have hmin_nn : 0 ≤ min T (1 / |Real.log (x / (n : ℝ))|) := le_min (by linarith) (by positivity)
  have h1 : (x / (n : ℝ)) ^ c * min T (1 / |Real.log (x / (n : ℝ))|) ≤
      4 * (2 * min T (x / |x - (n : ℝ)|)) := mul_le_mul hxn_le hmin_le hmin_nn (by norm_num)
  linarith [mul_le_mul_of_nonneg_left h1 hΛ_nn]

private lemma sum_near_mid_bound {x : ℝ} (hx : 4 < x) :
    let L : ℝ := max 2 (Real.log x)
    let S : Finset ℕ := (Finset.Icc 2 ⌊2 * x⌋₊).filter
      fun n : ℕ ↦ 1 < |x - (n : ℝ)| ∧ |x - (n : ℝ)| ≤ L
    ∑ n ∈ S, (1 : ℝ) / |x - (n : ℝ)| ≤
      4 * (16 * (1 + Real.log 2) + 1) * Real.log (Real.log (3 * x)) := by
  intro L S
  have hx_pos : 0 < x := by linarith
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hlogx_gt1 := one_lt_log_of_four_lt hx
  have hL_le : L ≤ 2 * Real.log x := max_le (by linarith) (by linarith)
  have hfloorL_ge1 : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by norm_cast; linarith)
  set S_lo : Finset ℕ := S.filter fun n : ℕ ↦ (n : ℝ) < x
  set S_hi : Finset ℕ := S.filter fun n : ℕ ↦ x ≤ (n : ℝ)
  have hpart : ∑ n ∈ S, (1 : ℝ) / |x - (n : ℝ)| =
      (∑ n ∈ S_lo, (1 : ℝ) / |x - (n : ℝ)|) + ∑ n ∈ S_hi, (1 : ℝ) / |x - (n : ℝ)| := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n : ℕ ↦ (n : ℝ) < x)]
    congr 2; ext n; simp [S_hi]
  rw [hpart]
  have hlo_lt : ∀ n ∈ S_lo, n < ⌊x⌋₊ := fun n hn ↦ by
    obtain ⟨hS, hlt⟩ := Finset.mem_filter.mp hn
    have hgt := (Finset.mem_filter.mp hS).2.1
    rw [abs_of_pos (by linarith)] at hgt
    exact Nat.cast_lt.mp (by linarith [Nat.lt_floor_add_one x] : (n : ℝ) < (⌊x⌋₊ : ℝ))
  have hhi_gt : ∀ n ∈ S_hi, ⌊x⌋₊ + 1 < n := fun n hn ↦ by
    obtain ⟨hS, hge⟩ := Finset.mem_filter.mp hn
    have hgt := (Finset.mem_filter.mp hS).2.1
    rw [abs_of_nonpos (by linarith)] at hgt
    exact Nat.cast_lt.mp
      (by push_cast; linarith [Nat.floor_le hx_pos.le] : ((⌊x⌋₊ + 1 : ℕ) : ℝ) < n)
  have hlo_sum : ∑ n ∈ S_lo, (1 : ℝ) / |x - (n : ℝ)| ≤
      ∑ k ∈ Finset.Icc 1 ⌊L⌋₊, (1 : ℝ) / (k : ℝ) := by
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
      (sum_inv_image_le (g := fun n : ℕ ↦ ⌊x⌋₊ - n) (fun n hn ↦ ?_) fun n₁ hn₁ n₂ hn₂ hEq ↦ by
        have := hlo_lt n₁ hn₁; have := hlo_lt n₂ hn₂; dsimp only at hEq; omega)
    · have hn_lt := hlo_lt n hn; have hlt := (Finset.mem_filter.mp hn).2
      have hpos : (0 : ℝ) < ((⌊x⌋₊ - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊ - n)
      rw [abs_of_pos (by linarith)]
      refine div_le_div_of_nonneg_left zero_le_one hpos ?_
      rw [Nat.cast_sub hn_lt.le]; linarith [Nat.floor_le hx_pos.le]
    · have hn_lt := hlo_lt n hn; have hlt := (Finset.mem_filter.mp hn).2
      have hL := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2
      rw [abs_of_pos (by linarith)] at hL
      refine Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩
      rw [Nat.cast_sub hn_lt.le]; linarith [Nat.floor_le hx_pos.le]
  have hhi_sum : ∑ n ∈ S_hi, (1 : ℝ) / |x - (n : ℝ)| ≤
      ∑ k ∈ Finset.Icc 1 ⌊L⌋₊, (1 : ℝ) / (k : ℝ) := by
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
      (sum_inv_image_le (g := fun n : ℕ ↦ n - (⌊x⌋₊ + 1)) (fun n hn ↦ ?_) fun n₁ hn₁ n₂ hn₂ hEq ↦ by
        have := hhi_gt n₁ hn₁; have := hhi_gt n₂ hn₂; dsimp only at hEq; omega)
    · have hn_gt := hhi_gt n hn; have hge := (Finset.mem_filter.mp hn).2
      have hpos : (0 : ℝ) < ((n - (⌊x⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - (⌊x⌋₊ + 1))
      rw [abs_of_nonpos (by linarith)]
      refine div_le_div_of_nonneg_left zero_le_one hpos ?_
      rw [Nat.cast_sub hn_gt.le]; push_cast; linarith [Nat.lt_floor_add_one x]
    · have hn_gt := hhi_gt n hn; have hge := (Finset.mem_filter.mp hn).2
      have hL := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2
      rw [abs_of_nonpos (by linarith)] at hL
      refine Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩
      rw [Nat.cast_sub hn_gt.le]; push_cast; linarith [Nat.lt_floor_add_one x]
  have hharm := harmonic_sum_le_one_add_log hfloorL_ge1
  have hlog_fl : Real.log (⌊L⌋₊ : ℝ) ≤ Real.log 2 + Real.log (Real.log (3 * x)) := by
    have hfl_pos : (0 : ℝ) < (⌊L⌋₊ : ℝ) := by exact_mod_cast hfloorL_ge1
    calc Real.log (⌊L⌋₊ : ℝ) ≤ Real.log L := Real.log_le_log hfl_pos (Nat.floor_le (by linarith))
      _ ≤ Real.log (2 * Real.log x) := Real.log_le_log (by linarith) hL_le
      _ = Real.log 2 + Real.log (Real.log x) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ Real.log 2 + Real.log (Real.log (3 * x)) := by
          have hle := Real.log_le_log hx_pos (by linarith : x ≤ 3 * x)
          linarith [Real.log_le_log (by linarith) hle]
  have hll := one_div_sixteen_le_log_log_three_mul (by linarith : 1 < x)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h1 : 4 * (1 + Real.log 2) ≤ 64 * (1 + Real.log 2) * Real.log (Real.log (3 * x)) := by
    nlinarith
  linarith

private lemma sum_near_primes_far_bound {x : ℝ} (hx : 4 < x) :
    let L : ℝ := max 2 (Real.log x)
    let S : Finset ℕ := (Finset.Icc 2 ⌊2 * x⌋₊).filter
      fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ L < |x - (n : ℝ)| ∧ n.Prime
    ∑ n ∈ S, x / |x - (n : ℝ)| ≤
      (6 / Real.log 2) * (16 * (1 + Real.log (1 / Real.log 2 + 1)) + 1) *
        x * Real.log (Real.log (3 * x)) := by
  intro L S
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_gt1 := one_lt_log_of_four_lt hx
  set J : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  have hJ_ge1 : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le _)
  have h2J_gt : x < (2 : ℝ) ^ J := by
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ J := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊x⌋₊
    linarith [Nat.lt_floor_add_one x]
  set block : ℕ → Finset ℕ := fun j ↦
    S.filter fun n : ℕ ↦ (2 : ℝ) ^ j < |x - (n : ℝ)| ∧ |x - (n : ℝ)| ≤ (2 : ℝ) ^ (j + 1)
  have hcover : S ⊆ (Finset.Icc 1 J).biUnion block := by
    intro n hn
    obtain ⟨_, hlo, hhi, hfar, _⟩ := Finset.mem_filter.mp hn
    have h2_lt : (2 : ℝ) < |x - (n : ℝ)| := lt_of_le_of_lt (le_max_left _ _) hfar
    have hlt_x : |x - (n : ℝ)| < x := by rw [abs_lt]; constructor <;> linarith
    set u : ℝ := |x - (n : ℝ)|
    have hceil_ge3 : 3 ≤ ⌈u⌉₊ := Nat.cast_lt.mp (lt_of_lt_of_le h2_lt (Nat.le_ceil u))
    set m : ℕ := ⌈u⌉₊ - 1
    set j : ℕ := Nat.log 2 m
    have hj_ge1 : 1 ≤ j := Nat.le_log_of_pow_le one_lt_two (by simpa using (by omega : 2 ≤ m))
    have h2j_lt_u : (2 : ℝ) ^ j < u := by
      have h1 : (2 : ℝ) ^ j ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ u)
      have hm_cast : (m : ℝ) = (⌈u⌉₊ : ℝ) - 1 := by
        dsimp only [m]; rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    have hu_le : u ≤ (2 : ℝ) ^ (j + 1) := by
      have hm_lt := Nat.lt_pow_succ_log_self one_lt_two m
      have hm1 : ⌈u⌉₊ = m + 1 := by dsimp only [m]; omega
      have h2 : (⌈u⌉₊ : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        exact_mod_cast (by rw [hm1]; exact Nat.succ_le_of_lt hm_lt)
      exact (Nat.le_ceil u).trans h2
    have hj_le_J : j ≤ J := by
      by_contra hgt; push Not at hgt
      have hpow : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hgt.le
      linarith
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_ge1, hj_le_J⟩,
      Finset.mem_filter.mpr ⟨hn, h2j_lt_u, hu_le⟩⟩
  have hsum_le : ∑ n ∈ S, x / |x - (n : ℝ)| ≤
      ∑ j ∈ Finset.Icc 1 J, ∑ n ∈ block j, x / |x - (n : ℝ)| :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ by positivity)).trans
      (sum_biUnion_le_of_nonneg _ _ _ (fun _ ↦ by positivity))
  have hblock_le : ∀ j ∈ Finset.Icc 1 J,
      ∑ n ∈ block j, x / |x - (n : ℝ)| ≤ (6 / Real.log 2) * x * ((1 : ℝ) / (j : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj.1
    have h2j_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ j :=
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj.1
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by linarith
    have hterm : ∀ n ∈ block j, x / |x - (n : ℝ)| ≤ x / (2 : ℝ) ^ j := fun n hn ↦
      div_le_div_of_nonneg_left hx_pos.le h2j_pos (Finset.mem_filter.mp hn).2.1.le
    have hcard_le : ((block j).card : ℝ) ≤ 6 * (2 : ℝ) ^ j / ((j : ℝ) * Real.log 2) := by
      set B_right : Finset ℕ := (block j).filter fun n : ℕ ↦ x < (n : ℝ)
      set B_left : Finset ℕ := (block j).filter fun n : ℕ ↦ (n : ℝ) ≤ x
      have hcard_split : (block j).card = B_right.card + B_left.card := by
        rw [← Finset.card_filter_add_card_filter_not (s := block j) (fun n : ℕ ↦ x < (n : ℝ))]
        congr 2; ext n; simp [B_left]
      have hright_sub : B_right ⊆
          (Finset.Ioc ⌊x + (2 : ℝ) ^ j⌋₊
            ⌊(x + (2 : ℝ) ^ j) + (2 : ℝ) ^ j⌋₊).filter Nat.Prime := by
        intro n hn
        obtain ⟨hb, hgt⟩ := Finset.mem_filter.mp hn
        obtain ⟨hS, h1, h2⟩ := Finset.mem_filter.mp hb
        have hp : n.Prime := (Finset.mem_filter.mp hS).2.2.2.2
        rw [abs_of_neg (by linarith)] at h1 h2
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(Nat.floor_lt (by linarith)).mpr (by linarith),
           Nat.le_floor (by rw [pow_succ] at h2; linarith)⟩, hp⟩
      have hright_card : (B_right.card : ℝ) ≤ 2 * (2 : ℝ) ^ j / ((j : ℝ) * Real.log 2) := by
        have hbt := card_primes_Ioc_lt (a := x + (2 : ℝ) ^ j) (y := (2 : ℝ) ^ j)
          (by linarith) (by linarith)
        rw [Real.log_pow] at hbt
        have hsub : (B_right.card : ℝ) ≤
            (((Finset.Ioc ⌊x + (2 : ℝ) ^ j⌋₊
              ⌊(x + (2 : ℝ) ^ j) + (2 : ℝ) ^ j⌋₊).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hright_sub
        linarith
      set aL : ℝ := max 0 (x - (2 : ℝ) ^ (j + 1) - 1 / 2)
      set yL : ℝ := (2 : ℝ) ^ j + 1 / 2
      have hleft_sub : B_left ⊆ (Finset.Ioc ⌊aL⌋₊ ⌊aL + yL⌋₊).filter Nat.Prime := by
        intro n hn
        obtain ⟨hb, hle⟩ := Finset.mem_filter.mp hn
        obtain ⟨hS, h1, h2⟩ := Finset.mem_filter.mp hb
        obtain ⟨hIcc, _, _, _, hp⟩ := Finset.mem_filter.mp hS
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hIcc).1
        rw [abs_of_nonneg (by linarith)] at h1 h2
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp⟩
        · exact (Nat.floor_lt (le_max_left _ _)).mpr
            (max_lt (by exact_mod_cast (by omega : 0 < n)) (by linarith))
        · have haL : x - (2 : ℝ) ^ (j + 1) - 1 / 2 ≤ aL := le_max_right _ _
          rw [pow_succ] at haL
          exact Nat.le_floor (by dsimp only [yL]; linarith)
      have hleft_card : (B_left.card : ℝ) ≤ 4 * (2 : ℝ) ^ j / ((j : ℝ) * Real.log 2) := by
        have hbt := card_primes_Ioc_lt (a := aL) (y := yL)
          (le_max_left _ _) (by dsimp only [yL]; linarith)
        have hsub : (B_left.card : ℝ) ≤
            (((Finset.Ioc ⌊aL⌋₊ ⌊aL + yL⌋₊).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hleft_sub
        have hyL_le : 2 * yL ≤ 4 * (2 : ℝ) ^ j := by dsimp only [yL]; linarith
        have hlog_ge : (j : ℝ) * Real.log 2 ≤ Real.log yL := by
          rw [← Real.log_pow]; exact Real.log_le_log h2j_pos (by dsimp only [yL]; linarith)
        have hfrac : 2 * yL / Real.log yL ≤ 4 * (2 : ℝ) ^ j / ((j : ℝ) * Real.log 2) :=
          div_le_div₀ (by positivity) hyL_le (by positivity) hlog_ge
        linarith
      have hcast : ((block j).card : ℝ) = (B_right.card : ℝ) + (B_left.card : ℝ) := by
        exact_mod_cast hcard_split
      calc ((block j).card : ℝ) = (B_right.card : ℝ) + (B_left.card : ℝ) := hcast
        _ ≤ 2 * (2 : ℝ) ^ j / ((j : ℝ) * Real.log 2) +
              4 * (2 : ℝ) ^ j / ((j : ℝ) * Real.log 2) := add_le_add hright_card hleft_card
        _ = 6 * (2 : ℝ) ^ j / ((j : ℝ) * Real.log 2) := by ring
    calc ∑ n ∈ block j, x / |x - (n : ℝ)|
        ≤ ∑ _n ∈ block j, x / (2 : ℝ) ^ j := Finset.sum_le_sum hterm
      _ = ((block j).card : ℝ) * (x / (2 : ℝ) ^ j) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (6 * (2 : ℝ) ^ j / ((j : ℝ) * Real.log 2)) * (x / (2 : ℝ) ^ j) := by gcongr
      _ = (6 / Real.log 2) * x * ((1 : ℝ) / (j : ℝ)) := by field_simp
  have hJ_le : (J : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log x := by
    have hfl_ne : ⌊x⌋₊ ≠ 0 := by have : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_cast; linarith); omega
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hfl_ne : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊).trans
        (Nat.floor_le hx_pos.le)
    have hlog_le : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_le
    have hnat_le : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos]; exact hlog_le
    have hJ_cast : (J : ℝ) = (Nat.log 2 ⌊x⌋₊ : ℝ) + 1 := by dsimp only [J]; push_cast; rfl
    linarith
  have hlogJ : Real.log (J : ℝ) ≤ Real.log (1 / Real.log 2 + 1) + Real.log (Real.log (3 * x)) := by
    calc Real.log (J : ℝ) ≤ Real.log ((1 / Real.log 2 + 1) * Real.log x) :=
          Real.log_le_log (by exact_mod_cast hJ_ge1) hJ_le
      _ = Real.log (1 / Real.log 2 + 1) + Real.log (Real.log x) :=
          Real.log_mul (by positivity) (by linarith)
      _ ≤ Real.log (1 / Real.log 2 + 1) + Real.log (Real.log (3 * x)) := by
          have hle := Real.log_le_log hx_pos (by linarith : x ≤ 3 * x)
          linarith [Real.log_le_log (by linarith) hle]
  have hll := one_div_sixteen_le_log_log_three_mul (by linarith : 1 < x)
  have hlogc_nn : 0 ≤ Real.log (1 / Real.log 2 + 1) :=
    Real.log_nonneg (by linarith [div_nonneg zero_le_one hlog2_pos.le])
  have h1 : 1 + Real.log (J : ℝ) ≤
      (16 * (1 + Real.log (1 / Real.log 2 + 1)) + 1) * Real.log (Real.log (3 * x)) := by nlinarith
  calc ∑ n ∈ S, x / |x - (n : ℝ)|
      ≤ ∑ j ∈ Finset.Icc 1 J, (6 / Real.log 2) * x * ((1 : ℝ) / (j : ℝ)) :=
        hsum_le.trans (Finset.sum_le_sum hblock_le)
    _ = (6 / Real.log 2) * x * ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (6 / Real.log 2) * x * (1 + Real.log (J : ℝ)) := by
        gcongr; exact harmonic_sum_le_one_add_log hJ_ge1
    _ ≤ (6 / Real.log 2) * (16 * (1 + Real.log (1 / Real.log 2 + 1)) + 1) *
          x * Real.log (Real.log (3 * x)) := by
        have hfac : 0 ≤ (6 / Real.log 2) * x := by positivity
        nlinarith

private lemma sum_pow_recip_dist_le {x : ℝ} (hx : 4 < x) {k : ℕ} (hk : 2 ≤ k) :
    let A : Finset ℕ := (Finset.Icc 2 ⌊2 * x⌋₊).filter fun m : ℕ ↦
      x / 2 < (m : ℝ) ^ k ∧ (m : ℝ) ^ k < 2 * x ∧ 2 < |x - (m : ℝ) ^ k|
    ∑ m ∈ A, x / |x - (m : ℝ) ^ k| ≤ (9 / 2) * x := by
  intro A
  have hx_pos : 0 < x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set r : ℝ := x ^ ((1 : ℝ) / (k : ℝ))
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by linarith) (div_pos one_pos hk_pos)
  have hr_pos : 0 < r := by linarith
  have hr_pow : r ^ k = x := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, one_div_mul_cancel hk_pos.ne',
      Real.rpow_one]
  have hr2_le : r ^ 2 ≤ x := by rw [← hr_pow]; exact pow_le_pow_right₀ hr_gt1.le hk
  have hflr_ge1 : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by norm_cast; linarith)
  set A_near : Finset ℕ := A.filter fun m : ℕ ↦ m = ⌊r⌋₊ ∨ m = ⌊r⌋₊ + 1
  set A_hi : Finset ℕ := A.filter fun m : ℕ ↦ ⌊r⌋₊ + 2 ≤ m
  set A_lo : Finset ℕ := A.filter fun m : ℕ ↦ m + 1 ≤ ⌊r⌋₊
  have hsub : A ⊆ A_near ∪ (A_hi ∪ A_lo) := fun m hm ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, A_near, A_hi, A_lo]
    by_cases h1 : m = ⌊r⌋₊ ∨ m = ⌊r⌋₊ + 1
    · exact Or.inl ⟨hm, h1⟩
    · rcases le_or_gt (⌊r⌋₊ + 2) m with h2 | h2
      · exact Or.inr (Or.inl ⟨hm, h2⟩)
      · exact Or.inr (Or.inr ⟨hm, by omega⟩)
  have hsplit : ∑ m ∈ A, x / |x - (m : ℝ) ^ k| ≤
      (∑ m ∈ A_near, x / |x - (m : ℝ) ^ k|) +
      (∑ m ∈ A_hi, x / |x - (m : ℝ) ^ k|) +
      (∑ m ∈ A_lo, x / |x - (m : ℝ) ^ k|) := by
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ ↦ x / |x - (m : ℝ) ^ k|)
      hsub (fun _ _ _ ↦ by positivity)
    have h1 := sum_union_le_of_nonneg A_near (A_hi ∪ A_lo)
      (fun m : ℕ ↦ x / |x - (m : ℝ) ^ k|) (fun _ ↦ by positivity)
    have h2 := sum_union_le_of_nonneg A_hi A_lo
      (fun m : ℕ ↦ x / |x - (m : ℝ) ^ k|) (fun _ ↦ by positivity)
    linarith
  have hnear_le : ∑ m ∈ A_near, x / |x - (m : ℝ) ^ k| ≤ x := by
    have hcard : A_near.card ≤ 2 := (Finset.card_le_card fun m hm ↦ by
      simpa [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hm).2).trans
      Finset.card_le_two
    calc ∑ m ∈ A_near, x / |x - (m : ℝ) ^ k|
        ≤ ∑ _m ∈ A_near, x / 2 := Finset.sum_le_sum fun m hm ↦
          div_le_div_of_nonneg_left hx_pos.le (by norm_num)
            (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2.2.le
      _ = (A_near.card : ℝ) * (x / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (x / 2) := by gcongr; exact_mod_cast hcard
      _ = x := by ring
  have hhi_le : ∑ m ∈ A_hi, x / |x - (m : ℝ) ^ k| ≤ (3 / 2) * x := by
    have hfl2r_ge1 : 1 ≤ ⌊2 * r⌋₊ := Nat.le_floor (by norm_cast; linarith)
    have hlog2r : Real.log (⌊2 * r⌋₊ : ℝ) ≤ 2 * r := by
      have h1 := Real.log_le_log (by exact_mod_cast hfl2r_ge1 : (0 : ℝ) < ⌊2 * r⌋₊)
        (Nat.floor_le (by positivity))
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * r)]
    calc ∑ m ∈ A_hi, x / |x - (m : ℝ) ^ k|
        ≤ ∑ m ∈ A_hi, (r / (k : ℝ)) * ((1 : ℝ) / ((m - (⌊r⌋₊ + 1) : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hge := (Finset.mem_filter.mp hm).2
          have hm_gt_r : r < (m : ℝ) := by
            have : ((⌊r⌋₊ + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : ⌊r⌋₊ + 1 < m)
            push_cast at this; linarith [Nat.lt_floor_add_one r]
          have hj_pos : (0 : ℝ) < ((m - (⌊r⌋₊ + 1) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < m - (⌊r⌋₊ + 1))
          have hj_le : ((m - (⌊r⌋₊ + 1) : ℕ) : ℝ) ≤ (m : ℝ) - r := by
            rw [Nat.cast_sub (by omega)]; push_cast; linarith [Nat.lt_floor_add_one r]
          have hpow_ge := pow_sub_pow_ge hr_pos.le hm_gt_r.le (by omega : 1 ≤ k)
          have hrk1 : r ^ (k - 1) = x / r := by
            rw [eq_div_iff hr_pos.ne', ← pow_succ, show k - 1 + 1 = k by omega, hr_pow]
          have hdiff_ge : ((m - (⌊r⌋₊ + 1) : ℕ) : ℝ) * (k : ℝ) * (x / r) ≤ |x - (m : ℝ) ^ k| := by
            have hmk_gt : x < (m : ℝ) ^ k := by
              rw [← hr_pow]; exact pow_lt_pow_left₀ hm_gt_r hr_pos.le (by omega)
            rw [abs_of_neg (by linarith), neg_sub, ← hrk1]
            have h2 : ((m - (⌊r⌋₊ + 1) : ℕ) : ℝ) * (k : ℝ) * r ^ (k - 1) ≤
                ((m : ℝ) - r) * (k : ℝ) * r ^ (k - 1) := by gcongr
            linarith
          exact (div_le_div_of_nonneg_left hx_pos.le (by positivity) hdiff_ge).trans_eq
            (by field_simp [hx_pos.ne', hr_pos.ne'])
      _ = (r / (k : ℝ)) * ∑ m ∈ A_hi, (1 : ℝ) / ((m - (⌊r⌋₊ + 1) : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (r / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 ⌊2 * r⌋₊, (1 : ℝ) / (j : ℝ) := by
          gcongr
          refine sum_inv_image_le (fun m hm ↦ ?_)
            (fun m₁ hm₁ m₂ hm₂ hEq ↦ by
              have := (Finset.mem_filter.mp hm₁).2; have := (Finset.mem_filter.mp hm₂).2; omega)
          obtain ⟨hA, hge⟩ := Finset.mem_filter.mp hm
          have hlt2x := (Finset.mem_filter.mp hA).2.2.1
          have hm_lt_2r : (m : ℝ) < 2 * r := by
            by_contra hnot; push Not at hnot
            have hpow := pow_le_pow_left₀ (by positivity) hnot k
            have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
              (pow_one 2).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
            rw [mul_pow, hr_pow] at hpow; nlinarith
          have hsub_le : ((m - (⌊r⌋₊ + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast Nat.sub_le m (⌊r⌋₊ + 1)
          exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (by linarith)⟩
      _ ≤ (r / (k : ℝ)) * (1 + Real.log (⌊2 * r⌋₊ : ℝ)) := by
          gcongr; exact harmonic_sum_le_one_add_log hfl2r_ge1
      _ ≤ (r / 2) * (3 * r) := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hrk : r / (k : ℝ) ≤ r / 2 := div_le_div_of_nonneg_left hr_pos.le (by norm_num) hk2
          have hlog_nn : 0 ≤ Real.log (⌊2 * r⌋₊ : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hfl2r_ge1)
          exact mul_le_mul hrk (by linarith) (by linarith) (by positivity)
      _ ≤ (3 / 2) * x := by nlinarith
  have hlo_le : ∑ m ∈ A_lo, x / |x - (m : ℝ) ^ k| ≤ 2 * x := by
    have hlogr : Real.log (⌊r⌋₊ : ℝ) ≤ r := by
      have h1 := Real.log_le_log (by exact_mod_cast hflr_ge1 : (0 : ℝ) < ⌊r⌋₊)
        (Nat.floor_le hr_pos.le)
      linarith [Real.log_le_sub_one_of_pos hr_pos]
    calc ∑ m ∈ A_lo, x / |x - (m : ℝ) ^ k|
        ≤ ∑ m ∈ A_lo, (2 * r / (k : ℝ)) * ((1 : ℝ) / ((⌊r⌋₊ - m : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          obtain ⟨hA, hle⟩ := Finset.mem_filter.mp hm
          obtain ⟨hIcc, hmk_gt, _, _⟩ := Finset.mem_filter.mp hA
          have hm_pos : (0 : ℝ) < (m : ℝ) := by
            have := (Finset.mem_Icc.mp hIcc).1; exact_mod_cast (by omega : 0 < m)
          have hm_lt_r : (m : ℝ) < r := by
            have : (m : ℝ) + 1 ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast hle
            linarith [Nat.floor_le hr_pos.le]
          have hj_pos : (0 : ℝ) < ((⌊r⌋₊ - m : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < ⌊r⌋₊ - m)
          have hj_le : ((⌊r⌋₊ - m : ℕ) : ℝ) ≤ r - (m : ℝ) := by
            rw [Nat.cast_sub (by omega)]; linarith [Nat.floor_le hr_pos.le]
          have hpow_ge := pow_sub_pow_ge hm_pos.le hm_lt_r.le (by omega : 1 ≤ k)
          have hmk1 : x / (2 * r) ≤ (m : ℝ) ^ (k - 1) := by
            rw [show (m : ℝ) ^ (k - 1) = (m : ℝ) ^ k / (m : ℝ) by
              rw [eq_div_iff hm_pos.ne', ← pow_succ, show k - 1 + 1 = k by omega]]
            exact (by ring : x / (2 * r) = (x / 2) / r).trans_le
              (div_le_div₀ (by positivity) hmk_gt.le hm_pos hm_lt_r.le)
          have hdiff_ge : ((⌊r⌋₊ - m : ℕ) : ℝ) * (k : ℝ) * (x / (2 * r)) ≤ |x - (m : ℝ) ^ k| := by
            have hmk_lt : (m : ℝ) ^ k < x := by
              rw [← hr_pow]; exact pow_lt_pow_left₀ hm_lt_r hm_pos.le (by omega)
            rw [abs_of_pos (by linarith)]
            have h1 := mul_le_mul (by gcongr : ((⌊r⌋₊ - m : ℕ) : ℝ) * (k : ℝ) ≤
              (r - (m : ℝ)) * (k : ℝ)) hmk1 (by positivity) (by positivity)
            linarith
          exact (div_le_div_of_nonneg_left hx_pos.le (by positivity) hdiff_ge).trans_eq
            (by field_simp [hx_pos.ne', hr_pos.ne'])
      _ = (2 * r / (k : ℝ)) * ∑ m ∈ A_lo, (1 : ℝ) / ((⌊r⌋₊ - m : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * r / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 ⌊r⌋₊, (1 : ℝ) / (j : ℝ) := by
          gcongr
          refine sum_inv_image_le
            (fun m hm ↦ by have := (Finset.mem_filter.mp hm).2; rw [Finset.mem_Icc]; omega)
            (fun m₁ hm₁ m₂ hm₂ hEq ↦ by
              have := (Finset.mem_filter.mp hm₁).2; have := (Finset.mem_filter.mp hm₂).2; omega)
      _ ≤ (2 * r / (k : ℝ)) * (1 + Real.log (⌊r⌋₊ : ℝ)) := by
          gcongr; exact harmonic_sum_le_one_add_log hflr_ge1
      _ ≤ r * (2 * r) := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hrk : 2 * r / (k : ℝ) ≤ r := by rw [div_le_iff₀ hk_pos]; nlinarith
          have hlog_nn : 0 ≤ Real.log (⌊r⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hflr_ge1)
          exact mul_le_mul hrk (by linarith) (by linarith) (by positivity)
      _ ≤ 2 * x := by nlinarith
  linarith

private lemma sum_near_higher_primePow_far_bound {x : ℝ} (hx : 4 < x) :
    let L : ℝ := max 2 (Real.log x)
    let S : Finset ℕ := (Finset.Icc 2 ⌊2 * x⌋₊).filter
      fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ L < |x - (n : ℝ)| ∧
        IsPrimePow n ∧ ¬ n.Prime
    ∑ n ∈ S, (Λ n : ℝ) * (x / |x - (n : ℝ)|) ≤
      9 * (16 * (1 + Real.log (2 / Real.log 2)) + 1) *
        x * Real.log x * Real.log (Real.log (3 * x)) := by
  intro L S
  classical
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_gt1 := one_lt_log_of_four_lt hx
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx_pos.ne']
    linarith [Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ x)]
  set K : ℕ := Nat.log 2 ⌊2 * x⌋₊
  have hfl2x_ge8 : 8 ≤ ⌊2 * x⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have hK_ge1 : 1 ≤ K := Nat.le_log_of_pow_le one_lt_two (by omega)
  set S_k : ℕ → Finset ℕ := fun k ↦ S.filter fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ p ^ k = n
  have hcover : S ⊆ (Finset.Icc 2 K).biUnion S_k := by
    intro n hn
    obtain ⟨hIcc, _, _, _, hpp, hnp⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, k, hp_prime, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by omega
      subst hk1; rw [pow_one] at hnp; exact hnp hp_prime
    have hk_le_K : k ≤ K := Nat.le_log_of_pow_le one_lt_two
      ((Nat.pow_le_pow_left hp_prime.two_le k).trans (Finset.mem_Icc.mp hIcc).2)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_ge2, hk_le_K⟩,
      Finset.mem_filter.mpr ⟨hn, p, hp_prime, rfl⟩⟩
  have hsum_le : ∑ n ∈ S, (Λ n : ℝ) * (x / |x - (n : ℝ)|) ≤
      ∑ k ∈ Finset.Icc 2 K, ∑ n ∈ S_k k, (Λ n : ℝ) * (x / |x - (n : ℝ)|) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover
      (fun _ _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))).trans
      (sum_biUnion_le_of_nonneg _ _ _
        (fun _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)))
  have hk_bound : ∀ k ∈ Finset.Icc 2 K,
      ∑ n ∈ S_k k, (Λ n : ℝ) * (x / |x - (n : ℝ)|) ≤
        9 * x * Real.log x * ((1 : ℝ) / (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    set A_k : Finset ℕ := (Finset.Icc 2 ⌊2 * x⌋₊).filter fun m : ℕ ↦
      x / 2 < (m : ℝ) ^ k ∧ (m : ℝ) ^ k < 2 * x ∧ 2 < |x - (m : ℝ) ^ k|
    have hsub_img : S_k k ⊆ A_k.image (fun m : ℕ ↦ m ^ k) := by
      intro n hn
      obtain ⟨hS, p, hp, rfl⟩ := Finset.mem_filter.mp hn
      obtain ⟨hIcc, hlo, hhi, hfar, _, _⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hp.two_le, (Nat.le_self_pow (by omega) p).trans (Finset.mem_Icc.mp hIcc).2⟩,
        by exact_mod_cast hlo, by exact_mod_cast hhi, ?_⟩, rfl⟩
      exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hfar : (2 : ℝ) < |x - ((p ^ k : ℕ) : ℝ)|)
    have hΛ_k : ∀ n ∈ S_k k, (Λ n : ℝ) ≤ 2 * Real.log x / (k : ℝ) := by
      intro n hn
      obtain ⟨hS, p, hp, rfl⟩ := Finset.mem_filter.mp hn
      have hhi : ((p ^ k : ℕ) : ℝ) < 2 * x := (Finset.mem_filter.mp hS).2.2.1
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hkp : (k : ℝ) * Real.log (p : ℝ) ≤ Real.log (2 * x) := by
        rw [← Real.log_pow]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        exact Real.log_le_log (by positivity) (by exact_mod_cast hhi.le)
      rw [le_div_iff₀ hk_pos]; linarith
    have hinj : Set.InjOn (fun m : ℕ ↦ m ^ k) (A_k : Set ℕ) := fun m₁ _ m₂ _ hEq ↦
      Nat.pow_left_injective (by omega : k ≠ 0) hEq
    calc ∑ n ∈ S_k k, (Λ n : ℝ) * (x / |x - (n : ℝ)|)
        ≤ ∑ n ∈ S_k k, (2 * Real.log x / (k : ℝ)) * (x / |x - (n : ℝ)|) :=
          Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (hΛ_k n hn) (by positivity)
      _ = (2 * Real.log x / (k : ℝ)) * ∑ n ∈ S_k k, x / |x - (n : ℝ)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * Real.log x / (k : ℝ)) *
            ∑ n ∈ A_k.image (fun m : ℕ ↦ m ^ k), x / |x - (n : ℝ)| := by
          gcongr
      _ = (2 * Real.log x / (k : ℝ)) * ∑ m ∈ A_k, x / |x - (m : ℝ) ^ k| := by
          rw [Finset.sum_image hinj]
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ by push_cast; rfl
      _ ≤ (2 * Real.log x / (k : ℝ)) * ((9 / 2) * x) := by
          gcongr; exact sum_pow_recip_dist_le hx hk.1
      _ = 9 * x * Real.log x * ((1 : ℝ) / (k : ℝ)) := by ring
  have hK_le : (K : ℝ) ≤ (2 / Real.log 2) * Real.log x := by
    have hpow_le : (2 : ℝ) ^ K ≤ 2 * x :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ K ≤ ⌊2 * x⌋₊).trans
        (Nat.floor_le (by linarith))
    have hlog_le : (K : ℝ) * Real.log 2 ≤ Real.log (2 * x) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_le
    rw [show (2 / Real.log 2) * Real.log x = (2 * Real.log x) / Real.log 2 by ring,
      le_div_iff₀ hlog2_pos]; linarith
  have hsub_Icc : Finset.Icc 2 K ⊆ Finset.Icc 1 K := fun k hk ↦ by
    simp only [Finset.mem_Icc] at hk ⊢; omega
  have hlogK : Real.log (K : ℝ) ≤ Real.log (2 / Real.log 2) + Real.log (Real.log (3 * x)) := by
    calc Real.log (K : ℝ) ≤ Real.log ((2 / Real.log 2) * Real.log x) :=
          Real.log_le_log (by exact_mod_cast hK_ge1) hK_le
      _ = Real.log (2 / Real.log 2) + Real.log (Real.log x) :=
          Real.log_mul (by positivity) (by linarith)
      _ ≤ Real.log (2 / Real.log 2) + Real.log (Real.log (3 * x)) := by
          have hle := Real.log_le_log hx_pos (by linarith : x ≤ 3 * x)
          linarith [Real.log_le_log (by linarith) hle]
  have hll := one_div_sixteen_le_log_log_three_mul (by linarith : 1 < x)
  have hlogc_nn : 0 ≤ Real.log (2 / Real.log 2) :=
    Real.log_nonneg ((one_le_div hlog2_pos).mpr (log_two_le_one.trans one_le_two))
  have h1 : 1 + Real.log (K : ℝ) ≤
      (16 * (1 + Real.log (2 / Real.log 2)) + 1) * Real.log (Real.log (3 * x)) := by nlinarith
  calc ∑ n ∈ S, (Λ n : ℝ) * (x / |x - (n : ℝ)|)
      ≤ ∑ k ∈ Finset.Icc 2 K, 9 * x * Real.log x * ((1 : ℝ) / (k : ℝ)) :=
        hsum_le.trans (Finset.sum_le_sum hk_bound)
    _ = 9 * x * Real.log x * ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (k : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 9 * x * Real.log x * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by gcongr
    _ ≤ 9 * x * Real.log x * (1 + Real.log (K : ℝ)) := by
        gcongr; exact harmonic_sum_le_one_add_log hK_ge1
    _ ≤ 9 * (16 * (1 + Real.log (2 / Real.log 2)) + 1) *
          x * Real.log x * Real.log (Real.log (3 * x)) := by
        have hfac : 0 ≤ 9 * x * Real.log x := by positivity
        nlinarith

/-! ### Main Theorem 1: Prime-power harmonic sum bound -/

/-- Uniform arithmetic bound for the right-vertical-line prime-power sum at abscissa
`c = 1 + 1 / log (3 * x)` in Gonek's (1993) explicit formula. -/
theorem exists_primePower_harmonic_sum_le :
    ∃ C > 0, ∀ x : ℝ, 1 < x → ∀ T : ℝ, 1 < T →
      ∀ d : ℝ, 0 < d → (∀ q : ℕ, IsPrimePow q → (q : ℝ) ≠ x → d ≤ |x - (q : ℝ)|) →
        let c : ℝ := 1 + 1 / Real.log (3 * x)
        ∑' n : ℕ, (if (n : ℝ) = x then (0 : ℝ) else
          (Λ n : ℝ) * (x / (n : ℝ)) ^ c * min T (1 / |Real.log (x / (n : ℝ))|)) ≤
          C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
            Real.log x * min T (x / d)) := by
  obtain ⟨Cζ, hCζ_pos, hCζ⟩ := exists_tsum_vonMangoldt_div_rpow_abscissa_le
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  set C_small : ℝ := 32 * Real.exp 1 * Cζ / Real.log (4 / 3 : ℝ)
  set C_tail : ℝ := 32 * Real.exp 1 * Cζ / Real.log 2
  set C_b1 : ℝ := 48 * (Real.log 7 / Real.log (3 / 2 : ℝ))
  set C_mid : ℝ := 64 * (16 * (1 + Real.log 2) + 1)
  set C_pr : ℝ := 16 * (6 / Real.log 2) * (16 * (1 + Real.log (1 / Real.log 2 + 1)) + 1)
  set C_hp : ℝ := 8 * 9 * (16 * (1 + Real.log (2 / Real.log 2)) + 1)
  set C : ℝ := max C_small (max (C_tail + C_mid + C_pr + C_hp) (max C_b1 48))
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C_small) (le_max_left _ _),
    fun x hx T hT d hd hdist ↦ ?_⟩
  intro c
  have hx_pos : 0 < x := by linarith
  have hlog3x := one_lt_log_three_mul hx
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos one_pos (by linarith : 0 < Real.log (3 * x))]
  have hxc : x ^ c ≤ Real.exp 1 * x := rpow_abscissa_le hx
  have hLsum : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c := summable_vonMangoldt_div_rpow hc_gt1
  have htsum_Λ : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ Cζ * Real.log (3 * x) := hCζ x hx
  have hlog_cmp := log_three_mul_le_mul hx hT
  have hll_nn := log_log_three_mul_nonneg hx
  have hmain_nn : 0 ≤ x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by
    have : 0 ≤ Real.log (2 * x * T) := Real.log_nonneg (by nlinarith)
    positivity
  have hsec_nn : 0 ≤ Real.log x * min T (x / d) :=
    mul_nonneg (Real.log_nonneg hx.le) (le_min (by linarith) (by positivity))
  set f : ℕ → ℝ := fun n ↦ if (n : ℝ) = x then 0 else
    (Λ n : ℝ) * (x / (n : ℝ)) ^ c * min T (1 / |Real.log (x / (n : ℝ))|)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp only [f]; split_ifs
    · exact le_rfl
    · have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have := Real.rpow_nonneg (div_nonneg hx_pos.le (Nat.cast_nonneg n)) c
      have : 0 ≤ min T (1 / |Real.log (x / (n : ℝ))|) := le_min (by linarith) (by positivity)
      positivity
  -- Case 1: `1 < x < 3 / 2`
  rcases lt_or_ge x (3 / 2 : ℝ) with hx_lt | hx_ge
  · have hf_le : ∀ n : ℕ,
        f n ≤ (Real.exp 1 * x / Real.log (4 / 3 : ℝ)) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by
      intro n
      rcases lt_or_ge n 2 with hn2 | hn2
      · have hΛ0 : Λ n = 0 := by
          interval_cases n <;>
            [exact ArithmeticFunction.map_zero; exact ArithmeticFunction.vonMangoldt_apply_one]
        simp [f, hΛ0]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hne : (n : ℝ) ≠ x := by linarith
        have hrat : (4 / 3 : ℝ) ≤ (n : ℝ) / x := (le_div_iff₀ hx_pos).mpr (by linarith)
        have hlog_ge : Real.log (4 / 3 : ℝ) ≤ |Real.log (x / (n : ℝ))| := by
          have hneg : Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) := by
            rw [← Real.log_inv, inv_div]
          rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
          exact Real.log_le_log (by norm_num) hrat
        have hmin : min T (1 / |Real.log (x / (n : ℝ))|) ≤ 1 / Real.log (4 / 3 : ℝ) :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one hlog43_pos hlog_ge)
        dsimp only [f]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), Real.div_rpow hx_pos.le hn_pos.le]
        have : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
        calc (Λ n : ℝ) * (x ^ c / (n : ℝ) ^ c) * min T (1 / |Real.log (x / (n : ℝ))|)
            ≤ (Λ n : ℝ) * ((Real.exp 1 * x) / (n : ℝ) ^ c) * (1 / Real.log (4 / 3 : ℝ)) := by
              gcongr
          _ = (Real.exp 1 * x / Real.log (4 / 3 : ℝ)) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by ring
    have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nn hf_le (hLsum.mul_left _)
    have hC : C_small ≤ C := le_max_left _ _
    have hCs_nn : 0 ≤ C_small := by positivity
    calc ∑' n : ℕ, f n
        ≤ ∑' n : ℕ, (Real.exp 1 * x / Real.log (4 / 3 : ℝ)) * ((Λ n : ℝ) / (n : ℝ) ^ c) :=
          hf_sum.tsum_le_tsum hf_le (hLsum.mul_left _)
      _ = (Real.exp 1 * x / Real.log (4 / 3 : ℝ)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c :=
          tsum_mul_left
      _ ≤ (Real.exp 1 * x / Real.log (4 / 3 : ℝ)) * (Cζ * Real.log (3 * x)) := by gcongr
      _ ≤ (Real.exp 1 * x / Real.log (4 / 3 : ℝ)) *
            (Cζ * (32 * Real.log (2 * x * T) * Real.log (Real.log (3 * x)))) := by gcongr
      _ = C_small * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
          dsimp only [C_small]; ring
      _ ≤ C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
            Real.log x * min T (x / d)) := by
          have h1 := mul_le_mul_of_nonneg_right hC hmain_nn
          have h2 : 0 ≤ C * (Real.log x * min T (x / d)) := mul_nonneg (hCs_nn.trans hC) hsec_nn
          linarith
  -- Case 2: `3 / 2 ≤ x`
  set S_near : Finset ℕ := (Finset.Icc 2 ⌊2 * x⌋₊).filter fun n : ℕ ↦
    x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x
  have hf_out : ∀ n : ℕ, n ∉ S_near →
      f n ≤ (Real.exp 1 * x / Real.log 2) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by
    intro n hn
    rcases lt_or_ge n 2 with hn2 | hn2
    · have hΛ0 : Λ n = 0 := by
        interval_cases n <;>
          [exact ArithmeticFunction.map_zero; exact ArithmeticFunction.vonMangoldt_apply_one]
      simp [f, hΛ0]
    · by_cases heq : (n : ℝ) = x
      · simp only [f, ite_eq_left_iff.mpr (fun h ↦ (h heq).elim)]
        have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnot : ¬ (x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x) := fun ⟨h1, h2⟩ ↦
          hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, Nat.le_floor h2.le⟩, h1, h2⟩)
        have hlog_ge : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
          rcases le_or_gt (n : ℝ) (x / 2) with hle | hgt
          · rw [abs_of_nonneg
              (Real.log_nonneg ((le_div_iff₀ hn_pos).mpr (by linarith) |>.trans' one_le_two))]
            exact Real.log_le_log (by norm_num) ((le_div_iff₀ hn_pos).mpr (by linarith))
          · have hge2 : 2 * x ≤ (n : ℝ) := by by_contra hlt; push Not at hlt; exact hnot ⟨hgt, hlt⟩
            have hneg : Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) := by
              rw [← Real.log_inv, inv_div]
            rw [hneg, abs_neg, abs_of_nonneg
              (Real.log_nonneg ((le_div_iff₀ hx_pos).mpr (by linarith) |>.trans' one_le_two))]
            exact Real.log_le_log (by norm_num) ((le_div_iff₀ hx_pos).mpr (by linarith))
        have hmin : min T (1 / |Real.log (x / (n : ℝ))|) ≤ 1 / Real.log 2 :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one hlog2_pos hlog_ge)
        dsimp only [f]
        rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim), Real.div_rpow hx_pos.le hn_pos.le]
        have : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
        calc (Λ n : ℝ) * (x ^ c / (n : ℝ) ^ c) * min T (1 / |Real.log (x / (n : ℝ))|)
            ≤ (Λ n : ℝ) * ((Real.exp 1 * x) / (n : ℝ) ^ c) * (1 / Real.log 2) := by gcongr
          _ = (Real.exp 1 * x / Real.log 2) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by ring
  have hsplit : ∑' n : ℕ, f n ≤
      (∑ n ∈ S_near, f n) +
      C_tail * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
    have hfin : Summable fun n : ℕ ↦ if n ∈ S_near then f n else 0 :=
      summable_of_ne_finset_zero (s := S_near) fun n hn ↦ by simp [hn]
    have hcomp_le : ∀ n : ℕ, (if n ∈ S_near then 0 else f n) ≤
        (Real.exp 1 * x / Real.log 2) * ((Λ n : ℝ) / (n : ℝ) ^ c) := fun n ↦ by
      by_cases hn : n ∈ S_near
      · simp only [hn, ↓reduceIte]
        have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
      · simp only [hn, ↓reduceIte]; exact hf_out n hn
    have hcomp : Summable fun n : ℕ ↦ if n ∈ S_near then 0 else f n :=
      Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact le_rfl; exact hf_nn n])
        hcomp_le (hLsum.mul_left _)
    have hpart : ∑' n : ℕ, f n =
        (∑ n ∈ S_near, f n) + ∑' n : ℕ, (if n ∈ S_near then 0 else f n) := by
      rw [show ∑ n ∈ S_near, f n = ∑' n : ℕ, if n ∈ S_near then f n else 0 by
            rw [tsum_eq_sum (s := S_near) (fun n hn ↦ by simp [hn])]
            exact Finset.sum_congr rfl fun n hn ↦ by simp [hn],
        ← hfin.tsum_add hcomp]
      exact tsum_congr fun n ↦ by by_cases hn : n ∈ S_near <;> simp [hn]
    rw [hpart]; gcongr
    calc ∑' n : ℕ, (if n ∈ S_near then 0 else f n)
        ≤ ∑' n : ℕ, (Real.exp 1 * x / Real.log 2) * ((Λ n : ℝ) / (n : ℝ) ^ c) :=
          hcomp.tsum_le_tsum hcomp_le (hLsum.mul_left _)
      _ = (Real.exp 1 * x / Real.log 2) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := tsum_mul_left
      _ ≤ (Real.exp 1 * x / Real.log 2) * (Cζ * Real.log (3 * x)) := by gcongr
      _ ≤ (Real.exp 1 * x / Real.log 2) *
            (Cζ * (32 * Real.log (2 * x * T) * Real.log (Real.log (3 * x)))) := by gcongr
      _ = C_tail * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
          dsimp only [C_tail]; ring
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have : 0 ≤ C_mid := by
    have := Real.log_nonneg one_le_two; dsimp only [C_mid]; positivity
  have hC_pr_nn : 0 ≤ C_pr := by
    have : 0 ≤ Real.log (1 / Real.log 2 + 1) :=
      Real.log_nonneg (by linarith [div_nonneg zero_le_one hlog2_pos.le])
    dsimp only [C_pr]; positivity
  have hC_hp_nn : 0 ≤ C_hp := by
    have : 0 ≤ Real.log (2 / Real.log 2) :=
      Real.log_nonneg ((one_le_div hlog2_pos).mpr (log_two_le_one.trans one_le_two))
    dsimp only [C_hp]; positivity
  -- Subcase 2a: `3 / 2 ≤ x ≤ 4`
  rcases le_or_gt x 4 with hx_le4 | hx_gt4
  · have hsub7 : S_near ⊆ Finset.Icc 2 7 := fun n hn ↦ by
      obtain ⟨hIcc, _, hhi⟩ := Finset.mem_filter.mp hn
      rw [Finset.mem_Icc] at hIcc ⊢
      exact ⟨hIcc.1, by have : n < 8 := Nat.cast_lt.mp (by linarith : (n : ℝ) < 8); omega⟩
    have hnear_le : ∑ n ∈ S_near, f n ≤ C_b1 * (Real.log x * min T (x / d)) := by
      have : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
      have hterm : ∀ n ∈ S_near,
          f n ≤ 8 * (Real.log 7 / Real.log (3 / 2 : ℝ)) * (Real.log x * min T (x / d)) := by
        intro n hn
        by_cases heq : (n : ℝ) = x
        · simp only [f, ite_eq_left_iff.mpr (fun h ↦ (h heq).elim)]; positivity
        · by_cases hpp : IsPrimePow n
          · obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
            have hn7 : n ≤ 7 := (Finset.mem_Icc.mp (hsub7 hn)).2
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (hsub7 hn)).1
            have hΛ_le : (Λ n : ℝ) ≤ (Real.log 7 / Real.log (3 / 2 : ℝ)) * Real.log x := by
              have h1 : (Λ n : ℝ) ≤ Real.log 7 := ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn7))
              have h3 : 1 ≤ Real.log x / Real.log (3 / 2 : ℝ) :=
                (one_le_div hlog32_pos).mpr (Real.log_le_log (by norm_num) hx_ge)
              calc (Λ n : ℝ) ≤ Real.log 7 * 1 := by linarith
                _ ≤ Real.log 7 * (Real.log x / Real.log (3 / 2 : ℝ)) := by gcongr
                _ = (Real.log 7 / Real.log (3 / 2 : ℝ)) * Real.log x := by ring
            have hmin_le : min T (x / |x - (n : ℝ)|) ≤ min T (x / d) :=
              min_le_min_left T (div_le_div_of_nonneg_left hx_pos.le hd (hdist n hpp heq))
            have hnt := near_term_le hx hT hlo hhi heq
            dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]
            have : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
            have : 0 ≤ min T (x / |x - (n : ℝ)|) := le_min (by linarith) (by positivity)
            calc (Λ n : ℝ) * (x / (n : ℝ)) ^ c * min T (1 / |Real.log (x / (n : ℝ))|)
                ≤ 8 * (Λ n : ℝ) * min T (x / |x - (n : ℝ)|) := hnt
              _ ≤ 8 * ((Real.log 7 / Real.log (3 / 2 : ℝ)) * Real.log x) * min T (x / d) := by
                  gcongr
              _ = 8 * (Real.log 7 / Real.log (3 / 2 : ℝ)) * (Real.log x * min T (x / d)) := by ring
          · simp only [f, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_mul, ite_self]
            positivity
      calc ∑ n ∈ S_near, f n
          ≤ ∑ _n ∈ S_near, 8 * (Real.log 7 / Real.log (3 / 2 : ℝ)) *
              (Real.log x * min T (x / d)) := Finset.sum_le_sum hterm
        _ = (S_near.card : ℝ) * (8 * (Real.log 7 / Real.log (3 / 2 : ℝ)) *
              (Real.log x * min T (x / d))) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 6 * (8 * (Real.log 7 / Real.log (3 / 2 : ℝ)) * (Real.log x * min T (x / d))) := by
            have hcard : S_near.card ≤ 6 := (Finset.card_le_card hsub7).trans (by decide)
            gcongr; exact_mod_cast hcard
        _ = C_b1 * (Real.log x * min T (x / d)) := by dsimp only [C_b1]; ring
    have hC1 : C_tail ≤ C := le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hC2 : C_b1 ≤ C :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    nlinarith
  -- Subcase 2b: `4 < x`
  have hlogx_le_2xT : Real.log x ≤ Real.log (2 * x * T) := Real.log_le_log hx_pos (by nlinarith)
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx_pos.ne']
    linarith [Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ x)]
  set L : ℝ := max 2 (Real.log x)
  set S_close : Finset ℕ := S_near.filter fun n : ℕ ↦ |x - (n : ℝ)| ≤ 1
  set S_mid : Finset ℕ := S_near.filter fun n : ℕ ↦ 1 < |x - (n : ℝ)| ∧ |x - (n : ℝ)| ≤ L
  set S_pr : Finset ℕ := S_near.filter fun n : ℕ ↦ L < |x - (n : ℝ)| ∧ n.Prime
  set S_hp : Finset ℕ := S_near.filter fun n : ℕ ↦ L < |x - (n : ℝ)| ∧ IsPrimePow n ∧ ¬ n.Prime
  have hnear_sub :
      S_near.filter (fun n : ℕ ↦ IsPrimePow n) ⊆ S_close ∪ (S_mid ∪ (S_pr ∪ S_hp)) := by
    intro n hn; obtain ⟨hS, hpp⟩ := Finset.mem_filter.mp hn
    simp only [Finset.mem_union, Finset.mem_filter, S_close, S_mid, S_pr, S_hp]
    rcases le_or_gt |x - (n : ℝ)| 1 with h1 | h1
    · exact Or.inl ⟨hS, h1⟩
    · rcases le_or_gt |x - (n : ℝ)| L with h2 | h2
      · exact Or.inr (Or.inl ⟨hS, h1, h2⟩)
      · by_cases hp : n.Prime
        · exact Or.inr (Or.inr (Or.inl ⟨hS, h2, hp⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hS, h2, hpp, hp⟩))
  have hnear_eq : ∑ n ∈ S_near, f n = ∑ n ∈ S_near.filter (fun n : ℕ ↦ IsPrimePow n), f n := by
    symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hpp : IsPrimePow n
    · simp [hpp]
    · simp [f, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  have hnear_split : ∑ n ∈ S_near, f n ≤
      (∑ n ∈ S_close, f n) + (∑ n ∈ S_mid, f n) + (∑ n ∈ S_pr, f n) + (∑ n ∈ S_hp, f n) := by
    rw [hnear_eq]
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg hnear_sub (fun n _ _ ↦ hf_nn n)
    have h1 := sum_union_le_of_nonneg S_close (S_mid ∪ (S_pr ∪ S_hp)) f hf_nn
    have h2 := sum_union_le_of_nonneg S_mid (S_pr ∪ S_hp) f hf_nn
    have h3 := sum_union_le_of_nonneg S_pr S_hp f hf_nn
    linarith
  have hΛ_near : ∀ n ∈ S_near, (Λ n : ℝ) ≤ 2 * Real.log x := fun n hn ↦ by
    obtain ⟨hIcc, _, hhi⟩ := Finset.mem_filter.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Icc.mp hIcc).1; exact_mod_cast (by omega : 0 < n)
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log hn_pos hhi.le).trans hlog2x_le)
  have hf_near_le : ∀ n ∈ S_near, (n : ℝ) ≠ x → f n ≤ 8 * ((Λ n : ℝ) * (x / |x - (n : ℝ)|)) := by
    intro n hS hne
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hS
    have hnt := near_term_le hx hT hlo hhi hne
    dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
    have : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    calc (Λ n : ℝ) * (x / (n : ℝ)) ^ c * min T (1 / |Real.log (x / (n : ℝ))|)
        ≤ 8 * (Λ n : ℝ) * min T (x / |x - (n : ℝ)|) := hnt
      _ ≤ 8 * (Λ n : ℝ) * (x / |x - (n : ℝ)|) := by gcongr; exact min_le_right _ _
      _ = 8 * ((Λ n : ℝ) * (x / |x - (n : ℝ)|)) := by ring
  have hclose_le : ∑ n ∈ S_close, f n ≤ 48 * (Real.log x * min T (x / d)) := by
    have hsub3 : S_close ⊆ Finset.Icc (⌊x⌋₊ - 1) (⌊x⌋₊ + 1) := fun n hn ↦ by
      have h1 := (Finset.mem_filter.mp hn).2; rw [abs_le] at h1
      have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
      have hfl_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hfl_ge4 : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_cast; linarith)
      have hlo_cast : ((⌊x⌋₊ - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      have hn_lt : n < ⌊x⌋₊ + 2 :=
        Nat.cast_lt.mp (by push_cast; linarith : (n : ℝ) < ((⌊x⌋₊ + 2 : ℕ) : ℝ))
      exact Finset.mem_Icc.mpr ⟨Nat.cast_le.mp hlo_cast, by omega⟩
    have hcard : S_close.card ≤ 3 := by
      have hfl_ge4 : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_cast; linarith)
      calc S_close.card ≤ (Finset.Icc (⌊x⌋₊ - 1) (⌊x⌋₊ + 1)).card := Finset.card_le_card hsub3
        _ = 3 := by rw [Nat.card_Icc]; omega
    have hterm : ∀ n ∈ S_close, f n ≤ 16 * (Real.log x * min T (x / d)) := by
      intro n hn; have hS := (Finset.mem_filter.mp hn).1
      by_cases heq : (n : ℝ) = x
      · simp only [f, ite_eq_left_iff.mpr (fun h ↦ (h heq).elim)]; positivity
      · by_cases hpp : IsPrimePow n
        · obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hS
          have hnt := near_term_le hx hT hlo hhi heq; have hΛ := hΛ_near n hS
          have hmin : min T (x / |x - (n : ℝ)|) ≤ min T (x / d) :=
            min_le_min_left T (div_le_div_of_nonneg_left hx_pos.le hd (hdist n hpp heq))
          dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]
          have : 0 ≤ min T (x / |x - (n : ℝ)|) := le_min (by linarith) (by positivity)
          have : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
          calc (Λ n : ℝ) * (x / (n : ℝ)) ^ c * min T (1 / |Real.log (x / (n : ℝ))|)
              ≤ 8 * (Λ n : ℝ) * min T (x / |x - (n : ℝ)|) := hnt
            _ ≤ 8 * (2 * Real.log x) * min T (x / d) := by gcongr
            _ = 16 * (Real.log x * min T (x / d)) := by ring
        · simp only [f, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_mul, ite_self]
          positivity
    calc ∑ n ∈ S_close, f n ≤ ∑ _n ∈ S_close, 16 * (Real.log x * min T (x / d)) :=
          Finset.sum_le_sum hterm
      _ = (S_close.card : ℝ) * (16 * (Real.log x * min T (x / d))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (16 * (Real.log x * min T (x / d))) := by gcongr; exact_mod_cast hcard
      _ = 48 * (Real.log x * min T (x / d)) := by ring
  have hmid_le : ∑ n ∈ S_mid, f n ≤
      C_mid * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
    have hsub_mid : S_mid ⊆ (Finset.Icc 2 ⌊2 * x⌋₊).filter
        fun n : ℕ ↦ 1 < |x - (n : ℝ)| ∧ |x - (n : ℝ)| ≤ L := fun n hn ↦ by
      obtain ⟨hS, h1, h2⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, h1, h2⟩
    calc ∑ n ∈ S_mid, f n
        ≤ ∑ n ∈ S_mid, (16 * x * Real.log x) * ((1 : ℝ) / |x - (n : ℝ)|) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨hS, h1, _⟩ := Finset.mem_filter.mp hn
          have hne : (n : ℝ) ≠ x := fun hEq ↦ by rw [hEq, sub_self, abs_zero] at h1; linarith
          calc f n ≤ 8 * ((Λ n : ℝ) * (x / |x - (n : ℝ)|)) := hf_near_le n hS hne
            _ ≤ 8 * ((2 * Real.log x) * (x / |x - (n : ℝ)|)) := by gcongr; exact hΛ_near n hS
            _ = (16 * x * Real.log x) * ((1 : ℝ) / |x - (n : ℝ)|) := by ring
      _ = (16 * x * Real.log x) * ∑ n ∈ S_mid, (1 : ℝ) / |x - (n : ℝ)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (16 * x * Real.log x) * ∑ n ∈ (Finset.Icc 2 ⌊2 * x⌋₊).filter
            (fun n : ℕ ↦ 1 < |x - (n : ℝ)| ∧ |x - (n : ℝ)| ≤ L), (1 : ℝ) / |x - (n : ℝ)| := by
          gcongr
      _ ≤ (16 * x * Real.log x) *
            (4 * (16 * (1 + Real.log 2) + 1) * Real.log (Real.log (3 * x))) := by
          gcongr; exact sum_near_mid_bound hx_gt4
      _ = C_mid * (x * Real.log x * Real.log (Real.log (3 * x))) := by dsimp only [C_mid]; ring
      _ ≤ C_mid * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by gcongr
  have hpr_le : ∑ n ∈ S_pr, f n ≤
      C_pr * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
    have hS_pr_eq : S_pr = (Finset.Icc 2 ⌊2 * x⌋₊).filter
        fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ L < |x - (n : ℝ)| ∧ n.Prime := by
      ext n; simp only [Finset.mem_filter, S_pr, S_near]; tauto
    calc ∑ n ∈ S_pr, f n ≤ ∑ n ∈ S_pr, (16 * Real.log x) * (x / |x - (n : ℝ)|) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨hS, hfar, _⟩ := Finset.mem_filter.mp hn
          have h2lt : (2 : ℝ) < |x - (n : ℝ)| := lt_of_le_of_lt (le_max_left _ _) hfar
          have hne : (n : ℝ) ≠ x := fun hEq ↦ by rw [hEq, sub_self, abs_zero] at h2lt; linarith
          calc f n ≤ 8 * ((Λ n : ℝ) * (x / |x - (n : ℝ)|)) := hf_near_le n hS hne
            _ ≤ 8 * ((2 * Real.log x) * (x / |x - (n : ℝ)|)) := by gcongr; exact hΛ_near n hS
            _ = (16 * Real.log x) * (x / |x - (n : ℝ)|) := by ring
      _ = (16 * Real.log x) * ∑ n ∈ S_pr, x / |x - (n : ℝ)| := (Finset.mul_sum _ _ _).symm
      _ ≤ (16 * Real.log x) *
            ((6 / Real.log 2) * (16 * (1 + Real.log (1 / Real.log 2 + 1)) + 1) *
              x * Real.log (Real.log (3 * x))) := by
          gcongr; rw [hS_pr_eq]; exact sum_near_primes_far_bound hx_gt4
      _ = C_pr * (x * Real.log x * Real.log (Real.log (3 * x))) := by dsimp only [C_pr]; ring
      _ ≤ C_pr * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by gcongr
  have hhp_le : ∑ n ∈ S_hp, f n ≤
      C_hp * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
    have hS_hp_eq : S_hp = (Finset.Icc 2 ⌊2 * x⌋₊).filter
        fun n : ℕ ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ L < |x - (n : ℝ)| ∧
          IsPrimePow n ∧ ¬ n.Prime := by
      ext n; simp only [Finset.mem_filter, S_hp, S_near]; tauto
    calc ∑ n ∈ S_hp, f n ≤ ∑ n ∈ S_hp, 8 * ((Λ n : ℝ) * (x / |x - (n : ℝ)|)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨hS, hfar, _, _⟩ := Finset.mem_filter.mp hn
          have h2lt : (2 : ℝ) < |x - (n : ℝ)| := lt_of_le_of_lt (le_max_left _ _) hfar
          exact hf_near_le n hS fun hEq ↦ by rw [hEq, sub_self, abs_zero] at h2lt; linarith
      _ = 8 * ∑ n ∈ S_hp, (Λ n : ℝ) * (x / |x - (n : ℝ)|) := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * (9 * (16 * (1 + Real.log (2 / Real.log 2)) + 1) *
            x * Real.log x * Real.log (Real.log (3 * x))) := by
          gcongr; rw [hS_hp_eq]; exact sum_near_higher_primePow_far_bound hx_gt4
      _ = C_hp * (x * Real.log x * Real.log (Real.log (3 * x))) := by dsimp only [C_hp]; ring
      _ ≤ C_hp * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by gcongr
  have hC1 : C_tail + C_mid + C_pr + C_hp ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2 : (48 : ℝ) ≤ C :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  nlinarith

/-! ### Main Theorem 2: Right-vertical-line integral evaluation -/

private lemma term_mul_cpow_eq {x c t : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term (fun k ↦ (Λ k : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) n *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) =
      (((Λ n : ℝ) * (x / (n : ℝ)) ^ c : ℝ) : ℂ) *
        Complex.exp (((Real.log (x / (n : ℝ)) : ℂ) * Complex.I) * (t : ℂ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  simp only [LSeries.term, hn, ↓reduceIte]
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
    Complex.cpow_def_of_ne_zero hx_ne, Complex.cpow_def_of_ne_zero hn_ne,
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hn_pos.le,
    div_mul_eq_mul_div, mul_div_assoc, ← Complex.exp_sub, Complex.ofReal_mul, mul_assoc]
  congr 1
  rw [Real.rpow_def_of_pos (div_pos hx hn_pos), Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; rw [Real.log_div hx.ne' hn_pos.ne']; push_cast; ring

private lemma norm_term_mul_cpow {x c t : ℝ} (hx : 0 < x) (n : ℕ) :
    ‖LSeries.term (fun k ↦ (Λ k : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) n *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖ =
      x ^ c * ((Λ n : ℝ) / (n : ℝ) ^ c) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term, ArithmeticFunction.map_zero]
  · rw [term_mul_cpow_eq hx hn, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcexp : ‖Complex.exp (((Real.log (x / (n : ℝ)) : ℂ) * Complex.I) * (t : ℂ))‖ = 1 := by
      have heq : ((Real.log (x / (n : ℝ)) : ℂ) * Complex.I) * (t : ℂ) =
          ((Real.log (x / (n : ℝ)) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hcexp, mul_one,
      abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (div_nonneg hx.le hn_pos.le) _)),
      Real.div_rpow hx.le hn_pos.le]
    ring

private lemma norm_inv_two_pi_mul_integral_cexp_le {a t₀ T T' : ℝ} (ha : a ≠ 0)
    (ht₀ : 2 ≤ t₀) (ht₀_hi : t₀ ≤ 3) (hT : 20 ≤ T) (hT'lo : T ≤ T') (hT'hi : T' ≤ T + 1) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in t₀..T', Complex.exp (((a : ℂ) * Complex.I) * (t : ℂ))‖ ≤ min T (1 / |a|) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlen_nn : 0 ≤ T' - t₀ := by linarith
  have hnorm_cexp : ∀ t : ℝ, ‖Complex.exp (((a : ℂ) * Complex.I) * (t : ℂ))‖ = 1 := fun t ↦ by
    have heq : ((a : ℂ) * Complex.I) * (t : ℂ) = ((a * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos]
  refine le_min ?_ ?_
  · have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := T')
      fun t _ ↦ (hnorm_cexp t).le
    rw [one_mul, abs_of_nonneg hlen_nn] at hint_le
    have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hinv_le1 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi_ge1
    have hlen_le : T' - t₀ ≤ T := by linarith
    calc (2 * Real.pi)⁻¹ * ‖∫ t in t₀..T', Complex.exp (((a : ℂ) * Complex.I) * (t : ℂ))‖
        ≤ (2 * Real.pi)⁻¹ * (T' - t₀) := by gcongr
      _ ≤ 1 * T := mul_le_mul hinv_le1 hlen_le hlen_nn zero_le_one
      _ = T := one_mul T
  · set α : ℂ := (a : ℂ) * Complex.I
    have hα_ne : α ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) Complex.I_ne_zero
    have hderiv : ∀ t ∈ Set.uIcc t₀ T',
        HasDerivAt (fun u : ℝ ↦ α⁻¹ * Complex.exp (α * (u : ℂ)))
          (Complex.exp (α * (t : ℂ))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ ↦ α * (u : ℂ)) α t := by simpa using h1.const_mul α
      have h4 := (h2.cexp).const_mul α⁻¹
      convert h4 using 1; field_simp [hα_ne]
    have hcont : Continuous fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t₀ T'),
      ← mul_sub, norm_mul, norm_inv]
    have hnorm_α : ‖α‖ = |a| := by
      dsimp only [α]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [hnorm_α]
    have hsub_le : ‖Complex.exp (α * (T' : ℂ)) - Complex.exp (α * (t₀ : ℂ))‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [hnorm_cexp T', hnorm_cexp t₀]; norm_num)
    have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    calc (2 * Real.pi)⁻¹ * (|a|⁻¹ *
            ‖Complex.exp (α * (T' : ℂ)) - Complex.exp (α * (t₀ : ℂ))‖)
        ≤ (2 * Real.pi)⁻¹ * (|a|⁻¹ * 2) := by gcongr
      _ = Real.pi⁻¹ * (1 / |a|) := by field_simp
      _ ≤ 1 * (1 / |a|) := by gcongr; exact inv_le_one_of_one_le₀ hpi_ge1
      _ = 1 / |a| := one_mul _

/-- Right-vertical-line evaluation and error bound for `-logDeriv riemannZeta s * x^s` on
`Re s = 1 + 1 / log (3 * x)` over `t ∈ [t₀, T']` with `2 ≤ t₀ ≤ 3` and `20 ≤ T ≤ T' ≤ T + 1`. -/
theorem exists_right_line_gonek_integral_sub_le :
    ∃ C > 0, ∀ x : ℝ, 1 < x → ∀ t₀ T T' : ℝ, 2 ≤ t₀ → t₀ ≤ 3 → 20 ≤ T → T ≤ T' → T' ≤ T + 1 →
      ∀ d : ℝ, 0 < d → (∀ q : ℕ, IsPrimePow q → (q : ℝ) ≠ x → d ≤ |x - (q : ℝ)|) →
        let c : ℝ := 1 + 1 / Real.log (3 * x)
        let mainTerm : ℝ :=
          if (⌊x⌋₊ : ℝ) = x then (T / (2 * Real.pi)) * (Λ ⌊x⌋₊ : ℝ) else 0
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ t in t₀..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) - (mainTerm : ℂ)‖ ≤
          C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
            Real.log x * min T (x / d)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_primePower_harmonic_sum_le
  refine ⟨C₁ + 48, by linarith, fun x hx t₀ T T' ht₀_lo ht₀_hi hT hT'lo hT'hi d hd hdist ↦ ?_⟩
  intro c mainTerm
  have hx_pos : 0 < x := by linarith
  have hT1 : 1 < T := by linarith
  have ht₀_le_T' : t₀ ≤ T' := by linarith
  have hlog3x := one_lt_log_three_mul hx
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos one_pos (by linarith : 0 < Real.log (3 * x))]
  have hLsum : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c := summable_vonMangoldt_div_rpow hc_gt1
  set g : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term (fun k ↦ (Λ k : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) n *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
  have hint_eq : (∫ t in t₀..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)) *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) =
      ∑' n : ℕ, ∫ t in t₀..T', g n t := by
    have hpt : ∀ t : ℝ, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) = ∑' n : ℕ, g n t := fun t ↦ by
      rw [← LSeries_vonMangoldt_eq_neg_logDeriv (by simp [hc_gt1]), LSeries, ← tsum_mul_right]
    simp_rw [hpt, intervalIntegral.integral_of_le ht₀_le_T']
    set μ : Measure ℝ := volume.restrict (Set.Ioc t₀ T')
    refine MeasureTheory.integral_tsum (fun n ↦ ?_) ?_
    · rcases eq_or_ne n 0 with rfl | hn
      · have h0 : g 0 = 0 := by ext t; simp [g, LSeries.term]
        rw [h0]; exact aestronglyMeasurable_zero
      · have heq : g n = fun t : ℝ ↦ (((Λ n : ℝ) * (x / (n : ℝ)) ^ c : ℝ) : ℂ) *
            Complex.exp (((Real.log (x / (n : ℝ)) : ℂ) * Complex.I) * (t : ℂ)) := by
          ext t; exact term_mul_cpow_eq hx_pos hn
        rw [heq]
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · have : 0 ≤ x ^ c := Real.rpow_nonneg hx_pos.le c
      have hlint : ∀ n : ℕ, ∫⁻ t, ‖g n t‖ₑ ∂μ =
          ENNReal.ofReal ((T' - t₀) * x ^ c * ((Λ n : ℝ) / (n : ℝ) ^ c)) := fun n ↦ by
        simp_rw [← ofReal_norm, show ∀ t : ℝ, ‖g n t‖ = x ^ c * ((Λ n : ℝ) / (n : ℝ) ^ c) from
          fun _t ↦ norm_term_mul_cpow hx_pos n]
        have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      simp_rw [hlint]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
            have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
            have : 0 ≤ T' - t₀ := by linarith
            positivity)
          (by simpa only [mul_assoc] using hLsum.mul_left ((T' - t₀) * x ^ c))]
      exact ENNReal.ofReal_ne_top
  rw [hint_eq, ← tsum_mul_left]
  set h_term : ℕ → ℂ := fun n ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in t₀..T', g n t
  set m_term : ℕ → ℂ := fun n ↦ if (n : ℝ) = x then (mainTerm : ℂ) else 0
  have hm_sum : Summable m_term := summable_of_ne_finset_zero (s := {⌊x⌋₊}) fun n hn ↦ by
    simp only [Finset.mem_singleton] at hn
    exact ite_eq_right_iff.mpr fun hEq ↦ (hn (by rw [← hEq, Nat.floor_natCast])).elim
  have hm_tsum : ∑' n : ℕ, m_term n = (mainTerm : ℂ) := by
    rw [tsum_eq_single ⌊x⌋₊ fun n hn ↦
      ite_eq_right_iff.mpr fun hEq ↦ (hn (by rw [← hEq, Nat.floor_natCast])).elim]
    dsimp only [m_term, mainTerm]; split_ifs <;> rfl
  have hnorm_ne : ∀ n : ℕ, (n : ℝ) ≠ x →
      ‖h_term n‖ ≤ (Λ n : ℝ) * (x / (n : ℝ)) ^ c * min T (1 / |Real.log (x / (n : ℝ))|) := by
    intro n hne
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [h_term, g, LSeries.term, ArithmeticFunction.map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have ha_ne : Real.log (x / (n : ℝ)) ≠ 0 := fun h0 ↦
        hne ((div_eq_one_iff_eq hn_pos.ne').mp ((Real.log_eq_zero.mp h0).resolve_left
          (div_pos hx_pos hn_pos).ne' |>.resolve_right (by linarith [div_pos hx_pos hn_pos]))).symm
      have hint_g : ∫ t in t₀..T', g n t =
          (((Λ n : ℝ) * (x / (n : ℝ)) ^ c : ℝ) : ℂ) *
            ∫ t in t₀..T', Complex.exp (((Real.log (x / (n : ℝ)) : ℂ) * Complex.I) * (t : ℂ)) := by
        simp_rw [g, term_mul_cpow_eq hx_pos hn0, intervalIntegral.integral_const_mul]
      dsimp only [h_term]
      rw [hint_g, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_assoc,
        norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (div_nonneg hx_pos.le hn_pos.le) _))]
      exact mul_le_mul_of_nonneg_left
        (norm_inv_two_pi_mul_integral_cexp_le ha_ne ht₀_lo ht₀_hi hT hT'lo hT'hi)
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (div_nonneg hx_pos.le hn_pos.le) _))
  have hnorm_all : ∀ n : ℕ, ‖h_term n - m_term n‖ ≤
      (if (n : ℝ) = x then (3 : ℝ) * Real.log x else 0) +
      (if (n : ℝ) = x then (0 : ℝ) else
        (Λ n : ℝ) * (x / (n : ℝ)) ^ c * min T (1 / |Real.log (x / (n : ℝ))|)) := by
    intro n
    by_cases hEq : (n : ℝ) = x
    · simp only [ite_eq_left_iff.mpr (fun h ↦ (h hEq).elim), add_zero]
      have hn_eq_fl : n = ⌊x⌋₊ := by rw [← hEq, Nat.floor_natCast]
      have hfl_eq : (⌊x⌋₊ : ℝ) = x := by rw [← hn_eq_fl, hEq]
      have hn0 : n ≠ 0 := fun h0 ↦ by subst h0; norm_num at hEq; linarith
      have hg_const : ∀ t : ℝ, g n t = (Λ n : ℂ) := fun t ↦ by
        dsimp only [g]
        rw [term_mul_cpow_eq hx_pos hn0, hEq, div_self hx_pos.ne', Real.one_rpow,
          mul_one, Real.log_one, Complex.ofReal_zero, zero_mul, zero_mul, Complex.exp_zero, mul_one]
      have hint_const : ∫ t in t₀..T', g n t = ((T' - t₀ : ℝ) : ℂ) * (Λ n : ℂ) := by
        simp_rw [hg_const]; rw [intervalIntegral.integral_const, Complex.real_smul]
      dsimp only [h_term, m_term, mainTerm]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hEq).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hfl_eq).elim), ← hn_eq_fl, hint_const]
      have hdiff : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((T' - t₀ : ℝ) : ℂ) * (Λ n : ℂ)) -
          (((T / (2 * Real.pi)) * (Λ n : ℝ) : ℝ) : ℂ) =
          ((((T' - t₀ - T) / (2 * Real.pi)) * (Λ n : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have habs : |T' - t₀ - T| ≤ 3 := by rw [abs_le]; constructor <;> linarith
      have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hΛ_le : (Λ n : ℝ) ≤ Real.log x := by
        rw [← hEq]; exact ArithmeticFunction.vonMangoldt_le_log
      calc |T' - t₀ - T| / (2 * Real.pi) * (Λ n : ℝ)
          ≤ 3 / 1 * Real.log x := mul_le_mul (div_le_div₀ (by norm_num) habs zero_lt_one h2pi_ge1)
            hΛ_le ArithmeticFunction.vonMangoldt_nonneg (by norm_num)
        _ = 3 * Real.log x := by ring
    · simp only [ite_eq_right_iff.mpr (fun h ↦ (hEq h).elim), zero_add]
      dsimp only [m_term]; rw [ite_eq_right_iff.mpr (fun h ↦ (hEq h).elim), sub_zero]
      exact hnorm_ne n hEq
  have hsum_h : Summable fun n : ℕ ↦ ‖h_term n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hLsum.mul_left ((2 * Real.pi)⁻¹ * (T' - t₀) * x ^ c))
    dsimp only [h_term]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hint_le : ‖∫ t in t₀..T', g n t‖ ≤ x ^ c * ((Λ n : ℝ) / (n : ℝ) ^ c) * (T' - t₀) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := T') (f := g n)
        (C := x ^ c * ((Λ n : ℝ) / (n : ℝ) ^ c)) fun t _ ↦
          (norm_term_mul_cpow (c := c) (t := t) hx_pos n).le
      rwa [abs_of_nonneg (by linarith : 0 ≤ T' - t₀)] at h
    calc (2 * Real.pi)⁻¹ * ‖∫ t in t₀..T', g n t‖
        ≤ (2 * Real.pi)⁻¹ * (x ^ c * ((Λ n : ℝ) / (n : ℝ) ^ c) * (T' - t₀)) := by gcongr
      _ = (2 * Real.pi)⁻¹ * (T' - t₀) * x ^ c * ((Λ n : ℝ) / (n : ℝ) ^ c) := by ring
  have hsum_diff : Summable fun n : ℕ ↦ ‖h_term n - m_term n‖ :=
    (hsum_h.add hm_sum.norm).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sub_le _ _)
  have hsum_main_err : Summable fun n : ℕ ↦ if (n : ℝ) = x then (3 : ℝ) * Real.log x else 0 :=
    summable_of_ne_finset_zero (s := {⌊x⌋₊}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn
      exact ite_eq_right_iff.mpr fun hEq ↦ (hn (by rw [← hEq, Nat.floor_natCast])).elim
  have hsum_harm : Summable fun n : ℕ ↦ if (n : ℝ) = x then (0 : ℝ) else
      (Λ n : ℝ) * (x / (n : ℝ)) ^ c * min T (1 / |Real.log (x / (n : ℝ))|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by
      split_ifs
      · exact le_rfl
      · have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
        have := Real.rpow_nonneg (div_nonneg hx_pos.le (Nat.cast_nonneg n)) c
        have : 0 ≤ min T (1 / |Real.log (x / (n : ℝ))|) := le_min (by linarith) (by positivity)
        positivity)
      (fun n ↦ ?_) (hLsum.mul_left (x ^ c * T))
    split_ifs
    · have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [ArithmeticFunction.map_zero]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [Real.div_rpow hx_pos.le hn_pos.le]
        have : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
        calc (Λ n : ℝ) * (x ^ c / (n : ℝ) ^ c) * min T (1 / |Real.log (x / (n : ℝ))|)
            ≤ (Λ n : ℝ) * (x ^ c / (n : ℝ) ^ c) * T := by gcongr; exact min_le_left _ _
          _ = x ^ c * T * ((Λ n : ℝ) / (n : ℝ) ^ c) := by ring
  rw [show (∑' n : ℕ, h_term n) - (mainTerm : ℂ) = ∑' n : ℕ, (h_term n - m_term n) by
    rw [← hm_tsum, ← (Summable.of_norm hsum_h).tsum_sub hm_sum]]
  have htri : ‖∑' n : ℕ, (h_term n - m_term n)‖ ≤
      (∑' n : ℕ, if (n : ℝ) = x then (3 : ℝ) * Real.log x else 0) +
      ∑' n : ℕ, (if (n : ℝ) = x then (0 : ℝ) else
        (Λ n : ℝ) * (x / (n : ℝ)) ^ c * min T (1 / |Real.log (x / (n : ℝ))|)) :=
    (norm_tsum_le_tsum_norm hsum_diff).trans
      ((hsum_diff.tsum_le_tsum hnorm_all (hsum_main_err.add hsum_harm)).trans_eq
        (hsum_main_err.tsum_add hsum_harm))
  have hmain_err_le : (∑' n : ℕ, if (n : ℝ) = x then (3 : ℝ) * Real.log x else 0) ≤
      48 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
        Real.log x * min T (x / d)) := by
    have hts : (∑' n : ℕ, if (n : ℝ) = x then (3 : ℝ) * Real.log x else 0) ≤ 3 * Real.log x := by
      rw [tsum_eq_single ⌊x⌋₊ fun n hn ↦ ite_eq_right_iff.mpr fun hEq ↦
        (hn (by rw [← hEq, Nat.floor_natCast])).elim]
      split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) (Real.log_nonneg hx.le)]
    have hlogx_le : Real.log x ≤ Real.log (2 * x * T) := Real.log_le_log hx_pos (by nlinarith)
    have hll := one_div_sixteen_le_log_log_three_mul hx
    have hsec_nn : 0 ≤ Real.log x * min T (x / d) :=
      mul_nonneg (Real.log_nonneg hx.le) (le_min (by linarith) (by positivity))
    have hlog2xT_nn : 0 ≤ Real.log (2 * x * T) := Real.log_nonneg (by nlinarith)
    have h1 : Real.log x ≤ x * Real.log (2 * x * T) :=
      (by linarith : Real.log x ≤ 1 * Real.log (2 * x * T)).trans (by gcongr)
    have hxt : 0 ≤ x * Real.log (2 * x * T) := mul_nonneg hx_pos.le hlog2xT_nn
    nlinarith
  have hharm_le := hC₁ x hx T hT1 d hd hdist
  dsimp only [c] at hharm_le htri ⊢
  linarith

end PaperLib.RiemannZeta.LandauGonek
