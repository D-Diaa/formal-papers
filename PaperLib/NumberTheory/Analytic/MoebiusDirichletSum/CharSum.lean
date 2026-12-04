module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.NumberTheory.Analytic.MoebiusDirichletSum.Reciprocal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Truncated Perron Inversion and Siegel–Walfisz Bounds for Character-Twisted Möbius Sums

This module proves a truncated Perron inversion error bound for bounded arithmetic functions and
deduces the Siegel–Walfisz theorem for the Möbius function twisted by Dirichlet characters:

- `ArithmeticFunction.exists_perron_bounded_error`: for any arithmetic function `f : ℕ → ℂ`
  satisfying `‖f n‖ ≤ 1`, the truncated Perron integral at `y = N + 1 / 2`, `c = 1 + 1 / log y`,
  and `T ≥ 2` differs from `∑ n ∈ Finset.Icc 1 N, f n` by at most `C_p * y * (log y)² / T`.
- `ArithmeticFunction.exists_norm_sum_moebius_mul_char_le`: for every `A, B > 0`, there exists
  `C > 0` such that for all `x ≥ 2`, `1 ≤ q ≤ (log x) ^ A`, and all Dirichlet characters `χ`
  modulo `q`, `‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n‖ ≤ C * x * (log x) ^ (-B)`.

## Main declarations

- `ArithmeticFunction.exists_perron_bounded_error`
- `ArithmeticFunction.exists_norm_sum_moebius_mul_char_le`
-/

@[expose] public section

open Complex Finset MeasureTheory Real
open scoped ArithmeticFunction.Moebius LSeries.notation

namespace ArithmeticFunction

private lemma abs_log_div_ge_of_near {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (ht_hi : t < 2 * y) :
    |t - y| / (2 * y) ≤ |Real.log (y / t)| := by
  by_cases hty : t ≤ y
  · have h1 : 1 - t / y ≤ Real.log (y / t) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hy ht)
      rwa [inv_div] at this
    have hnn : 0 ≤ Real.log (y / t) := Real.log_nonneg ((one_le_div ht).mpr hty)
    rw [abs_of_nonneg hnn, abs_of_nonpos (sub_nonpos.mpr hty), neg_sub]
    have h2 : (y - t) / (2 * y) ≤ (y - t) / y :=
      div_le_div_of_nonneg_left (by linarith) hy (by linarith)
    have h3 : (y - t) / y = 1 - t / y := by field_simp
    linarith
  · push Not at hty
    have h1 : 1 - y / t ≤ Real.log (t / y) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos ht hy)
      rwa [inv_div] at this
    have hlog_neg : Real.log (y / t) = -Real.log (t / y) := by
      rw [Real.log_div hy.ne' ht.ne', Real.log_div ht.ne' hy.ne']; ring
    have hpos : 0 ≤ Real.log (t / y) := Real.log_nonneg ((one_le_div hy).mpr hty.le)
    rw [hlog_neg, abs_neg, abs_of_nonneg hpos, abs_of_pos (sub_pos.mpr hty)]
    have h2 : (t - y) / (2 * y) ≤ (t - y) / t :=
      div_le_div_of_nonneg_left (by linarith) ht ht_hi.le
    have h3 : (t - y) / t = 1 - y / t := by field_simp
    linarith

private lemma sum_near_inv_sub_half_le (N : ℕ) :
    ∑ n ∈ Icc 1 (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤
      4 * (1 + Real.log ((N : ℝ) + 1)) := by
  have hdisj : Disjoint (Icc 1 N) (Icc (N + 1) (2 * N + 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
  have hunion : Icc 1 (2 * N + 1) = Icc 1 N ∪ Icc (N + 1) (2 * N + 1) := by
    ext n; simp only [mem_Icc, mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]
  have hleft : ∑ n ∈ Icc 1 N, |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤ 2 * (harmonic N : ℝ) := by
    calc
      ∑ n ∈ Icc 1 N, |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹
        ≤ ∑ n ∈ Icc 1 N, (2 : ℝ) * ((N + 1 - n : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnN := (mem_Icc.mp hn).2
          have hcast : ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + 1 - (n : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          have hnle : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
          rw [abs_of_neg (by linarith), neg_sub, hcast,
            show (2 : ℝ) * ((N : ℝ) + 1 - n)⁻¹ = (((N : ℝ) + 1 - n) / 2)⁻¹ by field_simp]
          exact inv_anti₀ (by linarith) (by linarith)
      _ = 2 * ∑ n ∈ Icc 1 N, ((N + 1 - n : ℕ) : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Icc 1 N, (k : ℝ)⁻¹ := by
          congr 1
          refine Finset.sum_nbij (fun n ↦ N + 1 - n)
            (fun n hn ↦ by simp only [mem_Icc] at hn ⊢; omega)
            (fun n₁ hn₁ n₂ hn₂ heq ↦ by
              simp only [mem_coe, mem_Icc] at hn₁ hn₂; dsimp only at heq; omega)
            (fun k hk ↦ by
              simp only [mem_coe, mem_Icc] at hk
              exact ⟨N + 1 - k, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩),
                by dsimp only; omega⟩)
            (fun _ _ ↦ rfl)
      _ = 2 * (harmonic N : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  have hright : ∑ n ∈ Icc (N + 1) (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤
      2 * (harmonic (N + 1) : ℝ) := by
    calc
      ∑ n ∈ Icc (N + 1) (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹
        ≤ ∑ n ∈ Icc (N + 1) (2 * N + 1), (2 : ℝ) * ((n - N : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 := (mem_Icc.mp hn).1
          have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := Nat.cast_sub (by omega)
          have hnge : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn1
          rw [abs_of_pos (by linarith), hcast,
            show (2 : ℝ) * ((n : ℝ) - N)⁻¹ = (((n : ℝ) - N) / 2)⁻¹ by field_simp]
          exact inv_anti₀ (by linarith) (by linarith)
      _ = 2 * ∑ n ∈ Icc (N + 1) (2 * N + 1), ((n - N : ℕ) : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Icc 1 (N + 1), (k : ℝ)⁻¹ := by
          congr 1
          refine Finset.sum_nbij (fun n ↦ n - N)
            (fun n hn ↦ by simp only [mem_Icc] at hn ⊢; omega)
            (fun n₁ hn₁ n₂ hn₂ heq ↦ by
              simp only [mem_coe, mem_Icc] at hn₁ hn₂; dsimp only at heq; omega)
            (fun k hk ↦ by
              simp only [mem_coe, mem_Icc] at hk
              exact ⟨N + k, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩),
                by dsimp only; omega⟩)
            (fun _ _ ↦ rfl)
      _ = 2 * (harmonic (N + 1) : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  have hh1 : (harmonic N : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · linarith [harmonic_le_one_add_log N,
        Real.log_le_log (Nat.cast_pos.mpr hN) (by linarith : (N : ℝ) ≤ (N : ℝ) + 1)]
  have hh2 : (harmonic (N + 1) : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (N + 1)
  linarith

/-- Truncated Perron error bound at `y = N + 1 / 2` and `c = 1 + 1 / log y` for any bounded
arithmetic function `f : ℕ → ℂ` (`‖f n‖ ≤ 1`). -/
theorem exists_perron_bounded_error :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ),
      3 ≤ N → 2 ≤ T → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤
        C_p * y * (Real.log y) ^ 2 / T := by
  refine ⟨40, by norm_num, fun N T f hN hT hf ↦ ?_⟩
  dsimp only
  let y : ℝ := (N : ℝ) + 1 / 2
  have hy3 : (3 : ℝ) ≤ y := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hlogy_gt1 : 1 < Real.log y := by
    have h2 : Real.exp 1 < y := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h2
  have hlogy_pos : 0 < Real.log y := zero_lt_one.trans hlogy_gt1
  let c : ℝ := 1 + 1 / Real.log y
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one hlogy_pos]
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
  have hc_le2 : c ≤ 2 := by
    have : 1 / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr hlogy_gt1.le
    dsimp only [c]; linarith
  have hy_ne_nat : ∀ n : ℕ, y ≠ (n : ℝ) := by
    intro n hyn
    have h2 : (2 * N + 1 : ℕ) = 2 * n := by
      have : ((2 * N + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
        push_cast; dsimp only [y] at hyn; linarith
      exact_mod_cast this
    omega
  have hceil : ⌈y⌉₊ = N + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero N)]
    push_cast; dsimp only [y]; constructor <;> linarith
  have hIco_eq : Ico 1 ⌈y⌉₊ = Icc 1 N := by
    rw [hceil]; ext n; simp only [mem_Ico, mem_Icc]; omega
  have hsum1 : LSeriesSummable (1 : ℕ → ℂ) (c : ℂ) :=
    LSeriesSummable_one_iff.mpr (by simpa using hc_gt1)
  have hsumf : LSeriesSummable f (c : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ hf n) (by simpa using hc_gt1)
  have hperron := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le (T := T) hy_pos hc_pos
    (by linarith) (fun n _ ↦ hy_ne_nat n) hsumf
  rw [hIco_eq] at hperron
  refine hperron.trans ?_
  let near : Finset ℕ := (Icc 1 (2 * N + 1)).filter (fun n ↦ y / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * y)
  let gFar : ℕ → ℝ := fun n ↦
    (y ^ c / (π * T * Real.log 2)) * ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖
  let gNear : ℕ → ℝ := fun n ↦
    if n ∈ near then (8 * y / (π * T)) * |(n : ℝ) - y|⁻¹ else 0
  have hsum_gFar : Summable gFar := (summable_norm_iff.mpr hsum1).mul_left _
  have hsum_gNear : Summable gNear :=
    summable_of_ne_finset_zero (s := near) fun n hn ↦ by simp [gNear, hn]
  have hterm_le : ∀ n : ℕ,
      ‖f n‖ * ((y / (n : ℝ)) ^ c / (π * T * |Real.log (y / (n : ℝ))|)) ≤ gFar n + gNear n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, div_zero, Real.zero_rpow hc_pos.ne', zero_div, mul_zero]
      exact add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
        (by dsimp only [gNear]; split_ifs <;> positivity)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      by_cases hmem : n ∈ near
      · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (norm_nonneg _)) ?_
        dsimp only [gNear]; simp only [hmem, ↓reduceIte]
        have ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hmem
        have hratio_le : (y / (n : ℝ)) ^ c ≤ 4 := by
          have h1 : y / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
          calc
            (y / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c := Real.rpow_le_rpow (by positivity) h1 hc_pos.le
            _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hc_le2
            _ = 4 := by norm_num
        have hlog_ge : |(n : ℝ) - y| / (2 * y) ≤ |Real.log (y / (n : ℝ))| :=
          abs_log_div_ge_of_near hy_pos hn_pos hhi
        have habs_pos : 0 < |(n : ℝ) - y| := abs_pos.mpr (sub_ne_zero.mpr (hy_ne_nat n).symm)
        have hden_le : (π * T * |Real.log (y / (n : ℝ))|)⁻¹ ≤
            (π * T * (|(n : ℝ) - y| / (2 * y)))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
        calc
          ‖f n‖ * ((y / (n : ℝ)) ^ c / (π * T * |Real.log (y / (n : ℝ))|))
            ≤ 1 * (4 * (π * T * (|(n : ℝ) - y| / (2 * y)))⁻¹) := by
              rw [div_eq_mul_inv]
              exact mul_le_mul (hf n) (mul_le_mul hratio_le hden_le (by positivity) (by norm_num))
                (by positivity) zero_le_one
          _ = (8 * y / (π * T)) * |(n : ℝ) - y|⁻¹ := by field_simp; ring
      · refine le_add_of_le_of_nonneg ?_ (by dsimp only [gNear]; simp [hmem])
        have hfar : (n : ℝ) ≤ y / 2 ∨ 2 * y ≤ (n : ℝ) := by
          by_contra hcon; push Not at hcon; apply hmem
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, ?_⟩, hcon⟩
          have h2y : 2 * y = (2 * N + 1 : ℕ) := by dsimp only [y]; push_cast; ring
          exact Nat.le_of_lt (Nat.cast_lt.mp (by linarith : (n : ℝ) < (2 * N + 1 : ℕ)))
        have hlog_ge : Real.log 2 ≤ |Real.log (y / (n : ℝ))| := by
          rcases hfar with hlo | hhi
          · exact (Real.log_le_log zero_lt_two ((le_div_iff₀ hn_pos).mpr (by linarith))).trans
              (le_abs_self _)
          · rw [show Real.log (y / (n : ℝ)) = -Real.log ((n : ℝ) / y) by
              rw [Real.log_div hy_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hy_pos.ne']; ring,
              abs_neg]
            exact (Real.log_le_log zero_lt_two ((le_div_iff₀ hy_pos).mpr (by linarith))).trans
              (le_abs_self _)
        have hnorm_term : ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖ = 1 / (n : ℝ) ^ c := by
          rw [LSeries.term_of_ne_zero hn0, norm_div, Pi.one_apply, norm_one,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
        dsimp only [gFar]
        rw [hnorm_term, Real.div_rpow hy_pos.le hn_pos.le]
        have hstep1 : ‖f n‖ * (y ^ c / (n : ℝ) ^ c / (π * T * |Real.log (y / (n : ℝ))|)) ≤
            1 * (y ^ c / (n : ℝ) ^ c / (π * T * Real.log 2)) := by
          refine mul_le_mul (hf n) ?_ (by positivity) zero_le_one
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
        exact hstep1.trans_eq (by ring)
  have htsum_orig : Summable fun n : ℕ ↦
      ‖f n‖ * ((y / (n : ℝ)) ^ c / (π * T * |Real.log (y / (n : ℝ))|)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le (hsum_gFar.add hsum_gNear)
  have hsplit_le : (∑' n : ℕ, ‖f n‖ * ((y / (n : ℝ)) ^ c / (π * T * |Real.log (y / (n : ℝ))|))) ≤
      (∑' n : ℕ, gFar n) + ∑' n : ℕ, gNear n := by
    rw [← hsum_gFar.tsum_add hsum_gNear]
    exact htsum_orig.tsum_le_tsum hterm_le (hsum_gFar.add hsum_gNear)
  have hyc_le : y ^ c ≤ 3 * y := by
    dsimp only [c]
    rw [Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
      mul_one_div_cancel hlogy_pos.ne']
    nlinarith [Real.exp_one_lt_d9]
  have hL1_le : ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖ ≤ Real.log y + 2 := by
    have hre_eq : ∀ n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖ =
        (LSeries.term (1 : ℕ → ℂ) (c : ℂ) n).re := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [LSeries.term_of_ne_zero hn0, Pi.one_apply, norm_div, norm_one,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
        have hden : (n : ℂ) ^ (c : ℂ) = (((n : ℝ) ^ c : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        rw [hden, Complex.div_ofReal_re, Complex.one_re]
    simp_rw [hre_eq]
    rw [← Complex.re_tsum hsum1]
    have hLS : (∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) (c : ℂ) n) = riemannZeta (c : ℂ) :=
      LSeries_one_eq_riemannZeta (by simpa using hc_gt1)
    rw [hLS]
    have hc_ne1 : (c : ℂ) ≠ 1 := by exact_mod_cast hc_gt1.ne'
    rw [riemannZeta_eq_inv_sub_add hc_ne1, Complex.add_re]
    have hinv_re : (((c : ℂ) - 1)⁻¹).re = Real.log y := by
      have : (c : ℂ) - 1 = (((1 / Real.log y : ℝ) : ℂ)) := by dsimp only [c]; push_cast; ring
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re, one_div, inv_inv]
    have hζ0 := (Complex.abs_re_le_norm (riemannZeta₀ (c : ℂ))).trans
      (MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₀_le (by simpa using hc_pos))
    have hc_norm : ‖(c : ℂ)‖ / (c : ℂ).re = 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le, Complex.ofReal_re, div_self hc_pos.ne']
    rw [hinv_re]; rw [hc_norm] at hζ0
    linarith [le_abs_self (riemannZeta₀ (c : ℂ)).re]
  have hpi_log2 : (2 : ℝ) ≤ π * Real.log 2 := by
    have h1 := Real.pi_gt_three
    have h2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hfar_bd : ∑' n : ℕ, gFar n ≤ 6 * y * (Real.log y) ^ 2 / T := by
    dsimp only [gFar]; rw [tsum_mul_left]
    have h1 : y ^ c / (π * T * Real.log 2) ≤ (3 * y) / (2 * T) :=
      div_le_div₀ (by positivity) hyc_le (by positivity) (by nlinarith)
    calc
      y ^ c / (π * T * Real.log 2) * ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖
        ≤ ((3 * y) / (2 * T)) * (Real.log y + 2) :=
          mul_le_mul h1 hL1_le (tsum_nonneg fun _ ↦ norm_nonneg _) (by positivity)
      _ ≤ 6 * y * (Real.log y) ^ 2 / T := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hly2 : Real.log y ≤ (Real.log y) ^ 2 := by nlinarith only [hlogy_gt1]
          have h12 : 1 ≤ (Real.log y) ^ 2 := by nlinarith only [hlogy_gt1]
          have hly3 : Real.log y + 2 ≤ 4 * (Real.log y) ^ 2 := by nlinarith only [hly2, h12]
          have hyt : 0 ≤ y * T := by positivity
          nlinarith only [hly3, hyt]
  have hnear_bd : ∑' n : ℕ, gNear n ≤ 34 * y * (Real.log y) ^ 2 / T := by
    rw [tsum_eq_sum (s := near) (fun n hn ↦ by simp [gNear, hn])]
    have hsum_eq : ∑ n ∈ near, gNear n =
        (8 * y / (π * T)) * ∑ n ∈ near, |(n : ℝ) - y|⁻¹ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n hn ↦ by simp [gNear, hn]
    rw [hsum_eq]
    have hsub_le : ∑ n ∈ near, |(n : ℝ) - y|⁻¹ ≤ 4 * (1 + Real.log ((N : ℝ) + 1)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)).trans (sum_near_inv_sub_half_le N)
    have hlogN1 : 1 + Real.log ((N : ℝ) + 1) ≤ 3 * Real.log y := by
      have h2 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * y) :=
        Real.log_le_log (by positivity) (by dsimp only [y]; linarith)
      rw [Real.log_mul two_ne_zero hy_pos.ne'] at h2
      have h3 : Real.log 2 ≤ Real.log y := Real.log_le_log zero_lt_two (by linarith)
      linarith
    have hpi3 : (3 : ℝ) ≤ π := Real.pi_gt_three.le
    calc
      (8 * y / (π * T)) * ∑ n ∈ near, |(n : ℝ) - y|⁻¹
        ≤ (8 * y / (3 * T)) * (12 * Real.log y) := by
          refine mul_le_mul
            (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
            (by linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 32 * y * Real.log y / T := by ring
      _ ≤ 34 * y * (Real.log y) ^ 2 / T := by
          have : Real.log y ≤ (Real.log y) ^ 2 := by nlinarith
          exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.log y)]) (by positivity)
  exact hsplit_le.trans ((add_le_add hfar_bd hnear_bd).trans_eq (by dsimp only [y]; ring))

private lemma perron_rect_shift_error_of_norm_le_one {C_p : ℝ}
    (hperron : ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ), 3 ≤ N → 2 ≤ T → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * (Real.log y) ^ 2 / T)
    {N : ℕ} (hN : 3 ≤ N) {y u r T c c₀ M_ld : ℝ}
    (hy_eq : y = (N : ℝ) + 1 / 2) (hu_eq : u = Real.log y)
    (hr_eq : r = c₀ / Real.sqrt u) (hT_eq : T = Real.exp (c₀ * Real.sqrt u))
    (hc_eq : c = 1 + 1 / u)
    (hc₀ : 0 < c₀) (hc₀_20 : c₀ ≤ 1 / 20) (hM_ld : 0 < M_ld)
    (hu4 : 4 ≤ u) (hT2 : 2 ≤ T)
    {f : ℕ → ℂ} (hf_bd : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {F : ℂ → ℂ}
    (hFL : ∀ t : ℝ, LSeries f ((c : ℂ) + t * I) = F ((c : ℂ) + t * I))
    (hF_diff : DifferentiableOn ℂ F (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T))
    (hF_bd : ∀ z ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T, ‖F z‖ ≤ M_ld) :
    ‖∑ n ∈ Icc 1 N, f n‖ ≤
      (C_p * u ^ 2 + 8 * M_ld * u) * y * Real.exp (-c₀ * Real.sqrt u) := by
  have hy3 : (3 : ℝ) ≤ y := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hy_pos : 0 < y := by linarith
  have hsqrt_u_ge2 : 2 ≤ Real.sqrt u := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt hu4
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr20 : r ≤ 1 / 20 := by rw [hr_eq]; exact (div_le_self hc₀.le (by linarith)).trans hc₀_20
  have hc_gt1 : 1 < c := by rw [hc_eq]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
  have hc_le2 : c ≤ 2 := by
    have : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
  have hc1 : 1 - r ≤ c := by linarith
  let H : ℂ → ℂ := fun s ↦ F s * ((y : ℂ) ^ s / s)
  have hper : ‖((2 * π : ℝ) : ℂ)⁻¹ *
      (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
      ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * u ^ 2 / T := by
    simpa [hy_eq, hu_eq, hc_eq] using hperron N T f hN hT2 hf_bd
  have hint_eq : ∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t =
      ∫ t in (-T)..T, H ((c : ℂ) + t * I) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [H]; rw [TauCeti.perronIntegrand_def, hFL t]
  rw [hint_eq] at hper
  have hH_diff : DifferentiableOn ℂ H (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := by
    intro z hz
    have hre : 1 - r ≤ z.re ∧ z.re ≤ c := by simpa [Set.uIcc_of_le hc1] using hz.1
    have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ (y : ℂ) ^ w / w) z :=
      (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))).div
        differentiableAt_id hz0
    exact (hF_diff z hz).mul hpow.differentiableWithinAt
  have hnorm_inv : ∀ a t : ℝ, 3 / 4 ≤ a → ‖((a : ℂ) + t * I)‖⁻¹ ≤ 2 / (1 + |t|) := by
    intro a t ha
    have h1 : (1 + |t|) / 2 ≤ ‖(a : ℂ) + t * I‖ := by
      have hsq : ((1 + |t|) / 2) ^ 2 ≤ a ^ 2 + t ^ 2 := by
        have := sq_abs t; nlinarith [sq_nonneg (|t| - 1)]
      have hns : ‖(a : ℂ) + t * I‖ ^ 2 = a ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith)
    rw [show (2 : ℝ) / (1 + |t|) = ((1 + |t|) / 2)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) h1
  have hleft_bd : ∀ t ∈ Set.Icc (-T) T,
      ‖H (((1 - r : ℝ) : ℂ) + t * I)‖ ≤ (2 * M_ld * y ^ (1 - r)) / (1 + |t|) := by
    intro t ht
    let z : ℂ := ((1 - r : ℝ) : ℂ) + t * I
    have hz_mem : z ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T :=
      ⟨by simp [z, hc1], by simpa [z, Set.uIcc_of_le (by linarith : -T ≤ T)] using ht⟩
    have hFz := hF_bd z hz_mem
    have hpow : ‖(y : ℂ) ^ z‖ = y ^ (1 - r) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]; simp [z]
    have hinv := hnorm_inv (1 - r) t (by linarith)
    dsimp only [H]
    rw [norm_mul, norm_div, hpow, div_eq_mul_inv]
    calc
      ‖F z‖ * (y ^ (1 - r) * ‖z‖⁻¹)
        ≤ M_ld * (y ^ (1 - r) * (2 / (1 + |t|))) :=
          mul_le_mul hFz (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity) hM_ld.le
      _ = (2 * M_ld * y ^ (1 - r)) / (1 + |t|) := by ring
  have hhoriz_bd : ∀ (u_im : ℝ), |u_im| = T → ∀ σ ∈ Set.Icc (1 - r) c,
      ‖H ((σ : ℂ) + (u_im : ℝ) * I)‖ ≤ 3 * M_ld * y / T := by
    intro u_im hu_im σ hσ
    let z : ℂ := (σ : ℂ) + (u_im : ℝ) * I
    have hz_mem : z ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T :=
      ⟨by simpa [z, Set.uIcc_of_le hc1] using hσ,
        by simpa [z, Set.uIcc_of_le (by linarith : -T ≤ T)] using abs_le.mp hu_im.le⟩
    have hFz := hF_bd z hz_mem
    have hpow : ‖(y : ℂ) ^ z‖ ≤ 3 * y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, show z.re = σ by simp [z]]
      have h1 : y ^ σ ≤ y ^ c := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2
      have h2 : y ^ c ≤ 3 * y := by
        rw [hc_eq, Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos, ← hu_eq,
          mul_one_div_cancel (by linarith : u ≠ 0)]
        nlinarith [Real.exp_one_lt_d9]
      linarith
    have hnorm_z : T ≤ ‖z‖ := by
      rw [← hu_im, show u_im = z.im by simp [z]]; exact Complex.abs_im_le_norm z
    dsimp only [H]
    rw [norm_mul, norm_div]
    calc
      ‖F z‖ * (‖(y : ℂ) ^ z‖ / ‖z‖) ≤ M_ld * (3 * y / T) :=
        mul_le_mul hFz (div_le_div₀ (by positivity) hpow (by linarith) hnorm_z)
          (by positivity) hM_ld.le
      _ = 3 * M_ld * y / T := by ring
  have hshift := MeasureTheory.PolynomialSiegelWalfisz.norm_vertical_integral_shift_simple_pole_one
    (R := 0) hr_pos hc_gt1 (by linarith) hH_diff (fun s _ _ ↦ by simp)
    hleft_bd (hhoriz_bd T (abs_of_pos (by linarith)))
    (hhoriz_bd (-T) (by rw [abs_neg, abs_of_pos (by linarith)]))
  rw [sub_zero] at hshift
  have hyr_eq : y ^ (1 - r) = y * Real.exp (-c₀ * Real.sqrt u) := by
    rw [Real.rpow_sub hy_pos, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hy_pos.le,
      Real.rpow_def_of_pos hy_pos, ← hu_eq, hr_eq]
    congr 2
    rw [show u * -(c₀ / Real.sqrt u) = -c₀ * (u / Real.sqrt u) by ring, Real.div_sqrt]
  have hTinv_eq : T⁻¹ = Real.exp (-c₀ * Real.sqrt u) := by
    rw [hT_eq, ← Real.exp_neg, neg_mul]
  have hlog1T : Real.log (1 + T) ≤ u := by
    have h2 : Real.log (1 + T) ≤ Real.log 2 + c₀ * Real.sqrt u := by
      calc
        Real.log (1 + T) ≤ Real.log (2 * T) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log T := Real.log_mul two_ne_zero (by positivity)
        _ = Real.log 2 + c₀ * Real.sqrt u := by rw [hT_eq, Real.log_exp]
    have hsq_le : Real.sqrt u ≤ u := by
      have : Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hca_le : c - (1 - r) ≤ 2 := by linarith
  have htri : ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ∑ n ∈ Icc 1 N, f n‖ +
        ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I))‖ := by
    have h1 := norm_sub_le
      (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)))
      (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ∑ n ∈ Icc 1 N, f n)
    simpa [sub_sub_cancel, add_comm] using h1
  have hterm1 : C_p * y * u ^ 2 / T = C_p * u ^ 2 * y * Real.exp (-c₀ * Real.sqrt u) := by
    rw [div_eq_mul_inv, hTinv_eq]; ring
  have hlog1T_nn : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have hterm2 : 2 * M_ld * y ^ (1 - r) * Real.log (1 + T) / π ≤
      (2 * M_ld * u) * y * Real.exp (-c₀ * Real.sqrt u) := by
    rw [hyr_eq]
    refine (div_le_self (by positivity) hpi1).trans ?_
    have := mul_le_mul_of_nonneg_left hlog1T
      (by positivity : 0 ≤ 2 * M_ld * (y * Real.exp (-c₀ * Real.sqrt u)))
    linarith
  have hterm3 : (3 * M_ld * y / T) * (c - (1 - r)) / π ≤
      (6 * M_ld * u) * y * Real.exp (-c₀ * Real.sqrt u) := by
    rw [div_eq_mul_inv (3 * M_ld * y) T, hTinv_eq]
    have h1 : (3 * M_ld * y * Real.exp (-c₀ * Real.sqrt u)) * (c - (1 - r)) / π ≤
        6 * M_ld * y * Real.exp (-c₀ * Real.sqrt u) := by
      refine (div_le_self (by positivity) hpi1).trans ?_
      have := mul_le_mul_of_nonneg_left hca_le
        (by positivity : 0 ≤ 3 * M_ld * y * Real.exp (-c₀ * Real.sqrt u))
      linarith
    have h2 : 6 * M_ld * y * Real.exp (-c₀ * Real.sqrt u) ≤
        (6 * M_ld * u) * y * Real.exp (-c₀ * Real.sqrt u) := by
      have : (1 : ℝ) ≤ u := by linarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ M_ld * y) (Real.exp_pos (-c₀ * Real.sqrt u)).le]
    exact h1.trans h2
  linarith

private lemma norm_sum_moebius_mul_trivChar_large_le
    {C_p A c₀ c₂ C₂ M_coef y u r T c : ℝ} {N q : ℕ} [NeZero q]
    (hperron : ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ), 3 ≤ N → 2 ≤ T → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * (Real.log y) ^ 2 / T)
    (hc₂_pos : 0 < c₂) (hC₂_pos : 0 < C₂)
    (hinv₂ : ∀ s : ℂ, 1 - c₂ / (Real.log (|s.im| + 4) + 2) ≤ s.re →
      riemannZeta₁ s ≠ 0 ∧ ‖(s - 1) / riemannZeta₁ s‖ ≤ C₂ * (Real.log (|s.im| + 4) + 2))
    (hN3 : 3 ≤ N) (hy_eq : y = (N : ℝ) + 1 / 2) (hu_eq : u = Real.log y)
    (hr_eq : r = c₀ / Real.sqrt u) (hT_eq : T = Real.exp (c₀ * Real.sqrt u))
    (hc_eq : c = 1 + 1 / u) (hc₀_pos : 0 < c₀) (hc₀_20 : c₀ ≤ 1 / 20) (hc₀_c2 : 12 * c₀ ≤ c₂)
    (hu4 : 4 ≤ u) (hT2 : 2 ≤ T) (h1q : (1 : ℝ) ≤ q) (hq_le_2u : (q : ℝ) ≤ (2 * u) ^ A)
    (hlog_qT : Real.log ((q : ℝ) * (T + 4)) + 2 ≤ 2 * c₀ * Real.sqrt u)
    (hM_coef_le : C₂ * (2 : ℝ) ^ (2 * A) ≤ M_coef) (hM_coef_pos : 0 < M_coef) :
    ‖∑ n ∈ Icc 1 N, (↗(1 : DirichletCharacter ℂ q) * ↗μ) n‖ ≤
      (C_p * u ^ 2 + 8 * (M_coef * u ^ (2 * A + 1)) * u) *
        y * Real.exp (-c₀ * Real.sqrt u) := by
  have hsqrt_u_ge2 : 2 ≤ Real.sqrt u := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt hu4
  have hsqrt_u_pos : 0 < Real.sqrt u := by linarith
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr20 : r ≤ 1 / 20 := by rw [hr_eq]; exact (div_le_self hc₀_pos.le (by linarith)).trans hc₀_20
  have hc_gt1 : 1 < c := by rw [hc_eq]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
  have hc1 : 1 - r ≤ c := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hf_bd : ∀ n : ℕ, ‖(↗(1 : DirichletCharacter ℂ q) * ↗μ) n‖ ≤ 1 := fun n ↦ by
    simp only [Pi.mul_apply, norm_mul, Complex.norm_intCast]
    have hμ : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
    exact (mul_le_mul ((1 : DirichletCharacter ℂ q).norm_le_one n) hμ (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  let F : ℂ → ℂ := fun w ↦
    ((w - 1) / riemannZeta₁ w) * (∏ p ∈ q.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (-w)))⁻¹
  have hrect₂ : ∀ z ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T,
      1 - c₂ / (Real.log (|z.im| + 4) + 2) ≤ z.re := by
    intro z hz
    have hre : 1 - r ≤ z.re ∧ z.re ≤ c := by simpa [Set.uIcc_of_le hc1] using hz.1
    have him : |z.im| ≤ T :=
      abs_le.mpr (by simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hz.2)
    have hlog_z : Real.log (|z.im| + 4) + 2 ≤ 2 * c₀ * Real.sqrt u := by
      have : Real.log (|z.im| + 4) ≤ Real.log ((q : ℝ) * (T + 4)) :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) (by nlinarith [abs_nonneg z.im, h1q])
      linarith
    have hlog_z_pos : 0 < Real.log (|z.im| + 4) + 2 := by
      linarith [Real.log_nonneg (by nlinarith [abs_nonneg z.im] : 1 ≤ |z.im| + 4)]
    have hstep : r ≤ c₂ / (2 * c₀ * Real.sqrt u) := by
      rw [hr_eq, div_le_div_iff₀ hsqrt_u_pos (by positivity)]
      have hc₀_le1 : c₀ ≤ 1 := by linarith
      nlinarith [hc₀_c2]
    have hle := hstep.trans (div_le_div_of_nonneg_left hc₂_pos.le hlog_z_pos hlog_z)
    linarith
  have hFL : ∀ t : ℝ,
      LSeries (↗(1 : DirichletCharacter ℂ q) * ↗μ) ((c : ℂ) + t * I) = F ((c : ℂ) + t * I) := by
    intro t
    let s : ℂ := (c : ℂ) + t * I
    have hs_gt1 : 1 < s.re := by simpa [s] using hc_gt1
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs_gt1
    have hmul : (1 : DirichletCharacter ℂ q).LFunction s *
        LSeries (↗(1 : DirichletCharacter ℂ q) * ↗μ) s = 1 := by
      rw [DirichletCharacter.LFunction_eq_LSeries _ hs_gt1]
      exact DirichletCharacter.LSeries.mul_mu_eq_one 1 hs_gt1
    have hL_eq : (1 : DirichletCharacter ℂ q).LFunction s =
        (∏ p ∈ q.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (-s))) * ((s - 1)⁻¹ * riemannZeta₁ s) := by
      change DirichletCharacter.LFunctionTrivChar q s = _
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1,
        riemannZeta_eq_inv_sub_mul hs1]
    have hinv : LSeries (↗(1 : DirichletCharacter ℂ q) * ↗μ) s =
        ((1 : DirichletCharacter ℂ q).LFunction s)⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
    rw [hinv, hL_eq, mul_inv, mul_inv, inv_inv]
    dsimp only [F]
    ring
  have hF_diff : DifferentiableOn ℂ F (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := by
    intro z hz
    have hz_lo := hrect₂ z hz
    have hre : 1 - r ≤ z.re :=
      (by simpa [Set.uIcc_of_le hc1] using hz.1 : 1 - r ≤ z.re ∧ z.re ≤ c).1
    have hζ₁_ne := (hinv₂ z hz_lo).1
    have hprod_ne := (norm_inv_eulerProd_le_sq (q := q) (by linarith : 3 / 4 ≤ z.re)).1
    have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1) / riemannZeta₁ w) z :=
      (differentiableAt_id.sub (differentiableAt_const 1)).div
        (differentiable_riemannZeta₁ z) hζ₁_ne
    have hd2 : DifferentiableAt ℂ
        (fun w : ℂ ↦ (∏ p ∈ q.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (-w)))⁻¹) z := by
      refine (Finset.analyticAt_fun_prod q.primeFactors fun p hp ↦ ?_).differentiableAt.inv hprod_ne
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hd_p : Differentiable ℂ (fun w : ℂ ↦ (1 : ℂ) - (p : ℂ) ^ (-w)) := fun w ↦
        (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_id.neg).const_cpow (Or.inl hp0))
      exact hd_p.analyticAt z
    exact (hd1.mul hd2).differentiableWithinAt
  have hF_bd : ∀ z ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T,
      ‖F z‖ ≤ M_coef * u ^ (2 * A + 1) := by
    intro z hz
    have hz_lo := hrect₂ z hz
    have hre : 1 - r ≤ z.re :=
      (by simpa [Set.uIcc_of_le hc1] using hz.1 : 1 - r ≤ z.re ∧ z.re ≤ c).1
    have him : |z.im| ≤ T :=
      abs_le.mpr (by simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hz.2)
    have hbd1 := (hinv₂ z hz_lo).2
    have hbd2 := (norm_inv_eulerProd_le_sq (q := q) (by linarith : 3 / 4 ≤ z.re)).2
    have hlog_z : Real.log (|z.im| + 4) + 2 ≤ u := by
      have h1 : Real.log (|z.im| + 4) ≤ Real.log ((q : ℝ) * (T + 4)) :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) (by nlinarith [abs_nonneg z.im, h1q])
      have hsq : Real.sqrt u ≤ u := by
        have : Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq (by linarith)] at this
      have h2c : 2 * c₀ ≤ 1 := by linarith
      have hcu : 2 * c₀ * Real.sqrt u ≤ u := by nlinarith only [h2c, hsq, hc₀_pos, hsqrt_u_pos]
      linarith [h1, hlog_qT, hcu]
    have hq2 : (q : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * A) * u ^ (2 * A) := by
      calc
        (q : ℝ) ^ 2 = (q : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast q 2).symm
        _ ≤ ((2 * u) ^ A) ^ (2 : ℝ) := Real.rpow_le_rpow hq_pos.le hq_le_2u (by norm_num)
        _ = (2 * u) ^ (2 * A) := by rw [← Real.rpow_mul (by positivity)]; ring_nf
        _ = (2 : ℝ) ^ (2 * A) * u ^ (2 * A) := Real.mul_rpow zero_le_two (by linarith)
    have hlog_nn : 0 ≤ Real.log (|z.im| + 4) + 2 := by
      linarith [Real.log_nonneg (by linarith [abs_nonneg z.im] : 1 ≤ |z.im| + 4)]
    dsimp only [F]
    rw [norm_mul]
    calc
      ‖(z - 1) / riemannZeta₁ z‖ * ‖(∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z)))⁻¹‖
        ≤ (C₂ * (Real.log (|z.im| + 4) + 2)) * (q : ℝ) ^ 2 :=
          mul_le_mul hbd1 hbd2 (norm_nonneg _) (mul_nonneg hC₂_pos.le hlog_nn)
      _ ≤ (C₂ * u) * ((2 : ℝ) ^ (2 * A) * u ^ (2 * A)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_z hC₂_pos.le) hq2
            (by positivity) (by positivity)
      _ = (C₂ * (2 : ℝ) ^ (2 * A)) * (u ^ (2 * A) * u) := by ring
      _ ≤ M_coef * u ^ (2 * A + 1) := by
          rw [Real.rpow_add (by linarith), Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hM_coef_le (by positivity)
  exact perron_rect_shift_error_of_norm_le_one hperron hN3 hy_eq hu_eq hr_eq hT_eq hc_eq
    hc₀_pos hc₀_20 (by positivity) hu4 hT2 hf_bd hFL hF_diff hF_bd

private lemma norm_sum_moebius_mul_nontriv_large_le
    {C_p A ε c₀ c₁ C₁ M_coef y u r T c : ℝ} {N q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hperron : ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ), 3 ≤ N → 2 ≤ T → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * (Real.log y) ^ 2 / T)
    (hc₁_pos : 0 < c₁) (hC₁_pos : 0 < C₁) (hε : 0 < ε)
    (hinv₁ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ,
      1 - min (c₁ / (Real.log ((q : ℝ) * (|s.im| + 4)) + 2)) (c₁ * (q : ℝ) ^ (-ε)) ≤ s.re →
      s.re ≤ 2 → χ.LFunction s ≠ 0 ∧
        ‖(χ.LFunction s)⁻¹‖ ≤ C₁ * (Real.log ((q : ℝ) * (|s.im| + 4)) + (q : ℝ) ^ ε + 2))
    (hN3 : 3 ≤ N) (hy_eq : y = (N : ℝ) + 1 / 2) (hu_eq : u = Real.log y)
    (hr_eq : r = c₀ / Real.sqrt u) (hT_eq : T = Real.exp (c₀ * Real.sqrt u))
    (hc_eq : c = 1 + 1 / u) (hc₀_pos : 0 < c₀) (hc₀_20 : c₀ ≤ 1 / 20) (hc₀_c1 : 12 * c₀ ≤ c₁)
    (hu4 : 4 ≤ u) (hT2 : 2 ≤ T) (hA : 0 < A) (hAε : A * ε ≤ 1 / 4)
    (h1q : (1 : ℝ) ≤ q) (hq_le_2u : (q : ℝ) ≤ (2 * u) ^ A) (hqeps_le : (q : ℝ) ^ ε ≤ 2 * u)
    (hlog_qT : Real.log ((q : ℝ) * (T + 4)) + 2 ≤ 2 * c₀ * Real.sqrt u)
    (hM_coef_le : 3 * C₁ ≤ M_coef) (hM_coef_pos : 0 < M_coef) :
    ‖∑ n ∈ Icc 1 N, (↗χ * ↗μ) n‖ ≤
      (C_p * u ^ 2 + 8 * (M_coef * u ^ (2 * A + 1)) * u) *
        y * Real.exp (-c₀ * Real.sqrt u) := by
  have hsqrt_u_ge2 : 2 ≤ Real.sqrt u := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt hu4
  have hsqrt_u_pos : 0 < Real.sqrt u := by linarith
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr20 : r ≤ 1 / 20 := by rw [hr_eq]; exact (div_le_self hc₀_pos.le (by linarith)).trans hc₀_20
  have hc_gt1 : 1 < c := by rw [hc_eq]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
  have hc_le2 : c ≤ 2 := by
    have : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); rw [hc_eq]; linarith
  have hc1 : 1 - r ≤ c := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hf_bd : ∀ n : ℕ, ‖(↗χ * ↗μ) n‖ ≤ 1 := fun n ↦ by
    simp only [Pi.mul_apply, norm_mul, Complex.norm_intCast]
    have hμ : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
    exact (mul_le_mul (χ.norm_le_one n) hμ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hrect_to_region₁ : ∀ z ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T,
      1 - min (c₁ / (Real.log ((q : ℝ) * (|z.im| + 4)) + 2)) (c₁ * (q : ℝ) ^ (-ε)) ≤ z.re ∧
        z.re ≤ 2 := by
    intro z hz
    have hre : 1 - r ≤ z.re ∧ z.re ≤ c := by simpa [Set.uIcc_of_le hc1] using hz.1
    have him : |z.im| ≤ T :=
      abs_le.mpr (by simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hz.2)
    have h1 : r ≤ c₁ / (Real.log ((q : ℝ) * (|z.im| + 4)) + 2) := by
      have hlog_z : Real.log ((q : ℝ) * (|z.im| + 4)) + 2 ≤ 2 * c₀ * Real.sqrt u := by
        have : Real.log ((q : ℝ) * (|z.im| + 4)) ≤ Real.log ((q : ℝ) * (T + 4)) :=
          Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hq_pos.le)
        linarith
      have hlog_z_pos : 0 < Real.log ((q : ℝ) * (|z.im| + 4)) + 2 := by
        linarith [Real.log_nonneg (by nlinarith [abs_nonneg z.im] : 1 ≤ (q : ℝ) * (|z.im| + 4))]
      have hstep : r ≤ c₁ / (2 * c₀ * Real.sqrt u) := by
        rw [hr_eq, div_le_div_iff₀ hsqrt_u_pos (by positivity)]
        have hc₀_le1 : c₀ ≤ 1 := by linarith
        nlinarith [hc₀_c1]
      exact hstep.trans (div_le_div_of_nonneg_left hc₁_pos.le hlog_z_pos hlog_z)
    have h2 : r ≤ c₁ * (q : ℝ) ^ (-ε) := by
      have hq_neg : (2 * u) ^ (-(1 / 4 : ℝ)) ≤ (q : ℝ) ^ (-ε) := by
        calc
          (2 * u) ^ (-(1 / 4 : ℝ)) ≤ (2 * u) ^ (-(A * ε)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = ((2 * u) ^ A) ^ (-ε) := by rw [← Real.rpow_mul (by linarith)]; congr 1; ring
          _ ≤ (q : ℝ) ^ (-ε) :=
              Real.rpow_le_rpow_of_nonpos hq_pos hq_le_2u (neg_nonpos.mpr hε.le)
      have h2pow : (1 / 2 : ℝ) * u ^ (-(1 / 4 : ℝ)) ≤ (2 * u) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.mul_rpow zero_le_two (by linarith)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Real.rpow_neg zero_le_two, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by positivity)
          ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one 2))
      have hu_pow : u ^ (-(1 / 2 : ℝ)) ≤ u ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hr_u : r = c₀ * u ^ (-(1 / 2 : ℝ)) := by
        rw [hr_eq, Real.sqrt_eq_rpow, Real.rpow_neg (by linarith), div_eq_mul_inv]
      rw [hr_u]
      calc
        c₀ * u ^ (-(1 / 2 : ℝ)) ≤ (c₁ / 2) * u ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul (by linarith) hu_pow (by positivity) (by positivity)
        _ = c₁ * ((1 / 2 : ℝ) * u ^ (-(1 / 4 : ℝ))) := by ring
        _ ≤ c₁ * (q : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_left (h2pow.trans hq_neg) hc₁_pos.le
    exact ⟨by linarith [le_min h1 h2], by linarith⟩
  let F : ℂ → ℂ := fun w ↦ (χ.LFunction w)⁻¹
  have hFL : ∀ t : ℝ, LSeries (↗χ * ↗μ) ((c : ℂ) + t * I) = F ((c : ℂ) + t * I) := by
    intro t
    let s : ℂ := (c : ℂ) + t * I
    have hs_gt1 : 1 < s.re := by simpa [s] using hc_gt1
    have hmul : χ.LFunction s * LSeries (↗χ * ↗μ) s = 1 := by
      rw [DirichletCharacter.LFunction_eq_LSeries _ hs_gt1]
      exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs_gt1
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  have hF_diff : DifferentiableOn ℂ F (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := by
    intro z hz
    obtain ⟨hz_lo, hz_hi⟩ := hrect_to_region₁ z hz
    have hne := (hinv₁ q χ hχ z hz_lo hz_hi).1
    exact ((DirichletCharacter.differentiable_LFunction hχ z).inv hne).differentiableWithinAt
  have hF_bd : ∀ z ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T,
      ‖F z‖ ≤ M_coef * u ^ (2 * A + 1) := by
    intro z hz
    obtain ⟨hz_lo, hz_hi⟩ := hrect_to_region₁ z hz
    have him : |z.im| ≤ T :=
      abs_le.mpr (by simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hz.2)
    have hbd := (hinv₁ q χ hχ z hz_lo hz_hi).2
    have hlog_z : Real.log ((q : ℝ) * (|z.im| + 4)) + 2 ≤ u := by
      have h1 : Real.log ((q : ℝ) * (|z.im| + 4)) ≤ Real.log ((q : ℝ) * (T + 4)) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hq_pos.le)
      have hsq : Real.sqrt u ≤ u := by
        have : Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq (by linarith)] at this
      have h2c : 2 * c₀ ≤ 1 := by linarith
      have hcu : 2 * c₀ * Real.sqrt u ≤ u := by nlinarith only [h2c, hsq, hc₀_pos, hsqrt_u_pos]
      linarith [h1, hlog_qT, hcu]
    have hsum_le : Real.log ((q : ℝ) * (|z.im| + 4)) + (q : ℝ) ^ ε + 2 ≤ u + 2 * u := by
      linarith only [hlog_z, hqeps_le]
    have h1u : u ≤ u ^ (2 * A + 1) := by
      have h1 : (1 : ℝ) ≤ u ^ (2 * A) := Real.one_le_rpow (by linarith) (by positivity)
      rw [Real.rpow_add (by linarith), Real.rpow_one]
      exact le_mul_of_one_le_left (by linarith) h1
    calc
      ‖F z‖ ≤ C₁ * (Real.log ((q : ℝ) * (|z.im| + 4)) + (q : ℝ) ^ ε + 2) := hbd
      _ ≤ C₁ * (u + 2 * u) := mul_le_mul_of_nonneg_left hsum_le hC₁_pos.le
      _ = (3 * C₁) * u := by ring
      _ ≤ M_coef * u ^ (2 * A + 1) := mul_le_mul hM_coef_le h1u (by linarith) hM_coef_pos.le
  exact perron_rect_shift_error_of_norm_le_one hperron hN3 hy_eq hu_eq hr_eq hT_eq hc_eq
    hc₀_pos hc₀_20 (by positivity) hu4 hT2 hf_bd hFL hF_diff hF_bd

/-- **Siegel–Walfisz theorem for the Möbius function twisted by Dirichlet characters.**
For every `A, B > 0`, there exists `C > 0` such that for all `x ≥ 2`, all `q ≥ 1` with
`(q : ℝ) ≤ (Real.log x) ^ A`, and all Dirichlet characters `χ` modulo `q`,
`‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n‖ ≤ C * x * (Real.log x) ^ (-B)`. -/
theorem exists_norm_sum_moebius_mul_char_le (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 2 ≤ x →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (χ : DirichletCharacter ℂ q),
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n‖ ≤ C * x * (Real.log x) ^ (-B) := by
  let ε : ℝ := 1 / (4 * max A 1)
  obtain ⟨c₁, C₁, hc₁_pos, hC₁_pos, hinv₁⟩ := exists_norm_inv_LFunction_le_siegel ε (by positivity)
  obtain ⟨c₂, C₂, hc₂_pos, hC₂_pos, hinv₂⟩ := exists_norm_inv_riemannZeta_le_zeroFree
  obtain ⟨C_p, hC_p_pos, hperron⟩ := exists_perron_bounded_error
  let c₀ : ℝ := min (min (c₁ / 12) (c₂ / 12)) (1 / 20)
  have hc₀_pos : 0 < c₀ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hc₀_20 : c₀ ≤ 1 / 20 := min_le_right _ _
  have hc₀_c1 : 12 * c₀ ≤ c₁ := by
    have : c₀ ≤ c₁ / 12 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hc₀_c2 : 12 * c₀ ≤ c₂ := by
    have : c₀ ≤ c₂ / 12 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  let M_u : ℝ := (4 * A + 10) / c₀
  let u₀ : ℝ := max 8 (max (2 * ((Real.log 2 / c₀) ^ 2 + 1)) (2 * (M_u ^ 4 + 1)))
  have hu₀_ge8 : 8 ≤ u₀ := le_max_left _ _
  let M_coef : ℝ := max (3 * C₁) (C₂ * (2 : ℝ) ^ (2 * A))
  have hM_coef_pos : 0 < M_coef := lt_max_of_lt_left (by positivity)
  obtain ⟨K_abs, hK_abs_pos, hK_abs⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le c₀ (B + 2 * A + 2) hc₀_pos
  let C_big : ℝ := 2 * (C_p + 8 * M_coef) * (2 : ℝ) ^ B * K_abs
  let C_small : ℝ := u₀ ^ B
  refine ⟨max C_big C_small, lt_max_of_lt_left (by positivity), fun x hx q hq hq_le χ ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hsmall : Real.log x ≤ u₀
  · have htriv : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n‖ ≤ x := by
      calc
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(moebius n : ℂ) * χ n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, Complex.norm_intCast]
            have hμ : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
            exact (mul_le_mul hμ (χ.norm_le_one n) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = (⌊x⌋₊ : ℝ) := by simp
        _ ≤ x := Nat.floor_le (by linarith)
    have hpow : (1 : ℝ) ≤ u₀ ^ B * (Real.log x) ^ (-B) := by
      rw [Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos hlogx_pos B)]
      exact Real.rpow_le_rpow hlogx_pos.le hsmall hB.le
    calc
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n‖ ≤ x := htriv
      _ ≤ x * (u₀ ^ B * (Real.log x) ^ (-B)) := le_mul_of_one_le_right (by linarith) hpow
      _ = C_small * x * (Real.log x) ^ (-B) := by dsimp only [C_small]; ring
      _ ≤ max C_big C_small * x * (Real.log x) ^ (-B) := by gcongr; exact le_max_right _ _
  · push Not at hsmall
    let hnq : NeZero q := ⟨by omega⟩
    let N : ℕ := ⌊x⌋₊
    have hN3 : 3 ≤ N := Nat.le_floor (by
      have hexp8 : Real.exp 8 ≤ x := by
        rw [← Real.exp_log (by linarith : 0 < x)]
        exact Real.exp_le_exp.mpr (by linarith)
      have hexp1 : (3 : ℝ) ≤ Real.exp 8 := by
        linarith only [Real.add_one_le_exp (8 : ℝ)]
      exact_mod_cast hexp1.trans hexp8)
    let y : ℝ := (N : ℝ) + 1 / 2
    have hy3 : (3 : ℝ) ≤ y := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      dsimp only [y]; linarith
    have hy_pos : 0 < y := by linarith
    have hy_le_2x : y ≤ 2 * x := by
      have : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
      dsimp only [y]; linarith
    have hx_le_2y : x ≤ 2 * y := by
      have : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
      dsimp only [y]; linarith
    let u : ℝ := Real.log y
    have hlogx_le_2u : Real.log x ≤ 2 * u := by
      have h1 : Real.log x ≤ Real.log (2 * y) := Real.log_le_log (by linarith) hx_le_2y
      rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1
      have h2 : Real.log 2 ≤ u := Real.log_le_log zero_lt_two (by linarith)
      linarith
    have hu4 : 4 ≤ u := by linarith
    let r : ℝ := c₀ / Real.sqrt u
    let T : ℝ := Real.exp (c₀ * Real.sqrt u)
    let c : ℝ := 1 + 1 / u
    have hT2 : 2 ≤ T := by
      have hu_T : (Real.log 2 / c₀) ^ 2 ≤ u := by
        have : 2 * ((Real.log 2 / c₀) ^ 2 + 1) ≤ u₀ := (le_max_left _ _).trans (le_max_right _ _)
        linarith
      have hsq : Real.log 2 / c₀ ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (div_nonneg (Real.log_nonneg one_le_two) hc₀_pos.le)]
        exact Real.sqrt_le_sqrt hu_T
      have hlog2 : Real.log 2 ≤ c₀ * Real.sqrt u := by
        rwa [div_le_iff₀ hc₀_pos, mul_comm] at hsq
      calc
        (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
        _ ≤ Real.exp (c₀ * Real.sqrt u) := Real.exp_le_exp.mpr hlog2
    have hq_le_2u : (q : ℝ) ≤ (2 * u) ^ A :=
      hq_le.trans (Real.rpow_le_rpow hlogx_pos.le hlogx_le_2u hA.le)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlog_qT : Real.log ((q : ℝ) * (T + 4)) + 2 ≤ 2 * c₀ * Real.sqrt u := by
      have hlog1 : Real.log ((q : ℝ) * (T + 4)) ≤
          A * Real.log (2 * u) + c₀ * Real.sqrt u + Real.log 3 := by
        calc
          Real.log ((q : ℝ) * (T + 4)) ≤ Real.log ((2 * u) ^ A * (3 * T)) :=
            Real.log_le_log (by positivity)
              (mul_le_mul hq_le_2u (by linarith) (by positivity) (by positivity))
          _ = Real.log ((2 * u) ^ A) + Real.log (3 * T) :=
              Real.log_mul (by positivity) (by positivity)
          _ = A * Real.log (2 * u) + (Real.log 3 + Real.log T) := by
              rw [Real.log_rpow (by positivity),
                Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity)]
          _ = A * Real.log (2 * u) + c₀ * Real.sqrt u + Real.log 3 := by
              dsimp only [T]; rw [Real.log_exp]; ring
      have hlog2u : Real.log (2 * u) ≤ 4 * u ^ (1 / 4 : ℝ) := by
        rw [Real.log_mul two_ne_zero (by linarith)]
        have hexp := Real.add_one_le_exp ((1 / 4 : ℝ) * Real.log u)
        rw [mul_comm, ← Real.rpow_def_of_pos (by linarith)] at hexp
        linarith [Real.log_two_lt_d9]
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h3
      have hM_le : M_u ≤ u ^ (1 / 4 : ℝ) := by
        have hu_M : M_u ^ 4 ≤ u := by
          have : 2 * (M_u ^ 4 + 1) ≤ u₀ := (le_max_right _ _).trans (le_max_right _ _)
          linarith
        have h4 : (u ^ (1 / 4 : ℝ)) ^ 4 = u := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (by linarith)
      have hsq_eq : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = Real.sqrt u := by
        rw [← Real.rpow_add (by linarith), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
          Real.sqrt_eq_rpow]
      have h1le : (1 : ℝ) ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hkey : A * Real.log (2 * u) + Real.log 3 + 2 ≤ c₀ * Real.sqrt u := by
        calc
          A * Real.log (2 * u) + Real.log 3 + 2
            ≤ (4 * A + 10) * u ^ (1 / 4 : ℝ) := by nlinarith
          _ = c₀ * M_u * u ^ (1 / 4 : ℝ) := by dsimp only [M_u]; field_simp
          _ ≤ c₀ * u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by gcongr
          _ = c₀ * Real.sqrt u := by rw [mul_assoc, hsq_eq]
      linarith
    have hAε : A * ε ≤ 1 / 4 := by
      dsimp only [ε]; rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith [le_max_left A 1]
    have hqeps_le : (q : ℝ) ^ ε ≤ 2 * u := by
      calc
        (q : ℝ) ^ ε ≤ ((2 * u) ^ A) ^ ε := Real.rpow_le_rpow hq_pos.le hq_le_2u (by positivity)
        _ = (2 * u) ^ (A * ε) := by rw [← Real.rpow_mul (by positivity)]
        _ ≤ (2 * u) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 2 * u := Real.rpow_one _
    have hmain_bound :
        ‖∑ n ∈ Icc 1 N, (↗χ * ↗μ) n‖ ≤
          (C_p * u ^ 2 + 8 * (M_coef * u ^ (2 * A + 1)) * u) *
            y * Real.exp (-c₀ * Real.sqrt u) := by
      by_cases hχ : χ = 1
      · subst hχ
        exact norm_sum_moebius_mul_trivChar_large_le hperron hc₂_pos hC₂_pos hinv₂
          hN3 rfl rfl rfl rfl rfl hc₀_pos hc₀_20 hc₀_c2 hu4 hT2 h1q hq_le_2u hlog_qT
          (le_max_right _ _) hM_coef_pos
      · exact norm_sum_moebius_mul_nontriv_large_le hχ hperron hc₁_pos hC₁_pos
          (by positivity) hinv₁ hN3 rfl rfl rfl rfl rfl hc₀_pos hc₀_20 hc₀_c1 hu4 hT2 hA hAε
          h1q hq_le_2u hqeps_le hlog_qT (le_max_left _ _) hM_coef_pos
    have hsum_eq : ∑ n ∈ Icc 1 N, (↗χ * ↗μ) n =
        ∑ n ∈ Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n :=
      Finset.sum_congr rfl fun n _ ↦ by simp [Pi.mul_apply, mul_comm]
    rw [hsum_eq] at hmain_bound
    have hpow_simp : C_p * u ^ 2 + 8 * (M_coef * u ^ (2 * A + 1)) * u ≤
        (C_p + 8 * M_coef) * u ^ (2 * A + 2) := by
      have hu_ge1 : (1 : ℝ) ≤ u := by linarith
      have hu2_le : u ^ 2 ≤ u ^ (2 * A + 2) := by
        rw [← Real.rpow_natCast u 2]
        exact Real.rpow_le_rpow_of_exponent_le hu_ge1 (by push_cast; linarith)
      have hu_prod : u ^ (2 * A + 1) * u = u ^ (2 * A + 2) := by
        conv_rhs => rw [show (2 * A + 2 : ℝ) = (2 * A + 1) + 1 by ring,
          Real.rpow_add (by linarith), Real.rpow_one]
      rw [show 8 * (M_coef * u ^ (2 * A + 1)) * u = 8 * M_coef * (u ^ (2 * A + 1) * u) by ring,
        hu_prod]
      nlinarith
    have habs : u ^ (B + 2 * A + 2) * Real.exp (-c₀ * Real.sqrt u) ≤ K_abs := by
      simpa [u] using hK_abs y hy3
    have hlogB : (Real.log x) ^ B ≤ (2 : ℝ) ^ B * u ^ B := by
      rw [← Real.mul_rpow zero_le_two (by linarith : 0 ≤ u)]
      exact Real.rpow_le_rpow hlogx_pos.le hlogx_le_2u hB.le
    have hu_split : u ^ (2 * A + 2) * u ^ B = u ^ (B + 2 * A + 2) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hfinal : ‖∑ n ∈ Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n‖ * (Real.log x) ^ B ≤
        C_big * x := by
      calc
        ‖∑ n ∈ Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n‖ * (Real.log x) ^ B
          ≤ ((C_p + 8 * M_coef) * u ^ (2 * A + 2) * y * Real.exp (-c₀ * Real.sqrt u)) *
              ((2 : ℝ) ^ B * u ^ B) :=
            mul_le_mul (hmain_bound.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_simp hy_pos.le) (Real.exp_pos _).le))
              hlogB (by positivity) (by positivity)
        _ = (C_p + 8 * M_coef) * (2 : ℝ) ^ B * y *
              (u ^ (B + 2 * A + 2) * Real.exp (-c₀ * Real.sqrt u)) := by
            rw [← hu_split]; ring
        _ ≤ (C_p + 8 * M_coef) * (2 : ℝ) ^ B * (2 * x) * K_abs := by gcongr
        _ = C_big * x := by dsimp only [C_big]; ring
    have h_div := (le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos B)).mpr hfinal
    rw [Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv]
    calc
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (moebius n : ℂ) * χ n‖ ≤ C_big * x / (Real.log x) ^ B := h_div
      _ ≤ max C_big C_small * x / (Real.log x) ^ B := by gcongr; exact le_max_left _ _

end ArithmeticFunction
