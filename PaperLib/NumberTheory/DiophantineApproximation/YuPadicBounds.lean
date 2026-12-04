module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicParams

import Mathlib.Tactic.IntervalCases

/-!
# Quantitative Inequalities and Extrapolation Step Bounds for Kunrui Yu's Theorem

This module defines `yuTargetConst` (definitionally identical to `NumberField.yuPadicConst`) and
proves all quantitative inequalities needed for Kunrui Yu's (2007) $p$-adic linear forms in
logarithms theorem:
- `yu_trivial_bound_le`: discharges the case `¬ (e < (p - 1) * ord)`.
- `yu_r1_bound_le`: discharges the rank-`1` optimal-sublattice case `r = 1`.
- `yu_hstep_bound_holds`: verifies the full `K`-step Schwarz extrapolation inequality `hstep_bound`
  required by `yu_baker_multiplicity_obstruction`, combining the four Siegel/extrapolation budgets
  (left branch of `min`) with the target-constant dominance bound (right branch of `min`).
-/

public section

namespace NumberField.YuPadic

section TargetConstAndBaseCases

/-- Structural constant matching `NumberField.yuPadicConst` verbatim. -/
noncomputable def yuTargetConst (n d e f p : ℕ) : ℝ :=
  16 * (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) *
    (e : ℝ) * (p : ℝ) ^ f * Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ))

theorem yuTargetConst_def (n d e f p : ℕ) :
    yuTargetConst n d e f p =
      16 * (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) *
        (e : ℝ) * (p : ℝ) ^ f * Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) := by rfl

@[simp]
theorem yuTargetConst_zero_d (n e f p : ℕ) : yuTargetConst n 0 e f p = 0 := by
  simp [yuTargetConst_def]

@[simp]
theorem yuTargetConst_zero_e (n d f p : ℕ) : yuTargetConst n d 0 f p = 0 := by
  simp [yuTargetConst_def]

private theorem one_le_log_two_mul_succ_mul {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (1 : ℝ) ≤ Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) := by
  have h3 : (3 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    push_cast; nlinarith
  exact one_lt_log_three.le.trans (Real.log_le_log (by norm_num) h3)

private theorem base_pow_mul_H_ge {n d : ℕ} {H_prod : ℝ} (hd : 1 ≤ d)
    (hH : (1 / (d : ℝ)) ^ n ≤ H_prod) :
    (d : ℝ) ^ (n + 4) ≤ (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * H_prod := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hbase : (d : ℝ) ≤ 20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ) := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
    nlinarith
  have hpow : (d : ℝ) ^ (2 * n + 4) ≤ (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) :=
    pow_le_pow_left₀ hd_pos.le hbase _
  have h1 : (d : ℝ) ^ (2 * n + 4) * (1 / (d : ℝ)) ^ n = (d : ℝ) ^ (n + 4) := by
    rw [one_div, inv_pow, show 2 * n + 4 = (n + 4) + n by omega, pow_add]
    field_simp [hd_pos.ne']
  calc (d : ℝ) ^ (n + 4)
      = (d : ℝ) ^ (2 * n + 4) * (1 / (d : ℝ)) ^ n := h1.symm
    _ ≤ (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * H_prod :=
        mul_le_mul hpow hH (by positivity) (by positivity)

private theorem core_const_mul_H_ge {n d e f p : ℕ} {H_prod : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hf : 1 ≤ f) (hp : p.Prime)
    (hH : (1 / (d : ℝ)) ^ n ≤ H_prod) :
    2 * (d : ℝ) * (e : ℝ) ≤
      (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
        Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * H_prod := by
  have hbase := base_pow_mul_H_ge hd hH
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdp : (d : ℝ) ≤ (d : ℝ) ^ (n + 4) := by
    simpa [pow_one] using pow_le_pow_right₀ hd1 (show 1 ≤ n + 4 by omega)
  have hpf : (2 : ℝ) ≤ (p : ℝ) ^ f := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    exact hp2.trans (by simpa [pow_one] using pow_le_pow_right₀ (by linarith) hf)
  have hlog := one_le_log_two_mul_succ_mul hn hd
  have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hH_nn : 0 ≤ H_prod := le_trans (by positivity) hH
  have hM_ge : (d : ℝ) ≤ (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * H_prod :=
    hdp.trans hbase
  calc 2 * (d : ℝ) * (e : ℝ)
      = (d : ℝ) * (e : ℝ) * 2 * 1 := by ring
    _ ≤ ((20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * H_prod) *
          (e : ℝ) * (p : ℝ) ^ f * Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) := by gcongr
    _ = (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
          Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * H_prod := by ring

/-- Trivial-case bound: if `¬ (e < (p - 1) * ord)`, then `ord ≤ yuTargetConst * log B * H_prod`.
-/
theorem yu_trivial_bound_le {n d e f p B : ℕ} {H_prod : ℝ} {ord : ℤ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hf : 1 ≤ f) (hp : p.Prime) (hB : 3 ≤ B)
    (hH : (1 / (d : ℝ)) ^ n ≤ H_prod)
    (hord : ¬ ((e : ℤ) < ((p : ℤ) - 1) * ord)) :
    (ord : ℝ) ≤ yuTargetConst n d e f p * Real.log (B : ℝ) * H_prod := by
  have hcore := core_const_mul_H_ge (e := e) hn hd hf hp hH
  have hlogB := one_lt_log_of_three_le hB
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hord_le : (ord : ℝ) ≤ (e : ℝ) := by
    have hp1 : (1 : ℤ) ≤ (p : ℤ) - 1 := by have := hp.two_le; omega
    have hZ : ord ≤ (e : ℤ) := by
      by_cases h0 : ord ≤ 0
      · omega
      · nlinarith
    exact_mod_cast hZ
  rw [yuTargetConst_def]
  have hrhs_ge : 2 * (d : ℝ) * (e : ℝ) ≤
      (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
        Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * Real.log (B : ℝ) * H_prod := by
    have hnn : 0 ≤ (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) *
        (p : ℝ) ^ f * Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * H_prod := by nlinarith
    calc 2 * (d : ℝ) * (e : ℝ)
        ≤ (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
            Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * H_prod := hcore
      _ = ((20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
            Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * H_prod) * 1 := by ring
      _ ≤ ((20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
            Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * H_prod) *
            Real.log (B : ℝ) := by gcongr
      _ = (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
            Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) *
            Real.log (B : ℝ) * H_prod := by ring
  nlinarith

/-- Rank-`1` optimal-sublattice bound: discharges the `r = 1` output of
`localOrder_le_of_finrank_eq_one` against `yuTargetConst * log B * H_prod`. -/
theorem yu_r1_bound_le {n d e f p B : ℕ} {covol H_prod : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hp : p.Prime) (hB : 3 ≤ B)
    (hH : (1 / (d : ℝ)) ^ n ≤ H_prod)
    (hopt : yuAVal n d ^ 1 * covol ≤ yuAVal n d ^ n * ((p : ℝ) ^ f - 1) * H_prod) :
    ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
        (Real.log 2 + (yuQ p e : ℝ) * Real.sqrt (n : ℝ) * covol) +
      (e : ℝ) * (Real.log (B : ℝ) / Real.log (p : ℝ)) ≤
      yuTargetConst n d e f p * Real.log (B : ℝ) * H_prod := by
  set M : ℝ := 20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)
  set C₀ : ℝ := M ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
      Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ))
  have hlog2 := sixty_nine_hundredths_lt_log_two
  have hlogp : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hlogB := one_lt_log_of_three_le hB
  have hlogM := one_le_log_two_mul_succ_mul hn hd
  have hcore : 2 * (d : ℝ) * (e : ℝ) ≤ C₀ * H_prod := core_const_mul_H_ge hn hd hf hp hH
  have hH_nn : 0 ≤ H_prod := le_trans (by positivity) hH
  have hC₀H_nn : 0 ≤ C₀ * H_prod := by positivity
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlog2_pos hlogp
  have hflog_ge : Real.log 2 ≤ (f : ℝ) * Real.log (p : ℝ) := by nlinarith
  have ht1 : ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) * Real.log 2 ≤
      C₀ * Real.log (B : ℝ) * H_prod := by
    have h1 : ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) * Real.log 2 ≤ (d : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le hlog2_pos hflog_ge)]
      nlinarith
    have h2 : (d : ℝ) ≤ C₀ * H_prod := by nlinarith
    have h3 : C₀ * H_prod ≤ C₀ * Real.log (B : ℝ) * H_prod := by
      have : C₀ * H_prod * 1 ≤ C₀ * H_prod * Real.log (B : ℝ) := by gcongr
      linarith
    linarith
  have ht3 : (e : ℝ) * (Real.log (B : ℝ) / Real.log (p : ℝ)) ≤
      2 * (C₀ * Real.log (B : ℝ) * H_prod) := by
    have hdiv : Real.log (B : ℝ) / Real.log (p : ℝ) ≤ 2 * Real.log (B : ℝ) := by
      rw [div_le_iff₀ hlogp_pos]
      nlinarith
    have h1 : (e : ℝ) * (Real.log (B : ℝ) / Real.log (p : ℝ)) ≤
        2 * (e : ℝ) * Real.log (B : ℝ) := by nlinarith
    have h2 : (e : ℝ) ≤ C₀ * H_prod := by nlinarith
    have h3 : 2 * (e : ℝ) * Real.log (B : ℝ) ≤
        2 * (C₀ * H_prod) * Real.log (B : ℝ) := by gcongr
    linarith
  have hcovol_le : covol ≤ (M ^ 2) ^ (n - 1) * (p : ℝ) ^ f * H_prod := by
    have hApos : 0 < yuAVal n d := yuAVal_pos
    have hAsplit : yuAVal n d ^ n = yuAVal n d ^ 1 * yuAVal n d ^ (n - 1) := by
      rw [← pow_add, show 1 + (n - 1) = n by omega]
    have h1 : covol ≤ yuAVal n d ^ (n - 1) * ((p : ℝ) ^ f - 1) * H_prod := by
      rw [hAsplit] at hopt
      have hmul : yuAVal n d ^ 1 * covol ≤
          yuAVal n d ^ 1 * (yuAVal n d ^ (n - 1) * ((p : ℝ) ^ f - 1) * H_prod) := by linarith
      exact le_of_mul_le_mul_left hmul (pow_pos hApos 1)
    have hA_le : yuAVal n d ≤ M ^ 2 := by
      have h := yuAVal_le_400 hn hd
      dsimp only [M]
      linarith
    have hpf : (p : ℝ) ^ f - 1 ≤ (p : ℝ) ^ f := by linarith
    calc covol ≤ yuAVal n d ^ (n - 1) * ((p : ℝ) ^ f - 1) * H_prod := h1
      _ ≤ (M ^ 2) ^ (n - 1) * (p : ℝ) ^ f * H_prod := by
          have hpow : yuAVal n d ^ (n - 1) ≤ (M ^ 2) ^ (n - 1) :=
            pow_le_pow_left₀ hApos.le hA_le _
          have hpf0 : 0 ≤ (p : ℝ) ^ f - 1 := by
            have : (1 : ℝ) ≤ (p : ℝ) ^ f := by
              exact_mod_cast Nat.one_le_pow f p hp.pos
            linarith
          gcongr
  have ht2 : ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
      ((yuQ p e : ℝ) * Real.sqrt (n : ℝ) * covol) ≤
      8 * (C₀ * Real.log (B : ℝ) * H_prod) := by
    have hq_le : (yuQ p e : ℝ) ≤ 4 * (e : ℝ) := by
      have h1 := yuQ_le_two_mul_yuRho hp he
      have h2 := yuRho_le_two_mul_e hp he
      linarith
    have hinv : 1 / ((f : ℝ) * Real.log (p : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le hlog2_pos hflog_ge)]
      nlinarith
    have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hdn_le : (d : ℝ) * (n : ℝ) ≤ M ^ 2 := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ n + 1 by omega)
      have hM_ge_d : (d : ℝ) ≤ M := by dsimp only [M]; nlinarith
      have hM_ge_n : (n : ℝ) ≤ M := by
        have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        dsimp only [M]; nlinarith
      rw [sq]
      exact mul_le_mul hM_ge_d hM_ge_n (Nat.cast_nonneg n) (by linarith)
    have hM1 : (1 : ℝ) ≤ M := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
      dsimp only [M]; nlinarith
    have hMpow : M ^ 2 * (M ^ 2) ^ (n - 1) ≤ M ^ (2 * n + 4) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ hM1 (by omega)
    by_cases hcov0 : 0 ≤ covol
    · calc ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
              ((yuQ p e : ℝ) * Real.sqrt (n : ℝ) * covol)
          = (1 / ((f : ℝ) * Real.log (p : ℝ))) * (yuQ p e : ℝ) *
              ((d : ℝ) * Real.sqrt (n : ℝ)) * covol := by ring
        _ ≤ 2 * (4 * (e : ℝ)) * ((d : ℝ) * (n : ℝ)) *
              ((M ^ 2) ^ (n - 1) * (p : ℝ) ^ f * H_prod) := by gcongr
        _ ≤ 2 * (4 * (e : ℝ)) * M ^ 2 *
              ((M ^ 2) ^ (n - 1) * (p : ℝ) ^ f * H_prod) := by gcongr
        _ = 8 * (M ^ 2 * (M ^ 2) ^ (n - 1)) * (e : ℝ) * (p : ℝ) ^ f * H_prod := by ring
        _ ≤ 8 * M ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f * H_prod := by gcongr
        _ = 8 * (M ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f * 1 * 1 * H_prod) := by ring
        _ ≤ 8 * (M ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
              Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) *
              Real.log (B : ℝ) * H_prod) := by gcongr
        _ = 8 * (C₀ * Real.log (B : ℝ) * H_prod) := by dsimp only [C₀]
    · have hlhs_neg : ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
          ((yuQ p e : ℝ) * Real.sqrt (n : ℝ) * covol) ≤ 0 := by
        have hpos1 : 0 ≤ (d : ℝ) / ((f : ℝ) * Real.log (p : ℝ)) := by positivity
        have hpos2 : 0 ≤ (yuQ p e : ℝ) * Real.sqrt (n : ℝ) := by positivity
        have hneg : (yuQ p e : ℝ) * Real.sqrt (n : ℝ) * covol ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpos2 (le_of_not_ge hcov0)
        exact mul_nonpos_of_nonneg_of_nonpos hpos1 hneg
      have hrhs_nn : 0 ≤ 8 * (C₀ * Real.log (B : ℝ) * H_prod) := by positivity
      linarith only [hlhs_neg, hrhs_nn]
  have htarget : yuTargetConst n d e f p * Real.log (B : ℝ) * H_prod =
      16 * (C₀ * Real.log (B : ℝ) * H_prod) := by
    rw [yuTargetConst_def]; dsimp only [C₀, M]; ring
  have hC0B_nn : 0 ≤ C₀ * Real.log (B : ℝ) * H_prod := by positivity
  rw [htarget, mul_add]
  linarith

end TargetConstAndBaseCases

section StepBoundLeft

private theorem yu_log_3N2_bound {n d B r ncard : ℕ} {δ cvol covol : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hcvol_pos : 0 < cvol) (hcovol_pos : 0 < covol)
    (hvr_le : cvol / covol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r)
    (hncard_le : (ncard : ℝ) ≤
      (1 + yuEps r) ^ r * cvol * yuU n d B r (cvol / covol) ^ r / covol) :
    let volRatio := cvol / covol
    let N := yuL0 n d B r volRatio * ncard
    2 * (d : ℝ) * Real.log (3 * (N : ℝ) ^ 2) ≤
      (5 / 1000 : ℝ) * (yuS0 d B : ℝ) * (yuT0 n d B r volRatio : ℝ) := by
  set volRatio := cvol / covol
  set N := yuL0 n d B r volRatio * ncard
  set S₀ := (yuS0 d B : ℝ)
  set T₀ := (yuT0 n d B r volRatio : ℝ)
  set U := yuU n d B r volRatio
  have hvr_pos : 0 < volRatio := div_pos hcvol_pos hcovol_pos
  have hY100 := yuY0_ge_100 (B := B) hn hd hr hδ hvr_pos hvr_le
  have hL102 := yuL0_le_102 hY100
  have hT0_10k := yuT0_ge_10000_mul_d_K (B := B) hn hd hr hδ hvr_pos hvr_le
  have hT0_42 := yuT0_ge_two_mul_d_FB3_pow (B := B) hn hd hr hδ hvr_pos hvr_le
  have hT0_pos : 0 < T₀ := Nat.cast_pos.mpr (yuT0_pos (B := B) hn hd hr hδ hvr_pos hvr_le)
  have hS0_ge : 572 * (d : ℝ) + 33 ≤ S₀ := by
    have h := Nat.cast_le (α := ℝ).mpr (yuS0_ge (d := d) (B := B))
    push_cast at h; exact h
  have hS0_pos : 0 < S₀ := Nat.cast_pos.mpr yuS0_pos
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hK13 : (13 : ℝ) ≤ (yuKSteps d r : ℝ) := by exact_mod_cast yuKSteps_ge_13 hd hr
  have hXpos : (0 : ℝ) < (yuXNat n d r : ℝ) :=
    Nat.cast_pos.mpr (yuXNat_pos (show 1 ≤ n by omega) hd)
  have hX1 : (1 : ℝ) ≤ (yuXNat n d r : ℝ) := by
    exact_mod_cast yuXNat_pos (show 1 ≤ n by omega) hd (r := r)
  have hU_nn : 0 ≤ U := (yuU_pos (B := B) hn hd hr hδ hvr_pos hvr_le).le
  have heps_lo : (3 / 4 : ℝ) ≤ (1 - yuEps r) ^ r := one_sub_yuEps_pow_ge (by omega)
  have heps_hi : (1 + yuEps r) ^ r ≤ 2 := one_add_yuEps_pow_le_two (by omega)
  have hfac2 : (2 : ℝ) ≤ (r.factorial : ℝ) := by
    have : 2 ≤ r.factorial := by
      calc 2 = Nat.factorial 2 := by decide
        _ ≤ r.factorial := Nat.factorial_le hr
    exact_mod_cast this
  have hXU : ((yuXNat n d r : ℝ) + 1) * U ≤ 2 * T₀ := by
    have hUeq : (yuXNat n d r : ℝ) * U = T₀ := by
      dsimp only [U, T₀]; rw [yuU_def, mul_div_cancel₀ _ hXpos.ne']
    have hU_le : U ≤ T₀ := by nlinarith
    linarith
  have hN_le : (N : ℝ) ≤ 4 * (d : ℝ) * S₀ * (2 * T₀) ^ r := by
    have hprod_le : (N : ℝ) ≤
        ((102 / 100 : ℝ) * yuY0 n d B r volRatio) *
          ((1 + yuEps r) ^ r * cvol * U ^ r / covol) := by
      dsimp only [N]; rw [Nat.cast_mul]
      exact mul_le_mul hL102 hncard_le (Nat.cast_nonneg _) (by positivity)
    have hYeq : yuY0 n d B r volRatio * ((1 + yuEps r) ^ r * cvol * U ^ r / covol) =
        2 * (d : ℝ) * S₀ * (((1 + yuEps r) ^ r / (1 - yuEps r) ^ r) *
          ((((yuXNat n d r : ℝ) + 1) * U) ^ r / (r.factorial : ℝ))) := by
      rw [yuY0_def, mul_pow]
      dsimp only [volRatio, S₀]
      have hfac_ne : (r.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos r)).ne'
      have heps_ne : (1 - yuEps r) ^ r ≠ 0 := by linarith
      field_simp [hcovol_pos.ne', hcvol_pos.ne', hfac_ne, heps_ne]
    have hratio_eps : (1 + yuEps r) ^ r / (1 - yuEps r) ^ r ≤ 8 / 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hpow_le : (((yuXNat n d r : ℝ) + 1) * U) ^ r / (r.factorial : ℝ) ≤
        (2 * T₀) ^ r / 2 := by
      have h1 : (((yuXNat n d r : ℝ) + 1) * U) ^ r ≤ (2 * T₀) ^ r :=
        pow_le_pow_left₀ (by positivity) hXU r
      exact div_le_div₀ (by positivity) h1 (by norm_num) hfac2
    calc (N : ℝ)
        ≤ (102 / 100 : ℝ) * (yuY0 n d B r volRatio *
            ((1 + yuEps r) ^ r * cvol * U ^ r / covol)) := by linarith
      _ = (102 / 100 : ℝ) * (2 * (d : ℝ) * S₀ *
            (((1 + yuEps r) ^ r / (1 - yuEps r) ^ r) *
              ((((yuXNat n d r : ℝ) + 1) * U) ^ r / (r.factorial : ℝ)))) := by rw [hYeq]
      _ ≤ (102 / 100 : ℝ) * (2 * (d : ℝ) * S₀ *
            ((8 / 3 : ℝ) * ((2 * T₀) ^ r / 2))) := by
            have h1 : 0 ≤ (1 + yuEps r) ^ r / (1 - yuEps r) ^ r := by
              exact div_nonneg (pow_nonneg (by linarith [yuEps_nonneg r]) r) (by linarith)
            gcongr
      _ = (272 / 100 : ℝ) * (d : ℝ) * S₀ * (2 * T₀) ^ r := by ring
      _ ≤ 4 * (d : ℝ) * S₀ * (2 * T₀) ^ r := by
            have hnn : 0 ≤ (d : ℝ) * S₀ * (2 * T₀) ^ r := by positivity
            linarith
  have hT0_10k' : 10000 * (d : ℝ) ≤ T₀ := by
    have hK1 : (1 : ℝ) ≤ (yuKSteps d r : ℝ) := by linarith only [hK13]
    calc 10000 * (d : ℝ) = 10000 * (d : ℝ) * 1 := by ring
      _ ≤ 10000 * (d : ℝ) * (yuKSteps d r : ℝ) := by gcongr
      _ ≤ T₀ := hT0_10k
  have hlog3N2 :
      Real.log (3 * (N : ℝ) ^ 2) ≤ 4 * Real.log S₀ + 2 * (r : ℝ) * Real.log (2 * T₀) := by
    by_cases hN0 : N = 0
    · simp only [hN0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Real.log_zero]
      have h1 : 0 ≤ Real.log S₀ := Real.log_nonneg (by linarith only [hS0_ge, hd1])
      have h2 : 0 ≤ Real.log (2 * T₀) := Real.log_nonneg (by linarith only [hT0_10k', hd1])
      positivity
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hsq : 3 * (N : ℝ) ^ 2 ≤ S₀ ^ 4 * (2 * T₀) ^ (2 * r) := by
        have h48 : 48 * (d : ℝ) ^ 2 ≤ S₀ ^ 2 := by
          have hdS : 7 * (d : ℝ) ≤ S₀ := by linarith only [hS0_ge, hd1]
          have hsqd : (7 * (d : ℝ)) ^ 2 ≤ S₀ ^ 2 := pow_le_pow_left₀ (by positivity) hdS 2
          nlinarith only [hsqd, sq_nonneg (d : ℝ)]
        calc 3 * (N : ℝ) ^ 2
            ≤ 3 * (4 * (d : ℝ) * S₀ * (2 * T₀) ^ r) ^ 2 := by gcongr
          _ = (48 * (d : ℝ) ^ 2) * S₀ ^ 2 * ((2 * T₀) ^ r) ^ 2 := by ring
          _ ≤ S₀ ^ 2 * S₀ ^ 2 * ((2 * T₀) ^ r) ^ 2 := by gcongr
          _ = S₀ ^ 4 * (2 * T₀) ^ (2 * r) := by rw [← pow_mul, mul_comm r 2]; ring
      calc Real.log (3 * (N : ℝ) ^ 2)
          ≤ Real.log (S₀ ^ 4 * (2 * T₀) ^ (2 * r)) :=
            Real.log_le_log (by positivity) hsq
        _ = Real.log (S₀ ^ 4) + Real.log ((2 * T₀) ^ (2 * r)) :=
            Real.log_mul (pow_pos hS0_pos 4).ne' (pow_pos (by linarith) _).ne'
        _ = 4 * Real.log S₀ + 2 * (r : ℝ) * Real.log (2 * T₀) := by
            rw [Real.log_pow, Real.log_pow]; push_cast; ring
  have hlogS0 : Real.log S₀ ≤ S₀ := by
    have := Real.log_le_sub_one_of_pos hS0_pos
    linarith only [this]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h2r_log : 2 * (r : ℝ) * Real.log (2 * T₀) ≤ T₀ := by
    have hsplit : 2 * T₀ = (8 * (r : ℝ)) * (T₀ / (4 * (r : ℝ))) := by field_simp; ring
    have hlog1 : Real.log (8 * (r : ℝ)) ≤ 8 * (r : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 8 * (r : ℝ))
      linarith only [this]
    have hlog2 : Real.log (T₀ / (4 * (r : ℝ))) ≤ T₀ / (4 * (r : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < T₀ / (4 * (r : ℝ)))
      linarith only [this]
    have hlogT : Real.log (2 * T₀) ≤ 8 * (r : ℝ) + T₀ / (4 * (r : ℝ)) := by
      rw [hsplit, Real.log_mul (by positivity) (by positivity)]
      linarith only [hlog1, hlog2]
    have h16r2 : 16 * (r : ℝ) ^ 2 ≤ T₀ / 2 := by
      have hK3r : (3 * r : ℝ) ≤ (yuKSteps d r : ℝ) := by
        have := yuKSteps_ge_three_mul_add_four hd hr
        exact_mod_cast (show 3 * r ≤ yuKSteps d r by omega)
      have hFB3 : (45 : ℝ) * (d : ℝ) * (yuKSteps d r : ℝ) ≤ (yuFB3 d r : ℝ) := by
        exact_mod_cast yuFB3_ge (d := d) (r := r)
      have hr_le_42 : (r : ℝ) ≤ (42 : ℝ) ^ r := by
        have hnat : r ≤ 42 ^ r := le_trans (Nat.lt_two_pow_self.le)
          (Nat.pow_le_pow_left (by omega) r)
        exact_mod_cast hnat
      have hFB3_ge : 135 * (r : ℝ) ≤ (yuFB3 d r : ℝ) := by
        calc 135 * (r : ℝ) = 45 * 1 * (3 * (r : ℝ)) := by ring
          _ ≤ 45 * (d : ℝ) * (yuKSteps d r : ℝ) := by gcongr
          _ ≤ (yuFB3 d r : ℝ) := hFB3
      have hprod : 2 * (1 : ℝ) * (135 * (r : ℝ)) * (r : ℝ) ≤
          2 * (d : ℝ) * (yuFB3 d r : ℝ) * (42 : ℝ) ^ r := by gcongr
      have hsq : 32 * (r : ℝ) ^ 2 ≤ 2 * (1 : ℝ) * (135 * (r : ℝ)) * (r : ℝ) := by
        have hr2 : 0 ≤ (r : ℝ) ^ 2 := sq_nonneg _
        have : 2 * (1 : ℝ) * (135 * (r : ℝ)) * (r : ℝ) = 270 * (r : ℝ) ^ 2 := by ring
        linarith only [this, hr2]
      linarith only [hsq, hprod, hT0_42]
    have hmul :
        2 * (r : ℝ) * (8 * (r : ℝ) + T₀ / (4 * (r : ℝ))) =
          16 * (r : ℝ) ^ 2 + T₀ / 2 := by
      field_simp; ring
    have hle : 2 * (r : ℝ) * Real.log (2 * T₀) ≤ 16 * (r : ℝ) ^ 2 + T₀ / 2 := by
      calc 2 * (r : ℝ) * Real.log (2 * T₀)
          ≤ 2 * (r : ℝ) * (8 * (r : ℝ) + T₀ / (4 * (r : ℝ))) := by gcongr
        _ = 16 * (r : ℝ) ^ 2 + T₀ / 2 := hmul
    linarith only [hle, h16r2]
  have h1 : 2 * (d : ℝ) * (4 * Real.log S₀) ≤ (1 / 1000 : ℝ) * S₀ * T₀ := by
    have hrat : (8 / 10000 : ℝ) ≤ (1 / 1000 : ℝ) := by norm_num
    calc 2 * (d : ℝ) * (4 * Real.log S₀)
        ≤ 2 * (d : ℝ) * (4 * S₀) := by gcongr
      _ = (8 / 10000 : ℝ) * S₀ * (10000 * (d : ℝ)) := by ring
      _ ≤ (1 / 1000 : ℝ) * S₀ * T₀ := by gcongr
  have h2 : 2 * (d : ℝ) * (2 * (r : ℝ) * Real.log (2 * T₀)) ≤
      (4 / 1000 : ℝ) * S₀ * T₀ := by
    have hS_ge : 500 * (d : ℝ) ≤ S₀ := by linarith only [hS0_ge, hd1]
    calc 2 * (d : ℝ) * (2 * (r : ℝ) * Real.log (2 * T₀))
        ≤ 2 * (d : ℝ) * T₀ := by gcongr
      _ = (4 / 1000 : ℝ) * (500 * (d : ℝ)) * T₀ := by ring
      _ ≤ (4 / 1000 : ℝ) * S₀ * T₀ := by gcongr
  have h3 : 2 * (d : ℝ) * Real.log (3 * (N : ℝ) ^ 2) ≤
      2 * (d : ℝ) * (4 * Real.log S₀ + 2 * (r : ℝ) * Real.log (2 * T₀)) := by gcongr
  linarith only [h1, h2, h3]

private theorem yu_log_S_add_kF_bound {d B r k : ℕ} (hd : 1 ≤ d) (hk : k ≤ yuKSteps d r) :
    Real.log (Real.exp 1 * ((yuS d B k : ℝ) + (yuKF B : ℝ)) / (yuKF B : ℝ)) ≤
      (7 / 10 : ℝ) * (yuLLogNat d r : ℝ) := by
  set kF := yuKF B
  set K := yuKSteps d r
  have hkF2 : 2 ≤ kF := yuKF_ge_two B
  have hkF_pos : (0 : ℝ) < (kF : ℝ) := by exact_mod_cast (show 0 < kF by omega)
  have hS0_le : yuS0 d B ≤ 319 * d * kF := by
    rw [yuS0_def]
    have h33 : 33 ≤ 33 * d * kF := by nlinarith
    change 286 * d * kF + 33 ≤ 319 * d * kF
    linarith
  have hSk_le : yuS d B k ≤ 2 ^ K * (319 * d * kF) := by
    calc yuS d B k ≤ yuS d B K := yuS_mono hk
      _ = 2 ^ K * yuS0 d B := by rw [yuS_def]
      _ ≤ 2 ^ K * (319 * d * kF) := Nat.mul_le_mul_left _ hS0_le
  have hsum_le : yuS d B k + kF ≤ 2 ^ (K + 1) * (319 * d) * kF := by
    have hkF_le : kF ≤ 2 ^ K * (319 * d * kF) := by
      have h1 : 1 ≤ 2 ^ K * (319 * d) := by
        have := Nat.one_le_pow K 2 (by omega)
        nlinarith
      calc kF = 1 * kF := (one_mul kF).symm
        _ ≤ (2 ^ K * (319 * d)) * kF := Nat.mul_le_mul_right kF h1
        _ = 2 ^ K * (319 * d * kF) := by ring
    have h2 : 2 ^ (K + 1) * (319 * d) * kF = 2 * (2 ^ K * (319 * d * kF)) := by
      rw [pow_succ']; ring
    omega
  have h319 : 319 * d ≤ 2 ^ Nat.clog 2 (319 * d) := Nat.le_pow_clog one_lt_two _
  have hexp4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
    have := exp_one_lt_272_div_100; norm_num at this ⊢; linarith
  have hinside : Real.exp 1 * ((yuS d B k : ℝ) + (kF : ℝ)) / (kF : ℝ) ≤
      (2 : ℝ) ^ yuLLogNat d r := by
    rw [div_le_iff₀ hkF_pos, yuLLogNat_def]
    have hsumR : (yuS d B k : ℝ) + (kF : ℝ) ≤
        (2 : ℝ) ^ (K + 1) * (319 * d : ℕ) * (kF : ℝ) := by exact_mod_cast hsum_le
    have h319R : ((319 * d : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (319 * d) := by
      exact_mod_cast h319
    calc Real.exp 1 * ((yuS d B k : ℝ) + (kF : ℝ))
        ≤ (2 : ℝ) ^ 2 * ((2 : ℝ) ^ (K + 1) * ((319 * d : ℕ) : ℝ) * (kF : ℝ)) := by
            gcongr
      _ ≤ (2 : ℝ) ^ 2 *
            ((2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ Nat.clog 2 (319 * d) * (kF : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (K + Nat.clog 2 (319 * d) + 3) * (kF : ℝ) := by
            have heq : (2 : ℝ) ^ 2 * ((2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ Nat.clog 2 (319 * d)) =
                (2 : ℝ) ^ (2 + (K + 1) + Nat.clog 2 (319 * d)) := by
              rw [pow_add, pow_add]; ring
            have hexp_eq : 2 + (K + 1) + Nat.clog 2 (319 * d) =
                K + Nat.clog 2 (319 * d) + 3 := by omega
            calc (2 : ℝ) ^ 2 *
                    ((2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ Nat.clog 2 (319 * d) * (kF : ℝ))
                = ((2 : ℝ) ^ 2 * ((2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ Nat.clog 2 (319 * d))) *
                    (kF : ℝ) := by ring
              _ = (2 : ℝ) ^ (K + Nat.clog 2 (319 * d) + 3) * (kF : ℝ) := by rw [heq, hexp_eq]
  have hpos : 0 < Real.exp 1 * ((yuS d B k : ℝ) + (kF : ℝ)) / (kF : ℝ) := by positivity
  calc Real.log (Real.exp 1 * ((yuS d B k : ℝ) + (kF : ℝ)) / (kF : ℝ))
      ≤ Real.log ((2 : ℝ) ^ yuLLogNat d r) := Real.log_le_log hpos hinside
    _ = (yuLLogNat d r : ℝ) * Real.log 2 := Real.log_pow 2 _
    _ ≤ (yuLLogNat d r : ℝ) * (7 / 10 : ℝ) := by gcongr; exact log_two_lt_seven_tenths.le
    _ = (7 / 10 : ℝ) * (yuLLogNat d r : ℝ) := by ring

private theorem yu_log_W_bound {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r) (hB : 3 ≤ B)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    let T₀ := yuT0 n d B r volRatio
    let U := yuU n d B r volRatio
    let W := 2 * (B : ℝ) * U / δ
    Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ))) ≤
      (3 / 2 : ℝ) * (yuKF B : ℝ) := by
  set T₀ := yuT0 n d B r volRatio
  set U := yuU n d B r volRatio
  set W := 2 * (B : ℝ) * U / δ
  have hT0_pos : (0 : ℝ) < (T₀ : ℝ) :=
    Nat.cast_pos.mpr (yuT0_pos (B := B) hn hd hr hδ hvr_pos hvr_le)
  have hXpos : (0 : ℝ) < (yuXNat n d r : ℝ) :=
    Nat.cast_pos.mpr (yuXNat_pos (show 1 ≤ n by omega) hd)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hU_pos : 0 < U := yuU_pos (B := B) hn hd hr hδ hvr_pos hvr_le
  have hUeq : (T₀ : ℝ) = (yuXNat n d r : ℝ) * U := by
    dsimp only [U, T₀]; rw [yuU_def, mul_div_cancel₀ _ hXpos.ne']
  have hXδ : 84 * (r : ℝ) * (n : ℝ) ≤ (yuXNat n d r : ℝ) * δ :=
    yuXNat_mul_delta_ge hd hr hδ
  have hterm_le : ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ) ≤ (B : ℝ) / 2 := by
    have hsimp : ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ) =
        2 * ((r - 1 : ℕ) : ℝ) * (B : ℝ) / ((yuXNat n d r : ℝ) * δ) := by
      dsimp only [W]; rw [hUeq]; field_simp [hδ_pos.ne', hU_pos.ne', hXpos.ne']
    rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have h4 : 4 * ((r - 1 : ℕ) : ℝ) ≤ (yuXNat n d r : ℝ) * δ := by nlinarith
    nlinarith
  have h1B : 1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ) ≤ (B : ℝ) := by
    have hB3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hpos : 0 < Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ)) := by positivity
  calc Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ)))
      ≤ Real.log (Real.exp 1 * (B : ℝ)) := Real.log_le_log hpos (by gcongr)
    _ = 1 + Real.log (B : ℝ) := by
        rw [Real.log_mul (Real.exp_pos 1).ne' hBpos.ne', Real.log_exp]
    _ ≤ (3 / 2 : ℝ) * (yuKF B : ℝ) := by
        have hkF2 : (2 : ℝ) ≤ (yuKF B : ℝ) := by exact_mod_cast yuKF_ge_two B
        have hlogB := log_le_yuKF B
        linarith

/-- Left branch of `hstep_bound`: the combined Siegel and extrapolation log-bounds are strictly
less than `S_k * M_k * yuRho - 2 * L₀ * yuRho`. -/
theorem yu_step_bound_left {n d e f p B r ncard : ℕ} {δ cvol covol : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hp : p.Prime) (hB : 3 ≤ B)
    (hr : 2 ≤ r) (hδ : 1 / (d : ℝ) ≤ δ) (hcvol_pos : 0 < cvol) (hcovol_pos : 0 < covol)
    (hvr_le : cvol / covol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r)
    (hncard_le : (ncard : ℝ) ≤
      (1 + yuEps r) ^ r * cvol * yuU n d B r (cvol / covol) ^ r / covol) :
    let volRatio := cvol / covol
    let L₀ := yuL0 n d B r volRatio
    let T₀ := yuT0 n d B r volRatio
    let U := yuU n d B r volRatio
    let kF := yuKF B
    let q := yuQ p e
    let W : ℝ := 2 * (B : ℝ) * U / δ
    let N : ℕ := L₀ * ncard
    let A_siegel : ℝ :=
      (Nat.lcmUpto kF : ℝ) ^ T₀ *
        (Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF) *
        (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ))) ^ T₀ *
        Real.exp (2 * (d : ℝ) * (q : ℝ) * (yuS d B 0 : ℝ) * (n : ℝ) * U)
    ∀ k < yuKSteps d r,
      ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
        (Real.log (3 * (N : ℝ) ^ 2 * A_siegel) +
          (T₀ : ℝ) * Real.log (Nat.lcmUpto kF : ℝ) +
          ((L₀ + kF : ℕ) : ℝ) *
            Real.log (Real.exp 1 * ((yuS d B (k + 1) : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
          (T₀ : ℝ) * Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ))) +
          2 * (q : ℝ) * (yuS d B (k + 1) : ℝ) * (n : ℝ) * U) <
        (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) * yuRho p e -
          2 * (L₀ : ℝ) * yuRho p e := by
  intro volRatio L₀ T₀ U kF q W N A_siegel k hk
  have hvr_pos : 0 < volRatio := div_pos hcvol_pos hcovol_pos
  have hrho_pos : 0 < yuRho p e := yuRho_pos hp he
  have hflog_pos : 0 < (f : ℝ) * Real.log (p : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hf) (Real.log_pos (by exact_mod_cast hp.one_lt))
  have hT0_pos : (0 : ℝ) < (T₀ : ℝ) :=
    Nat.cast_pos.mpr (yuT0_pos (B := B) hn hd hr hδ hvr_pos hvr_le)
  have hU_pos : 0 < U := yuU_pos (B := B) hn hd hr hδ hvr_pos hvr_le
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hkF_pos : (0 : ℝ) < (kF : ℝ) := by
    exact_mod_cast (show 0 < kF by have := yuKF_ge_two B; omega)
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto kF : ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos kF)
  have hA_pos : 0 < A_siegel := by dsimp only [A_siegel]; positivity
  -- Split `log (3 * N^2 * A_siegel)` cleanly (handle `N = 0` via `log 0 = 0`).
  have hlog_Asiegel : Real.log (3 * (N : ℝ) ^ 2 * A_siegel) ≤
      Real.log (3 * (N : ℝ) ^ 2) +
        (T₀ : ℝ) * Real.log (Nat.lcmUpto kF : ℝ) +
        ((L₀ + kF : ℕ) : ℝ) *
          Real.log (Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
        (T₀ : ℝ) * Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ))) +
        2 * (d : ℝ) * (q : ℝ) * (yuS d B 0 : ℝ) * (n : ℝ) * U := by
    have hlogA_eq : Real.log A_siegel =
        (T₀ : ℝ) * Real.log (Nat.lcmUpto kF : ℝ) +
          ((L₀ + kF : ℕ) : ℝ) *
            Real.log (Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
          (T₀ : ℝ) * Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ))) +
          2 * (d : ℝ) * (q : ℝ) * (yuS d B 0 : ℝ) * (n : ℝ) * U := by
      dsimp only [A_siegel]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
    by_cases hN0 : N = 0
    · simp only [hN0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_mul, Real.log_zero, zero_add]
      have h1 : 0 ≤ Real.log (Nat.lcmUpto kF : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.lcmUpto_pos kF)
      have h2 : 0 ≤ Real.log (Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) := by
        apply Real.log_nonneg
        rw [one_le_div hkF_pos]
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hS0 : (0 : ℝ) ≤ (yuS d B 0 : ℝ) := Nat.cast_nonneg _
        calc (kF : ℝ) = 1 * (kF : ℝ) := (one_mul _).symm
          _ ≤ Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) := by gcongr; linarith only [hS0]
      have h3 : 0 ≤ Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ))) := by
        apply Real.log_nonneg
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hWnn : 0 ≤ ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ) := by positivity
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ)) := by
                gcongr; linarith only [hWnn]
      positivity
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      rw [Real.log_mul (by positivity) hA_pos.ne', hlogA_eq]
      linarith
  -- Bound the four non-`q` log terms by `(7 / 50) * S₀ * T₀` after multiplying by `2 * d`.
  have hB4 := yu_log_3N2_bound (B := B) hn hd hr hδ hcvol_pos hcovol_pos hvr_le hncard_le
  have hlcm := log_lcmUpto_le kF
  have hlogW := yu_log_W_bound hn hd hr hB hδ hvr_pos hvr_le
  have hlogS0 := yu_log_S_add_kF_bound (B := B) hd (Nat.zero_le (yuKSteps d r))
  have hlogSk1 := yu_log_S_add_kF_bound (B := B) hd (show k + 1 ≤ yuKSteps d r by omega)
  have hS0_ge_kF : 286 * (d : ℝ) * (kF : ℝ) ≤ (yuS0 d B : ℝ) := by
    rw [yuS0_def]; push_cast; linarith
  have hL0FB3 : (L₀ : ℝ) * (yuFB3 d r : ℝ) ≤ (yuS0 d B : ℝ) * (T₀ : ℝ) :=
    yuS0_mul_yuT0_ge n d B r volRatio
  have hT0_10k := yuT0_ge_10000_mul_d_K (B := B) hn hd hr hδ hvr_pos hvr_le
  have hkF_T : (14 / 10 : ℝ) * (yuLLogNat d r : ℝ) ≤ (2 / 10 : ℝ) * (T₀ : ℝ) := by
    have hL2K : (yuLLogNat d r : ℝ) ≤ 2 * (yuKSteps d r : ℝ) + 12 := by
      exact_mod_cast yuLLogNat_le_two_mul_K_add d r
    have hK13 : (13 : ℝ) ≤ (yuKSteps d r : ℝ) := by exact_mod_cast yuKSteps_ge_13 hd hr
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h10k : 10000 * (yuKSteps d r : ℝ) ≤ (T₀ : ℝ) := by
      calc 10000 * (yuKSteps d r : ℝ) = 10000 * 1 * (yuKSteps d r : ℝ) := by ring
        _ ≤ 10000 * (d : ℝ) * (yuKSteps d r : ℝ) := by gcongr
        _ ≤ (T₀ : ℝ) := hT0_10k
    linarith only [hL2K, hK13, h10k]
  set nonQ : ℝ :=
    Real.log (3 * (N : ℝ) ^ 2) +
      2 * (T₀ : ℝ) * Real.log (Nat.lcmUpto kF : ℝ) +
      ((L₀ + kF : ℕ) : ℝ) *
        (Real.log (Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
          Real.log (Real.exp 1 * ((yuS d B (k + 1) : ℝ) + (kF : ℝ)) / (kF : ℝ))) +
      2 * (T₀ : ℝ) * Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ)))
  have hnonQ_bound : 2 * (d : ℝ) * nonQ + 2 * (L₀ : ℝ) ≤
      (7 / 50 : ℝ) * (yuS0 d B : ℝ) * (T₀ : ℝ) := by
    have hB1 : 2 * (d : ℝ) * (2 * (T₀ : ℝ) * Real.log (Nat.lcmUpto kF : ℝ)) ≤
        (116 / 10 : ℝ) * (d : ℝ) * (kF : ℝ) * (T₀ : ℝ) := by
      calc 2 * (d : ℝ) * (2 * (T₀ : ℝ) * Real.log (Nat.lcmUpto kF : ℝ))
          ≤ 2 * (d : ℝ) * (2 * (T₀ : ℝ) * ((29 / 10 : ℝ) * (kF : ℝ))) := by gcongr
        _ = (116 / 10 : ℝ) * (d : ℝ) * (kF : ℝ) * (T₀ : ℝ) := by ring
    have hB2 : 2 * (d : ℝ) *
        (2 * (T₀ : ℝ) *
          Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ)))) ≤
        6 * (d : ℝ) * (kF : ℝ) * (T₀ : ℝ) := by
      calc 2 * (d : ℝ) *
            (2 * (T₀ : ℝ) *
              Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ))))
          ≤ 2 * (d : ℝ) * (2 * (T₀ : ℝ) * ((3 / 2 : ℝ) * (kF : ℝ))) := by gcongr
        _ = 6 * (d : ℝ) * (kF : ℝ) * (T₀ : ℝ) := by ring
    have hCsum : Real.log (Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
        Real.log (Real.exp 1 * ((yuS d B (k + 1) : ℝ) + (kF : ℝ)) / (kF : ℝ)) ≤
        (14 / 10 : ℝ) * (yuLLogNat d r : ℝ) := by linarith only [hlogS0, hlogSk1]
    have hB3_kF : 2 * (d : ℝ) * ((kF : ℝ) * ((14 / 10 : ℝ) * (yuLLogNat d r : ℝ))) ≤
        (4 / 10 : ℝ) * (d : ℝ) * (kF : ℝ) * (T₀ : ℝ) := by
      calc 2 * (d : ℝ) * ((kF : ℝ) * ((14 / 10 : ℝ) * (yuLLogNat d r : ℝ)))
          ≤ 2 * (d : ℝ) * ((kF : ℝ) * ((2 / 10 : ℝ) * (T₀ : ℝ))) := by gcongr
        _ = (4 / 10 : ℝ) * (d : ℝ) * (kF : ℝ) * (T₀ : ℝ) := by ring
    have hB3_L0 : 2 * (d : ℝ) * ((L₀ : ℝ) * ((14 / 10 : ℝ) * (yuLLogNat d r : ℝ))) +
        2 * (L₀ : ℝ) ≤ (63 / 1000 : ℝ) * (yuS0 d B : ℝ) * (T₀ : ℝ) := by
      have hF : (28 / 10 : ℝ) * (d : ℝ) * (yuLLogNat d r : ℝ) + 2 ≤
          (63 / 1000 : ℝ) * (yuFB3 d r : ℝ) := by
        rw [yuFB3_def]; push_cast
        have hnn : (0 : ℝ) ≤ (d : ℝ) * (yuLLogNat d r : ℝ) := by positivity
        linarith only [hnn]
      have hL0nn : (0 : ℝ) ≤ (L₀ : ℝ) := Nat.cast_nonneg L₀
      calc 2 * (d : ℝ) * ((L₀ : ℝ) * ((14 / 10 : ℝ) * (yuLLogNat d r : ℝ))) +
            2 * (L₀ : ℝ)
          = (L₀ : ℝ) * ((28 / 10 : ℝ) * (d : ℝ) * (yuLLogNat d r : ℝ) + 2) := by ring
        _ ≤ (L₀ : ℝ) * ((63 / 1000 : ℝ) * (yuFB3 d r : ℝ)) := by gcongr
        _ = (63 / 1000 : ℝ) * ((L₀ : ℝ) * (yuFB3 d r : ℝ)) := by ring
        _ ≤ (63 / 1000 : ℝ) * ((yuS0 d B : ℝ) * (T₀ : ℝ)) := by gcongr
        _ = (63 / 1000 : ℝ) * (yuS0 d B : ℝ) * (T₀ : ℝ) := by ring
    have hB12kF : 18 * (d : ℝ) * (kF : ℝ) * (T₀ : ℝ) ≤
        (63 / 1000 : ℝ) * (yuS0 d B : ℝ) * (T₀ : ℝ) := by
      have hrat : (18 / 286 : ℝ) ≤ (63 / 1000 : ℝ) := by norm_num
      calc 18 * (d : ℝ) * (kF : ℝ) * (T₀ : ℝ)
          = (18 / 286 : ℝ) * (286 * (d : ℝ) * (kF : ℝ)) * (T₀ : ℝ) := by ring
        _ ≤ (63 / 1000 : ℝ) * (yuS0 d B : ℝ) * (T₀ : ℝ) := by gcongr
    have hCsplit : 2 * (d : ℝ) * (((L₀ + kF : ℕ) : ℝ) *
        (Real.log (Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
          Real.log (Real.exp 1 * ((yuS d B (k + 1) : ℝ) + (kF : ℝ)) / (kF : ℝ)))) ≤
        2 * (d : ℝ) * ((L₀ : ℝ) * ((14 / 10 : ℝ) * (yuLLogNat d r : ℝ))) +
          2 * (d : ℝ) * ((kF : ℝ) * ((14 / 10 : ℝ) * (yuLLogNat d r : ℝ))) := by
      calc 2 * (d : ℝ) * (((L₀ + kF : ℕ) : ℝ) *
              (Real.log (Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
                Real.log (Real.exp 1 * ((yuS d B (k + 1) : ℝ) + (kF : ℝ)) / (kF : ℝ))))
          ≤ 2 * (d : ℝ) *
              (((L₀ + kF : ℕ) : ℝ) * ((14 / 10 : ℝ) * (yuLLogNat d r : ℝ))) := by
              gcongr
        _ = 2 * (d : ℝ) * ((L₀ : ℝ) * ((14 / 10 : ℝ) * (yuLLogNat d r : ℝ))) +
              2 * (d : ℝ) * ((kF : ℝ) * ((14 / 10 : ℝ) * (yuLLogNat d r : ℝ))) := by
              push_cast; ring
    have hST0 : 0 ≤ (yuS0 d B : ℝ) * (T₀ : ℝ) := by positivity
    dsimp only [nonQ]
    linarith only [hB4, hB1, hB2, hB3_kF, hB3_L0, hB12kF, hCsplit, hST0]
  have hnonQ_nn : 0 ≤ nonQ := by
    have h1 : 0 ≤ Real.log (Nat.lcmUpto kF : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.lcmUpto_pos kF)
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : 0 ≤ Real.log (Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) := by
      apply Real.log_nonneg; rw [one_le_div hkF_pos]
      have hS0 : (0 : ℝ) ≤ (yuS d B 0 : ℝ) := Nat.cast_nonneg _
      calc (kF : ℝ) = 1 * (kF : ℝ) := (one_mul _).symm
        _ ≤ Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) := by gcongr; linarith only [hS0]
    have h3 :
        0 ≤ Real.log (Real.exp 1 * ((yuS d B (k + 1) : ℝ) + (kF : ℝ)) / (kF : ℝ)) := by
      apply Real.log_nonneg; rw [one_le_div hkF_pos]
      have hSk : (0 : ℝ) ≤ (yuS d B (k + 1) : ℝ) := Nat.cast_nonneg _
      calc (kF : ℝ) = 1 * (kF : ℝ) := (one_mul _).symm
        _ ≤ Real.exp 1 * ((yuS d B (k + 1) : ℝ) + (kF : ℝ)) := by gcongr; linarith only [hSk]
    have h4 : 0 ≤ Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ))) := by
      apply Real.log_nonneg
      have hWnn : 0 ≤ ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ) := by positivity
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ)) := by
              gcongr; linarith only [hWnn]
    have h5 : 0 ≤ Real.log (3 * (N : ℝ) ^ 2) := by
      by_cases hN0 : N = 0
      · simp [hN0]
      · apply Real.log_nonneg
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
        have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
          simpa using pow_le_pow_left₀ (by norm_num) hN1 2
        linarith only [hNsq]
    dsimp only [nonQ]
    positivity
  -- Combine non-`q` and `q` terms, dividing by `yuRho p e`.
  have hinv_rho : 1 / (yuRho p e * (f : ℝ) * Real.log (p : ℝ)) < 2 :=
    one_div_yuRho_mul_log_lt_two hp he hf
  have hq_rho : (q : ℝ) / (yuRho p e * (f : ℝ) * Real.log (p : ℝ)) < 3 :=
    yuQ_div_yuRho_mul_log_lt_three hp he hf
  have hSk_eq : (yuS d B k : ℝ) = (2 : ℝ) ^ k * (yuS0 d B : ℝ) := by
    rw [yuS_def]; push_cast; rfl
  have hSk1_eq : (yuS d B (k + 1) : ℝ) = 2 * (yuS d B k : ℝ) := by
    rw [yuS_def, yuS_def, pow_succ']; push_cast; ring
  have hSkMk : (7 / 50 : ℝ) * (yuS0 d B : ℝ) * (T₀ : ℝ) +
      3 * (d : ℝ) * (2 * (d : ℝ) * (yuS d B 0 : ℝ) + 2 * (yuS d B (k + 1) : ℝ)) *
        (n : ℝ) * U <
      (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) := by
    have hM := yuM_gt (n := n) (d := d) (B := B) (r := r) (volRatio := volRatio) k
    have hSk_pos : (0 : ℝ) < (yuS d B k : ℝ) := Nat.cast_pos.mpr (yuS_pos d B k)
    have hmul := mul_lt_mul_of_pos_left hM hSk_pos
    have hsimp : (yuS d B k : ℝ) *
        ((7 / 50 : ℝ) * (T₀ : ℝ) / (2 : ℝ) ^ k +
          3 * (d : ℝ) * (2 * (d : ℝ) / (2 : ℝ) ^ k + 4) * (n : ℝ) * U) =
        (7 / 50 : ℝ) * (yuS0 d B : ℝ) * (T₀ : ℝ) +
          3 * (d : ℝ) * (2 * (d : ℝ) * (yuS d B 0 : ℝ) + 2 * (yuS d B (k + 1) : ℝ)) *
            (n : ℝ) * U := by
      rw [yuS_zero, hSk1_eq, hSk_eq]
      have h2k : (2 : ℝ) ^ k ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne'
      field_simp [h2k]; ring
    linarith only [hmul, hsimp]
  have hdiv_lt :
      ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
        (nonQ + 2 * (d : ℝ) * (q : ℝ) * (yuS d B 0 : ℝ) * (n : ℝ) * U +
          2 * (q : ℝ) * (yuS d B (k + 1) : ℝ) * (n : ℝ) * U) / yuRho p e +
        2 * (L₀ : ℝ) <
      (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) := by
    have hrew1 : ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) * nonQ / yuRho p e =
        (1 / (yuRho p e * (f : ℝ) * Real.log (p : ℝ))) * ((d : ℝ) * nonQ) := by
      field_simp [hrho_pos.ne', hflog_pos.ne']
    have hrew2 : ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
        (2 * (d : ℝ) * (q : ℝ) * (yuS d B 0 : ℝ) * (n : ℝ) * U +
          2 * (q : ℝ) * (yuS d B (k + 1) : ℝ) * (n : ℝ) * U) / yuRho p e =
        ((q : ℝ) / (yuRho p e * (f : ℝ) * Real.log (p : ℝ))) *
          ((d : ℝ) * (2 * (d : ℝ) * (yuS d B 0 : ℝ) + 2 * (yuS d B (k + 1) : ℝ)) *
            (n : ℝ) * U) := by
      field_simp [hrho_pos.ne', hflog_pos.ne']
    have hpart1 : (1 / (yuRho p e * (f : ℝ) * Real.log (p : ℝ))) * ((d : ℝ) * nonQ) ≤
        2 * (d : ℝ) * nonQ := by
      have hd_nonQ : 0 ≤ (d : ℝ) * nonQ := mul_nonneg (Nat.cast_nonneg d) hnonQ_nn
      calc (1 / (yuRho p e * (f : ℝ) * Real.log (p : ℝ))) * ((d : ℝ) * nonQ)
          ≤ 2 * ((d : ℝ) * nonQ) := mul_le_mul_of_nonneg_right hinv_rho.le hd_nonQ
        _ = 2 * (d : ℝ) * nonQ := by ring
    have hpart2 : ((q : ℝ) / (yuRho p e * (f : ℝ) * Real.log (p : ℝ))) *
        ((d : ℝ) * (2 * (d : ℝ) * (yuS d B 0 : ℝ) + 2 * (yuS d B (k + 1) : ℝ)) *
          (n : ℝ) * U) ≤
        3 * (d : ℝ) * (2 * (d : ℝ) * (yuS d B 0 : ℝ) + 2 * (yuS d B (k + 1) : ℝ)) *
          (n : ℝ) * U := by
      have hnn : 0 ≤ (d : ℝ) * (2 * (d : ℝ) * (yuS d B 0 : ℝ) +
          2 * (yuS d B (k + 1) : ℝ)) * (n : ℝ) * U := by positivity
      calc ((q : ℝ) / (yuRho p e * (f : ℝ) * Real.log (p : ℝ))) *
            ((d : ℝ) * (2 * (d : ℝ) * (yuS d B 0 : ℝ) + 2 * (yuS d B (k + 1) : ℝ)) *
              (n : ℝ) * U)
          ≤ 3 * ((d : ℝ) * (2 * (d : ℝ) * (yuS d B 0 : ℝ) + 2 * (yuS d B (k + 1) : ℝ)) *
              (n : ℝ) * U) := mul_le_mul_of_nonneg_right hq_rho.le hnn
        _ = 3 * (d : ℝ) * (2 * (d : ℝ) * (yuS d B 0 : ℝ) + 2 * (yuS d B (k + 1) : ℝ)) *
              (n : ℝ) * U := by ring
    have hsplit_all :
        ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
          (nonQ + 2 * (d : ℝ) * (q : ℝ) * (yuS d B 0 : ℝ) * (n : ℝ) * U +
            2 * (q : ℝ) * (yuS d B (k + 1) : ℝ) * (n : ℝ) * U) / yuRho p e =
        ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) * nonQ / yuRho p e +
          ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
            (2 * (d : ℝ) * (q : ℝ) * (yuS d B 0 : ℝ) * (n : ℝ) * U +
              2 * (q : ℝ) * (yuS d B (k + 1) : ℝ) * (n : ℝ) * U) / yuRho p e := by ring
    rw [hsplit_all, hrew1, hrew2]
    linarith only [hpart1, hpart2, hnonQ_bound, hSkMk]
  have hlhs_le :
      Real.log (3 * (N : ℝ) ^ 2 * A_siegel) +
        (T₀ : ℝ) * Real.log (Nat.lcmUpto kF : ℝ) +
        ((L₀ + kF : ℕ) : ℝ) *
          Real.log (Real.exp 1 * ((yuS d B (k + 1) : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
        (T₀ : ℝ) * Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ))) +
        2 * (q : ℝ) * (yuS d B (k + 1) : ℝ) * (n : ℝ) * U ≤
      nonQ + 2 * (d : ℝ) * (q : ℝ) * (yuS d B 0 : ℝ) * (n : ℝ) * U +
        2 * (q : ℝ) * (yuS d B (k + 1) : ℝ) * (n : ℝ) * U := by
    dsimp only [nonQ]
    linarith
  have hmul_rho :
      ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
        (nonQ + 2 * (d : ℝ) * (q : ℝ) * (yuS d B 0 : ℝ) * (n : ℝ) * U +
          2 * (q : ℝ) * (yuS d B (k + 1) : ℝ) * (n : ℝ) * U) <
      (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) * yuRho p e -
        2 * (L₀ : ℝ) * yuRho p e := by
    have h1 := mul_lt_mul_of_pos_right hdiv_lt hrho_pos
    rw [add_mul, div_mul_cancel₀ _ hrho_pos.ne'] at h1
    linarith
  have hcoeff_nn : 0 ≤ (d : ℝ) / ((f : ℝ) * Real.log (p : ℝ)) := by positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlhs_le hcoeff_nn) hmul_rho

end StepBoundLeft

section StepBoundRight

private theorem hundred_mul_le_two_pow {K : ℕ} (hK : 13 ≤ K) : 100 * K ≤ 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 100 * (k + 1) ≤ 2 * (100 * k) := by omega
      _ ≤ 2 * 2 ^ k := by gcongr
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private theorem yu_step_energy_le {n d B r k : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r)
    (hk : k < yuKSteps d r) :
    3 * (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) +
        (yuT0 n d B r volRatio : ℝ) * (yuKF B : ℝ) ≤
      (7 / 10 : ℝ) * ((2 : ℝ) ^ yuKSteps d r / (yuKSteps d r : ℝ)) *
        (yuS0 d B : ℝ) * (yuT0 n d B r volRatio : ℝ) := by
  set K := yuKSteps d r
  set S₀ := (yuS0 d B : ℝ)
  set T₀ := (yuT0 n d B r volRatio : ℝ)
  set U := yuU n d B r volRatio
  have hK13 : 13 ≤ K := yuKSteps_ge_13 hd hr
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hXpos : (0 : ℝ) < (yuXNat n d r : ℝ) :=
    Nat.cast_pos.mpr (yuXNat_pos (show 1 ≤ n by omega) hd)
  have hS0_pos : 0 < S₀ := Nat.cast_pos.mpr yuS0_pos
  have hT0_pos : 0 < T₀ := Nat.cast_pos.mpr (yuT0_pos (B := B) hn hd hr hδ hvr_pos hvr_le)
  have hU_nn : 0 ≤ U := (yuU_pos (B := B) hn hd hr hδ hvr_pos hvr_le).le
  have hUeq : (yuXNat n d r : ℝ) * U = T₀ := by
    dsimp only [U, T₀]; rw [yuU_def, mul_div_cancel₀ _ hXpos.ne']
  have hM := yuM_le hU_nn k
  have hSk_eq : (yuS d B k : ℝ) = (2 : ℝ) ^ k * S₀ := by
    rw [yuS_def]; push_cast; rfl
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K / 2 := by
    have hnat : 2 * 2 ^ k ≤ 2 ^ K := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) hk
    have hR : 2 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := by exact_mod_cast hnat
    linarith
  have h100K : (100 : ℝ) ≤ (2 : ℝ) ^ K / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    exact_mod_cast hundred_mul_le_two_pow hK13
  have hSkM_le : 3 * (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) ≤
      (21 / 50 : ℝ) * S₀ * T₀ + 18 * (d : ℝ) ^ 2 * (n : ℝ) * S₀ * U +
        36 * (d : ℝ) * (n : ℝ) * (yuS d B k : ℝ) * U + 3 * (yuS d B k : ℝ) := by
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne'
    have hSk_nn : (0 : ℝ) ≤ (yuS d B k : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hM (show 0 ≤ 3 * (yuS d B k : ℝ) by positivity)
    have h2 : 3 * (yuS d B k : ℝ) *
        ((7 / 50 : ℝ) * T₀ / (2 : ℝ) ^ k +
          3 * (d : ℝ) * (2 * (d : ℝ) / (2 : ℝ) ^ k + 4) * (n : ℝ) * U + 1) =
        (21 / 50 : ℝ) * S₀ * T₀ + 18 * (d : ℝ) ^ 2 * (n : ℝ) * S₀ * U +
          36 * (d : ℝ) * (n : ℝ) * (yuS d B k : ℝ) * U + 3 * (yuS d B k : ℝ) := by
      rw [hSk_eq]; field_simp [h2k_ne]; ring
    linarith
  have hd2_le : 28 * (d : ℝ) ^ 2 * (n : ℝ) ≤ (yuXNat n d r : ℝ) := by
    rw [yuXNat_def]; push_cast
    have hnn : (0 : ℝ) ≤ 28 * (K : ℝ) * (d : ℝ) * (n : ℝ) := by positivity
    have heq : (28 * (d : ℝ) * (d : ℝ) + 28 * (yuKSteps d r : ℝ) * (d : ℝ)) * (n : ℝ) =
        28 * (d : ℝ) ^ 2 * (n : ℝ) + 28 * (K : ℝ) * (d : ℝ) * (n : ℝ) := by ring
    linarith only [heq, hnn]
  have hKd_le : 28 * (K : ℝ) * (d : ℝ) * (n : ℝ) ≤ (yuXNat n d r : ℝ) := by
    rw [yuXNat_def]; push_cast
    have hnn : (0 : ℝ) ≤ 28 * (d : ℝ) ^ 2 * (n : ℝ) := by positivity
    have heq : (28 * (d : ℝ) * (d : ℝ) + 28 * (yuKSteps d r : ℝ) * (d : ℝ)) * (n : ℝ) =
        28 * (d : ℝ) ^ 2 * (n : ℝ) + 28 * (K : ℝ) * (d : ℝ) * (n : ℝ) := by ring
    linarith only [heq, hnn]
  have hterm2 : 18 * (d : ℝ) ^ 2 * (n : ℝ) * S₀ * U ≤ (9 / 14 : ℝ) * S₀ * T₀ := by
    have h1 : 28 * (d : ℝ) ^ 2 * (n : ℝ) * U ≤ T₀ := by
      calc 28 * (d : ℝ) ^ 2 * (n : ℝ) * U ≤ (yuXNat n d r : ℝ) * U := by gcongr
        _ = T₀ := hUeq
    calc 18 * (d : ℝ) ^ 2 * (n : ℝ) * S₀ * U
        = (9 / 14 : ℝ) * S₀ * (28 * (d : ℝ) ^ 2 * (n : ℝ) * U) := by ring
      _ ≤ (9 / 14 : ℝ) * S₀ * T₀ := by gcongr
  have hterm3 : 36 * (d : ℝ) * (n : ℝ) * (yuS d B k : ℝ) * U ≤
      (9 / 14 : ℝ) * ((2 : ℝ) ^ K / (K : ℝ)) * S₀ * T₀ := by
    have h1 : 28 * (K : ℝ) * (d : ℝ) * (n : ℝ) * U ≤ T₀ := by
      calc 28 * (K : ℝ) * (d : ℝ) * (n : ℝ) * U ≤ (yuXNat n d r : ℝ) * U := by gcongr
        _ = T₀ := hUeq
    have hdnU : (d : ℝ) * (n : ℝ) * U ≤ T₀ / (28 * (K : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h1]
    calc 36 * (d : ℝ) * (n : ℝ) * (yuS d B k : ℝ) * U
        = 36 * ((d : ℝ) * (n : ℝ) * U) * ((2 : ℝ) ^ k * S₀) := by rw [hSk_eq]; ring
      _ ≤ 36 * (T₀ / (28 * (K : ℝ))) * (((2 : ℝ) ^ K / 2) * S₀) := by gcongr
      _ = (9 / 14 : ℝ) * ((2 : ℝ) ^ K / (K : ℝ)) * S₀ * T₀ := by ring
  have hterm4 : 3 * (yuS d B k : ℝ) ≤
      (1 / 1000 : ℝ) * ((2 : ℝ) ^ K / (K : ℝ)) * S₀ * T₀ := by
    have hT0_10k := yuT0_ge_10000_mul_d_K (B := B) hn hd hr hδ hvr_pos hvr_le
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h10k : 10000 * (K : ℝ) ≤ T₀ := by
      calc 10000 * (K : ℝ) = 10000 * 1 * (K : ℝ) := by ring
        _ ≤ 10000 * (d : ℝ) * (K : ℝ) := by gcongr
        _ ≤ T₀ := hT0_10k
    have hK_div : (1 : ℝ) ≤ T₀ / (10000 * (K : ℝ)) := by
      rw [one_le_div (by positivity)]; exact h10k
    calc 3 * (yuS d B k : ℝ)
        = 3 * ((2 : ℝ) ^ k * S₀) * 1 := by rw [hSk_eq]; ring
      _ ≤ 3 * (((2 : ℝ) ^ K / 2) * S₀) * (T₀ / (10000 * (K : ℝ))) := by gcongr
      _ = (3 / 20000 : ℝ) * ((2 : ℝ) ^ K / (K : ℝ)) * S₀ * T₀ := by ring
      _ ≤ (1 / 1000 : ℝ) * ((2 : ℝ) ^ K / (K : ℝ)) * S₀ * T₀ := by
            have hnn : 0 ≤ ((2 : ℝ) ^ K / (K : ℝ)) * S₀ * T₀ := by positivity
            linarith only [hnn]
  have hterm5 : T₀ * (yuKF B : ℝ) ≤ (1 / 100 : ℝ) * S₀ * T₀ := by
    have hS0kF : 286 * (yuKF B : ℝ) ≤ S₀ := by
      dsimp only [S₀]; rw [yuS0_def]; push_cast
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hkF_nn : (0 : ℝ) ≤ (yuKF B : ℝ) := Nat.cast_nonneg _
      calc 286 * (yuKF B : ℝ) = 286 * 1 * (yuKF B : ℝ) := by ring
        _ ≤ 286 * (d : ℝ) * (yuKF B : ℝ) := by gcongr
        _ ≤ 286 * (d : ℝ) * (yuKF B : ℝ) + 33 := by linarith
    calc T₀ * (yuKF B : ℝ)
        = (1 / 286 : ℝ) * (286 * (yuKF B : ℝ)) * T₀ := by ring
      _ ≤ (1 / 100 : ℝ) * S₀ * T₀ := by gcongr; norm_num
  have hrest : ((21 / 50 : ℝ) + (9 / 14 : ℝ) + (1 / 100 : ℝ)) * (S₀ * T₀) ≤
      (2 / 100 : ℝ) * ((2 : ℝ) ^ K / (K : ℝ)) * S₀ * T₀ := by
    have hST0 : 0 ≤ S₀ * T₀ := by positivity
    have hcoef : (21 / 50 : ℝ) + (9 / 14 : ℝ) + (1 / 100 : ℝ) ≤
        (2 / 100 : ℝ) * ((2 : ℝ) ^ K / (K : ℝ)) := by linarith only [h100K]
    calc ((21 / 50 : ℝ) + (9 / 14 : ℝ) + (1 / 100 : ℝ)) * (S₀ * T₀)
        ≤ ((2 / 100 : ℝ) * ((2 : ℝ) ^ K / (K : ℝ))) * (S₀ * T₀) :=
          mul_le_mul_of_nonneg_right hcoef hST0
      _ = (2 / 100 : ℝ) * ((2 : ℝ) ^ K / (K : ℝ)) * S₀ * T₀ := by ring
  have hST_ratio : 0 ≤ ((2 : ℝ) ^ K / (K : ℝ)) * S₀ * T₀ := by positivity
  linarith only [hSkM_le, hterm2, hterm3, hterm4, hterm5, hrest, hST_ratio]

private theorem clog_add_four_le_three_log {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (Nat.clog 2 d + 4 : ℝ) ≤ 3 * Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) := by
  have hlog2 := sixty_nine_hundredths_lt_log_two
  have hlog3 := one_lt_log_three
  have h5_le : (5 : ℝ) ≤ 3 * Real.log (2 * ((n + 1 : ℕ) : ℝ)) := by
    have h6 : (6 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hle := Real.log_le_log (by norm_num) h6
    linarith
  have hsplit : Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) =
      Real.log (2 * ((n + 1 : ℕ) : ℝ)) + Real.log (d : ℝ) :=
    Real.log_mul (by positivity) (Nat.cast_pos.mpr hd).ne'
  rw [hsplit]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [Nat.clog_one_right, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, add_zero]
    linarith
  · have hpred : 2 ^ (Nat.clog 2 d - 1) < d := Nat.pow_pred_clog_lt_self 2 hd2
    have hclog_pos : 1 ≤ Nat.clog 2 d :=
      Nat.one_le_iff_ne_zero.mpr ((Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by simpa using hd2)).ne'
    have hpowR : (2 : ℝ) ^ (Nat.clog 2 d - 1) < (d : ℝ) := by exact_mod_cast hpred
    have hlogd : ((Nat.clog 2 d - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (d : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by norm_num) _) hpowR.le
    have hsub : ((Nat.clog 2 d - 1 : ℕ) : ℝ) = (Nat.clog 2 d : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    rw [hsub] at hlogd
    have hclog_le : (Nat.clog 2 d : ℝ) - 1 ≤ 3 * Real.log (d : ℝ) := by
      have h0 : (0 : ℝ) ≤ (Nat.clog 2 d : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (Nat.clog 2 d : ℝ) := by exact_mod_cast hclog_pos
        linarith
      nlinarith
    linarith

private theorem yu_r_factor_le {r : ℕ} (hr : 2 ≤ r) :
    (286649 / 312500 : ℝ) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2) *
      ((1547 / 1250 : ℝ) * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2) ^ r ≤ 1 := by
  by_cases h7 : 7 ≤ r
  · have hr7 : (7 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h7
    have hbase : (1547 / 1250 : ℝ) * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast; nlinarith
    have hpow :
        ((1547 / 1250 : ℝ) * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2) ^ r ≤ 1 :=
      pow_le_one₀ (by positivity) hbase
    have hinv : 1 / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast; nlinarith
    calc (286649 / 312500 : ℝ) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2) *
            ((1547 / 1250 : ℝ) * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2) ^ r
        ≤ (286649 / 312500 : ℝ) * 1 * 1 := by gcongr
      _ ≤ 1 := by norm_num
  · interval_cases r <;> norm_num

private theorem yu_main_W_le_fifteen_core {n d e f p B r : ℕ} {δ cvol covol H_prod : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (he : 1 ≤ e) (hr : 2 ≤ r) (hrn : r ≤ n)
    (hp : p.Prime) (hB : 3 ≤ B)
    (hδ : 1 / (d : ℝ) ≤ δ) (hcvol_pos : 0 < cvol) (hcovol_pos : 0 < covol)
    (hcvol_ge : (2 : ℝ) ^ r ≤ cvol)
    (hvr_le : cvol / covol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r)
    (hH_nn : 0 ≤ H_prod)
    (hopt : yuAVal n d ^ r * covol ≤ yuAVal n d ^ n * ((p : ℝ) ^ f - 1) * H_prod) :
    (7 / 10 : ℝ) * ((2 : ℝ) ^ yuKSteps d r / (yuKSteps d r : ℝ)) *
        (yuS0 d B : ℝ) * (yuT0 n d B r (cvol / covol) : ℝ) * yuRho p e ≤
      15 * (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) *
        (e : ℝ) * (p : ℝ) ^ f * Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) *
        Real.log (B : ℝ) * H_prod := by
  set K := yuKSteps d r
  set volRatio := cvol / covol
  set M : ℝ := 20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)
  have hvr_pos : 0 < volRatio := div_pos hcvol_pos hcovol_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (show 0 < K by have := yuKSteps_ge_13 hd hr; omega)
  have hS0_pos : (0 : ℝ) < (yuS0 d B : ℝ) := Nat.cast_pos.mpr yuS0_pos
  have hrho_le : yuRho p e ≤ 2 * (e : ℝ) := yuRho_le_two_mul_e hp he
  have h2K_le : (2 : ℝ) ^ K ≤ 2 * (yuRSNat d r : ℝ) := by
    rw [show K = Nat.clog 2 (yuRSNat d r) from yuKSteps_def d r]
    exact_mod_cast two_pow_clog_le_two_mul (yuRSNat_pos hd r)
  have hS0_le : (yuS0 d B : ℝ) ≤ 605 * (d : ℝ) * Real.log (B : ℝ) := yuS0_le hd hB
  have hT0_le := yuT0_le_103 (B := B) hn hd hr hδ hvr_pos hvr_le
  have hFB3_le : (yuFB3 d r : ℝ) / (K : ℝ) ≤ 138 * (d : ℝ) := by
    rw [div_le_iff₀ hKpos]
    exact_mod_cast yuFB3_le_138 hd hr
  have hcovol_le : covol ≤ (M ^ 2) ^ (n - r) * (p : ℝ) ^ f * H_prod := by
    have hApos : 0 < yuAVal n d := yuAVal_pos
    have hAsplit : yuAVal n d ^ n = yuAVal n d ^ r * yuAVal n d ^ (n - r) := by
      rw [← pow_add, Nat.add_sub_of_le hrn]
    have h1 : covol ≤ yuAVal n d ^ (n - r) * ((p : ℝ) ^ f - 1) * H_prod := by
      rw [hAsplit] at hopt
      have hmul : yuAVal n d ^ r * covol ≤
          yuAVal n d ^ r * (yuAVal n d ^ (n - r) * ((p : ℝ) ^ f - 1) * H_prod) := by linarith
      exact le_of_mul_le_mul_left hmul (pow_pos hApos r)
    have hA_le : yuAVal n d ≤ M ^ 2 := by
      have h := yuAVal_le_400 (show 1 ≤ n by omega) hd
      dsimp only [M]; linarith
    have hpf0 : 0 ≤ (p : ℝ) ^ f - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) ^ f := by exact_mod_cast Nat.one_le_pow f p hp.pos
      linarith
    have hpf : (p : ℝ) ^ f - 1 ≤ (p : ℝ) ^ f := by linarith
    calc covol ≤ yuAVal n d ^ (n - r) * ((p : ℝ) ^ f - 1) * H_prod := h1
      _ ≤ (M ^ 2) ^ (n - r) * (p : ℝ) ^ f * H_prod := by
          have hpow := pow_le_pow_left₀ hApos.le hA_le (n - r)
          gcongr
  have hY0_div_le : yuY0 n d B r volRatio / (yuS0 d B : ℝ) ≤
      (2 * (d : ℝ) / ((7 / 2 : ℝ) * (3 / 4 : ℝ))) *
        (((272 / 100 : ℝ) / 2) * (((yuXNat n d r : ℝ) + 1) / (r : ℝ))) ^ r *
        ((M ^ 2) ^ (n - r) * (p : ℝ) ^ f * H_prod) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have heps_ge : (3 / 4 : ℝ) ≤ (1 - yuEps r) ^ r := one_sub_yuEps_pow_ge (by omega)
    have hfac_ge := factorial_ge_seven_halves_mul_pow hr
    have hden_ge : ((7 / 2 : ℝ) * ((r : ℝ) / (272 / 100 : ℝ)) ^ r) *
        ((3 / 4 : ℝ) * (2 : ℝ) ^ r) ≤
        (r.factorial : ℝ) * ((1 - yuEps r) ^ r * cvol) := by
      have h1 : (3 / 4 : ℝ) * (2 : ℝ) ^ r ≤ (1 - yuEps r) ^ r * cvol :=
        mul_le_mul heps_ge hcvol_ge (by positivity) (by linarith)
      exact mul_le_mul hfac_ge h1 (by positivity) (by positivity)
    have hYeq : yuY0 n d B r volRatio / (yuS0 d B : ℝ) =
        2 * (d : ℝ) * ((yuXNat n d r : ℝ) + 1) ^ r /
          ((r.factorial : ℝ) * ((1 - yuEps r) ^ r * cvol)) * covol := by
      rw [yuY0_def]
      dsimp only [volRatio]
      have hfac_ne : (r.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos r)).ne'
      have heps_ne : (1 - yuEps r) ^ r ≠ 0 := by linarith
      field_simp [hS0_pos.ne', hcovol_pos.ne', hcvol_pos.ne', hfac_ne, heps_ne]
    rw [hYeq]
    have hfrac : 2 * (d : ℝ) * ((yuXNat n d r : ℝ) + 1) ^ r /
          ((r.factorial : ℝ) * ((1 - yuEps r) ^ r * cvol)) ≤
        (2 * (d : ℝ) / ((7 / 2 : ℝ) * (3 / 4 : ℝ))) *
          (((272 / 100 : ℝ) / 2) * (((yuXNat n d r : ℝ) + 1) / (r : ℝ))) ^ r := by
      have h1 := div_le_div_of_nonneg_left (by positivity :
          0 ≤ 2 * (d : ℝ) * ((yuXNat n d r : ℝ) + 1) ^ r)
        (by positivity : 0 < ((7 / 2 : ℝ) * ((r : ℝ) / (272 / 100 : ℝ)) ^ r) *
          ((3 / 4 : ℝ) * (2 : ℝ) ^ r)) hden_ge
      refine h1.trans (le_of_eq ?_)
      have hl : ((r : ℝ) / (272 / 100 : ℝ)) ^ r =
          (r : ℝ) ^ r / (272 / 100 : ℝ) ^ r := div_pow _ _ r
      have hr1 : (((272 / 100 : ℝ) / 2) * (((yuXNat n d r : ℝ) + 1) / (r : ℝ))) ^ r =
          (272 / 100 : ℝ) ^ r / (2 : ℝ) ^ r *
            (((yuXNat n d r : ℝ) + 1) ^ r / (r : ℝ) ^ r) := by
        rw [mul_pow, div_pow _ (2 : ℝ) r, div_pow _ (r : ℝ) r]
      rw [hl, hr1]
      field_simp [hr_pos.ne']
    exact mul_le_mul hfrac hcovol_le hcovol_pos.le (by positivity)
  have hX_base : (13 * ((272 / 100 : ℝ) / 2) * (((yuXNat n d r : ℝ) + 1) / (r : ℝ))) ≤
      ((1547 / 1250 : ℝ) * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2) * M ^ 2 := by
    have hKle : yuKSteps d r ≤ 5 * r + 2 * d + 6 :=
      (yuKSteps_le hr).trans (by have := clog_two_le_self d; omega)
    have hXle : ((yuXNat n d r : ℝ) + 1) ≤
        28 * (d : ℝ) * (3 * (d : ℝ) + 5 * (r : ℝ) + 7) * (n : ℝ) := by
      rw [yuXNat_def]
      have hnat : (28 * d * d + 28 * yuKSteps d r * d) * n + 1 ≤
          28 * d * (3 * d + 5 * r + 7) * n := by
        have h1 : d + yuKSteps d r ≤ 3 * d + 5 * r + 6 := by omega
        have h2 : 28 * d * d + 28 * yuKSteps d r * d = 28 * d * (d + yuKSteps d r) := by ring
        have h3 : 28 * d * (3 * d + 5 * r + 7) * n =
            28 * d * (3 * d + 5 * r + 6) * n + 28 * d * n := by ring
        have h4 : 1 ≤ 28 * d * n := by nlinarith
        have h5 : 28 * d * (d + yuKSteps d r) ≤ 28 * d * (3 * d + 5 * r + 6) :=
          Nat.mul_le_mul_left _ h1
        have h6 := Nat.mul_le_mul_right n h5
        rw [h2, h3]; omega
      exact_mod_cast hnat
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_ratio : (3 * (d : ℝ) + 5 * (r : ℝ) + 7) ≤ (5 * (r : ℝ) + 10) * (d : ℝ) := by
      have h5r : (0 : ℝ) ≤ 5 * (r : ℝ) + 7 := by positivity
      have hmul : (5 * (r : ℝ) + 7) * 1 ≤ (5 * (r : ℝ) + 7) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hd1 h5r
      linarith only [hmul]
    have hnr_ratio :
        (n : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (r : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hrnR : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hr1, hrnR]
      have hrn1 : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) := by nlinarith only [hr1, hn1]
      have hdiff : 0 ≤ ((n : ℝ) - (r : ℝ)) * ((r : ℝ) * (n : ℝ) - 1) :=
        mul_nonneg (by linarith only [hrnR]) (by linarith only [hrn1])
      have hid : (r : ℝ) * ((n : ℝ) + 1) ^ 2 - (n : ℝ) * ((r : ℝ) + 1) ^ 2 =
          ((n : ℝ) - (r : ℝ)) * ((r : ℝ) * (n : ℝ) - 1) := by ring
      push_cast; linarith only [hdiff, hid]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hX_div : ((yuXNat n d r : ℝ) + 1) / (r : ℝ) ≤
        28 * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2 *
          ((n + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2 := by
      rw [div_le_iff₀ hr_pos]
      have h1 : ((yuXNat n d r : ℝ) + 1) ≤
          28 * (5 * (r : ℝ) + 10) * (d : ℝ) ^ 2 * (n : ℝ) := by
        calc ((yuXNat n d r : ℝ) + 1)
            ≤ 28 * (d : ℝ) * (3 * (d : ℝ) + 5 * (r : ℝ) + 7) * (n : ℝ) := hXle
          _ ≤ 28 * (d : ℝ) * ((5 * (r : ℝ) + 10) * (d : ℝ)) * (n : ℝ) := by gcongr
          _ = 28 * (5 * (r : ℝ) + 10) * (d : ℝ) ^ 2 * (n : ℝ) := by ring
      have h2 :
          (n : ℝ) ≤ (r : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rwa [div_le_iff₀ (by positivity)] at hnr_ratio
      calc ((yuXNat n d r : ℝ) + 1)
          ≤ 28 * (5 * (r : ℝ) + 10) * (d : ℝ) ^ 2 * (n : ℝ) := h1
        _ ≤ 28 * (5 * (r : ℝ) + 10) * (d : ℝ) ^ 2 *
              ((r : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by gcongr
        _ = 28 * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2 *
              ((n + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2 * (r : ℝ) := by ring
    calc 13 * ((272 / 100 : ℝ) / 2) * (((yuXNat n d r : ℝ) + 1) / (r : ℝ))
        ≤ 13 * ((272 / 100 : ℝ) / 2) *
            (28 * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2 *
              ((n + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2) := by gcongr
      _ = ((1547 / 1250 : ℝ) * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2) * M ^ 2 := by
            dsimp only [M]; ring
  have hclog := clog_add_four_le_three_log hn hd
  have hlogB_pos : 0 < Real.log (B : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le hB)
  have hlogM_pos : 0 < Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_two_mul_succ_mul (show 1 ≤ n by omega) hd)
  have hRS_eq : (yuRSNat d r : ℝ) =
      4 * (d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r * ((Nat.clog 2 d : ℝ) + 4) := by
    rw [yuRSNat_def]; push_cast; ring
  have hstep1 :
      (7 / 10 : ℝ) * ((2 : ℝ) ^ K / (K : ℝ)) * (yuS0 d B : ℝ) *
          (yuT0 n d B r volRatio : ℝ) * yuRho p e ≤
      (7 / 10 : ℝ) * (2 * (yuRSNat d r : ℝ)) * (605 * (d : ℝ) * Real.log (B : ℝ)) *
          ((103 / 100 : ℝ) *
            ((2 * (d : ℝ) / ((7 / 2 : ℝ) * (3 / 4 : ℝ))) *
              (((272 / 100 : ℝ) / 2) * (((yuXNat n d r : ℝ) + 1) / (r : ℝ))) ^ r *
              ((M ^ 2) ^ (n - r) * (p : ℝ) ^ f * H_prod)) *
            (138 * (d : ℝ))) * (2 * (e : ℝ)) := by
    have hsplit : (7 / 10 : ℝ) * ((2 : ℝ) ^ K / (K : ℝ)) * (yuS0 d B : ℝ) *
          (yuT0 n d B r volRatio : ℝ) * yuRho p e =
        (7 / 10 : ℝ) * (2 : ℝ) ^ K * (yuS0 d B : ℝ) *
          ((yuT0 n d B r volRatio : ℝ) / (K : ℝ)) * yuRho p e := by ring
    have hT0_div : (yuT0 n d B r volRatio : ℝ) / (K : ℝ) ≤
        (103 / 100 : ℝ) * (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) * (138 * (d : ℝ)) := by
      calc (yuT0 n d B r volRatio : ℝ) / (K : ℝ)
          ≤ ((103 / 100 : ℝ) * (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) *
              (yuFB3 d r : ℝ)) / (K : ℝ) := by gcongr
        _ = (103 / 100 : ℝ) * (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) *
              ((yuFB3 d r : ℝ) / (K : ℝ)) := by ring
        _ ≤ (103 / 100 : ℝ) * (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) *
              (138 * (d : ℝ)) := by
              have hY0_nn : 0 ≤ yuY0 n d B r volRatio / (yuS0 d B : ℝ) :=
                div_nonneg (yuY0_pos hd (by omega) hvr_pos).le hS0_pos.le
              gcongr
    have hT0_div2 : (yuT0 n d B r volRatio : ℝ) / (K : ℝ) ≤
        (103 / 100 : ℝ) *
          ((2 * (d : ℝ) / ((7 / 2 : ℝ) * (3 / 4 : ℝ))) *
            (((272 / 100 : ℝ) / 2) * (((yuXNat n d r : ℝ) + 1) / (r : ℝ))) ^ r *
            ((M ^ 2) ^ (n - r) * (p : ℝ) ^ f * H_prod)) * (138 * (d : ℝ)) := by
      refine hT0_div.trans ?_; gcongr
    rw [hsplit]
    have hrho_nn : 0 ≤ yuRho p e := (yuRho_pos hp he).le
    gcongr
  have hrn_inv :
      ((r + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / ((r + 1 : ℕ) : ℝ) ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 4 := by
    have hle : ((r + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hrn 1
    have h4 : ((r + 1 : ℕ) : ℝ) ^ 4 ≤ ((n + 1 : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hle 4
    have hpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
    calc ((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2
        = ((r + 1 : ℕ) : ℝ) ^ 4 := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 4 := h4
  have hMpow : M ^ 4 * (M ^ 2) ^ r * (M ^ 2) ^ (n - r) = M ^ (2 * n + 4) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  have hrfac := yu_r_factor_le hr
  have hpow_X : (13 : ℝ) ^ r *
        (((272 / 100 : ℝ) / 2) * (((yuXNat n d r : ℝ) + 1) / (r : ℝ))) ^ r ≤
      ((1547 / 1250 : ℝ) * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2) ^ r *
        (M ^ 2) ^ r := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ r
    simpa [mul_assoc] using hX_base
  refine hstep1.trans ?_
  rw [hRS_eq]
  calc (7 / 10 : ℝ) *
          (2 * (4 * (d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r *
            ((Nat.clog 2 d : ℝ) + 4))) *
          (605 * (d : ℝ) * Real.log (B : ℝ)) *
          ((103 / 100 : ℝ) *
            ((2 * (d : ℝ) / ((7 / 2 : ℝ) * (3 / 4 : ℝ))) *
              (((272 / 100 : ℝ) / 2) * (((yuXNat n d r : ℝ) + 1) / (r : ℝ))) ^ r *
              ((M ^ 2) ^ (n - r) * (p : ℝ) ^ f * H_prod)) *
            (138 * (d : ℝ))) * (2 * (e : ℝ))
      = (15 * (286649 / 312500 : ℝ) * (20 : ℝ) ^ 4 / 3) *
          ((Nat.clog 2 d : ℝ) + 4) * ((r + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 4 *
          ((13 : ℝ) ^ r *
            (((272 / 100 : ℝ) / 2) * (((yuXNat n d r : ℝ) + 1) / (r : ℝ))) ^ r) *
          ((M ^ 2) ^ (n - r) * (e : ℝ) * (p : ℝ) ^ f * Real.log (B : ℝ) * H_prod) := by ring
    _ ≤ (15 * (286649 / 312500 : ℝ) * (20 : ℝ) ^ 4 / 3) *
          (3 * Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ))) *
          ((1 / ((r + 1 : ℕ) : ℝ) ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 4) * (d : ℝ) ^ 4 *
          (((1547 / 1250 : ℝ) * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2) ^ r *
            (M ^ 2) ^ r) *
          ((M ^ 2) ^ (n - r) * (e : ℝ) * (p : ℝ) ^ f * Real.log (B : ℝ) * H_prod) := by gcongr
    _ = 15 * ((286649 / 312500 : ℝ) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2) *
          ((1547 / 1250 : ℝ) * (5 * (r : ℝ) + 10) / ((r + 1 : ℕ) : ℝ) ^ 2) ^ r) *
          (M ^ 4 * (M ^ 2) ^ r * (M ^ 2) ^ (n - r)) *
          (e : ℝ) * (p : ℝ) ^ f * Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) *
          Real.log (B : ℝ) * H_prod := by dsimp only [M]; ring
    _ ≤ 15 * 1 * (M ^ 4 * (M ^ 2) ^ r * (M ^ 2) ^ (n - r)) *
          (e : ℝ) * (p : ℝ) ^ f * Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) *
          Real.log (B : ℝ) * H_prod := by gcongr
    _ = 15 * M ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
          Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * Real.log (B : ℝ) * H_prod := by
        rw [hMpow]; ring

/-- Right-branch dominance: the combined extrapolation step energy plus `p`-adic denominator
losses is bounded by `yuTargetConst * log B * H_prod`. -/
theorem yu_W_le_target {n d e f p B r k : ℕ} {δ cvol covol H_prod : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hr : 2 ≤ r) (hrn : r ≤ n)
    (hp : p.Prime) (hB : 3 ≤ B)
    (hδ : 1 / (d : ℝ) ≤ δ) (hcvol_pos : 0 < cvol) (hcovol_pos : 0 < covol)
    (hcvol_ge : (2 : ℝ) ^ r ≤ cvol)
    (hvr_le : cvol / covol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r)
    (hH : (1 / (d : ℝ)) ^ n ≤ H_prod)
    (hopt : yuAVal n d ^ r * covol ≤ yuAVal n d ^ n * ((p : ℝ) ^ f - 1) * H_prod)
    (hk : k < yuKSteps d r) :
    let volRatio := cvol / covol
    (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) * yuRho p e +
      (e : ℝ) * (Nat.log p B : ℝ) +
      (yuT0 n d B r volRatio : ℝ) * (e : ℝ) * (Nat.log p (yuKF B) : ℝ) +
      (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) * (e : ℝ) / ((p : ℝ) - 1) +
      (yuM n d B r volRatio k : ℝ) * (e : ℝ) * (Nat.log p (yuS d B k) : ℝ) ≤
      yuTargetConst n d e f p * Real.log (B : ℝ) * H_prod := by
  set volRatio := cvol / covol
  have hvr_pos : 0 < volRatio := div_pos hcvol_pos hcovol_pos
  have hH_nn : 0 ≤ H_prod := le_trans (by positivity) hH
  have hrho_pos : 0 < yuRho p e := yuRho_pos hp he
  have h1 : (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) * (e : ℝ) / ((p : ℝ) - 1) ≤
      (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) * yuRho p e := by
    rw [mul_div_assoc]
    have hnn : 0 ≤ (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (e_div_pred_le_yuRho hp he) hnn
  have h2 : (yuM n d B r volRatio k : ℝ) * (e : ℝ) * (Nat.log p (yuS d B k) : ℝ) ≤
      (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) * yuRho p e := by
    have hlog := e_mul_natLog_le_yuRho_mul hp he (yuS d B k)
    have hMnn : 0 ≤ (yuM n d B r volRatio k : ℝ) := Nat.cast_nonneg _
    calc (yuM n d B r volRatio k : ℝ) * (e : ℝ) * (Nat.log p (yuS d B k) : ℝ)
        = (yuM n d B r volRatio k : ℝ) * ((e : ℝ) * (Nat.log p (yuS d B k) : ℝ)) := by ring
      _ ≤ (yuM n d B r volRatio k : ℝ) * (yuRho p e * (yuS d B k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog hMnn
      _ = (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) * yuRho p e := by ring
  have h3 : (yuT0 n d B r volRatio : ℝ) * (e : ℝ) * (Nat.log p (yuKF B) : ℝ) ≤
      (yuT0 n d B r volRatio : ℝ) * (yuKF B : ℝ) * yuRho p e := by
    have hlog := e_mul_natLog_le_yuRho_mul hp he (yuKF B)
    have hTnn : 0 ≤ (yuT0 n d B r volRatio : ℝ) := Nat.cast_nonneg _
    calc (yuT0 n d B r volRatio : ℝ) * (e : ℝ) * (Nat.log p (yuKF B) : ℝ)
        = (yuT0 n d B r volRatio : ℝ) * ((e : ℝ) * (Nat.log p (yuKF B) : ℝ)) := by ring
      _ ≤ (yuT0 n d B r volRatio : ℝ) * (yuRho p e * (yuKF B : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog hTnn
      _ = (yuT0 n d B r volRatio : ℝ) * (yuKF B : ℝ) * yuRho p e := by ring
  have h4 : (e : ℝ) * (Nat.log p B : ℝ) ≤ 2 * (e : ℝ) * Real.log (B : ℝ) :=
    e_mul_natLog_le_two_mul_e_mul_log hp (by omega)
  have henergy := yu_step_energy_le (B := B) hn hd hr hδ hvr_pos hvr_le hk
  have hmain := yu_main_W_le_fifteen_core hn hd he hr hrn hp hB hδ hcvol_pos hcovol_pos
    hcvol_ge hvr_le hH_nn hopt
  have hextra : 2 * (e : ℝ) * Real.log (B : ℝ) ≤
      (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
        Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * Real.log (B : ℝ) * H_prod := by
    have hcore := core_const_mul_H_ge (e := e) (show 1 ≤ n by omega) hd hf hp hH
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlogB_pos : 0 < Real.log (B : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le hB)
    have h2e : 2 * (e : ℝ) ≤
        (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
          Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * H_prod := by
      calc 2 * (e : ℝ) = 2 * 1 * (e : ℝ) := by ring
        _ ≤ 2 * (d : ℝ) * (e : ℝ) := by gcongr
        _ ≤ (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
              Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * H_prod := hcore
    calc 2 * (e : ℝ) * Real.log (B : ℝ)
        ≤ ((20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
            Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) * H_prod) * Real.log (B : ℝ) :=
          mul_le_mul_of_nonneg_right h2e hlogB_pos.le
      _ = (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) * (e : ℝ) * (p : ℝ) ^ f *
            Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) *
            Real.log (B : ℝ) * H_prod := by ring
  have hmul_energy :
      (3 * (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) +
        (yuT0 n d B r volRatio : ℝ) * (yuKF B : ℝ)) * yuRho p e ≤
      (7 / 10 : ℝ) * ((2 : ℝ) ^ yuKSteps d r / (yuKSteps d r : ℝ)) *
        (yuS0 d B : ℝ) * (yuT0 n d B r volRatio : ℝ) * yuRho p e := by
    exact mul_le_mul_of_nonneg_right henergy hrho_pos.le
  rw [yuTargetConst_def]
  linarith only [h1, h2, h3, h4, hmul_energy, hmain, hextra]

/-- Combined `hstep_bound` hypothesis for `yu_baker_multiplicity_obstruction`, deduced from the
contradiction hypothesis `yuTargetConst * log B * H_prod < ord`. -/
theorem yu_hstep_bound_holds {n d e f p B r ncard : ℕ} {δ cvol covol H_prod : ℝ} {ord : ℤ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hr : 2 ≤ r) (hrn : r ≤ n)
    (hp : p.Prime) (hB : 3 ≤ B)
    (hδ : 1 / (d : ℝ) ≤ δ) (hcvol_pos : 0 < cvol) (hcovol_pos : 0 < covol)
    (hcvol_ge : (2 : ℝ) ^ r ≤ cvol)
    (hvr_le : cvol / covol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r)
    (hncard_le : (ncard : ℝ) ≤
      (1 + yuEps r) ^ r * cvol * yuU n d B r (cvol / covol) ^ r / covol)
    (hH : (1 / (d : ℝ)) ^ n ≤ H_prod)
    (hopt : yuAVal n d ^ r * covol ≤ yuAVal n d ^ n * ((p : ℝ) ^ f - 1) * H_prod)
    (hcontra : yuTargetConst n d e f p * Real.log (B : ℝ) * H_prod < (ord : ℝ)) :
    let volRatio := cvol / covol
    let L₀ := yuL0 n d B r volRatio
    let T₀ := yuT0 n d B r volRatio
    let U := yuU n d B r volRatio
    let kF := yuKF B
    let q := yuQ p e
    let W : ℝ := 2 * (B : ℝ) * U / δ
    let N : ℕ := L₀ * ncard
    let A_siegel : ℝ :=
      (Nat.lcmUpto kF : ℝ) ^ T₀ *
        (Real.exp 1 * ((yuS d B 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF) *
        (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ))) ^ T₀ *
        Real.exp (2 * (d : ℝ) * (q : ℝ) * (yuS d B 0 : ℝ) * (n : ℝ) * U)
    ∀ k < yuKSteps d r,
      ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
        (Real.log (3 * (N : ℝ) ^ 2 * A_siegel) +
          (T₀ : ℝ) * Real.log (Nat.lcmUpto kF : ℝ) +
          ((L₀ + kF : ℕ) : ℝ) *
            Real.log (Real.exp 1 * ((yuS d B (k + 1) : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
          (T₀ : ℝ) * Real.log (Real.exp 1 * (1 + ((r - 1 : ℕ) : ℝ) * W / (T₀ : ℝ))) +
          2 * (q : ℝ) * (yuS d B (k + 1) : ℝ) * (n : ℝ) * U) <
        min ((yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) * yuRho p e -
              2 * (L₀ : ℝ) * yuRho p e)
          ((ord : ℝ) -
            (e : ℝ) * (Nat.log p B : ℝ) -
            (T₀ : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ) -
            (yuS d B k : ℝ) * (yuM n d B r volRatio k : ℝ) * (e : ℝ) / ((p : ℝ) - 1) -
            (yuM n d B r volRatio k : ℝ) * (e : ℝ) * (Nat.log p (yuS d B k) : ℝ)) := by
  intro volRatio L₀ T₀ U kF q W N A_siegel k hk
  have hleft := yu_step_bound_left hn hd he hf hp hB hr hδ hcvol_pos hcovol_pos
    hvr_le hncard_le k hk
  have hright := yu_W_le_target hn hd he hf hr hrn hp hB hδ hcvol_pos hcovol_pos
    hcvol_ge hvr_le hH hopt hk
  have hL0_nn : 0 ≤ 2 * (L₀ : ℝ) * yuRho p e := by
    have := (yuRho_pos hp he).le; positivity
  refine lt_min hleft ?_
  linarith only [hleft, hright, hcontra, hL0_nn]

end StepBoundRight

end NumberField.YuPadic
