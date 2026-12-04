/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates

import Mathlib.NumberTheory.Chebyshev
import PaperLib.NumberTheory.ArithmeticFunction.RamanujanCAStructure
import PaperLib.NumberTheory.ArithmeticFunction.RamanujanEnvelopeTransfer
import PaperLib.NumberTheory.LSeries.ChebyshevPsi1
import PaperLib.NumberTheory.LSeries.MertensPrimeRH
import TauCeti.NumberTheory.Chebyshev.PrimeTail

/-!
# Ramanujan's Conditional Asymptotic Formula on Colossally Abundant Numbers under RH

This module reduces Ramanujan's conditional two-sided asymptotic formula on colossally abundant
numbers (`PaperLib.ColossallyAbundant.ramanujan_ca_asymptotic_of_rh`) to the integrated Chebyshev
explicit formula `PaperLib.LSeries.chebyshev_psi1_explicit_formula`, via the conditional prime
Euler-product Mertens expansion `PaperLib.LSeries.sum_primesLE_neg_log_one_sub_inv_rh_asymptotic`,
the reciprocal-square prime sum asymptotic `PaperLib.LSeries.sum_primesLE_inv_sq_Ioc_asymptotic`,
the conditional Chebyshev prime bound `PaperLib.LSeries.abs_theta_sub_id_le_of_rh`, and the
unconditional structural bounds in `PaperLib.NumberTheory.ArithmeticFunction.RamanujanCAStructure`.

## Main Result

* `PaperLib.ArithmeticFunction.ramanujan_ca_asymptotic_of_rh`: under `RiemannHypothesis`, there
  exists a constant $C_0 \ge 0$ such that all sufficiently large colossally abundant numbers $n$
  satisfy
  $$|T(n) - R(\log\log n)| \le \frac{C_0}{\log\log n}.$$

## References

- S. Ramanujan, annotated by J.-L. Nicolas and G. Robin (1997), *Highly composite numbers*,
  The Ramanujan Journal 1 (2), 119–153, §71, DOI `10.1023/a:1009764017495`.
- O. R. Musin (2020), *Ramanujan's theorem and highest abundant numbers*, Arnold Math. J. 6,
  119–130, Theorem 2.
- J.-L. Nicolas (2022), *The sum of divisors function and the Riemann hypothesis*, The Ramanujan
  Journal 58 (4), 1113–1157, Theorem 1.1, DOI `10.1007/s11139-022-00572-6`.
-/

public section

open Filter Finset
open scoped Topology

namespace PaperLib.ArithmeticFunction

/-! ### 5. Main Theorem: Ramanujan's Conditional Asymptotic on CA Numbers -/


private lemma eventually_ca_thresholds (C_gap C_ε C_d1 C_ll2 B_Δ : ℝ) (hBΔ_nn : 0 ≤ B_Δ) :
    ∀ᶠ q : ℝ in Filter.atTop,
      1000 ≤ q ∧ 16 ≤ Real.log q ∧
      C_gap * (Real.log q) ^ 2 / Real.sqrt q ≤ 1 ∧
      C_ε * (Real.log q) ^ 3 / Real.sqrt q ≤ 1 ∧
      C_d1 * (Real.log q) ^ 2 / Real.sqrt q ≤ 1 / 2 ∧
      C_ll2 * Real.log q / Real.sqrt q ≤ 1 / 2 ∧
      B_Δ / (Real.sqrt q * Real.log q) ≤ 1 / 2 ∧
      (Real.log q) ^ 5 ≤ Real.sqrt q ∧
      (Real.log q) ^ 4 ≤ q ^ ((1 : ℝ) / 4) ∧
      q ^ ((1 : ℝ) / 3) * (Real.log q) ^ 2 ≤ Real.sqrt q ∧
      Real.sqrt (2 * q) * (1 + 4 / Real.log q) ≤ q ∧
      4 * q ^ ((1 : ℝ) / 3) ≤ Real.sqrt (2 * q) * (1 - 4 / Real.log q) ∧
      4 ≤ Real.sqrt (2 * q) * (1 - 4 / Real.log q) := by
  have hlog_atTop : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hlog_pow_div : ∀ (k : ℕ) (α : ℝ), 0 < α →
      Tendsto (fun q : ℝ ↦ (Real.log q) ^ k / q ^ α) atTop (𝓝 0) := fun k α hα ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · exact (tendsto_rpow_neg_atTop hα).congr' (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
        rw [pow_zero, one_div, Real.rpow_neg (by linarith)])
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hbd : ∀ᶠ q : ℝ in atTop,
          ‖(Real.log q) ^ k / q ^ α‖ ≤ ((k : ℝ) / (α / 2)) ^ k * q ^ (-(α / 2)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
        have hq0 : 0 < q := by linarith
        have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg hq
        have hpow := log_pow_le_rpow k hk1 (by positivity : 0 < α / 2) hq
        rw [Real.norm_of_nonneg (by positivity)]
        calc (Real.log q) ^ k / q ^ α
            ≤ (((k : ℝ) / (α / 2)) ^ k * q ^ (α / 2)) / q ^ α :=
              div_le_div_of_nonneg_right hpow (by positivity)
          _ = ((k : ℝ) / (α / 2)) ^ k * q ^ (-(α / 2)) := by
              rw [mul_div_assoc, ← Real.rpow_sub hq0]; ring_nf
      have ht := (tendsto_rpow_neg_atTop (show 0 < α / 2 by positivity)).const_mul
        (((k : ℝ) / (α / 2)) ^ k)
      rw [mul_zero] at ht
      exact squeeze_zero_norm' hbd ht
  have h1 : ∀ᶠ q : ℝ in atTop, 1000 ≤ q := eventually_ge_atTop 1000
  have h2 : ∀ᶠ q : ℝ in atTop, 16 ≤ Real.log q := hlog_atTop.eventually_ge_atTop 16
  have h3 : ∀ᶠ q : ℝ in atTop, C_gap * (Real.log q) ^ 2 / Real.sqrt q ≤ 1 := by
    have ht := (hlog_pow_div 2 (1 / 2) (by norm_num)).const_mul C_gap
    filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : C_gap * 0 < 1)),
      eventually_ge_atTop (1 : ℝ)] with q hq hq1
    rw [Real.sqrt_eq_rpow, mul_div_assoc]; exact hq
  have h4 : ∀ᶠ q : ℝ in atTop, C_ε * (Real.log q) ^ 3 / Real.sqrt q ≤ 1 := by
    have ht := (hlog_pow_div 3 (1 / 2) (by norm_num)).const_mul C_ε
    filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : C_ε * 0 < 1)),
      eventually_ge_atTop (1 : ℝ)] with q hq _
    rw [Real.sqrt_eq_rpow, mul_div_assoc]; exact hq
  have h5 : ∀ᶠ q : ℝ in atTop, C_d1 * (Real.log q) ^ 2 / Real.sqrt q ≤ 1 / 2 := by
    have ht := (hlog_pow_div 2 (1 / 2) (by norm_num)).const_mul C_d1
    filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : C_d1 * 0 < 1 / 2)),
      eventually_ge_atTop (1 : ℝ)] with q hq _
    rw [Real.sqrt_eq_rpow, mul_div_assoc]; exact hq
  have h6 : ∀ᶠ q : ℝ in atTop, C_ll2 * Real.log q / Real.sqrt q ≤ 1 / 2 := by
    have ht := (hlog_pow_div 1 (1 / 2) (by norm_num)).const_mul C_ll2
    filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : C_ll2 * 0 < 1 / 2)),
      eventually_ge_atTop (1 : ℝ)] with q hq _
    rw [pow_one] at hq; rw [Real.sqrt_eq_rpow, mul_div_assoc]; exact hq
  have h7 : ∀ᶠ q : ℝ in atTop, B_Δ / (Real.sqrt q * Real.log q) ≤ 1 / 2 := by
    have ht := (hlog_pow_div 0 (1 / 2) (by norm_num)).const_mul B_Δ
    filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : B_Δ * 0 < 1 / 2)), h2,
      eventually_ge_atTop (1 : ℝ)] with q hq hlog hq1
    simp only [pow_zero] at hq
    rw [Real.sqrt_eq_rpow]
    calc B_Δ / (q ^ ((1 : ℝ) / 2) * Real.log q)
        ≤ B_Δ / q ^ ((1 : ℝ) / 2) := by
          refine div_le_div_of_nonneg_left hBΔ_nn (by positivity) ?_
          nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < q) ((1 : ℝ) / 2)]
      _ = B_Δ * (1 / q ^ ((1 : ℝ) / 2)) := by rw [mul_one_div]
      _ ≤ 1 / 2 := hq
  have h8 : ∀ᶠ q : ℝ in atTop, (Real.log q) ^ 5 ≤ Real.sqrt q := by
    have ht := hlog_pow_div 5 (1 / 2) (by norm_num)
    filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop (1 : ℝ)] with q hq hq1
    rw [Real.sqrt_eq_rpow]
    exact (div_le_one (Real.rpow_pos_of_pos (by linarith) _)).mp hq
  have h9 : ∀ᶠ q : ℝ in atTop, (Real.log q) ^ 4 ≤ q ^ ((1 : ℝ) / 4) := by
    have ht := hlog_pow_div 4 (1 / 4) (by norm_num)
    filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop (1 : ℝ)] with q hq hq1
    exact (div_le_one (Real.rpow_pos_of_pos (by linarith) _)).mp hq
  have h10 : ∀ᶠ q : ℝ in atTop, q ^ ((1 : ℝ) / 3) * (Real.log q) ^ 2 ≤ Real.sqrt q := by
    have ht := hlog_pow_div 2 (1 / 6) (by norm_num)
    filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop (1 : ℝ)] with q hq hq1
    have hq0 : 0 < q := by linarith
    have hle : (Real.log q) ^ 2 ≤ q ^ ((1 : ℝ) / 6) :=
      (div_le_one (Real.rpow_pos_of_pos hq0 _)).mp hq
    calc q ^ ((1 : ℝ) / 3) * (Real.log q) ^ 2
        ≤ q ^ ((1 : ℝ) / 3) * q ^ ((1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = Real.sqrt q := by rw [← Real.rpow_add hq0, Real.sqrt_eq_rpow]; norm_num
  have h11 : ∀ᶠ q : ℝ in atTop, Real.sqrt (2 * q) * (1 + 4 / Real.log q) ≤ q := by
    filter_upwards [h1, h2] with q hq hlog
    have h14 : 1 + 4 / Real.log q ≤ 2 := by
      have : 4 / Real.log q ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hsq : (Real.sqrt (2 * q) * 2) ^ 2 ≤ q ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
    have hle : Real.sqrt (2 * q) * 2 ≤ q := by nlinarith [Real.sqrt_nonneg (2 * q)]
    nlinarith [Real.sqrt_nonneg (2 * q)]
  have h12 : ∀ᶠ q : ℝ in atTop,
      4 * q ^ ((1 : ℝ) / 3) ≤ Real.sqrt (2 * q) * (1 - 4 / Real.log q) := by
    have ht : Tendsto (fun q : ℝ ↦ q ^ (-(1 : ℝ) / 6)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)
    filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)), h1, h2]
      with q hq hq1 hlog
    have hq0 : 0 < q := by linarith
    have h34 : 3 / 4 ≤ 1 - 4 / Real.log q := by
      have : 4 / Real.log q ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hpow : q ^ ((1 : ℝ) / 3) ≤ (1 / 8) * Real.sqrt q := by
      calc q ^ ((1 : ℝ) / 3) = q ^ (-(1 : ℝ) / 6) * Real.sqrt q := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]; norm_num
        _ ≤ (1 / 8) * Real.sqrt q := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
    have hsq2 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsq2q : Real.sqrt q ≤ Real.sqrt (2 * q) := by
      rw [Real.sqrt_mul (by norm_num)]; nlinarith [Real.sqrt_nonneg q]
    calc 4 * q ^ ((1 : ℝ) / 3) ≤ 4 * ((1 / 8) * Real.sqrt q) := by linarith
      _ = (1 / 2) * Real.sqrt q := by ring
      _ ≤ (3 / 4) * Real.sqrt (2 * q) := by linarith [hsq2q, Real.sqrt_nonneg q]
      _ = Real.sqrt (2 * q) * (3 / 4) := by ring
      _ ≤ Real.sqrt (2 * q) * (1 - 4 / Real.log q) :=
          mul_le_mul_of_nonneg_left h34 (Real.sqrt_nonneg _)
  have h13 : ∀ᶠ q : ℝ in atTop, 4 ≤ Real.sqrt (2 * q) * (1 - 4 / Real.log q) := by
    filter_upwards [h1, h2] with q hq hlog
    have h34 : 3 / 4 ≤ 1 - 4 / Real.log q := by
      have : 4 / Real.log q ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hsq : 40 ≤ Real.sqrt (2 * q) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    nlinarith
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
    with q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩

private lemma ca_euler_defect_P_lo {ε : ℝ} {n : ℕ}
    (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n)
    (hq1000 : (1000 : ℝ) ≤ (n.greatestPrimeFactor : ℝ))
    (hlogq16 : 16 ≤ Real.log (n.greatestPrimeFactor : ℝ))
    (hq3_log2 : (n.greatestPrimeFactor : ℝ) ^ ((1 : ℝ) / 3) *
      (Real.log (n.greatestPrimeFactor : ℝ)) ^ 2 ≤ Real.sqrt (n.greatestPrimeFactor : ℝ))
    (hinv_lb : (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ) ≤ ε⁻¹) :
    let qN : ℕ := n.greatestPrimeFactor
    let q : ℝ := (qN : ℝ)
    let y₂m : ℝ := Real.sqrt (2 * q) * (1 - 4 / Real.log q)
    |∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂m),
      -Real.log (1 - ((p : ℝ) ^ (n.factorization p + 1))⁻¹)| ≤
      12 / (Real.sqrt q * (Real.log q) ^ 2) := by
  intro qN q y₂m
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := by linarith
  let dTerm : ℕ → ℝ := fun p ↦ -Real.log (1 - ((p : ℝ) ^ (n.factorization p + 1))⁻¹)
  let P_lo := (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂m)
  change |∑ p ∈ P_lo, dTerm p| ≤ 12 / (Real.sqrt q * (Real.log q) ^ 2)
  have hnn : 0 ≤ ∑ p ∈ P_lo, dTerm p := Finset.sum_nonneg fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).two_le
    have hpow : (2 : ℝ) ≤ (p : ℝ) ^ (n.factorization p + 1) := by
      calc (2 : ℝ) ≤ (p : ℝ) := hp2
        _ = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℝ) ^ (n.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hu1 : ((p : ℝ) ^ (n.factorization p + 1))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [hpow]
    have := (neg_log_one_sub_bounds hu1).1
    dsimp only [dTerm]; linarith [show 0 ≤ ((p : ℝ) ^ (n.factorization p + 1))⁻¹ by positivity]
  rw [abs_of_nonneg hnn]
  rw [← Finset.sum_filter_add_sum_filter_not P_lo
    (fun p : ℕ ↦ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3)) dTerm]
  have hq3_pos : 0 < q ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hq0 _
  have hq23_le : q ^ (-(2 : ℝ) / 3) ≤ 1 / (Real.sqrt q * (Real.log q) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hpow : q ^ (-(2 : ℝ) / 3) * Real.sqrt q = q ^ (-(1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]; norm_num
    have hle_q6 : (Real.log q) ^ 2 ≤ q ^ ((1 : ℝ) / 6) := by
      have h1 : q ^ ((1 : ℝ) / 3) * (Real.log q) ^ 2 ≤
          q ^ ((1 : ℝ) / 3) * q ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_add hq0]; norm_num [← Real.sqrt_eq_rpow]; exact hq3_log2
      exact le_of_mul_le_mul_left h1 hq3_pos
    calc q ^ (-(2 : ℝ) / 3) * (Real.sqrt q * (Real.log q) ^ 2)
        = q ^ (-(1 : ℝ) / 6) * (Real.log q) ^ 2 := by rw [← mul_assoc, hpow]
      _ ≤ q ^ (-(1 : ℝ) / 6) * q ^ ((1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left hle_q6 (by positivity)
      _ = 1 := by rw [← Real.rpow_add hq0]; norm_num
  have hlo1 : ∑ p ∈ P_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3)), dTerm p ≤
      4 * q ^ (-(2 : ℝ) / 3) := by
    have hloc := (Nat.isColossallyAbundantAt_iff_factorization hεn.pos).mp hεn
    have hterm : ∀ p ∈ P_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3)),
        dTerm p ≤ 4 / q := fun p hp ↦ by
      have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hp_pr := Nat.prime_of_mem_primesLE hmem
      have hp_le_q : (p : ℝ) ≤ q := Nat.cast_le.mpr (Nat.le_of_mem_primesLE hmem)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log q :=
        Real.log_le_log hp_pos hp_le_q
      have h1 : 1 / (2 * (p : ℝ) ^ (n.factorization p + 1) * Real.log (p : ℝ)) ≤
          1 / (q * Real.log q) := by
        have ha := (inv_two_mul_pow_mul_log_le_caCriticalParam hp_pr (by omega)).trans
          (hloc p hp_pr).2
        have hb : ε ≤ 1 / (q * Real.log q) := by
          rw [← inv_inv ε]; rw [one_div]; exact inv_anti₀ (by positivity) hinv_lb
        exact ha.trans hb
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
      have hinv_le : ((p : ℝ) ^ (n.factorization p + 1))⁻¹ ≤ 2 / q := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hq0]
        have h2 : q * Real.log q ≤ 2 * (p : ℝ) ^ (n.factorization p + 1) * Real.log q := by
          calc q * Real.log q = 1 * (q * Real.log q) := (one_mul _).symm
            _ ≤ 1 * (2 * (p : ℝ) ^ (n.factorization p + 1) * Real.log (p : ℝ)) := h1
            _ = (2 * (p : ℝ) ^ (n.factorization p + 1)) * Real.log (p : ℝ) := by ring
            _ ≤ (2 * (p : ℝ) ^ (n.factorization p + 1)) * Real.log q :=
                mul_le_mul_of_nonneg_left hlogp_le (by positivity)
        have h3 : q ≤ 2 * (p : ℝ) ^ (n.factorization p + 1) := le_of_mul_le_mul_right h2 hlogq
        linarith
      have hu1 : ((p : ℝ) ^ (n.factorization p + 1))⁻¹ ≤ 1 / 2 :=
        hinv_le.trans (by rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith)
      have h4 : 2 * ((p : ℝ) ^ (n.factorization p + 1))⁻¹ ≤ 4 / q := by
        calc 2 * ((p : ℝ) ^ (n.factorization p + 1))⁻¹ ≤ 2 * (2 / q) :=
              mul_le_mul_of_nonneg_left hinv_le (by norm_num)
          _ = 4 / q := by ring
      exact (neg_log_one_sub_le_two_mul (by positivity) hu1).trans h4
    have hcard : ((P_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3))).card : ℝ) ≤
        q ^ ((1 : ℝ) / 3) := by
      have hsub : P_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3)) ⊆
          Finset.Icc 1 ⌊q ^ ((1 : ℝ) / 3)⌋₊ := fun p hp ↦ by
        have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        exact Finset.mem_Icc.mpr
          ⟨(Nat.prime_of_mem_primesLE hmem).pos, Nat.le_floor (Finset.mem_filter.mp hp).2⟩
      have hc : (P_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3))).card ≤
          ⌊q ^ ((1 : ℝ) / 3)⌋₊ := (Finset.card_le_card hsub).trans (by simp)
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hq3_pos.le)
    calc ∑ p ∈ P_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3)), dTerm p
        ≤ ((P_lo.filter (fun p : ℕ ↦ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3))).card : ℝ) * (4 / q) := by
          simpa using Finset.sum_le_sum hterm
      _ ≤ q ^ ((1 : ℝ) / 3) * (4 / q) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * q ^ (-(2 : ℝ) / 3) := by
          rw [mul_div_assoc', show q ^ ((1 : ℝ) / 3) * 4 = 4 * q ^ ((1 : ℝ) / 3) by ring,
            mul_div_assoc, ← Real.rpow_sub_one hq0.ne']
          norm_num
  have hlo2 : ∑ p ∈ P_lo.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3)), dTerm p ≤
      8 * q ^ (-(2 : ℝ) / 3) := by
    have hle_sum : ∑ p ∈ P_lo.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3)), dTerm p ≤
        (2 * q ^ (-(1 : ℝ) / 3)) *
          ∑ p ∈ P_lo.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3)), ((p : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have ⟨hp_lo, hp_not⟩ := Finset.mem_filter.mp hp
      have ⟨hmem, hp_le_y2m⟩ := Finset.mem_filter.mp hp_lo
      have hp_gt : q ^ ((1 : ℝ) / 3) < (p : ℝ) := not_le.mp hp_not
      have hp_pr := Nat.prime_of_mem_primesLE hmem
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have ha2 := ca_factorization_ge_two_of_le_y2m hεpos hεn hp_pr hq1000 hinv_lb hp_le_y2m
      have hpow3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (n.factorization p + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hinv_le : ((p : ℝ) ^ (n.factorization p + 1))⁻¹ ≤ ((p : ℝ) ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) hpow3
      have h8 : (2 : ℝ) ≤ (p : ℝ) ^ 3 := by
        calc (2 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
      have hu1 : ((p : ℝ) ^ (n.factorization p + 1))⁻¹ ≤ 1 / 2 :=
        hinv_le.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h8)
      have hinv3 : ((p : ℝ) ^ 3)⁻¹ ≤ q ^ (-(1 : ℝ) / 3) * ((p : ℝ) ^ 2)⁻¹ := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hq0.le,
          show (p : ℝ) ^ 3 = (p : ℝ) * (p : ℝ) ^ 2 by ring, mul_inv]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hq3_pos hp_gt.le) (by positivity)
      calc dTerm p ≤ 2 * ((p : ℝ) ^ (n.factorization p + 1))⁻¹ :=
            neg_log_one_sub_le_two_mul (by positivity) hu1
        _ ≤ 2 * (q ^ (-(1 : ℝ) / 3) * ((p : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (hinv_le.trans hinv3) (by norm_num)
        _ = (2 * q ^ (-(1 : ℝ) / 3)) * ((p : ℝ) ^ 2)⁻¹ := by ring
    have htail : ∑ p ∈ P_lo.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3)),
        ((p : ℝ) ^ 2)⁻¹ ≤ 4 / q ^ ((1 : ℝ) / 3) := by
      have hsumm := TauCeti.summable_prime_inv_sq_gt (q ^ ((1 : ℝ) / 3))
      have hsub : ∑ p ∈ P_lo.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3)),
          ((p : ℝ) ^ 2)⁻¹ ≤
          ∑' p : ℕ, if p.Prime ∧ q ^ ((1 : ℝ) / 3) < (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0 := by
        calc _ = ∑ p ∈ P_lo.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ q ^ ((1 : ℝ) / 3)),
                if p.Prime ∧ q ^ ((1 : ℝ) / 3) < (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0 :=
              Finset.sum_congr rfl fun p hp ↦ by
                have ⟨h1, h2⟩ := Finset.mem_filter.mp hp
                split_ifs with h
                · rfl
                · exact absurd ⟨Nat.prime_of_mem_primesLE (Finset.mem_filter.mp h1).1,
                    not_le.mp h2⟩ h
          _ ≤ _ := hsumm.sum_le_tsum _ (fun _ _ ↦ by split_ifs <;> positivity)
      exact hsub.trans (TauCeti.tsum_prime_inv_sq_gt_le hq3_pos)
    calc _ ≤ (2 * q ^ (-(1 : ℝ) / 3)) * (4 / q ^ ((1 : ℝ) / 3)) :=
          hle_sum.trans (mul_le_mul_of_nonneg_left htail (by positivity))
      _ = 8 * q ^ (-(2 : ℝ) / 3) := by
          rw [mul_div_assoc', show 2 * q ^ (-(1 : ℝ) / 3) * 4 = 8 * q ^ (-(1 : ℝ) / 3) by ring,
            mul_div_assoc, ← Real.rpow_sub hq0]
          norm_num
  calc _ ≤ 4 * q ^ (-(2 : ℝ) / 3) + 8 * q ^ (-(2 : ℝ) / 3) := add_le_add hlo1 hlo2
    _ = 12 * q ^ (-(2 : ℝ) / 3) := by ring
    _ ≤ 12 * (1 / (Real.sqrt q * (Real.log q) ^ 2)) :=
        mul_le_mul_of_nonneg_left hq23_le (by norm_num)
    _ = 12 / (Real.sqrt q * (Real.log q) ^ 2) := by ring

private lemma ca_euler_defect_P_hi {C₂ ε : ℝ} {n : ℕ}
    (hC₂pos : 0 < C₂)
    (hC₂ : ∀ y x : ℝ, 4 ≤ y → y ≤ x →
      |(∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ)), ((p : ℝ) ^ 2)⁻¹) -
        (1 / (y * Real.log y) - 1 / (x * Real.log x))| ≤ C₂ / (y * (Real.log y) ^ 2))
    (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n) (hn2 : 2 ≤ n)
    (hq1000 : (1000 : ℝ) ≤ (n.greatestPrimeFactor : ℝ))
    (hlogq16 : 16 ≤ Real.log (n.greatestPrimeFactor : ℝ))
    (hlog5_sq : (Real.log (n.greatestPrimeFactor : ℝ)) ^ 5 ≤
      Real.sqrt (n.greatestPrimeFactor : ℝ))
    (hy2p_le_q : Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
      (1 + 4 / Real.log (n.greatestPrimeFactor : ℝ)) ≤ (n.greatestPrimeFactor : ℝ))
    (h4_le_y2m : 4 ≤ Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
      (1 - 4 / Real.log (n.greatestPrimeFactor : ℝ)))
    (hinv_ub1 : ε⁻¹ ≤ (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ) *
      (1 + 1 / Real.log (n.greatestPrimeFactor : ℝ))) :
    let qN : ℕ := n.greatestPrimeFactor
    let q : ℝ := (qN : ℝ)
    let y₂p : ℝ := Real.sqrt (2 * q) * (1 + 4 / Real.log q)
    |(∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂p < (p : ℝ)),
        -Real.log (1 - ((p : ℝ) ^ (n.factorization p + 1))⁻¹)) -
      Real.sqrt 2 / (Real.sqrt q * Real.log q)| ≤
      (45 + 4 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by
  intro qN q y₂p
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := by linarith
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqq_sq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hy2m_le_y2p : Real.sqrt (2 * q) * (1 - 4 / Real.log q) ≤ y₂p := by
    dsimp only [y₂p]
    have : 0 < 4 / Real.log q := by positivity
    nlinarith [Real.sqrt_nonneg (2 * q)]
  have hy2p_pos : 0 < y₂p := by linarith
  let dTerm : ℕ → ℝ := fun p ↦ -Real.log (1 - ((p : ℝ) ^ (n.factorization p + 1))⁻¹)
  let P_hi := (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂p < (p : ℝ))
  have hterm_hi : ∀ p ∈ P_hi, dTerm p = -Real.log (1 - ((p : ℝ) ^ 2)⁻¹) := fun p hp ↦ by
    have ⟨hmem, hgt⟩ := Finset.mem_filter.mp hp
    have h1 := ca_factorization_eq_one_of_gt_y2p hεpos hεn hn2
      (Nat.prime_of_mem_primesLE hmem) (Nat.le_of_mem_primesLE hmem) (by linarith) hinv_ub1 hgt
    simp [dTerm, h1]
  have hrem_hi : |∑ p ∈ P_hi, (dTerm p - ((p : ℝ) ^ 2)⁻¹)| ≤
      4 / (Real.sqrt q * (Real.log q) ^ 2) := by
    have hnn : 0 ≤ ∑ p ∈ P_hi, (dTerm p - ((p : ℝ) ^ 2)⁻¹) := Finset.sum_nonneg fun p hp ↦ by
      rw [hterm_hi p hp]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).two_le
      have hu1 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      exact (neg_log_one_sub_bounds hu1).1
    rw [abs_of_nonneg hnn]
    have hle1 : ∑ p ∈ P_hi, (dTerm p - ((p : ℝ) ^ 2)⁻¹) ≤
        (2 / y₂p ^ 2) * ∑ p ∈ P_hi, ((p : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [hterm_hi p hp]
      have ⟨hmem, hgt⟩ := Finset.mem_filter.mp hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hmem).two_le
      have hu1 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      have h2 := (neg_log_one_sub_bounds hu1).2
      have hp2_ge : y₂p ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ hy2p_pos.le hgt.le 2
      have hinv_le : ((p : ℝ) ^ 2)⁻¹ ≤ (y₂p ^ 2)⁻¹ := inv_anti₀ (by positivity) hp2_ge
      calc -Real.log (1 - ((p : ℝ) ^ 2)⁻¹) - ((p : ℝ) ^ 2)⁻¹
          ≤ 2 * (((p : ℝ) ^ 2)⁻¹) ^ 2 := h2
        _ = 2 * ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ 2 * (y₂p ^ 2)⁻¹ * ((p : ℝ) ^ 2)⁻¹ := by gcongr
        _ = (2 / y₂p ^ 2) * ((p : ℝ) ^ 2)⁻¹ := by ring
    have htail : ∑ p ∈ P_hi, ((p : ℝ) ^ 2)⁻¹ ≤ 4 / y₂p := by
      have hsumm := TauCeti.summable_prime_inv_sq_gt y₂p
      have hsub : ∑ p ∈ P_hi, ((p : ℝ) ^ 2)⁻¹ ≤
          ∑' p : ℕ, if p.Prime ∧ y₂p < (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0 := by
        calc ∑ p ∈ P_hi, ((p : ℝ) ^ 2)⁻¹
            = ∑ p ∈ P_hi, if p.Prime ∧ y₂p < (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0 :=
              Finset.sum_congr rfl fun p hp ↦ by
                have ⟨h1, h2⟩ := Finset.mem_filter.mp hp
                split_ifs with h
                · rfl
                · exact absurd ⟨Nat.prime_of_mem_primesLE h1, h2⟩ h
          _ ≤ _ := hsumm.sum_le_tsum P_hi (fun p _ ↦ by split_ifs <;> positivity)
      exact hsub.trans (TauCeti.tsum_prime_inv_sq_gt_le hy2p_pos)
    have hy2p_ge : Real.sqrt (2 * q) ≤ y₂p := by
      dsimp only [y₂p]
      have : 0 ≤ 4 / Real.log q := by positivity
      nlinarith [Real.sqrt_nonneg (2 * q)]
    have hy2p_sq : 2 * q ≤ y₂p ^ 2 := by
      calc 2 * q = (Real.sqrt (2 * q)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ y₂p ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy2p_ge 2
    have hy2p_ge_sqq : Real.sqrt q ≤ y₂p := (Real.sqrt_le_sqrt (by linarith)).trans hy2p_ge
    calc ∑ p ∈ P_hi, (dTerm p - ((p : ℝ) ^ 2)⁻¹)
        ≤ (2 / y₂p ^ 2) * (4 / y₂p) :=
          hle1.trans (mul_le_mul_of_nonneg_left htail (by positivity))
      _ ≤ (2 / (2 * q)) * (4 / Real.sqrt q) := by gcongr
      _ = 4 / (q * Real.sqrt q) := by field_simp [hq0.ne', hsqq.ne']
      _ ≤ 4 / (Real.sqrt q * (Real.log q) ^ 2) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have hlog2_le : (Real.log q) ^ 2 ≤ q := by
            have h1 : (Real.log q) ^ 2 ≤ (Real.log q) ^ 5 := by
              have h16 : (1 : ℝ) ≤ Real.log q := by linarith
              calc (Real.log q) ^ 2 = (Real.log q) ^ 2 * 1 := (mul_one _).symm
                _ ≤ (Real.log q) ^ 2 * (Real.log q) ^ 3 :=
                    mul_le_mul_of_nonneg_left (one_le_pow₀ h16) (by positivity)
                _ = (Real.log q) ^ 5 := by ring
            have hsq_le : Real.sqrt q ≤ q := by rw [Real.sqrt_le_left hq0.le]; nlinarith
            exact h1.trans (hlog5_sq.trans hsq_le)
          calc Real.sqrt q * (Real.log q) ^ 2 ≤ Real.sqrt q * q :=
                mul_le_mul_of_nonneg_left hlog2_le hsqq.le
            _ = q * Real.sqrt q := by ring
  have hsq_sum : |(∑ p ∈ P_hi, ((p : ℝ) ^ 2)⁻¹) -
      (1 / (y₂p * Real.log y₂p) - 1 / (q * Real.log q))| ≤
      (4 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by
    have h1 := hC₂ y₂p q (h4_le_y2m.trans hy2m_le_y2p) hy2p_le_q
    rw [Nat.floor_natCast] at h1
    have hy2p_ge_sq : Real.sqrt q ≤ y₂p := by
      have : Real.sqrt q ≤ Real.sqrt (2 * q) := Real.sqrt_le_sqrt (by linarith)
      dsimp only [y₂p]
      have : 0 ≤ 4 / Real.log q := by positivity
      nlinarith [Real.sqrt_nonneg (2 * q)]
    have hlogy2p_ge : Real.log q / 2 ≤ Real.log y₂p := by
      have hle := Real.log_le_log hsqq hy2p_ge_sq
      rw [Real.log_sqrt hq0.le] at hle
      exact hle
    refine h1.trans ?_
    calc C₂ / (y₂p * (Real.log y₂p) ^ 2)
        ≤ C₂ / (Real.sqrt q * (Real.log q / 2) ^ 2) := by
          refine div_le_div_of_nonneg_left hC₂pos.le (by positivity) ?_
          exact mul_le_mul hy2p_ge_sq (pow_le_pow_left₀ (by positivity) hlogy2p_ge 2)
            (by positivity) hy2p_pos.le
      _ = (4 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by ring
  have hinv_y2p := inv_y2_mul_log_y2_sub_asymptotic (q := q) (s := 4) hq1000
    (by norm_num) hlogq16
  have hq_inv_le : 1 / (q * Real.log q) ≤ 1 / (Real.sqrt q * (Real.log q) ^ 2) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have hlog_le_sq : Real.log q ≤ Real.sqrt q := by
      have : Real.log q ≤ (Real.log q) ^ 5 := by
        have h16 : (1 : ℝ) ≤ Real.log q := by linarith
        calc Real.log q = Real.log q * 1 := (mul_one _).symm
          _ ≤ Real.log q * (Real.log q) ^ 4 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ h16) (by positivity)
          _ = (Real.log q) ^ 5 := by ring
      exact this.trans hlog5_sq
    calc Real.sqrt q * (Real.log q) ^ 2
        = (Real.sqrt q * Real.log q) * Real.log q := by ring
      _ ≤ (Real.sqrt q * Real.log q) * Real.sqrt q :=
          mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
      _ = (Real.sqrt q * Real.sqrt q) * Real.log q := by ring
      _ = q * Real.log q := by rw [hsqq_sq]
  have hrew : (∑ p ∈ P_hi, dTerm p) - Real.sqrt 2 / (Real.sqrt q * Real.log q) =
      (∑ p ∈ P_hi, (dTerm p - ((p : ℝ) ^ 2)⁻¹)) +
      ((∑ p ∈ P_hi, ((p : ℝ) ^ 2)⁻¹) - (1 / (y₂p * Real.log y₂p) - 1 / (q * Real.log q))) +
      (1 / (y₂p * Real.log y₂p) - Real.sqrt 2 / (Real.sqrt q * Real.log q)) -
      1 / (q * Real.log q) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrew]
  have htri4 : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦
    calc |a + b + c - d| ≤ |a + b + c| + |d| := abs_sub _ _
      _ ≤ |a + b| + |c| + |d| := by linarith [abs_add_le (a + b) c]
      _ ≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le a b]
  refine (htri4 _ _ _ _).trans ?_
  rw [abs_of_pos (by positivity : 0 < 1 / (q * Real.log q))]
  calc _ ≤ 4 / (Real.sqrt q * (Real.log q) ^ 2) + (4 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) +
          40 / (Real.sqrt q * (Real.log q) ^ 2) + 1 / (Real.sqrt q * (Real.log q) ^ 2) := by
            linarith [hrem_hi, hsq_sum, hinv_y2p, hq_inv_le]
    _ = (45 + 4 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by ring

private lemma ca_euler_defect_P_mid {C₂ ε : ℝ} {n : ℕ}
    (hC₂pos : 0 < C₂)
    (hC₂ : ∀ y x : ℝ, 4 ≤ y → y ≤ x →
      |(∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ)), ((p : ℝ) ^ 2)⁻¹) -
        (1 / (y * Real.log y) - 1 / (x * Real.log x))| ≤ C₂ / (y * (Real.log y) ^ 2))
    (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n) (hn2 : 2 ≤ n)
    (hq1000 : (1000 : ℝ) ≤ (n.greatestPrimeFactor : ℝ))
    (hlogq16 : 16 ≤ Real.log (n.greatestPrimeFactor : ℝ))
    (h4_le_y2m : 4 ≤ Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
      (1 - 4 / Real.log (n.greatestPrimeFactor : ℝ))) :
    let qN : ℕ := n.greatestPrimeFactor
    let q : ℝ := (qN : ℝ)
    let y₂m : ℝ := Real.sqrt (2 * q) * (1 - 4 / Real.log q)
    let y₂p : ℝ := Real.sqrt (2 * q) * (1 + 4 / Real.log q)
    |∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p),
      -Real.log (1 - ((p : ℝ) ^ (n.factorization p + 1))⁻¹)| ≤
      (160 + 44 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by
  intro qN q y₂m y₂p
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := by linarith
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hy2m_pos : 0 < y₂m := by linarith
  have hy2m_le_y2p : y₂m ≤ y₂p := by
    dsimp only [y₂m, y₂p]
    have : 0 < 4 / Real.log q := by positivity
    nlinarith [Real.sqrt_nonneg (2 * q)]
  let dTerm : ℕ → ℝ := fun p ↦ -Real.log (1 - ((p : ℝ) ^ (n.factorization p + 1))⁻¹)
  let P_mid := (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p)
  have hnn : 0 ≤ ∑ p ∈ P_mid, dTerm p := Finset.sum_nonneg fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).two_le
    have hpow : (2 : ℝ) ≤ (p : ℝ) ^ (n.factorization p + 1) := by
      calc (2 : ℝ) ≤ (p : ℝ) := hp2
        _ = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℝ) ^ (n.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hu1 : ((p : ℝ) ^ (n.factorization p + 1))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hpow
    have := (neg_log_one_sub_bounds hu1).1
    dsimp only [dTerm]; linarith [show 0 ≤ ((p : ℝ) ^ (n.factorization p + 1))⁻¹ by positivity]
  rw [abs_of_nonneg hnn]
  have hle_sq : ∑ p ∈ P_mid, dTerm p ≤ 2 * ∑ p ∈ P_mid, ((p : ℝ) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hmem := (Finset.mem_filter.mp hp).1
    have hp_pr := Nat.prime_of_mem_primesLE hmem
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have ha1 : 1 ≤ n.factorization p := by
      have hm : p ∈ n.primeFactors := by
        rw [primeFactors_eq_primesLE_of_isColossallyAbundant ⟨ε, hεpos, hεn⟩ hn2]; exact hmem
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hm))
    have hpow_ge : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (n.factorization p + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hinv_le : ((p : ℝ) ^ (n.factorization p + 1))⁻¹ ≤ ((p : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hpow_ge
    have hu1 : ((p : ℝ) ^ (n.factorization p + 1))⁻¹ ≤ 1 / 2 :=
      hinv_le.trans (by rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith)
    exact (neg_log_one_sub_le_two_mul (by positivity) hu1).trans (by linarith)
  have hsub_mid : P_mid ⊆ (Nat.primesLE ⌊y₂p⌋₊).filter (fun p : ℕ ↦ y₂m < (p : ℝ)) :=
    fun p hp ↦ by
    have ⟨hmem, hgt, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, Nat.prime_of_mem_primesLE hmem⟩, hgt⟩
  have hsum_sub : ∑ p ∈ P_mid, ((p : ℝ) ^ 2)⁻¹ ≤
      ∑ p ∈ (Nat.primesLE ⌊y₂p⌋₊).filter (fun p : ℕ ↦ y₂m < (p : ℝ)), ((p : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_mid fun _ _ _ ↦ by positivity
  have h1 := hC₂ y₂m y₂p h4_le_y2m hy2m_le_y2p
  have hinv_y2m : |1 / (y₂m * Real.log y₂m) - Real.sqrt 2 / (Real.sqrt q * Real.log q)| ≤
      40 / (Real.sqrt q * (Real.log q) ^ 2) := by
    have h := inv_y2_mul_log_y2_sub_asymptotic (q := q) (s := -4) hq1000 (by norm_num) hlogq16
    dsimp only at h
    have hy2m_rw : Real.sqrt (2 * q) * (1 + (-4 : ℝ) / Real.log q) = y₂m := by
      dsimp only [y₂m]; ring
    rwa [hy2m_rw] at h
  have hinv_y2p : |1 / (y₂p * Real.log y₂p) - Real.sqrt 2 / (Real.sqrt q * Real.log q)| ≤
      40 / (Real.sqrt q * (Real.log q) ^ 2) :=
    inv_y2_mul_log_y2_sub_asymptotic (q := q) (s := 4) hq1000 (by norm_num) hlogq16
  have hdiff_inv : 1 / (y₂m * Real.log y₂m) - 1 / (y₂p * Real.log y₂p) ≤
      80 / (Real.sqrt q * (Real.log q) ^ 2) := by
    have hm := (le_abs_self (1 / (y₂m * Real.log y₂m) -
      Real.sqrt 2 / (Real.sqrt q * Real.log q))).trans hinv_y2m
    have hp := (neg_le_abs (1 / (y₂p * Real.log y₂p) -
      Real.sqrt 2 / (Real.sqrt q * Real.log q))).trans hinv_y2p
    calc 1 / (y₂m * Real.log y₂m) - 1 / (y₂p * Real.log y₂p)
        = (1 / (y₂m * Real.log y₂m) - Real.sqrt 2 / (Real.sqrt q * Real.log q)) +
          -(1 / (y₂p * Real.log y₂p) - Real.sqrt 2 / (Real.sqrt q * Real.log q)) := by ring
      _ ≤ 40 / (Real.sqrt q * (Real.log q) ^ 2) + 40 / (Real.sqrt q * (Real.log q) ^ 2) :=
          add_le_add hm hp
      _ = 80 / (Real.sqrt q * (Real.log q) ^ 2) := by ring
  have hy2m_ge : (3 / 4 : ℝ) * Real.sqrt q ≤ y₂m := by
    dsimp only [y₂m]
    have h34 : 3 / 4 ≤ 1 - 4 / Real.log q := by
      have : 4 / Real.log q ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogq (by norm_num)]; linarith
      linarith
    have hsq2 : Real.sqrt q ≤ Real.sqrt (2 * q) := Real.sqrt_le_sqrt (by linarith)
    calc (3 / 4 : ℝ) * Real.sqrt q ≤ (3 / 4 : ℝ) * Real.sqrt (2 * q) := by linarith
      _ = Real.sqrt (2 * q) * (3 / 4) := by ring
      _ ≤ Real.sqrt (2 * q) * (1 - 4 / Real.log q) :=
          mul_le_mul_of_nonneg_left h34 (Real.sqrt_nonneg _)
  have hlogy2m_ge : Real.log q / 4 ≤ Real.log y₂m := by
    have h1 : Real.sqrt q / 2 ≤ y₂m := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div hsqq.ne' (by norm_num), Real.log_sqrt hq0.le] at h2
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have herr_y2m : C₂ / (y₂m * (Real.log y₂m) ^ 2) ≤
      (22 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by
    calc C₂ / (y₂m * (Real.log y₂m) ^ 2)
        ≤ C₂ / (((3 / 4 : ℝ) * Real.sqrt q) * (Real.log q / 4) ^ 2) := by
          refine div_le_div_of_nonneg_left hC₂pos.le (by positivity) ?_
          exact mul_le_mul hy2m_ge (pow_le_pow_left₀ (by positivity) hlogy2m_ge 2)
            (by positivity) hy2m_pos.le
      _ = (64 / 3 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by ring
      _ ≤ (22 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsum_le : ∑ p ∈ (Nat.primesLE ⌊y₂p⌋₊).filter (fun p : ℕ ↦ y₂m < (p : ℝ)),
      ((p : ℝ) ^ 2)⁻¹ ≤ (80 + 22 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by
    have := (abs_le.mp h1).2
    rw [add_div]
    linarith
  calc ∑ p ∈ P_mid, dTerm p ≤ 2 * ∑ p ∈ P_mid, ((p : ℝ) ^ 2)⁻¹ := hle_sq
    _ ≤ 2 * ((80 + 22 * C₂) / (Real.sqrt q * (Real.log q) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hsum_sub.trans hsum_le) (by norm_num)
    _ = (160 + 44 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by ring

private lemma ca_euler_defect_asymptotic {C₂ ε : ℝ} {n : ℕ}
    (hC₂pos : 0 < C₂)
    (hC₂ : ∀ y x : ℝ, 4 ≤ y → y ≤ x →
      |(∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ)), ((p : ℝ) ^ 2)⁻¹) -
        (1 / (y * Real.log y) - 1 / (x * Real.log x))| ≤ C₂ / (y * (Real.log y) ^ 2))
    (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n) (hn2 : 2 ≤ n)
    (hq1000 : (1000 : ℝ) ≤ (n.greatestPrimeFactor : ℝ))
    (hlogq16 : 16 ≤ Real.log (n.greatestPrimeFactor : ℝ))
    (hlog5_sq : (Real.log (n.greatestPrimeFactor : ℝ)) ^ 5 ≤
      Real.sqrt (n.greatestPrimeFactor : ℝ))
    (hq3_log2 : (n.greatestPrimeFactor : ℝ) ^ ((1 : ℝ) / 3) *
      (Real.log (n.greatestPrimeFactor : ℝ)) ^ 2 ≤ Real.sqrt (n.greatestPrimeFactor : ℝ))
    (hy2p_le_q : Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
      (1 + 4 / Real.log (n.greatestPrimeFactor : ℝ)) ≤ (n.greatestPrimeFactor : ℝ))
    (h4_le_y2m : 4 ≤ Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
      (1 - 4 / Real.log (n.greatestPrimeFactor : ℝ)))
    (hinv_lb : (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ) ≤ ε⁻¹)
    (hinv_ub1 : ε⁻¹ ≤ (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ) *
      (1 + 1 / Real.log (n.greatestPrimeFactor : ℝ))) :
    let qN : ℕ := n.greatestPrimeFactor
    let q : ℝ := (qN : ℝ)
    |(∑ p ∈ Nat.primesLE qN, -Real.log (1 - ((p : ℝ) ^ (n.factorization p + 1))⁻¹)) -
      Real.sqrt 2 / (Real.sqrt q * Real.log q)| ≤
      (220 + 48 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by
  intro qN q
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := by linarith
  let y₂m : ℝ := Real.sqrt (2 * q) * (1 - 4 / Real.log q)
  let y₂p : ℝ := Real.sqrt (2 * q) * (1 + 4 / Real.log q)
  have hy2m_le_y2p : y₂m ≤ y₂p := by
    dsimp only [y₂m, y₂p]
    have : 0 < 4 / Real.log q := by positivity
    nlinarith [Real.sqrt_nonneg (2 * q)]
  let dTerm : ℕ → ℝ := fun p ↦ -Real.log (1 - ((p : ℝ) ^ (n.factorization p + 1))⁻¹)
  let D : ℝ := ∑ p ∈ Nat.primesLE qN, dTerm p
  change |D - Real.sqrt 2 / (Real.sqrt q * Real.log q)| ≤ _
  let P_hi := (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂p < (p : ℝ))
  let P_mid := (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p)
  let P_lo := (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂m)
  have hD_split : D = (∑ p ∈ P_hi, dTerm p) + (∑ p ∈ P_mid, dTerm p) + ∑ p ∈ P_lo, dTerm p := by
    dsimp only [D, P_hi, P_mid, P_lo]
    have s1 := (Finset.sum_filter_add_sum_filter_not (Nat.primesLE qN)
      (fun p : ℕ ↦ (p : ℝ) ≤ y₂p) dTerm).symm
    have s2 := (Finset.sum_filter_add_sum_filter_not
      ((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂p))
      (fun p : ℕ ↦ (p : ℝ) ≤ y₂m) dTerm).symm
    have eq1 : ((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂p)).filter
        (fun p : ℕ ↦ (p : ℝ) ≤ y₂m) =
        (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂m) := by
      ext p; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨h, _⟩, hm⟩; exact ⟨h, hm⟩
      · rintro ⟨h, hm⟩; exact ⟨⟨h, hm.trans hy2m_le_y2p⟩, hm⟩
    have eq2 : ((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂p)).filter
        (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y₂m) =
        (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p) := by
      ext p; simp only [Finset.mem_filter, not_le]; constructor
      · rintro ⟨⟨h, hp⟩, hm⟩; exact ⟨h, hm, hp⟩
      · rintro ⟨h, hm, hp⟩; exact ⟨⟨h, hp⟩, hm⟩
    have eq3 : (Nat.primesLE qN).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y₂p) =
        (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂p < (p : ℝ)) := by
      ext p; simp only [Finset.mem_filter, not_le]
    rw [s1, s2, eq1, eq2, eq3]; ring
  have hP_hi : |(∑ p ∈ P_hi, dTerm p) - Real.sqrt 2 / (Real.sqrt q * Real.log q)| ≤
      (45 + 4 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) :=
    ca_euler_defect_P_hi hC₂pos hC₂ hεpos hεn hn2 hq1000 hlogq16 hlog5_sq hy2p_le_q h4_le_y2m
      hinv_ub1
  have hP_mid : |∑ p ∈ P_mid, dTerm p| ≤ (160 + 44 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) :=
    ca_euler_defect_P_mid hC₂pos hC₂ hεpos hεn hn2 hq1000 hlogq16 h4_le_y2m
  have hP_lo : |∑ p ∈ P_lo, dTerm p| ≤ 12 / (Real.sqrt q * (Real.log q) ^ 2) :=
    ca_euler_defect_P_lo hεpos hεn hq1000 hlogq16 hq3_log2 hinv_lb
  rw [hD_split]
  have hrew : (∑ p ∈ P_hi, dTerm p) + (∑ p ∈ P_mid, dTerm p) + (∑ p ∈ P_lo, dTerm p) -
      Real.sqrt 2 / (Real.sqrt q * Real.log q) =
      ((∑ p ∈ P_hi, dTerm p) - Real.sqrt 2 / (Real.sqrt q * Real.log q)) +
      (∑ p ∈ P_mid, dTerm p) + (∑ p ∈ P_lo, dTerm p) := by ring
  rw [hrew]
  have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  refine (htri3 _ _ _).trans ?_
  calc _ ≤ (45 + 4 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) +
          (160 + 44 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) +
          12 / (Real.sqrt q * (Real.log q) ^ 2) := by linarith [hP_hi, hP_mid, hP_lo]
    _ = (217 + 48 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by ring
    _ ≤ (220 + 48 * C₂) / (Real.sqrt q * (Real.log q) ^ 2) := by
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma ca_log_log_log_asymptotic {L q Cθ C_log : ℝ}
    (hCθpos : 0 < Cθ) (hClog_nn : 0 ≤ C_log)
    (hq1000 : 1000 ≤ q) (hlogq16 : 16 ≤ Real.log q)
    (hlog5_sq : (Real.log q) ^ 5 ≤ Real.sqrt q)
    (hθ : |Chebyshev.theta q - q| ≤ Cθ * Real.sqrt q * (Real.log q) ^ 2)
    (hL_asymp : |L - (Chebyshev.theta q + Real.sqrt (2 * q))| ≤ C_log * Real.sqrt q / Real.log q)
    (hd1_sm : (Cθ + 2 + C_log) * (Real.log q) ^ 2 / Real.sqrt q ≤ 1 / 2)
    (hll2_sm : ((Cθ + 2 + C_log) + (C_log + 2 * (Cθ + 2 + C_log) ^ 2)) *
      Real.log q / Real.sqrt q ≤ 1 / 2) :
    let C_d1 : ℝ := Cθ + 2 + C_log
    let C_ll1 : ℝ := C_log + 2 * C_d1 ^ 2
    let C_ll2 : ℝ := C_d1 + C_ll1
    let C_lll : ℝ := C_ll1 + 2 * C_ll2 ^ 2
    |(L - q) / q| ≤ C_d1 * (Real.log q) ^ 2 / Real.sqrt q ∧
    |Real.log L - Real.log q| ≤ C_ll2 * (Real.log q) ^ 2 / Real.sqrt q ∧
    |(Real.log (Real.log L) - Real.log (Real.log q)) -
      ((Chebyshev.theta q - q) / (q * Real.log q) + Real.sqrt 2 / (Real.sqrt q * Real.log q))| ≤
      C_lll / (Real.sqrt q * (Real.log q) ^ 2) ∧
    0 < Real.log L ∧ Real.log L ≤ 2 * Real.log q := by
  intro C_d1 C_ll1 C_ll2 C_lll
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := by linarith
  have hlogq1 : (1 : ℝ) ≤ Real.log q := by linarith
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqq_sq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hC_d1_nn : 0 ≤ C_d1 := by dsimp only [C_d1]; positivity
  have hC_ll1_nn : 0 ≤ C_ll1 := by dsimp only [C_ll1]; positivity
  have hC_ll2_nn : 0 ≤ C_ll2 := by dsimp only [C_ll2]; positivity
  let δ₁ : ℝ := (L - q) / q
  have hδ₁_asymp : |δ₁ - ((Chebyshev.theta q - q) / q + Real.sqrt 2 / Real.sqrt q)| ≤
      C_log / (Real.sqrt q * Real.log q) := by
    have hrew : δ₁ - ((Chebyshev.theta q - q) / q + Real.sqrt 2 / Real.sqrt q) =
        (L - (Chebyshev.theta q + Real.sqrt (2 * q))) / q := by
      have h2q : Real.sqrt 2 / Real.sqrt q = Real.sqrt (2 * q) / q := by
        rw [Real.sqrt_mul (by norm_num), div_eq_div_iff hsqq.ne' hq0.ne']
        calc Real.sqrt 2 * q = Real.sqrt 2 * (Real.sqrt q * Real.sqrt q) := by rw [hsqq_sq]
          _ = Real.sqrt 2 * Real.sqrt q * Real.sqrt q := by ring
      dsimp only [δ₁]
      rw [h2q]
      ring
    rw [hrew, abs_div, abs_of_pos hq0]
    calc |L - (Chebyshev.theta q + Real.sqrt (2 * q))| / q
        ≤ (C_log * Real.sqrt q / Real.log q) / q :=
          div_le_div_of_nonneg_right hL_asymp hq0.le
      _ = C_log / (Real.sqrt q * Real.log q) := by
          rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
          calc C_log * Real.sqrt q * (Real.sqrt q * Real.log q)
              = C_log * (Real.sqrt q * Real.sqrt q) * Real.log q := by ring
            _ = C_log * q * Real.log q := by rw [hsqq_sq]
            _ = C_log * (Real.log q * q) := by ring
  have hδ₁_abs : |δ₁| ≤ C_d1 * (Real.log q) ^ 2 / Real.sqrt q := by
    have hθ_q : |(Chebyshev.theta q - q) / q| ≤ Cθ * (Real.log q) ^ 2 / Real.sqrt q := by
      rw [abs_div, abs_of_pos hq0]
      calc |Chebyshev.theta q - q| / q
          ≤ (Cθ * Real.sqrt q * (Real.log q) ^ 2) / q :=
            div_le_div_of_nonneg_right hθ hq0.le
        _ = Cθ * (Real.log q) ^ 2 / Real.sqrt q := by
            rw [div_eq_div_iff hq0.ne' hsqq.ne']
            calc Cθ * Real.sqrt q * (Real.log q) ^ 2 * Real.sqrt q
                = Cθ * (Real.sqrt q * Real.sqrt q) * (Real.log q) ^ 2 := by ring
              _ = Cθ * q * (Real.log q) ^ 2 := by rw [hsqq_sq]
              _ = Cθ * (Real.log q) ^ 2 * q := by ring
    have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2_bd : Real.sqrt 2 / Real.sqrt q ≤ 2 * (Real.log q) ^ 2 / Real.sqrt q := by
      refine div_le_div_of_nonneg_right ?_ hsqq.le
      calc Real.sqrt 2 ≤ 2 := hsq2_le2
        _ = 2 * 1 := (mul_one 2).symm
        _ ≤ 2 * (Real.log q) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hlogq1) (by norm_num)
    have hlog_bd : C_log / (Real.sqrt q * Real.log q) ≤ C_log * (Real.log q) ^ 2 / Real.sqrt q := by
      rw [div_le_div_iff₀ (by positivity) hsqq]
      calc C_log * Real.sqrt q = (C_log * Real.sqrt q) * 1 := (mul_one _).symm
        _ ≤ (C_log * Real.sqrt q) * (Real.log q) ^ 3 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hlogq1) (by positivity)
        _ = C_log * (Real.log q) ^ 2 * (Real.sqrt q * Real.log q) := by ring
    have htri : |δ₁| ≤ |δ₁ - ((Chebyshev.theta q - q) / q + Real.sqrt 2 / Real.sqrt q)| +
        |(Chebyshev.theta q - q) / q| + |Real.sqrt 2 / Real.sqrt q| := by
      have h1 := abs_add_le (δ₁ - ((Chebyshev.theta q - q) / q + Real.sqrt 2 / Real.sqrt q))
        ((Chebyshev.theta q - q) / q + Real.sqrt 2 / Real.sqrt q)
      have h2 := abs_add_le ((Chebyshev.theta q - q) / q) (Real.sqrt 2 / Real.sqrt q)
      simp only [sub_add_cancel] at h1
      linarith
    rw [abs_of_pos (by positivity : 0 < Real.sqrt 2 / Real.sqrt q)] at htri
    calc |δ₁| ≤ C_log * (Real.log q) ^ 2 / Real.sqrt q +
            Cθ * (Real.log q) ^ 2 / Real.sqrt q + 2 * (Real.log q) ^ 2 / Real.sqrt q := by
              linarith [hδ₁_asymp.trans hlog_bd, hθ_q, h2_bd]
      _ = C_d1 * (Real.log q) ^ 2 / Real.sqrt q := by dsimp only [C_d1]; ring
  have hδ₁_half : |δ₁| ≤ 1 / 2 := hδ₁_abs.trans hd1_sm
  have hL_eq : L = q * (1 + δ₁) := by dsimp only [δ₁]; field_simp [hq0.ne']; ring
  have h1δ₁_pos : 0 < 1 + δ₁ := by linarith [(abs_le.mp hδ₁_half).1]
  have hll_diff : Real.log L - Real.log q = Real.log (1 + δ₁) := by
    rw [hL_eq, Real.log_mul hq0.ne' h1δ₁_pos.ne']; ring
  have hδ₁_sq : 2 * δ₁ ^ 2 ≤ 2 * C_d1 ^ 2 / (Real.sqrt q * Real.log q) := by
    have hsq : δ₁ ^ 2 ≤ C_d1 ^ 2 * (Real.log q) ^ 4 / q := by
      calc δ₁ ^ 2 = |δ₁| ^ 2 := (sq_abs _).symm
        _ ≤ (C_d1 * (Real.log q) ^ 2 / Real.sqrt q) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hδ₁_abs 2
        _ = C_d1 ^ 2 * (Real.log q) ^ 4 / q := by
            rw [div_pow, mul_pow, Real.sq_sqrt hq0.le]; ring
    calc 2 * δ₁ ^ 2 ≤ 2 * (C_d1 ^ 2 * (Real.log q) ^ 4 / q) := by linarith
      _ = (2 * C_d1 ^ 2 * (Real.log q) ^ 4) / q := by ring
      _ ≤ 2 * C_d1 ^ 2 / (Real.sqrt q * Real.log q) := by
          rw [div_le_div_iff₀ hq0 (by positivity)]
          calc 2 * C_d1 ^ 2 * (Real.log q) ^ 4 * (Real.sqrt q * Real.log q)
              = (2 * C_d1 ^ 2 * Real.sqrt q) * (Real.log q) ^ 5 := by ring
            _ ≤ (2 * C_d1 ^ 2 * Real.sqrt q) * Real.sqrt q :=
                mul_le_mul_of_nonneg_left hlog5_sq (by positivity)
            _ = 2 * C_d1 ^ 2 * (Real.sqrt q * Real.sqrt q) := by ring
            _ = 2 * C_d1 ^ 2 * q := by rw [hsqq_sq]
  have hll_asymp : |(Real.log L - Real.log q) -
      ((Chebyshev.theta q - q) / q + Real.sqrt 2 / Real.sqrt q)| ≤
      C_ll1 / (Real.sqrt q * Real.log q) := by
    rw [hll_diff]
    have h1 := abs_log_one_add_sub_le hδ₁_half
    have htri := abs_add_le (Real.log (1 + δ₁) - δ₁)
      (δ₁ - ((Chebyshev.theta q - q) / q + Real.sqrt 2 / Real.sqrt q))
    have hrew : (Real.log (1 + δ₁) - δ₁) +
        (δ₁ - ((Chebyshev.theta q - q) / q + Real.sqrt 2 / Real.sqrt q)) =
        Real.log (1 + δ₁) - ((Chebyshev.theta q - q) / q + Real.sqrt 2 / Real.sqrt q) := by ring
    rw [hrew] at htri
    calc _ ≤ 2 * C_d1 ^ 2 / (Real.sqrt q * Real.log q) + C_log / (Real.sqrt q * Real.log q) := by
          linarith [h1.trans hδ₁_sq, hδ₁_asymp]
      _ = C_ll1 / (Real.sqrt q * Real.log q) := by dsimp only [C_ll1]; ring
  have hll_abs : |Real.log L - Real.log q| ≤ C_ll2 * (Real.log q) ^ 2 / Real.sqrt q := by
    rw [hll_diff]
    have h1 := abs_log_one_add_sub_le hδ₁_half
    have hle2 : 2 * C_d1 ^ 2 / (Real.sqrt q * Real.log q) ≤
        C_ll1 * (Real.log q) ^ 2 / Real.sqrt q := by
      rw [div_le_div_iff₀ (by positivity) hsqq]
      have h2d : 2 * C_d1 ^ 2 ≤ C_ll1 := by dsimp only [C_ll1]; linarith
      calc 2 * C_d1 ^ 2 * Real.sqrt q
          ≤ C_ll1 * Real.sqrt q := mul_le_mul_of_nonneg_right h2d hsqq.le
        _ = (C_ll1 * Real.sqrt q) * 1 := (mul_one _).symm
        _ ≤ (C_ll1 * Real.sqrt q) * (Real.log q) ^ 3 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hlogq1) (by positivity)
        _ = C_ll1 * (Real.log q) ^ 2 * (Real.sqrt q * Real.log q) := by ring
    have htri : |Real.log (1 + δ₁)| ≤ |Real.log (1 + δ₁) - δ₁| + |δ₁| := by
      simpa using abs_add_le (Real.log (1 + δ₁) - δ₁) δ₁
    calc |Real.log (1 + δ₁)|
        ≤ C_ll1 * (Real.log q) ^ 2 / Real.sqrt q + C_d1 * (Real.log q) ^ 2 / Real.sqrt q := by
          linarith [h1.trans (hδ₁_sq.trans hle2), hδ₁_abs]
      _ = C_ll2 * (Real.log q) ^ 2 / Real.sqrt q := by dsimp only [C_ll2]; ring
  let δ₂ : ℝ := (Real.log L - Real.log q) / Real.log q
  have hδ₂_abs : |δ₂| ≤ C_ll2 * Real.log q / Real.sqrt q := by
    dsimp only [δ₂]
    rw [abs_div, abs_of_pos hlogq]
    calc |Real.log L - Real.log q| / Real.log q
        ≤ (C_ll2 * (Real.log q) ^ 2 / Real.sqrt q) / Real.log q :=
          div_le_div_of_nonneg_right hll_abs hlogq.le
      _ = C_ll2 * Real.log q / Real.sqrt q := by field_simp [hsqq.ne', hlogq.ne']
  have hδ₂_half : |δ₂| ≤ 1 / 2 := hδ₂_abs.trans hll2_sm
  have hll_eq : Real.log L = Real.log q * (1 + δ₂) := by
    dsimp only [δ₂]; field_simp [hlogq.ne']; ring
  have h1δ₂_pos : 0 < 1 + δ₂ := by linarith [(abs_le.mp hδ₂_half).1]
  have hll_pos : 0 < Real.log L := by rw [hll_eq]; positivity
  have hll_le_two : Real.log L ≤ 2 * Real.log q := by
    rw [hll_eq]
    have hle2 : 1 + δ₂ ≤ 2 := by linarith [(abs_le.mp hδ₂_half).2]
    calc Real.log q * (1 + δ₂) ≤ Real.log q * 2 := mul_le_mul_of_nonneg_left hle2 hlogq.le
      _ = 2 * Real.log q := by ring
  have hlll_asymp :
      |(Real.log (Real.log L) - Real.log (Real.log q)) -
        ((Chebyshev.theta q - q) / (q * Real.log q) + Real.sqrt 2 / (Real.sqrt q * Real.log q))| ≤
      C_lll / (Real.sqrt q * (Real.log q) ^ 2) := by
    have hdiff : Real.log (Real.log L) - Real.log (Real.log q) = Real.log (1 + δ₂) := by
      rw [hll_eq, Real.log_mul hlogq.ne' h1δ₂_pos.ne']; ring
    rw [hdiff]
    have h1 := abs_log_one_add_sub_le hδ₂_half
    have hδ₂_sq : 2 * δ₂ ^ 2 ≤ 2 * C_ll2 ^ 2 / (Real.sqrt q * (Real.log q) ^ 2) := by
      have hsq : δ₂ ^ 2 ≤ C_ll2 ^ 2 * (Real.log q) ^ 2 / q := by
        calc δ₂ ^ 2 = |δ₂| ^ 2 := (sq_abs _).symm
          _ ≤ (C_ll2 * Real.log q / Real.sqrt q) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hδ₂_abs 2
          _ = C_ll2 ^ 2 * (Real.log q) ^ 2 / q := by
              rw [div_pow, mul_pow, Real.sq_sqrt hq0.le]
      calc 2 * δ₂ ^ 2 ≤ 2 * (C_ll2 ^ 2 * (Real.log q) ^ 2 / q) := by linarith
        _ = (2 * C_ll2 ^ 2 * (Real.log q) ^ 2) / q := by ring
        _ ≤ 2 * C_ll2 ^ 2 / (Real.sqrt q * (Real.log q) ^ 2) := by
            rw [div_le_div_iff₀ hq0 (by positivity)]
            have hlog4_sq : (Real.log q) ^ 4 ≤ Real.sqrt q := by
              calc (Real.log q) ^ 4 = (Real.log q) ^ 4 * 1 := (mul_one _).symm
                _ ≤ (Real.log q) ^ 4 * Real.log q :=
                    mul_le_mul_of_nonneg_left hlogq1 (by positivity)
                _ = (Real.log q) ^ 5 := by ring
                _ ≤ Real.sqrt q := hlog5_sq
            calc 2 * C_ll2 ^ 2 * (Real.log q) ^ 2 * (Real.sqrt q * (Real.log q) ^ 2)
                = (2 * C_ll2 ^ 2 * Real.sqrt q) * (Real.log q) ^ 4 := by ring
              _ ≤ (2 * C_ll2 ^ 2 * Real.sqrt q) * Real.sqrt q :=
                  mul_le_mul_of_nonneg_left hlog4_sq (by positivity)
              _ = 2 * C_ll2 ^ 2 * (Real.sqrt q * Real.sqrt q) := by ring
              _ = 2 * C_ll2 ^ 2 * q := by rw [hsqq_sq]
    have h2 : |δ₂ - ((Chebyshev.theta q - q) / (q * Real.log q) +
        Real.sqrt 2 / (Real.sqrt q * Real.log q))| ≤ C_ll1 / (Real.sqrt q * (Real.log q) ^ 2) := by
      have hrew : δ₂ - ((Chebyshev.theta q - q) / (q * Real.log q) +
          Real.sqrt 2 / (Real.sqrt q * Real.log q)) =
          ((Real.log L - Real.log q) -
            ((Chebyshev.theta q - q) / q + Real.sqrt 2 / Real.sqrt q)) / Real.log q := by
        dsimp only [δ₂]; field_simp [hq0.ne', hsqq.ne', hlogq.ne']
      rw [hrew, abs_div, abs_of_pos hlogq]
      calc _ ≤ (C_ll1 / (Real.sqrt q * Real.log q)) / Real.log q :=
            div_le_div_of_nonneg_right hll_asymp hlogq.le
        _ = C_ll1 / (Real.sqrt q * (Real.log q) ^ 2) := by rw [div_div]; ring_nf
    have htri := abs_add_le (Real.log (1 + δ₂) - δ₂)
      (δ₂ - ((Chebyshev.theta q - q) / (q * Real.log q) +
        Real.sqrt 2 / (Real.sqrt q * Real.log q)))
    have hrew : (Real.log (1 + δ₂) - δ₂) +
        (δ₂ - ((Chebyshev.theta q - q) / (q * Real.log q) +
          Real.sqrt 2 / (Real.sqrt q * Real.log q))) =
        Real.log (1 + δ₂) - ((Chebyshev.theta q - q) / (q * Real.log q) +
          Real.sqrt 2 / (Real.sqrt q * Real.log q)) := by ring
    rw [hrew] at htri
    calc _ ≤ 2 * C_ll2 ^ 2 / (Real.sqrt q * (Real.log q) ^ 2) +
            C_ll1 / (Real.sqrt q * (Real.log q) ^ 2) := by linarith [h1.trans hδ₂_sq, h2]
      _ = C_lll / (Real.sqrt q * (Real.log q) ^ 2) := by dsimp only [C_lll]; ring
  exact ⟨hδ₁_abs, hll_abs, hlll_asymp, hll_pos, hll_le_two⟩

private lemma ca_ramanujanT_from_asymptotics
    {L q T Rq Rn Δ osc C_Δ C_d1 C_ll2 L_H τ : ℝ}
    (hCΔ_nn : 0 ≤ C_Δ) (hCd1_nn : 0 ≤ C_d1) (hCll2_nn : 0 ≤ C_ll2)
    (hL_nn : 0 ≤ L_H) (hτ_nn : 0 ≤ τ)
    (hq1000 : 1000 ≤ q) (hlogq16 : 16 ≤ Real.log q)
    (hlog5_sq : (Real.log q) ^ 5 ≤ Real.sqrt q)
    (hlog4_q4 : (Real.log q) ^ 4 ≤ q ^ ((1 : ℝ) / 4))
    (hΔ_sm : (2 + τ + C_Δ) / (Real.sqrt q * Real.log q) ≤ 1 / 2)
    (hosc : |osc| ≤ τ)
    (hRq : Rq = Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) - osc))
    (hT_eq : T = Real.exp Real.eulerMascheroniConstant * Real.log L * Real.sqrt L *
      (1 - Real.exp (-Δ)))
    (hΔ_asymp : |Δ - (2 * (Real.sqrt 2 - 1) - osc) / (Real.sqrt q * Real.log q)| ≤
      C_Δ / (Real.sqrt q * (Real.log q) ^ 2))
    (hδ₁_abs : |(L - q) / q| ≤ C_d1 * (Real.log q) ^ 2 / Real.sqrt q)
    (hδ₁_half : |(L - q) / q| ≤ 1 / 2)
    (hll_abs : |Real.log L - Real.log q| ≤ C_ll2 * (Real.log q) ^ 2 / Real.sqrt q)
    (hll_pos : 0 < Real.log L) (hll_le_two : Real.log L ≤ 2 * Real.log q)
    (hholder_in : |Rn - Rq| ≤ L_H * Real.sqrt |Real.log L - Real.log q|) :
    let B_Δ : ℝ := 2 + τ + C_Δ
    let C_η : ℝ := C_ll2 + C_d1 + C_ll2 * C_d1
    let C_main : ℝ := Real.exp Real.eulerMascheroniConstant *
      (C_Δ + 2 * B_Δ ^ 2 + C_η * (B_Δ + 2 * B_Δ ^ 2))
    let C_H : ℝ := L_H * Real.sqrt C_ll2
    |T - Rn| ≤ (2 * (C_main + C_H)) / Real.log L := by
  intro B_Δ C_η C_main C_H
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := by linarith
  have hlogq1 : (1 : ℝ) ≤ Real.log q := by linarith
  have hlogq_le_sq : Real.log q ≤ (Real.log q) ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left hlogq1 hlogq.le
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqq_le_q : Real.sqrt q ≤ q := by
    rw [Real.sqrt_le_left hq0.le]
    simpa [sq] using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ q by linarith) hq0.le
  have hBΔ_nn : 0 ≤ B_Δ := by dsimp only [B_Δ]; positivity
  have hCη_nn : 0 ≤ C_η := by dsimp only [C_η]; positivity
  have hCmain_nn : 0 ≤ C_main := by dsimp only [C_main]; positivity
  have hCH_nn : 0 ≤ C_H := by dsimp only [C_H]; positivity
  let δ₁ : ℝ := (L - q) / q
  let δ₂ : ℝ := (Real.log L - Real.log q) / Real.log q
  have hL_eq : L = q * (1 + δ₁) := by dsimp only [δ₁]; field_simp [hq0.ne']; ring
  have h1δ₁_pos : 0 < 1 + δ₁ := by linarith [(abs_le.mp hδ₁_half).1]
  have hδ₂_abs : |δ₂| ≤ C_ll2 * Real.log q / Real.sqrt q := by
    dsimp only [δ₂]
    rw [abs_div, abs_of_pos hlogq]
    calc |Real.log L - Real.log q| / Real.log q
        ≤ (C_ll2 * (Real.log q) ^ 2 / Real.sqrt q) / Real.log q :=
          div_le_div_of_nonneg_right hll_abs hlogq.le
      _ = C_ll2 * Real.log q / Real.sqrt q := by field_simp [hsqq.ne', hlogq.ne']
  have hll_eq : Real.log L = Real.log q * (1 + δ₂) := by
    dsimp only [δ₂]; field_simp [hlogq.ne']; ring
  have hΔ_abs : |Δ| ≤ B_Δ / (Real.sqrt q * Real.log q) := by
    have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsq2_ge1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hnum : |2 * (Real.sqrt 2 - 1) - osc| ≤ 2 + τ := by
      have h1 : |2 * (Real.sqrt 2 - 1)| ≤ 2 := by
        rw [abs_of_nonneg (by linarith)]; linarith
      exact (abs_sub _ _).trans (add_le_add h1 hosc)
    have hCΔ_le : C_Δ / (Real.sqrt q * (Real.log q) ^ 2) ≤ C_Δ / (Real.sqrt q * Real.log q) := by
      refine div_le_div_of_nonneg_left hCΔ_nn (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hlogq_le_sq hsqq.le
    have htri : |Δ| ≤ |Δ - (2 * (Real.sqrt 2 - 1) - osc) / (Real.sqrt q * Real.log q)| +
        |(2 * (Real.sqrt 2 - 1) - osc) / (Real.sqrt q * Real.log q)| := by
      simpa using abs_add_le
        (Δ - (2 * (Real.sqrt 2 - 1) - osc) / (Real.sqrt q * Real.log q))
        ((2 * (Real.sqrt 2 - 1) - osc) / (Real.sqrt q * Real.log q))
    rw [abs_div, abs_of_pos (mul_pos hsqq hlogq)] at htri
    calc |Δ| ≤ C_Δ / (Real.sqrt q * Real.log q) + (2 + τ) / (Real.sqrt q * Real.log q) := by
          have := div_le_div_of_nonneg_right hnum (mul_pos hsqq hlogq).le
          linarith [hΔ_asymp.trans hCΔ_le]
      _ = B_Δ / (Real.sqrt q * Real.log q) := by dsimp only [B_Δ]; ring
  have hΔ_half : |Δ| ≤ 1 / 2 := hΔ_abs.trans hΔ_sm
  have hexp_Δ : |(1 - Real.exp (-Δ)) - Δ| ≤ 2 * B_Δ ^ 2 / (Real.sqrt q * (Real.log q) ^ 2) := by
    have h1 := abs_one_sub_exp_neg_sub_le hΔ_half
    have hsq : Δ ^ 2 ≤ B_Δ ^ 2 / (q * (Real.log q) ^ 2) := by
      calc Δ ^ 2 = |Δ| ^ 2 := (sq_abs _).symm
        _ ≤ (B_Δ / (Real.sqrt q * Real.log q)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hΔ_abs 2
        _ = B_Δ ^ 2 / (q * (Real.log q) ^ 2) := by
            rw [div_pow, mul_pow, Real.sq_sqrt hq0.le]
    calc |(1 - Real.exp (-Δ)) - Δ| ≤ 2 * (B_Δ ^ 2 / (q * (Real.log q) ^ 2)) := by linarith
      _ = (2 * B_Δ ^ 2) / (q * (Real.log q) ^ 2) := by ring
      _ ≤ (2 * B_Δ ^ 2) / (Real.sqrt q * (Real.log q) ^ 2) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right hsqq_le_q (by positivity)
  have h1mexp_abs : |1 - Real.exp (-Δ)| ≤ (B_Δ + 2 * B_Δ ^ 2) / (Real.sqrt q * Real.log q) := by
    have htri : |1 - Real.exp (-Δ)| ≤ |(1 - Real.exp (-Δ)) - Δ| + |Δ| := by
      simpa using abs_add_le ((1 - Real.exp (-Δ)) - Δ) Δ
    have hle : 2 * B_Δ ^ 2 / (Real.sqrt q * (Real.log q) ^ 2) ≤
        2 * B_Δ ^ 2 / (Real.sqrt q * Real.log q) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hlogq_le_sq hsqq.le
    calc |1 - Real.exp (-Δ)|
        ≤ 2 * B_Δ ^ 2 / (Real.sqrt q * Real.log q) + B_Δ / (Real.sqrt q * Real.log q) := by
          linarith [hexp_Δ.trans hle, hΔ_abs]
      _ = (B_Δ + 2 * B_Δ ^ 2) / (Real.sqrt q * Real.log q) := by ring
  let η : ℝ := (Real.log L * Real.sqrt L) / (Real.sqrt q * Real.log q) - 1
  have hη_abs : |η| ≤ C_η / Real.log q := by
    let δ₃ : ℝ := Real.sqrt L / Real.sqrt q - 1
    have hδ₃_abs : |δ₃| ≤ C_d1 / Real.log q := by
      have hrew : δ₃ = δ₁ / (Real.sqrt (1 + δ₁) + 1) := by
        dsimp only [δ₃]
        rw [hL_eq, Real.sqrt_mul hq0.le, mul_div_cancel_left₀ _ hsqq.ne']
        have hden : Real.sqrt (1 + δ₁) + 1 ≠ 0 := by positivity
        have hsq : Real.sqrt (1 + δ₁) ^ 2 = 1 + δ₁ := Real.sq_sqrt h1δ₁_pos.le
        rw [eq_div_iff hden]
        linear_combination hsq
      rw [hrew, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt (1 + δ₁) + 1)]
      have hden_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + δ₁) + 1 := by linarith [Real.sqrt_nonneg (1 + δ₁)]
      calc |δ₁| / (Real.sqrt (1 + δ₁) + 1) ≤ |δ₁| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden_ge1
        _ = |δ₁| := div_one _
        _ ≤ C_d1 * (Real.log q) ^ 2 / Real.sqrt q := hδ₁_abs
        _ ≤ C_d1 / Real.log q := by
            rw [div_le_div_iff₀ hsqq hlogq]
            have hlog3 : (Real.log q) ^ 3 ≤ Real.sqrt q := by
              calc (Real.log q) ^ 3 = (Real.log q) ^ 3 * 1 := (mul_one _).symm
                _ ≤ (Real.log q) ^ 3 * (Real.log q) ^ 2 :=
                    mul_le_mul_of_nonneg_left (one_le_pow₀ hlogq1) (by positivity)
                _ = (Real.log q) ^ 5 := by ring
                _ ≤ Real.sqrt q := hlog5_sq
            have hmul : C_d1 * (Real.log q) ^ 2 * Real.log q = C_d1 * (Real.log q) ^ 3 := by ring
            rw [hmul]; exact mul_le_mul_of_nonneg_left hlog3 hCd1_nn
    have hδ₂_log : |δ₂| ≤ C_ll2 / Real.log q := by
      refine hδ₂_abs.trans ?_
      rw [div_le_div_iff₀ hsqq hlogq]
      have hlog2 : (Real.log q) ^ 2 ≤ Real.sqrt q := by
        calc (Real.log q) ^ 2 = (Real.log q) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (Real.log q) ^ 2 * (Real.log q) ^ 3 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hlogq1) (by positivity)
          _ = (Real.log q) ^ 5 := by ring
          _ ≤ Real.sqrt q := hlog5_sq
      have hmul : C_ll2 * Real.log q * Real.log q = C_ll2 * (Real.log q) ^ 2 := by ring
      rw [hmul]; exact mul_le_mul_of_nonneg_left hlog2 hCll2_nn
    have hη_eq : η = δ₂ + δ₃ + δ₂ * δ₃ := by
      dsimp only [η, δ₃]
      rw [hll_eq]
      field_simp [hsqq.ne', hlogq.ne']
      ring
    rw [hη_eq]
    have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
      linarith [abs_add_le (a + b) c, abs_add_le a b]
    have hprod : |δ₂ * δ₃| ≤ (C_ll2 * C_d1) / Real.log q := by
      rw [abs_mul]
      calc |δ₂| * |δ₃| ≤ (C_ll2 / Real.log q) * (C_d1 / Real.log q) :=
            mul_le_mul hδ₂_log hδ₃_abs (abs_nonneg _) (by positivity)
        _ = (C_ll2 * C_d1) / (Real.log q) ^ 2 := by ring
        _ ≤ (C_ll2 * C_d1) / Real.log q :=
            div_le_div_of_nonneg_left (by positivity) hlogq hlogq_le_sq
    refine (htri3 _ _ _).trans ?_
    calc _ ≤ C_ll2 / Real.log q + C_d1 / Real.log q + (C_ll2 * C_d1) / Real.log q := by
          linarith [hδ₂_log, hδ₃_abs, hprod]
      _ = C_η / Real.log q := by dsimp only [C_η]; ring
  have hT_vs_Rq : |T - Rq| ≤ C_main / Real.log q := by
    have hprod_eq : Real.log L * Real.sqrt L = Real.sqrt q * Real.log q * (1 + η) := by
      dsimp only [η]; field_simp [hsqq.ne', hlogq.ne']; ring
    rw [hT_eq, hRq]
    have hrew :
        Real.exp Real.eulerMascheroniConstant * Real.log L * Real.sqrt L * (1 - Real.exp (-Δ)) -
        Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) - osc) =
        Real.exp Real.eulerMascheroniConstant * (Real.sqrt q * Real.log q) *
          ((Δ - (2 * (Real.sqrt 2 - 1) - osc) / (Real.sqrt q * Real.log q)) +
            ((1 - Real.exp (-Δ)) - Δ) + η * (1 - Real.exp (-Δ))) := by
      have hmul : Real.exp Real.eulerMascheroniConstant * Real.log L * Real.sqrt L *
            (1 - Real.exp (-Δ)) =
          Real.exp Real.eulerMascheroniConstant * (Real.sqrt q * Real.log q) *
            (1 + η) * (1 - Real.exp (-Δ)) := by
        rw [show Real.exp Real.eulerMascheroniConstant * Real.log L * Real.sqrt L =
            Real.exp Real.eulerMascheroniConstant * (Real.log L * Real.sqrt L) by ring, hprod_eq]
        ring
      rw [hmul]
      field_simp [hsqq.ne', hlogq.ne']
      ring
    rw [hrew, abs_mul, abs_of_pos (by positivity :
      0 < Real.exp Real.eulerMascheroniConstant * (Real.sqrt q * Real.log q))]
    have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
      linarith [abs_add_le (a + b) c, abs_add_le a b]
    have hη_term : |η * (1 - Real.exp (-Δ))| ≤
        (C_η * (B_Δ + 2 * B_Δ ^ 2)) / (Real.sqrt q * (Real.log q) ^ 2) := by
      rw [abs_mul]
      calc |η| * |1 - Real.exp (-Δ)|
          ≤ (C_η / Real.log q) * ((B_Δ + 2 * B_Δ ^ 2) / (Real.sqrt q * Real.log q)) :=
            mul_le_mul hη_abs h1mexp_abs (abs_nonneg _) (by positivity)
        _ = (C_η * (B_Δ + 2 * B_Δ ^ 2)) / (Real.sqrt q * (Real.log q) ^ 2) := by ring
    have hsum_in :
        |(Δ - (2 * (Real.sqrt 2 - 1) - osc) / (Real.sqrt q * Real.log q)) +
          ((1 - Real.exp (-Δ)) - Δ) + η * (1 - Real.exp (-Δ))| ≤
        (C_Δ + 2 * B_Δ ^ 2 + C_η * (B_Δ + 2 * B_Δ ^ 2)) / (Real.sqrt q * (Real.log q) ^ 2) := by
      refine (htri3 _ _ _).trans ?_
      calc _ ≤ C_Δ / (Real.sqrt q * (Real.log q) ^ 2) +
              2 * B_Δ ^ 2 / (Real.sqrt q * (Real.log q) ^ 2) +
              (C_η * (B_Δ + 2 * B_Δ ^ 2)) / (Real.sqrt q * (Real.log q) ^ 2) := by
                linarith [hΔ_asymp, hexp_Δ, hη_term]
        _ = (C_Δ + 2 * B_Δ ^ 2 + C_η * (B_Δ + 2 * B_Δ ^ 2)) / (Real.sqrt q * (Real.log q) ^ 2) := by
            ring
    calc Real.exp Real.eulerMascheroniConstant * (Real.sqrt q * Real.log q) * _
        ≤ Real.exp Real.eulerMascheroniConstant * (Real.sqrt q * Real.log q) *
            ((C_Δ + 2 * B_Δ ^ 2 + C_η * (B_Δ + 2 * B_Δ ^ 2)) /
              (Real.sqrt q * (Real.log q) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_in (by positivity)
      _ = C_main / Real.log q := by
          dsimp only [C_main]; field_simp [hsqq.ne', hlogq.ne']
  have hholder : |Rq - Rn| ≤ C_H / Real.log q := by
    rw [abs_sub_comm] at hholder_in
    have hsq_le : Real.sqrt |Real.log L - Real.log q| ≤ Real.sqrt C_ll2 / Real.log q := by
      have hsq_bound : Real.sqrt (C_ll2 * (Real.log q) ^ 2 / Real.sqrt q) ≤
          Real.sqrt C_ll2 / Real.log q := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hCll2_nn, Real.sqrt_sq hlogq.le]
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hsqq) hlogq]
        have hq4_eq : Real.sqrt (Real.sqrt q) = q ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]; norm_num
        rw [hq4_eq]
        have hlog2_q4 : (Real.log q) ^ 2 ≤ q ^ ((1 : ℝ) / 4) := by
          have : (Real.log q) ^ 2 ≤ (Real.log q) ^ 4 := by
            calc (Real.log q) ^ 2 = (Real.log q) ^ 2 * 1 := (mul_one _).symm
              _ ≤ (Real.log q) ^ 2 * (Real.log q) ^ 2 :=
                  mul_le_mul_of_nonneg_left (one_le_pow₀ hlogq1) (by positivity)
              _ = (Real.log q) ^ 4 := by ring
          exact this.trans hlog4_q4
        have hmul : Real.sqrt C_ll2 * Real.log q * Real.log q =
            Real.sqrt C_ll2 * (Real.log q) ^ 2 := by ring
        rw [hmul]
        exact mul_le_mul_of_nonneg_left hlog2_q4 (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_sqrt hll_abs).trans hsq_bound
    calc |Rq - Rn| ≤ L_H * Real.sqrt |Real.log L - Real.log q| := hholder_in
      _ ≤ L_H * (Real.sqrt C_ll2 / Real.log q) := mul_le_mul_of_nonneg_left hsq_le hL_nn
      _ = C_H / Real.log q := by dsimp only [C_H]; ring
  have htri : |T - Rn| ≤ |T - Rq| + |Rq - Rn| := by
    simpa [sub_add_sub_cancel] using abs_add_le (T - Rq) (Rq - Rn)
  have hinv_ll : 1 / Real.log q ≤ 2 / Real.log L := by
    rw [div_le_div_iff₀ hlogq hll_pos]; linarith [hll_le_two]
  calc |T - Rn| ≤ C_main / Real.log q + C_H / Real.log q := by linarith [hT_vs_Rq, hholder]
    _ = (C_main + C_H) * (1 / Real.log q) := by ring
    _ ≤ (C_main + C_H) * (2 / Real.log L) := mul_le_mul_of_nonneg_left hinv_ll (by positivity)
    _ = (2 * (C_main + C_H)) / Real.log L := by ring

/-- **Ramanujan's conditional asymptotic formula on colossally abundant numbers**: under
`RiemannHypothesis`, there exists a constant $C_0 \ge 0$ such that all sufficiently large
colossally abundant numbers $n$ satisfy
$$|T(n) - R(\log\log n)| \le \frac{C_0}{\log\log n}.$$

Reduced to `PaperLib.LSeries.chebyshev_psi1_explicit_formula` via
`PaperLib.LSeries.sum_primesLE_neg_log_one_sub_inv_rh_asymptotic`,
`PaperLib.LSeries.sum_primesLE_inv_sq_Ioc_asymptotic`, and
`PaperLib.LSeries.abs_theta_sub_id_le_of_rh`. -/
theorem ramanujan_ca_asymptotic_of_rh (hRH : RiemannHypothesis) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      n.IsColossallyAbundant →
        |n.ramanujanT - Complex.ramanujanOscR (Real.log (Real.log (n : ℝ)))| ≤
          C₀ / Real.log (Real.log (n : ℝ)) := by
  obtain ⟨Cθ, hCθpos, hCθ⟩ := PaperLib.LSeries.abs_theta_sub_id_le_of_rh hRH
  obtain ⟨C₂, hC₂pos, hC₂⟩ := PaperLib.LSeries.sum_primesLE_inv_sq_Ioc_asymptotic hRH
  obtain ⟨C_M, hCMpos, hCM⟩ := PaperLib.LSeries.sum_primesLE_neg_log_one_sub_inv_rh_asymptotic hRH
  obtain ⟨L, hLnn, hL⟩ := ramanujanOscR_holder_half
  have hτ_nn : 0 ≤ Complex.ramanujanTau := le_trans (abs_nonneg _)
    (Complex.abs_zetaZeroOscSum_le_tau_of_rh hRH 0)
  -- Explicit asymptotic constants (independent of n and q)
  let C_gap : ℝ := 16 * Cθ + 2
  let C_ε : ℝ := 3 * C_gap
  let C_log : ℝ := 40 + 6 * Cθ + 4 * Real.log 4
  let C_d1 : ℝ := Cθ + 2 + C_log
  let C_ll1 : ℝ := C_log + 2 * C_d1 ^ 2
  let C_ll2 : ℝ := C_d1 + C_ll1
  let C_lll : ℝ := C_ll1 + 2 * C_ll2 ^ 2
  let C_D : ℝ := 220 + 48 * C₂
  let C_Δ : ℝ := C_M + C_lll + C_D
  let B_Δ : ℝ := 2 + Complex.ramanujanTau + C_Δ
  let C_η : ℝ := C_ll2 + C_d1 + C_ll2 * C_d1
  let C_main : ℝ := Real.exp Real.eulerMascheroniConstant *
    (C_Δ + 2 * B_Δ ^ 2 + C_η * (B_Δ + 2 * B_Δ ^ 2))
  let C_H : ℝ := L * Real.sqrt C_ll2
  let C₀ : ℝ := 2 * (C_main + C_H)
  -- Choose a threshold Q₀ large enough that all polynomial-in-log-q / power-of-q ratios are small
  have hQ_ev := eventually_ca_thresholds C_gap C_ε C_d1 C_ll2 B_Δ (by positivity)
  rw [Filter.eventually_atTop] at hQ_ev
  obtain ⟨Q_real, hQ_real⟩ := hQ_ev
  let Q₀ : ℕ := max 1000 ⌈Q_real⌉₊
  obtain ⟨N₀, hN₀⟩ := exists_ca_greatestPrimeFactor_ge Q₀
  refine ⟨C₀, by positivity, Filter.eventually_atTop.mpr ⟨max N₀ 16, fun n hn hca ↦ ?_⟩⟩
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hn2 : 2 ≤ n := by omega
  obtain ⟨ε, hεpos, hεn⟩ := hca
  set qN : ℕ := n.greatestPrimeFactor
  have hq_ge_Q₀ : Q₀ ≤ qN := hN₀ n hnN ⟨ε, hεpos, hεn⟩
  set q : ℝ := (qN : ℝ)
  have hq_ge_Qr : Q_real ≤ q := by
    have h1 : ⌈Q_real⌉₊ ≤ qN := (le_max_right 1000 ⌈Q_real⌉₊).trans hq_ge_Q₀
    have h2 : (⌈Q_real⌉₊ : ℝ) ≤ (qN : ℝ) := by exact_mod_cast h1
    exact (Nat.le_ceil Q_real).trans h2
  obtain ⟨hq1000, hlogq16, hgap_sm, heps_sm, hd1_sm, hll2_sm, hΔ_sm, hlog5_sq, hlog4_q4,
    hq3_log2, hy2p_le_q, hcube_le_y2m, h4_le_y2m⟩ := hQ_real q hq_ge_Qr
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := by linarith
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  -- Parameter sandwich
  have hsand := ca_inv_eps_sandwich hCθpos hCθ hεpos hεn hn2 (by omega) hgap_sm
  have hinv_lb : q * Real.log q ≤ ε⁻¹ := hsand.1
  have hinv_ub1 : ε⁻¹ ≤ q * Real.log q * (1 + 1 / Real.log q) := by
    refine hsand.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : C_ε * (Real.log q) ^ 2 / Real.sqrt q ≤ 1 / Real.log q := by
      rw [div_le_div_iff₀ hsqq hlogq]
      have h1 : C_ε * (Real.log q) ^ 3 ≤ Real.sqrt q := (div_le_one hsqq).mp heps_sm
      calc C_ε * (Real.log q) ^ 2 * Real.log q = C_ε * (Real.log q) ^ 3 := by ring
        _ ≤ Real.sqrt q := h1
        _ = 1 * Real.sqrt q := (one_mul _).symm
    linarith
  have hinv_ub2 : ε⁻¹ ≤ 2 * q * Real.log q := by
    have hle2 : 1 + 1 / Real.log q ≤ 2 := by
      have : 1 / Real.log q ≤ 1 := by rw [div_le_one hlogq]; linarith
      linarith
    calc ε⁻¹ ≤ q * Real.log q * (1 + 1 / Real.log q) := hinv_ub1
      _ ≤ q * Real.log q * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ = 2 * q * Real.log q := by ring
  -- Step A: `log n` expansion
  have hlog_n_asymp : |Real.log (n : ℝ) - (Chebyshev.theta q + Real.sqrt (2 * q))| ≤
      C_log * Real.sqrt q / Real.log q :=
    ca_log_n_asymptotic hCθpos hCθ hεpos hεn hn2 hq1000 hlogq16 hlog4_q4 hq3_log2
      hy2p_le_q hcube_le_y2m h4_le_y2m hinv_lb hinv_ub1 hinv_ub2
  -- Step B: `log (log n)` and `log (log (log n))` expansions
  obtain ⟨hδ₁_abs, hll_abs, hlll_asymp, hll_pos, hll_le_two⟩ :=
    ca_log_log_log_asymptotic hCθpos (by positivity : 0 ≤ C_log) hq1000 hlogq16 hlog5_sq
      (hCθ q (by linarith)) hlog_n_asymp hd1_sm hll2_sm
  have hδ₁_half : |(Real.log (n : ℝ) - q) / q| ≤ 1 / 2 := hδ₁_abs.trans hd1_sm
  -- Step C: Euler-product defect `D` expansion
  let dTerm : ℕ → ℝ := fun p ↦ -Real.log (1 - ((p : ℝ) ^ (n.factorization p + 1))⁻¹)
  let D : ℝ := ∑ p ∈ Nat.primesLE qN, dTerm p
  have hD_asymp : |D - Real.sqrt 2 / (Real.sqrt q * Real.log q)| ≤
      C_D / (Real.sqrt q * (Real.log q) ^ 2) :=
    ca_euler_defect_asymptotic hC₂pos hC₂ hεpos hεn hn2 hq1000 hlogq16 hlog5_sq hq3_log2
      hy2p_le_q h4_le_y2m hinv_lb hinv_ub1
  -- Step D: Combine Δ, Ramanujan's T(n), and Hölder transfer
  let Δ : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log (Real.log (n : ℝ))) -
    Real.log (n.abundancyIndex : ℝ)
  have hΔ_asymp :
      |Δ - (2 * (Real.sqrt 2 - 1) - Complex.zetaZeroOscSum (Real.log q)) /
        (Real.sqrt q * Real.log q)| ≤ C_Δ / (Real.sqrt q * (Real.log q) ^ 2) := by
    have hM := hCM q (by linarith)
    rw [Nat.floor_natCast] at hM
    have hΔ_eq : Δ =
        (Real.eulerMascheroniConstant + Real.log (Real.log q) -
          ∑ p ∈ Nat.primesLE qN, -Real.log (1 - (p : ℝ)⁻¹)) +
        (Real.log (Real.log (Real.log (n : ℝ))) - Real.log (Real.log q)) + D := by
      dsimp only [Δ, D, dTerm]
      rw [ca_log_abundancyIndex_eq ⟨ε, hεpos, hεn⟩ hn2]
      ring
    have hrew : Δ - (2 * (Real.sqrt 2 - 1) - Complex.zetaZeroOscSum (Real.log q)) /
          (Real.sqrt q * Real.log q) =
        ((Real.eulerMascheroniConstant + Real.log (Real.log q) -
            ∑ p ∈ Nat.primesLE qN, -Real.log (1 - (p : ℝ)⁻¹)) -
          (-(Chebyshev.theta q - q) / (q * Real.log q) -
            (2 + Complex.zetaZeroOscSum (Real.log q)) / (Real.sqrt q * Real.log q))) +
        ((Real.log (Real.log (Real.log (n : ℝ))) - Real.log (Real.log q)) -
          ((Chebyshev.theta q - q) / (q * Real.log q) +
            Real.sqrt 2 / (Real.sqrt q * Real.log q))) +
        (D - Real.sqrt 2 / (Real.sqrt q * Real.log q)) := by
      rw [hΔ_eq]; ring
    rw [hrew]
    have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
      linarith [abs_add_le (a + b) c, abs_add_le a b]
    refine (htri3 _ _ _).trans ?_
    calc _ ≤ C_M / (Real.sqrt q * (Real.log q) ^ 2) + C_lll / (Real.sqrt q * (Real.log q) ^ 2) +
            C_D / (Real.sqrt q * (Real.log q) ^ 2) := by linarith [hM, hlll_asymp, hD_asymp]
      _ = C_Δ / (Real.sqrt q * (Real.log q) ^ 2) := by dsimp only [C_Δ]; ring
  have hT_eq : n.ramanujanT = Real.exp Real.eulerMascheroniConstant *
      Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) * (1 - Real.exp (-Δ)) := by
    rw [Nat.ramanujanT_eq_sub_abundancyIndex_mul_sqrt]
    have hab_pos : (0 : ℝ) < (n.abundancyIndex : ℝ) := by
      exact_mod_cast Nat.abundancyIndex_pos (by omega)
    have hexp_eq : Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) *
        Real.exp (-Δ) = (n.abundancyIndex : ℝ) := by
      have h1 : Real.log (Real.log (n : ℝ)) = Real.exp (Real.log (Real.log (Real.log (n : ℝ)))) :=
        (Real.exp_log hll_pos).symm
      conv_lhs => rw [h1]
      rw [← Real.exp_add, ← Real.exp_add]
      have harg : Real.eulerMascheroniConstant + Real.log (Real.log (Real.log (n : ℝ))) + -Δ =
          Real.log (n.abundancyIndex : ℝ) := by dsimp only [Δ]; ring
      rw [harg, Real.exp_log hab_pos]
    have hsub : Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) -
        (n.abundancyIndex : ℝ) =
        Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) *
          (1 - Real.exp (-Δ)) := by
      linarith
    rw [hsub]; ring
  exact ca_ramanujanT_from_asymptotics
    (by positivity : 0 ≤ C_Δ) (by positivity : 0 ≤ C_d1) (by positivity : 0 ≤ C_ll2)
    hLnn hτ_nn hq1000 hlogq16 hlog5_sq hlog4_q4 hΔ_sm
    (Complex.abs_zetaZeroOscSum_le_tau_of_rh hRH (Real.log q))
    (Complex.ramanujanOscR_def (Real.log q)) hT_eq hΔ_asymp
    hδ₁_abs hδ₁_half hll_abs hll_pos hll_le_two
    (by simpa [abs_sub_comm] using hL (Real.log (Real.log (n : ℝ))) (Real.log q))

end PaperLib.ArithmeticFunction
