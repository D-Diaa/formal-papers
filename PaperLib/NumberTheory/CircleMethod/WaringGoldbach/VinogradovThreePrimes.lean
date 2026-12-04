module

public import PaperLib.NumberTheory.CircleMethod.WaringGoldbach.VinogradovSingularSeries

import PaperLib.NumberTheory.Prime.Goldbach.Basic
import PaperLib.NumberTheory.CircleMethod.WaringGoldbach.VinogradovMajorArc

/-!
# Vinogradov's Three-Primes Asymptotic Formula and Theorem

This module proves Vinogradov's three-primes asymptotic formula for the weighted ternary Goldbach
representation count
$$R_3(N) = \sum_{\substack{1 \le n_1, n_2, n_3 \le N \\ n_1 + n_2 + n_3 = N}}
  \Lambda(n_1)\Lambda(n_2)\Lambda(n_3)$$
and deduces Vinogradov's three-primes theorem under standard Lean axioms: every sufficiently large
odd integer is a sum of three primes.

## Main declarations

- `PaperLib.CircleMethod.exists_vinogradov_three_primes_asymptotic`: Vinogradov's asymptotic
  formula
  $\bigl|R_3(N) - \frac{1}{2}\mathrm{Re}(\mathfrak{S}_3(N)) N^2\bigr| \le C N^2 (\log N)^{-A}$.
- `PaperLib.CircleMethod.exists_odd_eq_add_three_primes`: Vinogradov's three-primes theorem for
  all sufficiently large odd integers, accompanied by
  `PaperLib.CircleMethod.nine_eq_three_add_three_add_three` and
  `PaperLib.CircleMethod.not_odd_eq_add_three_primes_of_le_five`.
-/

public section

namespace PaperLib.CircleMethod

open _root_.CircleMethod

/-! ### Vinogradov's three-primes asymptotic formula -/

private lemma vinogradov_minorArc_bound {A : ℝ} {N Q : ℕ} (hA : 0 < A) (hN : 3 ≤ N)
    (hlog2 : 2 ≤ Real.log N) (hlog2B : 4 * (Real.log N) ^ (2 * (2 * A + 14)) ≤
      (N : ℝ) ^ (2 / 5 : ℝ))
    (hQ1 : 1 ≤ Q) (hQge : (Real.log N) ^ (2 * A + 14) / 2 ≤ Q)
    (h2QK : 2 * (Q : ℝ) < (N : ℝ) / (Real.log N) ^ (2 * A + 14)) :
    ‖∫ α in minorArcs Q ((N : ℝ) / (Real.log N) ^ (2 * A + 14)),
      primeExpSum N α ^ 3 * stdExp (-((N : ℝ) * α))‖ ≤
        4800 * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
  set B : ℝ := 2 * A + 14
  set K : ℝ := (N : ℝ) / (Real.log N) ^ B
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlogN_pos : 0 < Real.log N := by linarith
  have hsup : ∀ α ∈ minorArcs Q K,
      ‖primeExpSum N α‖ ≤ 4800 * (N : ℝ) * (Real.log N) ^ (4 - B / 2) := fun α hα ↦ by
    have hbd := norm_primeExpSum_le_of_mem_minorArcs (N := (N : ℝ))
      (by exact_mod_cast (by omega : 2 ≤ N)) hQ1 h2QK hα
    have h1 : (1 + Real.log N) ^ 4 ≤ 16 * (Real.log N) ^ 4 :=
      have hle : 1 + Real.log N ≤ 2 * Real.log N := by linarith
      (pow_le_pow_left₀ (by positivity) hle 4).trans_eq (by ring)
    have hQ_rpow : (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (Real.log N) ^ (-(B / 2)) := by
      calc (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((Real.log N) ^ B / 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hQge (by norm_num)
        _ = (Real.log N) ^ (-(B / 2)) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.div_rpow (by positivity) zero_le_two, ← Real.rpow_mul hlogN_pos.le,
              Real.rpow_neg zero_le_two, div_inv_eq_mul]; congr 2; ring
        _ ≤ 2 * (Real.log N) ^ (-(B / 2)) := by
            have h212 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
              simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 2 : ℝ) ≤
                1)
            nlinarith [Real.rpow_pos_of_pos hlogN_pos (-(B / 2))]
    have hK_rpow : (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) =
        (N : ℝ) * (Real.log N) ^ (-(B / 2)) := by
      dsimp [K]
      rw [Real.div_rpow hN_pos.le (by positivity), mul_div_assoc', ← Real.rpow_add hN_pos,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_mul hlogN_pos.le, div_eq_mul_inv, ← Real.rpow_neg hlogN_pos.le]
      congr 2; ring
    have hN45 : (N : ℝ) ^ (4 / 5 : ℝ) ≤ (N : ℝ) * (Real.log N) ^ (-(B / 2)) := by
      rw [Real.rpow_neg hlogN_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h1 : (Real.log N) ^ (B / 2) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
        have hsq : ((Real.log N) ^ (B / 2)) ^ 2 ≤ ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogN_pos.le,
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le,
            show (1 / 5 : ℝ) * (2 : ℕ) = 2 / 5 by norm_num]
          have : (Real.log N) ^ (B / 2 * (2 : ℕ)) ≤ (Real.log N) ^ (2 * B) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; dsimp [B]; linarith)
          linarith [Real.rpow_pos_of_pos hlogN_pos (2 * B)]
        nlinarith [Real.rpow_pos_of_pos hlogN_pos (B / 2), Real.rpow_pos_of_pos hN_pos (1 / 5)]
      calc (N : ℝ) ^ (4 / 5 : ℝ) * (Real.log N) ^ (B / 2)
          ≤ (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hsum3 : (N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
        (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) ≤ 4 * (N : ℝ) * (Real.log N) ^ (-(B / 2)) := by
      rw [hK_rpow]; nlinarith [mul_le_mul_of_nonneg_left hQ_rpow hN_pos.le]
    calc ‖primeExpSum N α‖
        ≤ (75 * (16 * (Real.log N) ^ 4)) * (4 * (N : ℝ) * (Real.log N) ^ (-(B / 2))) :=
          hbd.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hsum3
            (by positivity) (by positivity))
      _ = 4800 * (N : ℝ) * ((Real.log N) ^ (4 : ℝ) * (Real.log N) ^ (-(B / 2))) := by
          rw [show (Real.log N) ^ (4 : ℝ) = (Real.log N) ^ 4 by
            exact_mod_cast Real.rpow_natCast (Real.log N) 4]; ring
      _ = 4800 * (N : ℝ) * (Real.log N) ^ (4 - B / 2) := by
          rw [← Real.rpow_add hlogN_pos, sub_eq_add_neg]
  have hg_cont : Continuous fun α : ℝ ↦ primeExpSum N α ^ 3 * stdExp (-((N : ℝ) * α)) :=
    ((continuous_primeExpSum N).pow 3).mul (by fun_prop)
  have hsq_int : MeasureTheory.IntegrableOn (fun α : ℝ ↦ ‖primeExpSum N α‖ ^ 2) (Set.Ico 0 1) :=
    (((continuous_primeExpSum N).norm.pow 2).continuousOn.integrableOn_Icc).mono_set
      Set.Ico_subset_Icc_self
  calc ‖∫ α in minorArcs Q K, primeExpSum N α ^ 3 * stdExp (-((N : ℝ) * α))‖
      ≤ ∫ α in minorArcs Q K, ‖primeExpSum N α ^ 3 * stdExp (-((N : ℝ) * α))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ α in minorArcs Q K,
          (4800 * (N : ℝ) * (Real.log N) ^ (4 - B / 2)) * ‖primeExpSum N α‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_on
          (hg_cont.norm.continuousOn.integrableOn_Icc.mono_set
            ((minorArcs_subset_Ico Q K).trans Set.Ico_subset_Icc_self))
          ((hsq_int.mono_set (minorArcs_subset_Ico Q K)).const_mul _)
          (measurableSet_minorArcs Q K) fun α hα ↦ by
            rw [norm_mul, norm_pow, norm_stdExp, mul_one,
              show ‖primeExpSum N α‖ ^ 3 = ‖primeExpSum N α‖ * ‖primeExpSum N α‖ ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right (hsup α hα) (sq_nonneg _)
    _ = (4800 * (N : ℝ) * (Real.log N) ^ (4 - B / 2)) *
          ∫ α in minorArcs Q K, ‖primeExpSum N α‖ ^ 2 := MeasureTheory.integral_const_mul _ _
    _ ≤ (4800 * (N : ℝ) * (Real.log N) ^ (4 - B / 2)) *
          ∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [intervalIntegral.integral_of_le zero_le_one,
          ← MeasureTheory.integral_Ico_eq_integral_Ioc]
        exact MeasureTheory.setIntegral_mono_set hsq_int
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall (minorArcs_subset_Ico Q K))
    _ ≤ (4800 * (N : ℝ) * (Real.log N) ^ (4 - B / 2)) * ((N : ℝ) * (Real.log N) ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_zero_one_norm_primeExpSum_sq_le N) (by positivity)
    _ = 4800 * (N : ℝ) ^ 2 * (Real.log N) ^ (6 - B / 2) := by
        rw [show (Real.log N) ^ 2 = (Real.log N) ^ (2 : ℝ) by
          exact_mod_cast (Real.rpow_natCast (Real.log N) 2).symm]
        calc _ = 4800 * (N : ℝ) ^ 2 * ((Real.log N) ^ (4 - B / 2) * (Real.log N) ^ (2 : ℝ)) := by
              ring
          _ = _ := by rw [← Real.rpow_add hlogN_pos]; congr 2; ring
    _ ≤ 4800 * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [B]; linarith)) (by positivity)

private lemma vinogradov_majorArc_approx_bound {A Cma : ℝ} {N Q : ℕ} (_hA : 0 < A) (hCma : 0 < Cma)
    (hN : 3 ≤ N) (hlog2 : 2 ≤ Real.log N) (hQle : (Q : ℝ) ≤ (Real.log N) ^ (2 * A + 14))
    (hMA : ∀ q a : ℕ, ∀ β : ℝ, 1 ≤ q → (q : ℝ) ≤ (Real.log N) ^ (2 * A + 14) → Nat.Coprime a q →
      |β| ≤ (Real.log N) ^ (2 * A + 14) / ((q : ℝ) * N) →
      ‖primeExpSum N ((a : ℝ) / q + β) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * dirichletKernel N β‖ ≤
        Cma * (N : ℝ) / (Real.log N) ^ (2 * (2 * A + 14) + A + 3)) :
    let K : ℝ := (N : ℝ) / (Real.log N) ^ (2 * A + 14)
    ‖(∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
          primeExpSum N ((a : ℝ) / q + β) ^ 3 * stdExp (-((N : ℝ) * ((a : ℝ) / q + β)))) -
      (∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N *
        ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
          dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β)))‖ ≤
      6 * Cma * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
  intro K
  set B : ℝ := 2 * A + 14
  set D : ℝ := 2 * B + A + 3
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlogN_pos : 0 < Real.log N := by linarith
  have hMapprox_eq :
      (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
          (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * dirichletKernel N β) ^ 3 *
            stdExp (-((N : ℝ) * ((a : ℝ) / q + β)))) =
      ∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N *
        ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
          dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β)) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hinner : ∀ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
          (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * dirichletKernel N β) ^ 3 *
            stdExp (-((N : ℝ) * ((a : ℝ) / q + β))) =
        (((ArithmeticFunction.moebius q : ℂ) ^ 3 / (q.totient : ℂ) ^ 3) *
          stdExp ((a : ℝ) * ((-(N : ℤ) : ℤ) : ℝ) / q)) *
          ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
            dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β)) := fun a _ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      rw [show -((N : ℝ) * ((a : ℝ) / q + β)) =
        (a : ℝ) * ((-(N : ℤ) : ℤ) : ℝ) / q + (-((N : ℝ) * β)) by push_cast; ring,
        stdExp_add, mul_pow, div_pow]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_coprime_stdExp_div_eq_ramanujan hq1 (-(N : ℤ)), ZMod.intRamanujanSum_neg_right,
      ← vinogradovSingularTerm_def]
  rw [← hMapprox_eq, ← Finset.sum_sub_distrib]
  have hnormS : ∀ α : ℝ, ‖primeExpSum N α‖ ≤ (N : ℝ) * Real.log N := fun α ↦ by
    rw [primeExpSum_def, Nat.floor_natCast]
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 N, Real.log N :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
            rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
              (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
              (by exact_mod_cast (Finset.mem_Icc.mp hn).2)))
      _ = (N : ℝ) * Real.log N := by simp
  set Cstep : ℝ := 3 * ((N : ℝ) * Real.log N) ^ 2 * (Cma * (N : ℝ) / (Real.log N) ^ D)
  calc ‖∑ q ∈ Finset.Icc 1 Q, _‖
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          Cstep * (2 / ((q : ℝ) * K)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqQ : (q : ℝ) ≤ (Real.log N) ^ B :=
          (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ Q).trans hQle
        have hmu_le1 : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
          rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
          exact div_le_one_of_le₀ ((abs_moebius_le_one q).trans
            (by exact_mod_cast Nat.totient_pos.mpr hq1)) (by positivity)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
        have hc1 : Continuous (fun β : ℝ ↦ primeExpSum N ((a : ℝ) / q + β) ^ 3 *
            stdExp (-((N : ℝ) * ((a : ℝ) / q + β)))) :=
          (((continuous_primeExpSum N).comp (continuous_const.add continuous_id)).pow 3).mul
            (by fun_prop)
        have hc2 : Continuous (fun β : ℝ ↦
            (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * dirichletKernel N β) ^ 3 *
              stdExp (-((N : ℝ) * ((a : ℝ) / q + β)))) :=
          ((continuous_const.mul (continuous_dirichletKernel N)).pow 3).mul (by fun_prop)
        rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _)]
        have hrad_nn : (0 : ℝ) ≤ 1 / ((q : ℝ) * K) := by positivity
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
          Cstep) fun β hβ ↦ ?_).trans_eq
          (by rw [show 1 / ((q : ℝ) * K) - -(1 / ((q : ℝ) * K)) = 2 / ((q : ℝ) * K) by ring,
            abs_of_nonneg (by positivity)])
        rw [Set.uIoc_of_le (by linarith)] at hβ
        have hβ_abs : |β| ≤ (Real.log N) ^ B / ((q : ℝ) * N) :=
          (abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩ : |β| ≤ 1 / ((q : ℝ) * K)).trans_eq
            (by dsimp [K, B]; field_simp [hN_pos.ne'])
        set z : ℂ := primeExpSum N ((a : ℝ) / q + β)
        set w : ℂ := ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * dirichletKernel N β
        have hz : ‖z‖ ≤ (N : ℝ) * Real.log N := hnormS _
        have hw : ‖w‖ ≤ (N : ℝ) * Real.log N := by
          dsimp [w]; rw [norm_mul]
          have := mul_le_mul hmu_le1 (norm_dirichletKernel_le N β) (norm_nonneg _) zero_le_one
          nlinarith
        have hzw : ‖z - w‖ ≤ Cma * (N : ℝ) / (Real.log N) ^ D :=
          hMA q a β hq1 hqQ (Finset.mem_filter.mp ha).2 hβ_abs
        have hquad : ‖z ^ 2 + z * w + w ^ 2‖ ≤ 3 * ((N : ℝ) * Real.log N) ^ 2 := by
          have htri : ‖z ^ 2 + z * w + w ^ 2‖ ≤ ‖z ^ 2‖ + ‖z * w‖ + ‖w ^ 2‖ := by
            linarith [norm_add_le (z ^ 2 + z * w) (w ^ 2), norm_add_le (z ^ 2) (z * w)]
          rw [norm_pow, norm_mul, norm_pow] at htri
          nlinarith [norm_nonneg z, norm_nonneg w]
        rw [show z ^ 3 * stdExp (-((N : ℝ) * ((a : ℝ) / q + β))) -
            w ^ 3 * stdExp (-((N : ℝ) * ((a : ℝ) / q + β))) =
            ((z - w) * (z ^ 2 + z * w + w ^ 2)) * stdExp (-((N : ℝ) * ((a : ℝ) / q + β))) by ring,
          norm_mul, norm_stdExp, mul_one, norm_mul]
        exact (mul_le_mul hzw hquad (norm_nonneg _) (by positivity)).trans_eq
          (by dsimp [Cstep]; ring)
    _ ≤ (Q : ℝ) * (Cstep * (2 / K)) := by
        calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) * (Cstep * (2 / ((q : ℝ) * K))) :=
              Finset.sum_le_sum fun q _ ↦ by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) (by positivity)
          _ = ∑ _q ∈ Finset.Icc 1 Q, Cstep * (2 / K) := Finset.sum_congr rfl fun q hq ↦ by
              have hq0 : (q : ℝ) ≠ 0 := by
                exact_mod_cast (by have := (Finset.mem_Icc.mp hq).1; omega : q ≠ 0)
              field_simp [hq0]
          _ = _ := by simp
    _ ≤ 6 * Cma * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
        have hQK : (Q : ℝ) * (2 / K) ≤ 2 * (Real.log N) ^ (2 * B) / (N : ℝ) := by
          dsimp [K]
          rw [show (Q : ℝ) * (2 / ((N : ℝ) / (Real.log N) ^ B)) =
            2 * ((Q : ℝ) * (Real.log N) ^ B) / (N : ℝ) by field_simp [hN_pos.ne']]
          refine div_le_div_of_nonneg_right ?_ hN_pos.le
          calc 2 * ((Q : ℝ) * (Real.log N) ^ B) ≤ 2 * ((Real.log N) ^ B * (Real.log N) ^ B) := by
                gcongr
            _ = 2 * (Real.log N) ^ (2 * B) := by
                rw [← Real.rpow_add hlogN_pos, show B + B = 2 * B by ring]
        calc _ = ((Q : ℝ) * (2 / K)) * (3 * Cma * (N : ℝ) ^ 3 * (Real.log N) ^ 2 /
                (Real.log N) ^ D) := by dsimp [Cstep]; ring
          _ ≤ (2 * (Real.log N) ^ (2 * B) / (N : ℝ)) *
                (3 * Cma * (N : ℝ) ^ 3 * (Real.log N) ^ 2 / (Real.log N) ^ D) :=
              mul_le_mul_of_nonneg_right hQK (by positivity)
          _ = 6 * Cma * (N : ℝ) ^ 2 * ((Real.log N) ^ (2 * B + 2) / (Real.log N) ^ D) := by
              rw [show (Real.log N) ^ (2 * B + 2) = (Real.log N) ^ (2 * B) * (Real.log N) ^ 2 by
                rw [Real.rpow_add hlogN_pos]; exact_mod_cast congrArg _ (Real.rpow_natCast _ 2)]
              field_simp [hN_pos.ne']; ring
          _ ≤ 6 * Cma * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← Real.rpow_sub hlogN_pos]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [D]; linarith)

private lemma vinogradov_majorArc_main_bound {A : ℝ} {N Q : ℕ} (hA : 0 < A) (hN : 3 ≤ N)
    (hlog2 : 2 ≤ Real.log N) (hlog2B : 4 * (Real.log N) ^ (2 * (2 * A + 14)) ≤
      (N : ℝ) ^ (2 / 5 : ℝ))
    (hQ1 : 1 ≤ Q) (hQle : (Q : ℝ) ≤ (Real.log N) ^ (2 * A + 14))
    (hQge : (Real.log N) ^ (2 * A + 14) / 2 ≤ Q)
    (hK2 : 2 < (N : ℝ) / (Real.log N) ^ (2 * A + 14)) :
    let K : ℝ := (N : ℝ) / (Real.log N) ^ (2 * A + 14)
    ‖(∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N *
        ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
          dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β))) -
      Complex.ofReal ((1 / 2 : ℝ) * (N : ℝ) ^ 2) * vinogradovSingularSeries N‖ ≤
      44 * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
  intro K
  set B : ℝ := 2 * A + 14
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlogN_pos : 0 < Real.log N := by linarith
  set M_ext : ℂ := ∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N *
    ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β))
  have hM2 : ‖(∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N *
        ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
          dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β))) - M_ext‖ ≤
      4 * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
    dsimp [M_ext]; rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, (4 / (q : ℝ) ^ (3 / 2 : ℝ)) * (((q : ℝ) * K) ^ 2) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq ↦ by
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
            rw [← mul_sub, norm_mul, norm_sub_rev]
            have hr_le : 1 / ((q : ℝ) * K) ≤ 1 / 2 := by
              rw [one_div_le_one_div (by positivity) two_pos]
              have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
              have hK_gt : 2 < K := hK2
              nlinarith
            have htail := norm_integral_dirichletKernel_cube_tail_le (N := N)
              (r := 1 / ((q : ℝ) * K)) (by positivity) hr_le
            rw [show (1 / ((q : ℝ) * K))⁻¹ = (q : ℝ) * K by simp] at htail
            exact mul_le_mul (norm_vinogradovSingularTerm_le hq1 N) htail (norm_nonneg _)
              (by positivity))
      _ ≤ ∑ _q ∈ Finset.Icc 1 Q, 4 * (Q : ℝ) ^ (1 / 2 : ℝ) * K ^ 2 :=
          Finset.sum_le_sum fun q hq ↦ by
            have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
            have hqQ : (q : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.mp hq).2
            rw [mul_pow, show (4 / (q : ℝ) ^ (3 / 2 : ℝ)) * ((q : ℝ) ^ 2 * K ^ 2) =
              4 * ((q : ℝ) ^ (2 : ℝ) / (q : ℝ) ^ (3 / 2 : ℝ)) * K ^ 2 by
                rw [show (q : ℝ) ^ (2 : ℝ) = (q : ℝ) ^ 2 by
                  exact_mod_cast Real.rpow_natCast (q : ℝ) 2]; ring,
              ← Real.rpow_sub hq_pos, show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num]; gcongr
      _ = 4 * ((Q : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ)) * K ^ 2 := by simp; ring
      _ ≤ 4 * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
          have hQ32 : (Q : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ) ≤ (Real.log N) ^ (3 * B / 2) :=
            (mul_le_mul hQle (Real.rpow_le_rpow (Nat.cast_nonneg _) hQle (by norm_num))
              (by positivity) (by positivity)).trans_eq (by
                rw [← Real.rpow_mul hlogN_pos.le, ← Real.rpow_add hlogN_pos]; congr 1; ring)
          have hK2 : K ^ 2 = (N : ℝ) ^ 2 / (Real.log N) ^ (2 * B) := by
            dsimp [K]; rw [div_pow, ← Real.rpow_natCast ((Real.log N) ^ B) 2,
              ← Real.rpow_mul hlogN_pos.le, show B * (2 : ℕ) = 2 * B by push_cast; ring]
          calc _ ≤ 4 * (Real.log N) ^ (3 * B / 2) * ((N : ℝ) ^ 2 / (Real.log N) ^ (2 * B)) := by
                rw [← hK2]; gcongr
            _ = 4 * (N : ℝ) ^ 2 * ((Real.log N) ^ (3 * B / 2) / (Real.log N) ^ (2 * B)) := by ring
            _ ≤ 4 * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [← Real.rpow_sub hlogN_pos]
                exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [B]; linarith)
  set J_N : ℂ := Complex.ofReal ((1 / 2 : ℝ) * (N : ℝ) ^ 2)
  have hM3 : ‖M_ext - J_N * vinogradovSingularSeries N‖ ≤
    40 * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
    dsimp [M_ext]; rw [← Finset.sum_mul, integral_dirichletKernel_cube hN]
    set S_Q : ℂ := ∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N
    set I_N : ℂ := ((((N - 1) * (N - 2) : ℕ) : ℝ) / 2 : ℂ)
    rw [show S_Q * I_N - J_N * vinogradovSingularSeries N =
      S_Q * (I_N - J_N) + (S_Q - vinogradovSingularSeries N) * J_N by ring]
    have hSQ_le : ‖S_Q‖ ≤ 17 := by
      have h1 : ‖S_Q - vinogradovSingularSeries N‖ ≤ 8 := by
        rw [norm_sub_rev]
        exact (norm_vinogradovSingularSeries_tail_le hQ1 N).trans
          (div_le_self (by norm_num) (Real.one_le_sqrt.mpr (by exact_mod_cast hQ1)))
      have h3 : ‖S_Q‖ ≤ ‖S_Q - vinogradovSingularSeries N‖ + ‖vinogradovSingularSeries N‖ := by
        simpa using norm_add_le (S_Q - vinogradovSingularSeries N) (vinogradovSingularSeries N)
      linarith [norm_vinogradovSingularSeries_le N]
    have hIJ : ‖I_N - J_N‖ ≤ 2 * (N : ℝ) := by
      have heq : I_N - J_N = Complex.ofReal
          ((((N - 1) * (N - 2) : ℕ) : ℝ) / 2 - (1 / 2 : ℝ) * (N : ℝ) ^ 2) := by
        dsimp [I_N, J_N]; push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_eq_abs, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]
      push_cast
      rw [show ((N : ℝ) - 1) * ((N : ℝ) - 2) / 2 - 1 / 2 * (N : ℝ) ^ 2 =
        -(3 / 2 * (N : ℝ) - 1) by ring, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    have hterm_a : ‖S_Q * (I_N - J_N)‖ ≤ 34 * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
      have hlogA_le_N : (Real.log N) ^ A ≤ (N : ℝ) := by
        have h1 : (Real.log N) ^ A ≤ (Real.log N) ^ (2 * B) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [B]; linarith)
        have h2 : (N : ℝ) ^ (2 / 5 : ℝ) ≤ (N : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
        linarith [Real.rpow_pos_of_pos hlogN_pos (2 * B)]
      rw [norm_mul]
      calc ‖S_Q‖ * ‖I_N - J_N‖ ≤ 17 * (2 * (N : ℝ)) :=
            mul_le_mul hSQ_le hIJ (norm_nonneg _) (by norm_num)
        _ ≤ 34 * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
            rw [Real.rpow_neg hlogN_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            nlinarith
    have hterm_b : ‖(S_Q - vinogradovSingularSeries N) * J_N‖ ≤
        6 * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
      rw [norm_mul, norm_sub_rev,
        show ‖J_N‖ = (1 / 2 : ℝ) * (N : ℝ) ^ 2 by
          dsimp [J_N]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
      have htail : 8 / Real.sqrt Q ≤ 12 * (Real.log N) ^ (-A) := by
        have hsqrtQ : (Real.log N) ^ (B / 2) / 2 ≤ Real.sqrt Q := by
          rw [show (Real.log N) ^ (B / 2) = Real.sqrt ((Real.log N) ^ B) by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlogN_pos.le]; congr 1; ring]
          calc Real.sqrt ((Real.log N) ^ B) / 2 ≤ Real.sqrt ((Real.log N) ^ B) / Real.sqrt 2 :=
                div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr two_pos)
                  (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
            _ = Real.sqrt ((Real.log N) ^ B / 2) := (Real.sqrt_div (by positivity) 2).symm
            _ ≤ Real.sqrt Q := Real.sqrt_le_sqrt hQge
        have h1 : 8 / Real.sqrt Q ≤ 16 * (Real.log N) ^ (-(B / 2)) := by
          rw [Real.rpow_neg hlogN_pos.le, ← div_eq_mul_inv,
            div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)]; linarith
        have h2 : (Real.log N) ^ (-(B / 2)) ≤ (Real.log N) ^ (-A - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [B]; linarith)
        have h3 : 16 * (Real.log N) ^ (-A - 1) ≤ 12 * (Real.log N) ^ (-A) := by
          rw [sub_eq_add_neg, Real.rpow_add hlogN_pos, Real.rpow_neg_one]
          have : (Real.log N)⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hlogN_pos).mpr (by linarith)
          nlinarith [Real.rpow_pos_of_pos hlogN_pos (-A)]
        linarith
      calc ‖vinogradovSingularSeries N - S_Q‖ * ((1 / 2 : ℝ) * (N : ℝ) ^ 2)
          ≤ (8 / Real.sqrt Q) * ((1 / 2 : ℝ) * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (norm_vinogradovSingularSeries_tail_le hQ1 N) (by positivity)
        _ ≤ (12 * (Real.log N) ^ (-A)) * ((1 / 2 : ℝ) * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right htail (by positivity)
        _ = 6 * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by ring
    exact (norm_add_le _ _).trans (by linarith)
  calc _ = ‖((∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N *
            ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
              dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β))) - M_ext) +
            (M_ext - J_N * vinogradovSingularSeries N)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- **Vinogradov's Three-Primes Asymptotic Formula**: for every $A > 0$, there exists $C > 0$
such that for all $N \ge 3$,
$\bigl|R_3(N) - \frac{1}{2}\mathrm{Re}(\mathfrak{S}_3(N)) N^2\bigr| \le C N^2 (\log N)^{-A}$. -/
theorem exists_vinogradov_three_primes_asymptotic {A : ℝ} (hA : 0 < A) :
    ∃ C > 0, ∀ N : ℕ, 3 ≤ N →
      |vonMangoldtTernaryCount N - (1 / 2 : ℝ) * (vinogradovSingularSeries N).re * (N : ℝ) ^ 2| ≤
        C * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
  set B : ℝ := 2 * A + 14
  set D : ℝ := 2 * B + A + 3
  obtain ⟨N₁, Cma, hN₁, hCma_pos, hMA⟩ :=
    exists_primeExpSum_majorArc_dirichletKernel_bound (B := B) (D :=
      D) (by positivity) (by positivity)
  obtain ⟨K₂, hK₂_pos, hK₂⟩ :=
    rpow_log_le_const_mul_rpow (B := 2 * B) (δ := 1 / 5) (by positivity) (by norm_num)
  set N₀ : ℕ := max N₁ (max (max 10 (Nat.ceil (Real.exp 2))) (Nat.ceil ((4 * K₂) ^ 5)))
  set Clarge : ℝ := 4800 + 6 * Cma + 44
  have hlarge : ∀ N : ℕ, N₀ ≤ N →
      |vonMangoldtTernaryCount N - (1 / 2 : ℝ) * (vinogradovSingularSeries N).re * (N : ℝ) ^ 2| ≤
        Clarge * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := fun N hN ↦ by
    have hN3 : 3 ≤ N := by omega
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hN_pos : (0 : ℝ) < N := by positivity
    have hlogN_ge2 : 2 ≤ Real.log N := by
      have he2 : Real.exp 2 ≤ N := (Nat.le_ceil _).trans (by
        exact_mod_cast ((le_max_right 10 _).trans (le_max_left _ _)).trans
          ((le_max_right N₁ _).trans hN))
      rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) he2
    have hlogN_pos : 0 < Real.log N := by linarith
    have hlog2B_le : 4 * (Real.log N) ^ (2 * B) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
      have hN5 : (4 * K₂) ^ 5 ≤ (N : ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast ((le_max_right _ _).trans (le_max_right N₁ _)).trans hN)
      have h4K : 4 * K₂ ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
        calc 4 * K₂ = ((4 * K₂) ^ 5) ^ (1 / 5 : ℝ) := by
              rw [← Real.rpow_natCast (4 * K₂) 5, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hN5 (by norm_num)
      calc 4 * (Real.log N) ^ (2 * B) ≤ (4 * K₂) * (N : ℝ) ^ (1 / 5 : ℝ) := by
            linarith [hK₂ N hN1]
        _ ≤ (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right h4K (by positivity)
        _ = (N : ℝ) ^ (2 / 5 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    set Q : ℕ := ⌊(Real.log N) ^ B⌋₊
    set K : ℝ := (N : ℝ) / (Real.log N) ^ B
    have hlogB_ge2 : 2 ≤ (Real.log N) ^ B := by
      calc (2 : ℝ) ≤ (2 : ℝ) ^ B := by
            simpa using Real.rpow_le_rpow_of_exponent_le one_le_two
              (by dsimp [B]; linarith : (1 : ℝ) ≤ B)
        _ ≤ (Real.log N) ^ B := Real.rpow_le_rpow zero_le_two hlogN_ge2 (by positivity)
    have hQ1 : 1 ≤ Q := Nat.le_floor (by norm_cast; linarith)
    have hQ_le : (Q : ℝ) ≤ (Real.log N) ^ B := Nat.floor_le (by positivity)
    have hQ_ge : (Real.log N) ^ B / 2 ≤ (Q : ℝ) := by
      have := Nat.lt_floor_add_one ((Real.log N) ^ B); linarith
    have h2Q_lt_K : 2 * (Q : ℝ) < K := by
      rw [show K = (N : ℝ) / (Real.log N) ^ B by rfl, lt_div_iff₀ (by positivity)]
      have hN25_lt : (N : ℝ) ^ (2 / 5 : ℝ) < (N : ℝ) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt hN_gt1 (by norm_num : (2 / 5 : ℝ) < 1)
      calc 2 * (Q : ℝ) * (Real.log N) ^ B ≤ 2 * (Real.log N) ^ B * (Real.log N) ^ B := by gcongr
        _ = 2 * (Real.log N) ^ (2 * B) := by
            rw [mul_assoc, ← Real.rpow_add hlogN_pos, show B + B = 2 * B by ring]
        _ < 4 * (Real.log N) ^ (2 * B) := by linarith [Real.rpow_pos_of_pos hlogN_pos (2 * B)]
        _ ≤ (N : ℝ) ^ (2 / 5 : ℝ) := hlog2B_le
        _ < (N : ℝ) := hN25_lt
    have hK_gt2 : 2 < K := by have h1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ1; linarith
    set g : ℝ → ℂ := fun α ↦ primeExpSum N α ^ 3 * stdExp (-((N : ℝ) * α))
    have hg_cont : Continuous g := ((continuous_primeExpSum N).pow 3).mul (by fun_prop)
    have hg_per : Function.Periodic g 1 := fun α ↦ by
      dsimp [g]; rw [primeExpSum_periodic N α,
        show -((N : ℝ) * (α + 1)) = -((N : ℝ) * α) - ((N : ℤ) : ℝ) by push_cast; ring,
        stdExp_sub_intCast]
    have hdecomp := integral_zero_one_eq_farey_decomp_complex h2Q_lt_K hg_cont hg_per
    rw [← vonMangoldtTernaryCount_eq_integral N] at hdecomp
    have hminor := vinogradov_minorArc_bound hA hN3 hlogN_ge2 hlog2B_le hQ1 hQ_ge h2Q_lt_K
    have hM1 := vinogradov_majorArc_approx_bound hA hCma_pos hN3 hlogN_ge2 hQ_le
      fun q a β hq hqle hcop hβ ↦ hMA N q a β ((le_max_left _ _).trans hN) hq hqle hcop hβ
    have hM23 := vinogradov_majorArc_main_bound hA hN3 hlogN_ge2 hlog2B_le hQ1 hQ_le hQ_ge hK_gt2
    set M_main : ℂ := Complex.ofReal ((1 / 2 : ℝ) * (N : ℝ) ^ 2) * vinogradovSingularSeries N
    have hre_eq : (vonMangoldtTernaryCount N : ℝ) -
        (1 / 2 : ℝ) * (vinogradovSingularSeries N).re * (N : ℝ) ^ 2 =
        ((vonMangoldtTernaryCount N : ℂ) - M_main).re := by
      dsimp [M_main]; simp only [Complex.re_ofReal_mul]; ring
    rw [hre_eq]
    calc |((vonMangoldtTernaryCount N : ℂ) - M_main).re|
        ≤ ‖(vonMangoldtTernaryCount N : ℂ) - M_main‖ := Complex.abs_re_le_norm _
      _ ≤ (‖(∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
            ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)), g ((a : ℝ) / q + β)) -
          (∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N *
            ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
              dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β)))‖ +
          ‖(∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N *
            ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
              dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β))) - M_main‖) +
          ‖∫ α in minorArcs Q K, g α‖ := by
          rw [hdecomp]
          set A₁ : ℂ := ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
            ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)), g ((a : ℝ) / q + β)
          set A₂ : ℂ := ∑ q ∈ Finset.Icc 1 Q, vinogradovSingularTerm q N *
            ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
              dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β))
          set A₃ : ℂ := ∫ α in minorArcs Q K, g α
          rw [show (A₁ + A₃) - M_main = ((A₁ - A₂) + (A₂ - M_main)) + A₃ by ring]
          linarith [norm_add_le ((A₁ - A₂) + (A₂ - M_main)) A₃,
            norm_add_le (A₁ - A₂) (A₂ - M_main)]
      _ ≤ Clarge * (N : ℝ) ^ 2 * (Real.log N) ^ (-A) := by
          dsimp [Clarge, g, K] at hminor hM1 hM23 ⊢; linarith
  let f : ℕ → ℝ := fun N ↦
    |vonMangoldtTernaryCount N - (1 / 2 : ℝ) * (vinogradovSingularSeries N).re * (N : ℝ) ^ 2| /
      ((N : ℝ) ^ 2 * (Real.log N) ^ (-A))
  have hf_nn : ∀ M ∈ Finset.Icc 3 N₀, 0 ≤ f M := fun M hM ↦ by
    have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hM).1
    have : 0 < Real.log M := Real.log_pos (by linarith); dsimp [f]; positivity
  set C : ℝ := Clarge + ∑ M ∈ Finset.Icc 3 N₀, f M
  refine ⟨C, by dsimp [C, Clarge]; linarith [Finset.sum_nonneg hf_nn], fun N hN ↦ ?_⟩
  rcases le_or_gt N₀ N with hge | hlt
  · have hCl : Clarge ≤ C := by dsimp [C]; linarith [Finset.sum_nonneg hf_nn]
    exact (hlarge N hge).trans (by
      rw [mul_assoc Clarge, mul_assoc C]
      exact mul_le_mul_of_nonneg_right hCl (by
        have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
        have : 0 < Real.log N := Real.log_pos (by linarith); positivity))
  · have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
    have hf_le : f N ≤ C := by
      have h1 := Finset.single_le_sum hf_nn (Finset.mem_Icc.mpr ⟨hN, hlt.le⟩)
      dsimp [C, Clarge]; linarith
    rw [mul_assoc C]; exact (div_le_iff₀ (by positivity)).mp hf_le

/-! ### Vinogradov's three-primes theorem and small-integer witnesses -/

/-- **Vinogradov's Three-Primes Theorem**: every sufficiently large odd natural number is the
sum of three prime numbers. -/
theorem exists_odd_eq_add_three_primes :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ N = p₁ + p₂ + p₃ := by
  obtain ⟨C, hC_pos, hasymp⟩ :=
    exists_vinogradov_three_primes_asymptotic (A := 1) zero_lt_one
  obtain ⟨K, hK_pos, hK⟩ :=
    rpow_log_le_const_mul_rpow (B := 3) (δ := 1 / 4) (by norm_num) (by norm_num)
  set N₀ : ℕ := max 3 (max (Nat.ceil (Real.exp (8 * C))) (Nat.ceil ((24 * K) ^ 4) + 1))
  refine ⟨N₀, fun N hN hodd ↦ ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlog_ge : 8 * C ≤ Real.log N := by
    have h1 : Real.exp (8 * C) ≤ N := (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_left _ _).trans (le_max_right 3 _)).trans hN)
    rw [← Real.log_exp (8 * C)]; exact Real.log_le_log (Real.exp_pos _) h1
  have hlog_pos : 0 < Real.log N := by linarith
  have hR_lower : (1 / 8 : ℝ) * (N : ℝ) ^ 2 < vonMangoldtTernaryCount N := by
    have hS := half_lt_vinogradovSingularSeries_of_odd hodd
    have hbd := (abs_sub_le_iff.mp (hasymp N hN3)).2
    have herr : C * (N : ℝ) ^ 2 * (Real.log N) ^ (-(1 : ℝ)) ≤ (1 / 8 : ℝ) * (N : ℝ) ^ 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hlog_pos]; nlinarith
    nlinarith [sq_pos_of_pos hN_pos]
  by_contra hno; push Not at hno
  have hR_upper : vonMangoldtTernaryCount N ≤
      3 * (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log N) ^ 3 := by
    rw [vonMangoldtTernaryCount_def]
    let g : ℕ → ℕ → ℕ → ℝ := fun a b c ↦
      if ¬ a.Prime ∧ a + b + c = N then ArithmeticFunction.vonMangoldt a * (Real.log N) ^ 2 else 0
    have hg_nn : ∀ a b c, 0 ≤ g a b c := fun a b c ↦ by
      dsimp [g]; split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
      · exact le_rfl
    have hle : ∀ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ Real.log N := fun n hn ↦
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
        (by exact_mod_cast (Finset.mem_Icc.mp hn).1) (by exact_mod_cast (Finset.mem_Icc.mp hn).2))
    have hsplit : ∀ n₁ ∈ Finset.Icc 1 N, ∀ n₂ ∈ Finset.Icc 1 N, ∀ n₃ ∈ Finset.Icc 1 N,
        (if n₁ + n₂ + n₃ = N then ArithmeticFunction.vonMangoldt n₁ *
          ArithmeticFunction.vonMangoldt n₂ * ArithmeticFunction.vonMangoldt n₃ else 0) ≤
        g n₁ n₂ n₃ + g n₂ n₁ n₃ + g n₃ n₁ n₂ := fun n₁ hn₁ n₂ hn₂ n₃ hn₃ ↦ by
      by_cases heq : n₁ + n₂ + n₃ = N
      · have hnot : ¬ n₁.Prime ∨ ¬ n₂.Prime ∨ ¬ n₃.Prime := by
          by_contra hall; push Not at hall
          exact hno n₁ n₂ n₃ hall.1 hall.2.1 hall.2.2 heq.symm
        have h1 := ArithmeticFunction.vonMangoldt_nonneg (n := n₁)
        have h2 := ArithmeticFunction.vonMangoldt_nonneg (n := n₂)
        have h3 := ArithmeticFunction.vonMangoldt_nonneg (n := n₃)
        have hle1 := hle n₁ hn₁; have hle2 := hle n₂ hn₂; have hle3 := hle n₃ hn₃
        simp only [heq, ↓reduceIte]
        rcases hnot with hp | hp | hp
        · have hm : ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ *
              ArithmeticFunction.vonMangoldt n₃ ≤ g n₁ n₂ n₃ := by
            dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp, heq⟩ h, sq, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hle2 hle3 h3 hlog_pos.le) h1
          linarith [hg_nn n₂ n₁ n₃, hg_nn n₃ n₁ n₂]
        · have hm : ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ *
              ArithmeticFunction.vonMangoldt n₃ ≤ g n₂ n₁ n₃ := by
            have heq2 : n₂ + n₁ + n₃ = N := by omega
            dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp, heq2⟩ h, sq]
            rw [mul_comm (ArithmeticFunction.vonMangoldt n₁), mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hle1 hle3 h3 hlog_pos.le) h2
          linarith [hg_nn n₁ n₂ n₃, hg_nn n₃ n₁ n₂]
        · have hm : ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ *
              ArithmeticFunction.vonMangoldt n₃ ≤ g n₃ n₁ n₂ := by
            have heq3 : n₃ + n₁ + n₂ = N := by omega
            dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp, heq3⟩ h, sq]
            rw [mul_comm _ (ArithmeticFunction.vonMangoldt n₃)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hle1 hle2 h2 hlog_pos.le) h3
          linarith [hg_nn n₁ n₂ n₃, hg_nn n₂ n₁ n₃]
      · simp only [heq, ↓reduceIte]; linarith [hg_nn n₁ n₂ n₃, hg_nn n₂ n₁ n₃, hg_nn n₃ n₁ n₂]
    have hg_sum : ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ∑ c ∈ Finset.Icc 1 N, g a b c ≤
        (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log N) ^ 3 := by
      have hinner : ∀ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ∑ c ∈ Finset.Icc 1 N, g a b c ≤
          if ¬ a.Prime then (N : ℝ) * (ArithmeticFunction.vonMangoldt a * (Real.log N) ^ 2)
          else 0 := by
        intro a _
        by_cases hp : a.Prime
        · simp only [g, hp, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
        · simp only [g, hp, not_false_eq_true, true_and, ↓reduceIte]
          calc _ ≤ ∑ _b ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt a * (Real.log N) ^ 2) :=
                Finset.sum_le_sum fun b _ ↦ by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                  have hcard : ((Finset.Icc 1 N).filter (fun c ↦ a + b + c = N)).card ≤ 1 := by
                    refine (Finset.card_le_card (t := {N - (a + b)}) fun c hc ↦ ?_).trans (by simp)
                    simp only [Finset.mem_filter, Finset.mem_singleton] at hc ⊢; omega
                  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))).trans_eq
                    (one_mul _)
            _ = (N : ℝ) * (ArithmeticFunction.vonMangoldt a * (Real.log N) ^ 2) := by simp
      calc _ ≤ ∑ a ∈ Finset.Icc 1 N,
              if ¬ a.Prime then (N : ℝ) * (ArithmeticFunction.vonMangoldt a * (Real.log N) ^ 2)
              else 0 :=
            Finset.sum_le_sum hinner
        _ = (N : ℝ) * (Real.log N) ^ 2 *
              ∑ a ∈ (Finset.Icc 1 N).filter (fun a ↦ ¬ a.Prime),
                ArithmeticFunction.vonMangoldt a := by
            rw [Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
        _ ≤ (N : ℝ) * (Real.log N) ^ 2 * (Real.sqrt N * Real.log N) :=
            mul_le_mul_of_nonneg_left (sum_vonMangoldt_not_prime_le (by omega))
              (by positivity)
        _ = (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log N) ^ 3 := by
            rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
              Real.rpow_add hN_pos, Real.rpow_one]; ring
    have hg_sum2 : ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
        g n₂ n₁ n₃ ≤ (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log N) ^ 3 := by
          rw [Finset.sum_comm]; exact hg_sum
    have hg_sum3 : ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
        g n₃ n₁ n₂ ≤ (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log N) ^ 3 := by
      have hswap : ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, g n₃ n₁ n₂ =
          ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, g n₃ n₁ n₂ := by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      rw [hswap]; exact hg_sum
    calc _ ≤ ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
            (g n₁ n₂ n₃ + g n₂ n₁ n₃ + g n₃ n₁ n₂) :=
          Finset.sum_le_sum fun n₁ hn₁ ↦ Finset.sum_le_sum fun n₂ hn₂ ↦
            Finset.sum_le_sum fun n₃ hn₃ ↦ hsplit n₁ hn₁ n₂ hn₂ n₃ hn₃
      _ ≤ 3 * (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log N) ^ 3 := by
          simp_rw [Finset.sum_add_distrib]; linarith
  have hcontra : 3 * (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log N) ^ 3 ≤ (1 / 8 : ℝ) * (N : ℝ) ^ 2 := by
    have hN4 : (24 * K) ^ 4 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (by have := ((le_max_right _ _).trans (le_max_right 3 _)).trans hN; omega :
        Nat.ceil ((24 * K) ^ 4) ≤ N))
    have h24K : 24 * K ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc 24 * K = ((24 * K) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast (24 * K) 4, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hN4 (by norm_num)
    have hlog3 : (Real.log N) ^ 3 ≤ K * (N : ℝ) ^ (1 / 4 : ℝ) := by
      simpa [show (Real.log N) ^ (3 : ℝ) = (Real.log N) ^ 3 by
        exact_mod_cast Real.rpow_natCast (Real.log N) 3] using hK N hN1
    calc 3 * (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log N) ^ 3
        ≤ 3 * (N : ℝ) ^ (3 / 2 : ℝ) * (K * (N : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = (1 / 8 : ℝ) * (24 * K) * ((N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) *
            ((N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h24K (by norm_num)) (by positivity)
      _ = (1 / 8 : ℝ) * (N : ℝ) ^ 2 := by
          rw [mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
  linarith

/-- Concrete non-vacuity witness for Vinogradov's three-primes theorem: $9 = 3 + 3 + 3$. -/
theorem nine_eq_three_add_three_add_three :
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ 9 = p₁ + p₂ + p₃ :=
  ⟨3, 3, 3, by decide, by decide, by decide, rfl⟩

/-- Sharpness witness for Vinogradov's three-primes theorem: no natural number $N \le 5$
(in particular no odd integer $\le 5$) is a sum of three primes. -/
theorem not_odd_eq_add_three_primes_of_le_five {N : ℕ} (hN : N ≤ 5) :
    ¬ ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ N = p₁ + p₂ + p₃ :=
  PaperLib.Goldbach.not_exists_three_primes_of_le_five hN

end PaperLib.CircleMethod
