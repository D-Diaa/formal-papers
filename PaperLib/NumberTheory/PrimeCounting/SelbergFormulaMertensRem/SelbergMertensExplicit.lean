module

public import PaperLib.NumberTheory.Analytic.SelbergAsymptotic
public import PaperLib.NumberTheory.EulerProduct.MertensProduct
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
import PaperLib.NumberTheory.ArithmeticFunction.DirichletDivisorProblem
import PaperLib.NumberTheory.ArithmeticFunction.DirichletHyperbola
import PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.AsymptoticBounds
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Interval
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.NumberTheory.Chebyshev.Mertens
import TauCeti.NumberTheory.Chebyshev.PrimeTail
import TauCeti.NumberTheory.SumPrimePow

/-!
# Tatuzawa–Iseki Identity, Selberg's Symmetry Formula, Abel Equivalence, and Explicit Mertens Bounds

Elementary prime number theory results:
1. Tatuzawa–Iseki Möbius inversion (`vonMangoldt_eq_sum_divisors_moebius_log`,
   `tatuzawaIseki_mobiusLogIdentity_inversion`, `tatuzawaIseki_mobiusLogIdentity_Ioc`,
   `tatuzawaIseki_mobiusLogIdentity_const_example`).
2. Selberg's fundamental symmetry formula (`selbergAsymptoticFormula_vonMangoldtLog_exact`,
   `selbergAsymptoticFormula_vonMangoldtLog_isBigO`,
   `selbergAsymptoticFormula_vonMangoldtLog_iff_selbergLambdaTwo`,
   `selbergAsymptoticFormula_chebyshevTheta_isBigO`).
3. Abel partial-summation equivalence (`abelSummation_primeCount_isEquiv_iff_theta`,
   `theta_isEquiv_id_iff_psi_isEquiv_id`, `primeCounting_theta_psi_abelEquivalence`).
4. Explicit uniform error bounds for Mertens's three theorems (`mertensFirst_explicit_uniformBound`,
   `mertensFirst_isBigO`, `mertensSecond_explicit_uniformBound`,
   `meisselMertensConstant_eq_gamma_add_tsum`, `mertensThird_explicit_uniformBound`,
   `mertensThreeTheorems_meisselMertensConst_conv`).
-/

public section

open Asymptotics Filter Finset MeasureTheory PaperLib
open scoped ArithmeticFunction Nat Topology

namespace PaperLib.NumberTheory.LargeSieveSelbergPiltz

/-! ### Common Elementary Helpers -/

private lemma Icc_one_eq_Ioc_zero (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

private lemma sum_Icc_zero_eq_Icc_two (c : ℕ → ℝ) (hc0 : c 0 = 0) (hc1 : c 1 = 0) (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, c k = ∑ n ∈ Finset.Icc 2 N, c n := by
  rcases N with _ | _ | m
  · simp [hc0]
  · rw [show Finset.Icc 0 1 = {0, 1} by decide, show Finset.Icc 2 1 = ∅ by decide]; simp [hc0, hc1]
  · rw [show Finset.Icc 0 (m + 2) = insert 0 (insert 1 (Finset.Icc 2 (m + 2))) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), hc0, hc1, zero_add, zero_add]

private lemma sum_Icc_one_vonMangoldt (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n = Chebyshev.psi x := by
  rw [Icc_one_eq_Ioc_zero, Chebyshev.psi_eq_sum_Icc,
    show Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Ioc 0 ⌊x⌋₊) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), ArithmeticFunction.vonMangoldt.map_zero, zero_add]

private lemma exp_one_ge_eight_thirds : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg zero_le_one 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow,
    Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul] at h
  norm_num at h; exact h

private lemma log_two_lt_one_elem : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp two_pos).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])

private lemma log_four_lt_three_halves : Real.log 4 < 3 / 2 := by
  have hpow : (4 : ℝ) ^ 2 < (Real.exp 1) ^ 3 :=
    (by norm_num : (4 : ℝ) ^ 2 < (8 / 3 : ℝ) ^ 3).trans_le
      (pow_le_pow_left₀ (by norm_num) exp_one_ge_eight_thirds 3)
  have hlog : 2 * Real.log 4 < 3 := by
    calc 2 * Real.log 4 = Real.log ((4 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
      _ < Real.log ((Real.exp 1) ^ 3) := Real.log_lt_log (by positivity) hpow
      _ = 3 := by rw [Real.log_pow, Real.log_exp]; norm_num
  linarith

private lemma eulerMascheroni_nonneg_lt_one :
    0 ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 1 :=
  ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans Real.one_half_lt_eulerMascheroniConstant.le,
    Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)⟩

private lemma psi_le_three_mul {x : ℝ} (hx : 1 ≤ x) : Chebyshev.psi x ≤ 3 * x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlog_sqrt := Real.log_le_sub_one_of_pos (div_pos hsqrt_pos (Real.exp_pos 1))
  rw [Real.log_div hsqrt_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_sqrt
  have hdiv_e : Real.sqrt x / Real.exp 1 ≤ (3 / 8 : ℝ) * Real.sqrt x :=
    (div_le_div_of_nonneg_left hsqrt_pos.le (by norm_num)
      exp_one_ge_eight_thirds).trans_eq (by ring)
  have hsqrt_le : 2 * Real.sqrt x * Real.log x ≤ (3 / 2 : ℝ) * x := calc
    2 * Real.sqrt x * Real.log x = 4 * Real.sqrt x * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    _ ≤ 4 * Real.sqrt x * ((3 / 8 : ℝ) * Real.sqrt x) := by gcongr; linarith
    _ = (3 / 2 : ℝ) * x := by linear_combination (3 / 2 : ℝ) * Real.mul_self_sqrt hx0.le
  nlinarith [Chebyshev.psi_le hx, log_four_lt_three_halves]

private lemma vonMangoldt_div_bounds {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - 3 / 2 ≤
        ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) ∧
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ Real.log x + 3 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [Icc_one_eq_Ioc_zero]
  refine ⟨Chebyshev.log_sub_le_sum_vonMangoldt_div hx0.le, le_of_mul_le_mul_left ?_ hx0⟩
  have hfac : Real.log ((⌊x⌋₊ ! : ℕ) : ℝ) ≤ x * Real.log x := by
    rw [← Real.sum_log_eq_log_factorial]; exact Real.sum_log_le' hx
  nlinarith [Chebyshev.mul_sum_vonMangoldt_div_sub_psi_le_log_floor_factorial x,
    psi_le_three_mul hx]

private lemma sum_Icc_nonprime_vonMangoldt_div_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime), ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤
      2 := by
  by_cases hN2 : N < 2
  · have hz : ∀ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n / (n : ℝ) = 0 := fun n hn ↦ by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      rw [show n = 1 by omega]; simp
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]; norm_num
  · push Not at hN2
    have h_part := Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log
      (f := fun d ↦ if ¬ d.Prime then ArithmeticFunction.vonMangoldt d / (d : ℝ) else 0)
      (fun d hd ↦ by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hd]) N
    rw [Finset.sum_filter, h_part]
    have h_inner : ∀ p ∈ Nat.primesLE N,
        (∑ k ∈ Finset.Icc 1 (p.log N), if ¬ (p ^ k).Prime then
            ArithmeticFunction.vonMangoldt (p ^ k) / ((p ^ k : ℕ) : ℝ) else 0) =
          ∑ k ∈ Finset.Ioc 1 (p.log N), Real.log (p : ℝ) / (p : ℝ) ^ k := fun p hp ↦ by
      have hp_p := Nat.prime_of_mem_primesLE hp
      have hlog_pos : 1 ≤ p.log N := Nat.log_pos hp_p.one_lt (Nat.le_of_mem_primesLE hp)
      rw [← Finset.add_sum_Ioc_eq_sum_Icc hlog_pos, pow_one]
      simp only [hp_p, not_true_eq_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hnp : ¬ (p ^ k).Prime := Nat.Prime.not_prime_pow (Finset.mem_Ioc.mp hk).1
      simp only [hnp, not_false_eq_true, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_pow
        (by have := (Finset.mem_Ioc.mp hk).1; omega : k ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp_p, Nat.cast_pow]
    rw [Finset.sum_congr rfl h_inner]
    let g : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
    have h_bd : ∀ p ∈ Nat.primesLE N,
        ∑ k ∈ Finset.Ioc 1 (p.log N), Real.log (p : ℝ) / (p : ℝ) ^ k ≤ g p := fun p hp ↦ by
      have hp_p := Nat.prime_of_mem_primesLE hp
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_p.one_lt
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hgeom : ∀ M : ℕ, 1 ≤ M → ∑ k ∈ Finset.Ioc 1 M, (1 : ℝ) / (p : ℝ) ^ k ≤
          1 / ((p : ℝ) * ((p : ℝ) - 1)) - 1 / ((p : ℝ) ^ M * ((p : ℝ) - 1)) :=
        Nat.le_induction (by simp [pow_one]) fun M hM ih ↦ by
          rw [Finset.sum_Ioc_succ_top hM]
          have hstep : 1 / ((p : ℝ) * ((p : ℝ) - 1)) - 1 / ((p : ℝ) ^ M * ((p : ℝ) - 1)) +
              1 / (p : ℝ) ^ (M + 1) =
              1 / ((p : ℝ) * ((p : ℝ) - 1)) - 1 / ((p : ℝ) ^ (M + 1) * ((p : ℝ) - 1)) := by
            rw [pow_succ]; field_simp [hp0.ne', (sub_pos.mpr hp1).ne']; ring
          linarith
      have htail : 0 ≤ 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1)) := by positivity
      have hge := hgeom (p.log N) (Nat.log_pos hp_p.one_lt (Nat.le_of_mem_primesLE hp))
      calc ∑ k ∈ Finset.Ioc 1 (p.log N), Real.log (p : ℝ) / (p : ℝ) ^ k
          = Real.log (p : ℝ) * ∑ k ∈ Finset.Ioc 1 (p.log N), 1 / (p : ℝ) ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_one_div _ _).symm
        _ ≤ Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.log_nonneg hp1.le)
        _ = g p := mul_one_div _ _
    let S₃ := (Nat.primesLE N).filter (fun p : ℕ ↦ (3 : ℝ) < (p : ℝ))
    have hsub : Nat.primesLE N ⊆ insert 2 (insert 3 S₃) := fun p hp ↦ by
      have := Nat.two_le_of_mem_primesLE hp
      by_cases h2 : p = 2 <;> [simp [h2]; by_cases h3 : p = 3 <;>
        [simp [h3]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hp, by exact_mod_cast (by omega : 3 < p)⟩))]]
    have hg_nn : ∀ n ∈ insert 2 (insert 3 S₃), 0 ≤ g n := fun n hn ↦ by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
        rcases Finset.mem_insert.mp hn with rfl | hn; · norm_num
        rcases Finset.mem_insert.mp hn with rfl | hn; · norm_num
        exact_mod_cast Nat.two_le_of_mem_primesLE (Finset.mem_filter.mp hn).1
      exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
    have hg2 : g 2 ≤ 1 / 2 := by simp only [g]; push_cast; linarith [log_two_lt_one_elem]
    have hg3 : g 3 ≤ 1 / 4 := by
      simp only [g]; push_cast
      linarith [Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 4), log_four_lt_three_halves]
    have h_sq := TauCeti.sum_primesLE_log_div_sq_le (a := 3) (b := (N : ℝ)) (by norm_num)
    rw [Nat.floor_natCast] at h_sq
    have hS₃ : ∑ p ∈ S₃, g p ≤ 5 / 4 := by
      have h_le : ∑ p ∈ S₃, g p ≤ (5 / 4 : ℝ) * ∑ p ∈ S₃, Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
        have hp3 : 3 < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
        have hne4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp_p) (by decide)
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 5 ≤ p)
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
        dsimp only [g]
        calc Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
            ≤ Real.log (p : ℝ) / ((p : ℝ) * ((4 / 5 : ℝ) * (p : ℝ))) := by gcongr; linarith
          _ = (5 / 4 : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by ring
      linarith [mul_le_mul_of_nonneg_left h_sq (by norm_num : (0 : ℝ) ≤ 5 / 4),
        log_four_lt_three_halves]
    calc ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Ioc 1 (p.log N), Real.log (p : ℝ) / (p : ℝ) ^ k
        ≤ ∑ p ∈ Nat.primesLE N, g p := Finset.sum_le_sum h_bd
      _ ≤ ∑ n ∈ insert 2 (insert 3 S₃), g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ hg_nn n hn
      _ = g 2 + (g 3 + ∑ n ∈ S₃, g n) := by
          rw [Finset.sum_insert (by simp [S₃]), Finset.sum_insert (by simp [S₃])]
      _ ≤ 2 := by linarith

private lemma sum_Icc_two_mul_log_eq_sub_integral (c : ℕ → ℝ) (hc0 : c 0 = 0) (hc1 : c 1 = 0)
    {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, c n * Real.log (n : ℝ) =
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, c n) * Real.log x -
        ∫ t in (2 : ℝ)..x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, c n) / t := by
  have hint : IntegrableOn (deriv Real.log) (Set.Icc (2 : ℝ) x) :=
    (continuousOn_id.inv₀ fun t ht ↦ by change t ≠ 0; linarith [ht.1]).integrableOn_Icc.congr_fun
      (fun t ht ↦ ((Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).deriv).symm)
      measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x
    (fun t ht ↦ Real.differentiableAt_log (by linarith [ht.1])) hint
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, Real.log (k : ℝ) * c k =
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, c n * Real.log (n : ℝ) := by
    rw [sum_Icc_zero_eq_Icc_two _ (by simp [hc0]) (by simp [hc1])]
    exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  have hint_eq : ∫ t in Set.Ioc (2 : ℝ) x, deriv Real.log t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      ∫ t in (2 : ℝ)..x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, c n) / t := by
    rw [intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [(Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).deriv,
      sum_Icc_zero_eq_Icc_two c hc0 hc1, div_eq_inv_mul]
  rw [hlhs, sum_Icc_zero_eq_Icc_two c hc0 hc1, hint_eq, mul_comm (Real.log x)] at habel
  exact habel

/-! ### Section 1: Tatuzawa–Iseki Möbius Inversion Identity -/

private lemma sum_divisors_moebius_real (k : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) = if k = 1 then 1 else 0 := by
  have hmul : ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k = if k = 1 then 1 else 0 := by
    rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]; simp [ArithmeticFunction.one_apply]
  rw [ArithmeticFunction.mul_apply] at hmul
  simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply] at hmul
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun d e ↦ (ArithmeticFunction.moebius d : ℝ) * ((ArithmeticFunction.zeta e : ℕ) : ℝ))]
    at hmul
  refine (Finset.sum_congr rfl fun d hd ↦ ?_).trans hmul
  have hkd : 0 < k / d :=
    Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  simp [ArithmeticFunction.zeta_apply_ne hkd.ne']

private lemma sum_divisors_moebius_mul_log_div {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (x / (d : ℝ)) =
      (if k = 1 then Real.log x else 0) + ArithmeticFunction.vonMangoldt k := by
  have hterm : ∀ d ∈ k.divisors,
      (ArithmeticFunction.moebius d : ℝ) * Real.log (x / (d : ℝ)) =
        (ArithmeticFunction.moebius d : ℝ) * Real.log x -
          (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) := fun d hd ↦ by
    rw [Real.log_div hx.ne' (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)).ne']; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_divisors_moebius_real k hk]
  have hlog_sum :
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) =
        -ArithmeticFunction.vonMangoldt k := by
    simpa [ArithmeticFunction.log_apply] using (ArithmeticFunction.sum_moebius_mul_log_eq (n := k))
  rw [hlog_sum]; split_ifs <;> ring

/-- Exact Möbius–logarithmic divisor identity for the von Mangoldt function:
for every `k ≥ 1`, `Λ k = ∑ d ∈ k.divisors, (μ d : ℝ) * Real.log (k / d)`. -/
theorem vonMangoldt_eq_sum_divisors_moebius_log {k : ℕ} (hk : 1 ≤ k) :
    ArithmeticFunction.vonMangoldt k =
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((k : ℝ) / (d : ℝ)) := by
  rw [sum_divisors_moebius_mul_log_div (Nat.cast_pos.mpr hk) hk]
  split_ifs with hk1 <;> simp [hk1]

/-- **Tatuzawa–Iseki Möbius–logarithmic inversion identity** on `Finset.Icc 1 ⌊x⌋₊`. -/
theorem tatuzawaIseki_mobiusLogIdentity_inversion (F G : ℝ → ℝ)
    (hG : ∀ y : ℝ, 1 ≤ y → G y = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, F (y / n))
    {x : ℝ} (hx : 1 ≤ x) :
    F x * Real.log x +
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * F (x / n) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n) * G (x / n) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  set N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have h_expand :
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n) * G (x / n) =
        ∑ p ∈ (Finset.Icc 1 N).sigma (fun n ↦ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊),
          (ArithmeticFunction.moebius p.1 : ℝ) * Real.log (x / p.1) * F (x / (p.1 * p.2 : ℕ)) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hn_le : (n : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx_pos.le)
    rw [hG (x / n) ((one_le_div hn_pos).mpr hn_le), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.cast_mul, div_div]
  have h_regroup :
      ∑ q ∈ (Finset.Icc 1 N).sigma (fun k ↦ k.divisors),
          (ArithmeticFunction.moebius q.2 : ℝ) * Real.log (x / q.2) * F (x / (q.1 : ℕ)) =
        ∑ p ∈ (Finset.Icc 1 N).sigma (fun n ↦ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊),
          (ArithmeticFunction.moebius p.1 : ℝ) * Real.log (x / p.1) * F (x / (p.1 * p.2 : ℕ)) := by
    refine Finset.sum_nbij' (fun q ↦ ⟨q.2, q.1 / q.2⟩) (fun p ↦ ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
      rcases hq with ⟨⟨hk1, hkN⟩, ⟨hdvd, _⟩⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hk1
      have hmul_le : ((k / d : ℕ) : ℝ) ≤ x / (d : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hd_pos), ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
        exact (Nat.cast_le.mpr hkN).trans (Nat.floor_le hx_pos.le)
      exact ⟨⟨hd_pos, (Nat.le_of_dvd hk1 hdvd).trans hkN⟩,
        ⟨Nat.div_pos (Nat.le_of_dvd hk1 hdvd) hd_pos, Nat.le_floor hmul_le⟩⟩
    · rintro ⟨n, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hn1, _⟩, ⟨hm1, hm_fl⟩⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hm_le : (m : ℝ) ≤ x / (n : ℝ) :=
        (Nat.cast_le.mpr hm_fl).trans (Nat.floor_le (div_nonneg hx_pos.le hn_pos.le))
      have hnm_le : ((n * m : ℕ) : ℝ) ≤ x := by
        push_cast; rw [le_div_iff₀ hn_pos] at hm_le; linarith
      exact ⟨⟨Nat.mul_pos hn1 hm1, Nat.le_floor hnm_le⟩,
        ⟨dvd_mul_right n m, (Nat.mul_pos hn1 hm1).ne'⟩⟩
    · rintro ⟨k, d⟩ hq; simp only [Finset.mem_sigma, Nat.mem_divisors] at hq
      exact Sigma.ext (Nat.mul_div_cancel' hq.2.1) (heq_of_eq rfl)
    · rintro ⟨n, m⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m hp.1.1))
    · rintro ⟨k, d⟩ hq; simp only [Finset.mem_sigma, Nat.mem_divisors] at hq
      rw [Nat.mul_div_cancel' hq.2.1]
  rw [h_expand, ← h_regroup, Finset.sum_sigma]
  have h_inner :
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors,
          (ArithmeticFunction.moebius d : ℝ) * Real.log (x / d) * F (x / k) =
        ∑ k ∈ Finset.Icc 1 N, ((if k = 1 then Real.log x else 0) * F (x / k) +
          ArithmeticFunction.vonMangoldt k * F (x / k)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [← Finset.sum_mul, sum_divisors_moebius_mul_log_div hx_pos (Finset.mem_Icc.mp hk).1,
        add_mul]
  rw [h_inner, Finset.sum_add_distrib]
  have h_first :
      ∑ k ∈ Finset.Icc 1 N, (if k = 1 then Real.log x else 0) * F (x / k) = F x * Real.log x := by
    rw [Finset.sum_eq_single 1]
    · simp [mul_comm]
    · intro k _ hk1; simp [hk1]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) hnot
  rw [h_first]

/-- **Tatuzawa–Iseki Möbius–logarithmic inversion identity** on `Finset.Ioc 0 ⌊x⌋₊`. -/
theorem tatuzawaIseki_mobiusLogIdentity_Ioc (F G : ℝ → ℝ)
    (hG : ∀ y : ℝ, 1 ≤ y → G y = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, F (y / n))
    {x : ℝ} (hx : 1 ≤ x) :
    F x * Real.log x +
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * F (x / n) =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n) * G (x / n) := by
  simpa only [Icc_one_eq_Ioc_zero] using
    tatuzawaIseki_mobiusLogIdentity_inversion F G
      (fun y hy ↦ by rw [Icc_one_eq_Ioc_zero, hG y hy]) hx

/-- Specialization of the Tatuzawa–Iseki identity to `F(y) = 1_{y ≥ 1}`, giving
`log x + ψ x = ∑_{n ≤ x} μ(n) log(x/n) ⌊x/n⌋` for every `x ≥ 1`. -/
theorem tatuzawaIseki_mobiusLogIdentity_const_example {x : ℝ} (hx : 1 ≤ x) :
    Real.log x + Chebyshev.psi x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n) * (⌊x / n⌋₊ : ℝ) := by
  let F : ℝ → ℝ := fun y ↦ if 1 ≤ y then 1 else 0
  have hF : ∀ {y : ℝ}, 1 ≤ y → ∀ n ∈ Finset.Icc 1 ⌊y⌋₊, F (y / n) = 1 := fun {y} hy n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hn_le : (n : ℝ) ≤ y :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
    simp [F, (one_le_div hn_pos).mpr hn_le]
  have hid := tatuzawaIseki_mobiusLogIdentity_inversion F (fun y ↦ (⌊y⌋₊ : ℝ)) (fun y hy ↦ by
    rw [Finset.sum_congr rfl (hF hy), Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one]) hx
  have h_psi :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * F (x / n) = Chebyshev.psi x := by
    rw [← sum_Icc_one_vonMangoldt x]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hF hx n hn, mul_one]
  rwa [show F x * Real.log x = Real.log x by simp [F, hx], h_psi] at hid

/-! ### Section 2: Selberg's Fundamental Symmetry Formula via Tatuzawa–Iseki -/

private lemma floor_div_natCast_eq_floor_div {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    ⌊y / (n : ℝ)⌋₊ = ⌊y⌋₊ / n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine le_antisymm ((Nat.le_div_iff_mul_le hn).mpr (Nat.le_floor ?_)) (Nat.le_floor ?_)
  · push_cast; exact (le_div_iff₀ hn_pos).mp (Nat.floor_le (div_nonneg hy hn_pos.le))
  · rw [le_div_iff₀ hn_pos]
    exact (show ((⌊y⌋₊ / n : ℕ) : ℝ) * (n : ℝ) ≤ (⌊y⌋₊ : ℝ) by
      exact_mod_cast Nat.div_mul_le_self ⌊y⌋₊ n).trans (Nat.floor_le hy)

private lemma selberg_F_sum_bound {y : ℝ} (hy : 1 ≤ y) :
    let F : ℝ → ℝ := fun z ↦
      Chebyshev.psi z - (⌊z⌋₊ : ℝ) + 2 * Real.eulerMascheroniConstant * (if 1 ≤ z then 1 else 0)
    |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, F (y / (n : ℝ))| ≤ 10 * Real.sqrt y := by
  intro F
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hpsi_fac :
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Chebyshev.psi (y / (n : ℝ)) = Real.log ((⌊y⌋₊ ! : ℕ) : ℝ) := by
    rw [PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.log_factorial_eq_sum_chebyshevPsi ⌊y⌋₊]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Chebyshev.psi_eq_psi_coe_floor (y / (n : ℝ)),
      Chebyshev.psi_eq_psi_coe_floor ((⌊y⌋₊ : ℝ) / n),
      floor_div_natCast_eq_floor_div hy0 (Finset.mem_Icc.mp hn).1,
      ArithmeticFunction.natFloor_natCast_div]
  have hsigma : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (⌊y / (n : ℝ)⌋₊ : ℝ) =
      ((ArithmeticFunction.summatory (ArithmeticFunction.sigma 0) y : ℕ) : ℝ) := by
    rw [← ArithmeticFunction.summatory_natCoe, ArithmeticFunction.sigma_zero_eq_zeta_mul_zeta,
      ArithmeticFunction.natCoe_mul, ArithmeticFunction.summatory_mul_eq_sum_mul_summatory]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn_ne, Nat.cast_one,
      one_mul, ArithmeticFunction.summatory_coe_zeta]
  have hind : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (2 * Real.eulerMascheroniConstant *
        (if 1 ≤ y / (n : ℝ) then (1 : ℝ) else 0)) =
      2 * Real.eulerMascheroniConstant * (⌊y⌋₊ : ℝ) := by
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
        2 * Real.eulerMascheroniConstant * (if 1 ≤ y / (n : ℝ) then (1 : ℝ) else 0) =
          2 * Real.eulerMascheroniConstant := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      have hn_le : (n : ℝ) ≤ y :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hy0)
      simp [(one_le_div hn_pos).mpr hn_le]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_comm]
  have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, F (y / (n : ℝ)) =
      (Real.log ((⌊y⌋₊ ! : ℕ) : ℝ) - (y * Real.log y - y)) -
        (((ArithmeticFunction.summatory (ArithmeticFunction.sigma 0) y : ℕ) : ℝ) -
          (y * Real.log y + (2 * Real.eulerMascheroniConstant - 1) * y)) +
        2 * Real.eulerMascheroniConstant * ((⌊y⌋₊ : ℝ) - y) := by
    simp only [F, Finset.sum_add_distrib, Finset.sum_sub_distrib, hpsi_fac, hsigma, hind]; ring
  have h1 : |Real.log ((⌊y⌋₊ ! : ℕ) : ℝ) - (y * Real.log y - y)| ≤ 2 * Real.sqrt y := by
    rw [← Real.sum_log_eq_log_factorial]
    have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < y))
    have hlog : Real.log y = 2 * Real.log (Real.sqrt y) := by rw [Real.log_sqrt hy0]; ring
    exact abs_le.mpr ⟨by linarith [Real.le_sum_log hy], by linarith [Real.sum_log_le hy]⟩
  have h2 := ArithmeticFunction.abs_summatory_sigma_zero_sub_le hy
  have hgam := eulerMascheroni_nonneg_lt_one
  have hfl : |(⌊y⌋₊ : ℝ) - y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one y], by linarith [Nat.floor_le hy0]⟩
  have h3 : |2 * Real.eulerMascheroniConstant * ((⌊y⌋₊ : ℝ) - y)| ≤ 2 * Real.sqrt y := by
    rw [abs_mul, abs_of_nonneg (by linarith)]; nlinarith [Real.one_le_sqrt.mpr hy]
  rw [hsum_eq]
  linarith [abs_add_le
    ((Real.log ((⌊y⌋₊ ! : ℕ) : ℝ) - (y * Real.log y - y)) -
      (((ArithmeticFunction.summatory (ArithmeticFunction.sigma 0) y : ℕ) : ℝ) -
        (y * Real.log y + (2 * Real.eulerMascheroniConstant - 1) * y)))
    (2 * Real.eulerMascheroniConstant * ((⌊y⌋₊ : ℝ) - y)),
    abs_sub (Real.log ((⌊y⌋₊ ! : ℕ) : ℝ) - (y * Real.log y - y))
      (((ArithmeticFunction.summatory (ArithmeticFunction.sigma 0) y : ℕ) : ℝ) -
        (y * Real.log y + (2 * Real.eulerMascheroniConstant - 1) * y))]

private lemma sum_Icc_rpow_neg_three_quarters_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      set u : ℝ := ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
      set v : ℝ := (m : ℝ) ^ (1 / 4 : ℝ)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hvu : v ≤ u :=
        Real.rpow_le_rpow hm_pos.le (by exact_mod_cast Nat.le_succ m) (by norm_num)
      have hu4 : u ^ 4 = ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hm1_pos.le]; norm_num
      have hv4 : v ^ 4 = (m : ℝ) := by
        rw [← Real.rpow_natCast v 4, ← Real.rpow_mul hm_pos.le]; norm_num
      have h4 : u ^ 4 - v ^ 4 = 1 := by rw [hu4, hv4, Nat.cast_add, Nat.cast_one]; ring
      have hfac : (u - v) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) = 1 := by
        linear_combination h4
      have hv_nn : 0 ≤ v := Real.rpow_nonneg hm_pos.le _
      have hpoly : u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3 ≤ 4 * u ^ 3 := by
        nlinarith [pow_le_pow_left₀ hv_nn hvu 2, pow_le_pow_left₀ hv_nn hvu 3]
      have hu3 : u ^ 3 = ((m + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hm1_pos.le]; norm_num
      have hstep : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * (u - v) := by
        rw [Real.rpow_neg hm1_pos.le, ← hu3, inv_eq_one_div,
          div_le_iff₀ (pow_pos (Real.rpow_pos_of_pos hm1_pos _) 3)]
        nlinarith [mul_le_mul_of_nonneg_left hpoly (sub_nonneg.mpr hvu)]
      linarith

/-- **Selberg's fundamental symmetry formula (explicit form)**:
`∃ C > 0, ∀ x ≥ 1, |ψ x * log x + ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * ψ (x / n) - 2 x log x| ≤ C * x`. -/
theorem selbergAsymptoticFormula_vonMangoldtLog_exact :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 1 ≤ x →
      |Chebyshev.psi x * Real.log x +
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Chebyshev.psi (x / n) -
          2 * x * Real.log x| ≤ C * x := by
  refine ⟨178, by norm_num, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  let F : ℝ → ℝ := fun y ↦
    Chebyshev.psi y - (⌊y⌋₊ : ℝ) + 2 * Real.eulerMascheroniConstant * (if 1 ≤ y then 1 else 0)
  let G : ℝ → ℝ := fun y ↦ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, F (y / (n : ℝ))
  have hid := tatuzawaIseki_mobiusLogIdentity_inversion F G (fun _ _ ↦ rfl) hx
  have hgam := eulerMascheroni_nonneg_lt_one
  have hvon_err :
      |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) - Real.log x| ≤ 6 := by
    rw [Icc_one_eq_Ioc_zero]
    exact (Chebyshev.abs_sum_vonMangoldt_div_sub_log_le hx).trans
      (by linarith [log_four_lt_three_halves])
  have hLHS_err : |(F x * Real.log x +
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * F (x / n)) -
      (Chebyshev.psi x * Real.log x +
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Chebyshev.psi (x / n) -
        2 * x * Real.log x)| ≤ 18 * x := by
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * F (x / n) =
        ArithmeticFunction.vonMangoldt n * Chebyshev.psi (x / n) -
          x * (ArithmeticFunction.vonMangoldt n / (n : ℝ)) +
          2 * Real.eulerMascheroniConstant * ArithmeticFunction.vonMangoldt n +
          ArithmeticFunction.vonMangoldt n * (x / (n : ℝ) - (⌊x / (n : ℝ)⌋₊ : ℝ)) := fun n hn ↦ by
      have hdiv : 1 ≤ x / (n : ℝ) := (one_le_div (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)).mpr
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx_pos.le))
      simp only [F, hdiv, ↓reduceIte, mul_one]; ring
    let A₁ := (2 * Real.eulerMascheroniConstant + (x - (⌊x⌋₊ : ℝ))) * Real.log x
    let A₂ := x * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) - Real.log x)
    let A₃ := 2 * Real.eulerMascheroniConstant * Chebyshev.psi x
    let A₄ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt n * (x / (n : ℝ) - (⌊x / (n : ℝ)⌋₊ : ℝ))
    have halg : (F x * Real.log x +
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * F (x / n)) -
        (Chebyshev.psi x * Real.log x +
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Chebyshev.psi (x / n) -
          2 * x * Real.log x) = A₁ - A₂ + A₃ + A₄ := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_Icc_one_vonMangoldt]
      simp only [F, hx, ↓reduceIte, mul_one, A₁, A₂, A₃, A₄]; ring
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hlogx_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
    have hfl_nn : 0 ≤ x - (⌊x⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hx_pos.le)
    have hfl_le : x - (⌊x⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one x]
    have hpsi3 := psi_le_three_mul hx
    have h_t1 : |A₁| ≤ 3 * x := by
      dsimp only [A₁]; rw [abs_of_nonneg (mul_nonneg (by linarith) hlogx_nn)]; nlinarith
    have h_t2 : |A₂| ≤ 6 * x := by
      dsimp only [A₂]; rw [abs_mul, abs_of_pos hx_pos]
      exact (mul_le_mul_of_nonneg_left hvon_err hx_pos.le).trans_eq (mul_comm x 6)
    have h_t3 : |A₃| ≤ 6 * x := by
      dsimp only [A₃]; rw [abs_of_nonneg (mul_nonneg (by linarith) (Chebyshev.psi_nonneg x))]
      nlinarith
    have h_t4 : |A₄| ≤ 3 * x := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun n _ ↦
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (sub_nonneg.mpr (Nat.floor_le (div_nonneg hx_pos.le (Nat.cast_nonneg n)))))]
      have hle : A₄ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum fun n _ ↦ by
          nlinarith [Nat.lt_floor_add_one (x / (n : ℝ)),
            ArithmeticFunction.vonMangoldt_nonneg (n := n)]
      linarith [sum_Icc_one_vonMangoldt x]
    rw [halg]; linarith [abs_add_le (A₁ - A₂ + A₃) A₄, abs_add_le (A₁ - A₂) A₃, abs_sub A₁ A₂]
  have hRHS_bd : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n) * G (x / n)| ≤ 160 * x :=
    calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n) * G (x / n)|
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            |(ArithmeticFunction.moebius n : ℝ) * Real.log (x / n) * G (x / n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 40 * (x / (n : ℝ)) ^ (3 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hyn : 1 ≤ x / (n : ℝ) :=
            (one_le_div (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)).mpr
              ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx_pos.le))
          have hy0 : 0 < x / (n : ℝ) := zero_lt_one.trans_le hyn
          have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
          have hlog_rpow : Real.log (x / (n : ℝ)) ≤ 4 * (x / (n : ℝ)) ^ (1 / 4 : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 (1 / 4 : ℝ))
            rw [Real.log_rpow hy0] at h1; linarith
          have hmul_rpow : Real.log (x / (n : ℝ)) * Real.sqrt (x / (n : ℝ)) ≤
              4 * (x / (n : ℝ)) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            calc Real.log (x / (n : ℝ)) * (x / (n : ℝ)) ^ (1 / 2 : ℝ)
                ≤ (4 * (x / (n : ℝ)) ^ (1 / 4 : ℝ)) * (x / (n : ℝ)) ^ (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_right hlog_rpow (Real.rpow_nonneg hy0.le _)
              _ = 4 * (x / (n : ℝ)) ^ (3 / 4 : ℝ) := by
                  rw [mul_assoc, ← Real.rpow_add hy0]; norm_num
          have hlog_nn : 0 ≤ Real.log (x / (n : ℝ)) := Real.log_nonneg hyn
          rw [abs_mul, abs_mul, abs_of_nonneg hlog_nn]
          have h2 := mul_le_mul (by nlinarith : |(ArithmeticFunction.moebius n : ℝ)| *
              Real.log (x / (n : ℝ)) ≤ Real.log (x / (n : ℝ)))
            (selberg_F_sum_bound hyn) (abs_nonneg _) hlog_nn
          linarith [hmul_rpow]
      _ = 40 * x ^ (3 / 4 : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
          rw [Real.div_rpow hx_pos.le hn_pos.le, Real.rpow_neg hn_pos.le]; ring
      _ ≤ 40 * x ^ (3 / 4 : ℝ) * (4 * (⌊x⌋₊ : ℝ) ^ (1 / 4 : ℝ)) := by
          gcongr; exact sum_Icc_rpow_neg_three_quarters_le ⌊x⌋₊
      _ ≤ 160 * x := by
          have hxx : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
            rw [← Real.rpow_add hx_pos]; norm_num
          calc 40 * x ^ (3 / 4 : ℝ) * (4 * (⌊x⌋₊ : ℝ) ^ (1 / 4 : ℝ))
              ≤ 40 * x ^ (3 / 4 : ℝ) * (4 * x ^ (1 / 4 : ℝ)) := by
                gcongr; exact Nat.floor_le hx_pos.le
            _ = 160 * x := by linear_combination 160 * hxx
  rw [hid] at hLHS_err
  have htri := abs_sub
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n) * G (x / n))
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n) * G (x / n)) -
      (Chebyshev.psi x * Real.log x +
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Chebyshev.psi (x / n) -
        2 * x * Real.log x))
  rw [sub_sub_cancel] at htri; linarith

/-- **Selberg's fundamental symmetry formula (`=O[atTop] id` form)**:
`ψ x * log x + ∑_{n ≤ x} Λ n * ψ (x / n) - 2 x log x = O(x)`. -/
theorem selbergAsymptoticFormula_vonMangoldtLog_isBigO :
    (fun x : ℝ ↦ Chebyshev.psi x * Real.log x +
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Chebyshev.psi (x / n) -
        2 * x * Real.log x) =O[Filter.atTop] id := by
  obtain ⟨C, _, hC⟩ := selbergAsymptoticFormula_vonMangoldtLog_exact
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (zero_le_one.trans hx)]; exact hC x hx

/-- Equivalence between the Tatuzawa–Iseki Selberg symmetry formula and
`ArithmeticFunction.sum_Ioc_selbergLambdaTwo_sub_isBigO`. -/
theorem selbergAsymptoticFormula_vonMangoldtLog_iff_selbergLambdaTwo :
    ((fun x : ℝ ↦ Chebyshev.psi x * Real.log x +
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Chebyshev.psi (x / n) -
          2 * x * Real.log x) =O[Filter.atTop] id) ↔
      ((fun x : ℝ ↦
          (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.selbergLambdaTwo n) -
            2 * x * Real.log x) =O[Filter.atTop] (fun x : ℝ ↦ x)) := by
  have hconv : ∀ x : ℝ,
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Chebyshev.psi (x / n) =
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n := fun x ↦ by
    rw [← ArithmeticFunction.summatory_eq_sum_Ioc,
      ArithmeticFunction.summatory_mul_eq_sum_mul_summatory]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [ArithmeticFunction.summatory_apply, sum_Icc_one_vonMangoldt]
  have habel_diff :
      (fun x : ℝ ↦ Chebyshev.psi x * Real.log x -
          ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ))
        =O[Filter.atTop] id := by
    have hev :
        (fun x : ℝ ↦ Chebyshev.psi x * Real.log x -
            ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ)) =ᶠ[atTop]
          fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, Chebyshev.psi t / t := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have habel := sum_Icc_two_mul_log_eq_sub_integral
        (fun n ↦ ArithmeticFunction.vonMangoldt n) ArithmeticFunction.vonMangoldt.map_zero
        ArithmeticFunction.vonMangoldt_apply_one hx
      have hsum_psi : ∀ t : ℝ, ∑ n ∈ Finset.Icc 2 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n =
          Chebyshev.psi t := fun t ↦ by
        rw [← sum_Icc_zero_eq_Icc_two _ ArithmeticFunction.vonMangoldt.map_zero
          ArithmeticFunction.vonMangoldt_apply_one, ← Chebyshev.psi_eq_sum_Icc]
      have hsum_log : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) =
          ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) := by
        rw [← Icc_one_eq_Ioc_zero, ← sum_Icc_zero_eq_Icc_two _ (by simp) (by simp),
          show Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ArithmeticFunction.vonMangoldt.map_zero, zero_mul, zero_add]
      rw [← hsum_log, hsum_psi x, show (∫ t in (2 : ℝ)..x,
          (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) / t) =
          ∫ t in (2 : ℝ)..x, Chebyshev.psi t / t from
        intervalIntegral.integral_congr fun t _ ↦ by rw [hsum_psi t]] at habel; linarith
    refine Asymptotics.IsBigO.congr' (Asymptotics.IsBigO.of_bound (Real.log 4 + 4) ?_)
      hev.symm EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have h_int_psi : IntegrableOn (fun t : ℝ ↦ Chebyshev.psi t / t) (Set.Ioc (2 : ℝ) x) :=
      ((integrableOn_mul_sum_Icc (m := 0) (c := fun k ↦ ArithmeticFunction.vonMangoldt k)
        zero_le_two (continuousOn_id.inv₀ fun t ht ↦ by change t ≠ 0; linarith [ht.1] :
          ContinuousOn (fun t : ℝ ↦ t⁻¹) _).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self).congr_fun
        (fun t _ ↦ by
          dsimp only; rw [Pi.inv_apply, id_eq, ← Chebyshev.psi_eq_sum_Icc, inv_mul_eq_div])
        measurableSet_Ioc
    have h_nn : 0 ≤ ∫ t in (2 : ℝ)..x, Chebyshev.psi t / t :=
      intervalIntegral.integral_nonneg hx fun t ht ↦
        div_nonneg (Chebyshev.psi_nonneg t) (by linarith [ht.1])
    have h_le : ∫ t in (2 : ℝ)..x, Chebyshev.psi t / t ≤ ∫ _t in (2 : ℝ)..x, (Real.log 4 + 4) := by
      refine intervalIntegral.integral_mono_on hx
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr h_int_psi)
        intervalIntegrable_const fun t ht ↦ ?_
      rw [div_le_iff₀ (by linarith [ht.1])]
      exact Chebyshev.psi_le_const_mul_self (by linarith [ht.1])
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_le
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg h_nn, abs_of_nonneg (by linarith : 0 ≤ x)]
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hdiff :
      (fun x : ℝ ↦
          (Chebyshev.psi x * Real.log x +
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Chebyshev.psi (x / n) -
            2 * x * Real.log x) -
          ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.selbergLambdaTwo n) -
            2 * x * Real.log x)) =O[Filter.atTop] id := by
    refine habel_diff.congr_left fun x ↦ ?_
    have hsel : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.selbergLambdaTwo n =
          (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
              (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n) +
            ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦
        ArithmeticFunction.selbergLambdaTwo_eq_vonMangoldt_mul_add n
    rw [hsel, hconv]; ring
  exact ⟨fun h1 ↦ ((h1.sub hdiff).congr_left fun x ↦ by ring).congr_right fun _ ↦ rfl,
    fun h2 ↦ ((h2.congr_right fun _ ↦ rfl).add hdiff).congr_left fun x ↦ by ring⟩

private lemma sum_Icc_vonMangoldt_div_sqrt_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) ≤
      2 * (Real.log 4 + 4) * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  let f : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ))
  have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) x,
      HasDerivAt f (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by linarith [ht.1]))).congr_deriv
      (by rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num])
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) x) :=
    (ContinuousOn.integrableOn_Icc (continuousOn_const.mul
      (ContinuousOn.rpow continuousOn_id continuousOn_const fun t ht ↦
        Or.inl (by change t ≠ 0; linarith [ht.1])))).congr_fun
      (fun t ht ↦ ((hf_deriv t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ (c := fun n ↦ ArithmeticFunction.vonMangoldt n)
    ArithmeticFunction.vonMangoldt.map_zero ArithmeticFunction.vonMangoldt_apply_one x
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) =
      ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f (k : ℝ) * ArithmeticFunction.vonMangoldt k := by
    rw [Icc_one_eq_Ioc_zero, show Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Ioc 0 ⌊x⌋₊) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ArithmeticFunction.vonMangoldt.map_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv,
      ← Real.rpow_neg (Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1).le, mul_comm]
  rw [hlhs, habel, ← Chebyshev.psi_eq_sum_Icc]
  have hfx : f x * Chebyshev.psi x ≤ (Real.log 4 + 4) * Real.sqrt x := calc
    f x * Chebyshev.psi x ≤ x ^ (-(1 / 2 : ℝ)) * ((Real.log 4 + 4) * x) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hx_pos.le)
        (Real.rpow_nonneg hx_pos.le _)
    _ = (Real.log 4 + 4) * (x ^ (1 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by simp; ring
    _ = (Real.log 4 + 4) * Real.sqrt x := by
      rw [← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]; norm_num
  have hint_le : -∫ t in Set.Ioc (2 : ℝ) x,
        deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt k ≤
      (Real.log 4 + 4) * Real.sqrt x := by
    rw [← integral_neg]
    calc ∫ t in Set.Ioc (2 : ℝ) x,
            -(deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt k)
        ≤ ∫ t in Set.Ioc (2 : ℝ) x, ((Real.log 4 + 4) / 2) * t ^ (-(1 / 2 : ℝ)) := by
          refine setIntegral_mono_on
            ((integrableOn_mul_sum_Icc (m := 0) (c := fun k ↦ ArithmeticFunction.vonMangoldt k)
              zero_le_two hf_int).mono_set Set.Ioc_subset_Icc_self).neg
            ((ContinuousOn.integrableOn_Icc (continuousOn_const.mul
              (ContinuousOn.rpow continuousOn_id continuousOn_const fun t ht ↦
                Or.inl (by change t ≠ 0; linarith [ht.1]))) :
              IntegrableOn _ (Set.Icc 2 x) volume).mono_set Set.Ioc_subset_Icc_self)
            measurableSet_Ioc fun t ht ↦ ?_
          have ht_pos : 0 < t := by linarith [ht.1]
          rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, ← Chebyshev.psi_eq_sum_Icc]
          have hpsi_t := Chebyshev.psi_le_const_mul_self ht_pos.le
          have ht_nn : 0 ≤ (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by positivity
          calc -(-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * Chebyshev.psi t)
              ≤ (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * ((Real.log 4 + 4) * t) := by nlinarith
            _ = ((Real.log 4 + 4) / 2) * (t ^ (1 : ℝ) * t ^ (-(3 / 2 : ℝ))) := by simp; ring
            _ = ((Real.log 4 + 4) / 2) * t ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_add ht_pos]; norm_num
      _ = ((Real.log 4 + 4) / 2) * ∫ t in (2 : ℝ)..x, t ^ (-(1 / 2 : ℝ)) := by
          rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul]
      _ ≤ (Real.log 4 + 4) * Real.sqrt x := by
          rw [integral_rpow (Or.inl (by norm_num)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
            ← Real.sqrt_eq_rpow]
          have h2_nn : 0 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
          have hlog4_nn : 0 ≤ Real.log 4 + 4 := by
            linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
          nlinarith
  linarith

/-- **Selberg's fundamental symmetry formula (Chebyshev `θ` form)**:
`θ x * log x + ∑_{p ≤ x} log p * θ (x / p) - 2 x log x = O(x)`. -/
theorem selbergAsymptoticFormula_chebyshevTheta_isBigO :
    (fun x : ℝ ↦ Chebyshev.theta x * Real.log x +
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) * Chebyshev.theta (x / p) -
        2 * x * Real.log x) =O[Filter.atTop] id := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hK_nn : 0 ≤ K := by
    have := hK 1; rw [Real.sqrt_one, mul_one] at this
    linarith [sub_nonneg.mpr (Chebyshev.theta_le_psi 1)]
  have h_diff1 :
      (fun x : ℝ ↦ (Chebyshev.psi x - Chebyshev.theta x) * Real.log x) =O[Filter.atTop] id := by
    refine Asymptotics.IsBigO.of_bound (2 * K) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x))
      rw [Real.log_sqrt hx0] at h1; linarith
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hx0, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)), abs_of_nonneg (Real.log_nonneg hx)]
    calc (Chebyshev.psi x - Chebyshev.theta x) * Real.log x
        ≤ (K * Real.sqrt x) * (2 * Real.sqrt x) := mul_le_mul (hK x) hlog_le (Real.log_nonneg hx)
          (mul_nonneg hK_nn (Real.sqrt_nonneg x))
      _ = 2 * K * x := by linear_combination 2 * K * Real.mul_self_sqrt hx0
  have h_diff2 :
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * (Chebyshev.psi (x / n) - Chebyshev.theta (x / n)))
        =O[Filter.atTop] id := by
    refine Asymptotics.IsBigO.of_bound (2 * K * (Real.log 4 + 4)) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have h_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt n * (Chebyshev.psi (x / n) - Chebyshev.theta (x / n)) :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg h_nn, abs_of_nonneg hx0]
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ArithmeticFunction.vonMangoldt n * (Chebyshev.psi (x / n) - Chebyshev.theta (x / n))
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (K * Real.sqrt (x / n)) :=
          Finset.sum_le_sum fun n _ ↦
            mul_le_mul_of_nonneg_left (hK (x / n)) ArithmeticFunction.vonMangoldt_nonneg
      _ = K * Real.sqrt x *
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [Real.sqrt_div hx0]; ring
      _ ≤ K * Real.sqrt x * (2 * (Real.log 4 + 4) * Real.sqrt x) := by
          gcongr; exact sum_Icc_vonMangoldt_div_sqrt_le hx
      _ = 2 * K * (Real.log 4 + 4) * x := by
          linear_combination 2 * K * (Real.log 4 + 4) * Real.mul_self_sqrt hx0
  have h_diff3 :
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * Chebyshev.theta (x / n) -
            ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) * Chebyshev.theta (x / p))
        =O[Filter.atTop] id := by
    refine Asymptotics.IsBigO.of_bound (2 * Real.log 4) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt n * Chebyshev.theta (x / n) -
          ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) * Chebyshev.theta (x / p) =
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n * Chebyshev.theta (x / n) := by
      have h_part := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime
        (fun n ↦ ArithmeticFunction.vonMangoldt n * Chebyshev.theta (x / n))
      rw [← Nat.primesLE_eq_filter_Icc_one] at h_part
      have h_primes : ∑ p ∈ Nat.primesLE ⌊x⌋₊,
            ArithmeticFunction.vonMangoldt p * Chebyshev.theta (x / p) =
          ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) * Chebyshev.theta (x / p) :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
      linarith
    have h_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n * Chebyshev.theta (x / n) := Finset.sum_nonneg fun n _ ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Chebyshev.theta_nonneg _)
    simp only [hsplit, Real.norm_eq_abs, id_eq, abs_of_nonneg h_nn, abs_of_nonneg hx0]
    calc ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n * Chebyshev.theta (x / n)
        ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n * (Real.log 4 * (x / (n : ℝ))) :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
            (Chebyshev.theta_le_log4_mul_x (div_nonneg hx0 (Nat.cast_nonneg n)))
            ArithmeticFunction.vonMangoldt_nonneg
      _ = Real.log 4 * x * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ 2 * Real.log 4 * x := by
          nlinarith [sum_Icc_nonprime_vonMangoldt_div_le ⌊x⌋₊,
            mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) hx0]
  refine (selbergAsymptoticFormula_vonMangoldtLog_isBigO.sub
    (h_diff1.add (h_diff2.add h_diff3))).congr_left fun x ↦ ?_
  simp only [mul_sub, Finset.sum_sub_distrib]; ring

/-! ### Section 3: Exact Abel Partial-Summation Equivalence -/

private lemma sum_Icc_two_eq_div_log_add_integral (a : ℕ → ℝ) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n =
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * Real.log (n : ℝ)) / Real.log x +
        ∫ t in (2 : ℝ)..x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, a n * Real.log (n : ℝ)) /
          (t * Real.log t ^ 2) := by
  let c : ℕ → ℝ := fun n ↦ a n * Real.log (n : ℝ)
  have hc0 : c 0 = 0 := by simp [c, ha0]
  have hc1 : c 1 = 0 := by simp [c, ha1]
  have hderiv_eq : ∀ t ∈ Set.Icc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ (Real.log u)⁻¹) (-(t * Real.log t ^ 2)⁻¹) t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    refine ((Real.hasDerivAt_log ht_pos.ne').inv hlogt).congr_deriv ?_
    field_simp [ht_pos.ne', hlogt]
  have hint : IntegrableOn (deriv (fun u : ℝ ↦ (Real.log u)⁻¹)) (Set.Icc (2 : ℝ) x) :=
    ((continuousOn_id.mul ((Real.continuousOn_log.mono
      (fun t ht ↦ by change t ≠ 0; linarith [ht.1])).pow 2)).inv₀
      (fun t ht ↦ mul_ne_zero (by change t ≠ 0; linarith [ht.1])
        (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')) :
      ContinuousOn (fun t : ℝ ↦ (t * Real.log t ^ 2)⁻¹) _).neg.integrableOn_Icc.congr_fun
      (fun t ht ↦ ((hderiv_eq t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x
    (fun t ht ↦ (hderiv_eq t ht).differentiableAt) hint
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k =
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n := by
    rw [sum_Icc_zero_eq_Icc_two _ (by simp [hc0]) (by simp [hc1])]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    simp only [c]; field_simp [hlogn]
  have hint_eq :
      -∫ t in Set.Ioc (2 : ℝ) x,
          deriv (fun u : ℝ ↦ (Real.log u)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        ∫ t in (2 : ℝ)..x, (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, c n) / (t * Real.log t ^ 2) := by
    rw [← integral_neg, intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [(hderiv_eq t (Set.Ioc_subset_Icc_self ht)).deriv, sum_Icc_zero_eq_Icc_two c hc0 hc1,
      neg_mul, neg_neg, inv_mul_eq_div]
  rw [hlhs, sum_Icc_zero_eq_Icc_two c hc0 hc1, inv_mul_eq_div, sub_eq_add_neg, hint_eq] at habel
  exact habel

private lemma exists_pos_bound_ge_two {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 2 ≤ x → 0 < g x) (h : f =O[Filter.atTop] g) :
    ∃ M > 0, ∃ X₀ ≥ (2 : ℝ), ∀ t ≥ X₀, f t ≤ M * g t := by
  obtain ⟨M, hM, hev⟩ := h.exists_pos
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  refine ⟨M, hM, max 2 X, le_max_left _ _, fun t ht ↦ ?_⟩
  have hbd := hX t ((le_max_right 2 X).trans ht)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf t),
    abs_of_pos (hg t ((le_max_left 2 X).trans ht))] at hbd

/-- **General Abel partial-summation equivalence**: for any nonnegative sequence `a : ℕ → ℝ`
vanishing at `0` and `1`, `∑_{2 ≤ n ≤ x} a(n) ~ x / log x` if and only if
`∑_{2 ≤ n ≤ x} a(n) log n ~ x` as `x → ∞`, proved purely by Abel summation without PNT. -/
theorem abelSummation_primeCount_isEquiv_iff_theta (a : ℕ → ℝ) (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n) ~[Filter.atTop]
        (fun x : ℝ ↦ x / Real.log x) ↔
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * Real.log (n : ℝ)) ~[Filter.atTop] id := by
  let A : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n
  let B : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * Real.log (n : ℝ)
  have hA_nn : ∀ x : ℝ, 0 ≤ A x := fun x ↦ Finset.sum_nonneg fun n _ ↦ ha_nonneg n
  have hB_nn : ∀ x : ℝ, 0 ≤ B x := fun x ↦ Finset.sum_nonneg fun n hn ↦
    mul_nonneg (ha_nonneg n)
      (Real.log_nonneg (by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 1 ≤ n)))
  have hInt_mul : ∀ {c : ℕ → ℝ} {g : ℝ → ℝ} {a₀ b₀ : ℝ}, c 0 = 0 → c 1 = 0 →
      2 ≤ a₀ → a₀ ≤ b₀ → ContinuousOn (fun t ↦ (g t)⁻¹) (Set.Icc a₀ b₀) →
      IntervalIntegrable (fun t : ℝ ↦ (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, c n) / g t) volume a₀ b₀ :=
    fun {c g a₀ b₀} hc0 hc1 ha₀ hab hg ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr <|
      ((integrableOn_mul_sum_Icc (m := 0) (c := c) (by linarith) hg.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self).congr_fun
        (fun t _ ↦ by dsimp only; rw [sum_Icc_zero_eq_Icc_two c hc0 hc1, inv_mul_eq_div])
        measurableSet_Ioc
  have hA_int : ∀ {a₀ b₀ : ℝ}, 2 ≤ a₀ → a₀ ≤ b₀ →
      IntervalIntegrable (fun t : ℝ ↦ A t / t) volume a₀ b₀ := fun {a₀ b₀} ha₀ hab ↦
    hInt_mul ha0 ha1 ha₀ hab (continuousOn_id.inv₀ fun t ht ↦ by change t ≠ 0; linarith [ht.1])
  have hB_int : ∀ {a₀ b₀ : ℝ}, 2 ≤ a₀ → a₀ ≤ b₀ →
      IntervalIntegrable (fun t : ℝ ↦ B t / (t * Real.log t ^ 2)) volume a₀ b₀ :=
    fun {a₀ b₀} ha₀ hab ↦ hInt_mul (by simp [ha0]) (by simp [ha1]) ha₀ hab
      ((continuousOn_id.mul ((Real.continuousOn_log.mono
        fun t ht ↦ by change t ≠ 0; linarith [ht.1]).pow 2)).inv₀ fun t ht ↦
        mul_ne_zero (by change t ≠ 0; linarith [ht.1])
          (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'))
  have h_ev_id : ∀ᶠ x : ℝ in Filter.atTop, id x ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx; change x ≠ 0; linarith
  have h_ev_xlog : ∀ᶠ x : ℝ in Filter.atTop, x / Real.log x ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    exact (div_pos (by linarith) (Real.log_pos (by linarith))).ne'
  constructor
  · intro hA
    rw [Asymptotics.isEquivalent_iff_tendsto_one h_ev_id]
    have hA_lim := (Asymptotics.isEquivalent_iff_tendsto_one h_ev_xlog).mp hA
    obtain ⟨M, hM_pos, X₀, hX₀_2, hAX₀⟩ := exists_pos_bound_ge_two hA_nn
      (fun t ht ↦ div_pos (by linarith) (Real.log_pos (by linarith))) hA.isBigO
    let C₀ : ℝ := ∫ t in (2 : ℝ)..X₀, A t / t
    have hAt_div : ∀ {t : ℝ}, X₀ ≤ t → A t / t ≤ M / Real.log t := fun {t} ht ↦ by
      rw [div_le_iff₀ (by linarith : 0 < t)]
      linarith [hAX₀ t ht, show M * (t / Real.log t) = M / Real.log t * t by ring]
    have h_int_tend : Tendsto (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, A t / t) / x) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (show Tendsto (fun x : ℝ ↦
          C₀ / x + (M / Real.log 2) / Real.sqrt x + 2 * M / Real.log x) atTop (𝓝 0) from by
        simpa using ((tendsto_const_nhds.div_atTop tendsto_id).add
          (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)).add
          (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop))
      · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
        exact div_nonneg (intervalIntegral.integral_nonneg hx fun t ht ↦
          div_nonneg (hA_nn t) (by linarith [ht.1])) (by linarith)
      · filter_upwards [Filter.eventually_ge_atTop (max (X₀ ^ 2) 4)] with x hx
        have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
        have hx0 : 0 < x := by linarith
        have hsqrt2 : 2 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
        have hX₀_sqrt : X₀ ≤ Real.sqrt x := by
          rw [Real.le_sqrt (by linarith) hx0.le]; exact (le_max_left _ _).trans hx
        have hsqrt_le : Real.sqrt x ≤ x := (Real.sqrt_le_left hx0.le).mpr (by nlinarith)
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
          (hA_int le_rfl hX₀_2) (hA_int hX₀_2 hX₀_sqrt)
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (hA_int le_rfl hsqrt2) (hA_int hsqrt2 hsqrt_le)
        have h_mid : ∫ t in X₀..Real.sqrt x, A t / t ≤ (M / Real.log 2) * Real.sqrt x := by
          have hle := intervalIntegral.integral_mono_on hX₀_sqrt (hA_int hX₀_2 hX₀_sqrt)
            (intervalIntegrable_const (c := M / Real.log 2)) fun t ht ↦
              (hAt_div ht.1).trans (div_le_div_of_nonneg_left hM_pos.le (Real.log_pos (by norm_num))
                (Real.log_le_log (by norm_num) (hX₀_2.trans ht.1)))
          rw [intervalIntegral.integral_const, smul_eq_mul] at hle
          nlinarith [div_nonneg hM_pos.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
        have h_top : ∫ t in Real.sqrt x..x, A t / t ≤ (2 * M / Real.log x) * x := by
          have hle := intervalIntegral.integral_mono_on hsqrt_le (hA_int hsqrt2 hsqrt_le)
            (intervalIntegrable_const (c := 2 * M / Real.log x)) fun t ht ↦ by
              have hlogt : Real.log x / 2 ≤ Real.log t := by
                rw [← Real.log_sqrt hx0.le]; exact Real.log_le_log (Real.sqrt_pos.mpr hx0) ht.1
              exact (hAt_div (hX₀_sqrt.trans ht.1)).trans
                ((div_le_div_of_nonneg_left hM_pos.le (half_pos (Real.log_pos (by linarith)))
                  hlogt).trans_eq (by ring))
          rw [intervalIntegral.integral_const, smul_eq_mul] at hle
          nlinarith [div_nonneg (by positivity : 0 ≤ 2 * M) (Real.log_nonneg (by linarith : 1 ≤ x)),
            Real.sqrt_nonneg x]
        have h1 : (M / Real.log 2) * Real.sqrt x / x = (M / Real.log 2) / Real.sqrt x := by
          rw [div_eq_div_iff hx0.ne' (Real.sqrt_pos.mpr hx0).ne', mul_assoc,
            Real.mul_self_sqrt hx0.le]
        exact (div_le_div_of_nonneg_right (show ∫ t in (2 : ℝ)..x, A t / t ≤
            C₀ + (M / Real.log 2) * Real.sqrt x + (2 * M / Real.log x) * x from by linarith)
            hx0.le).trans_eq (by rw [add_div, add_div, h1, mul_div_cancel_right₀ _ hx0.ne'])
    refine (show Tendsto (fun x : ℝ ↦ A x / (x / Real.log x) - (∫ t in (2 : ℝ)..x, A t / t) / x)
        atTop (𝓝 1) from by simpa using hA_lim.sub h_int_tend).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    simp only [A, Pi.div_apply, id_eq]; rw [sum_Icc_two_mul_log_eq_sub_integral a ha0 ha1 hx]
    field_simp [(by linarith : x ≠ 0), (Real.log_pos (by linarith)).ne']
  · intro hB
    rw [Asymptotics.isEquivalent_iff_tendsto_one h_ev_xlog]
    have hB_lim := (Asymptotics.isEquivalent_iff_tendsto_one h_ev_id).mp hB
    obtain ⟨M, hM_pos, X₀, hX₀_2, hBX₀⟩ := exists_pos_bound_ge_two hB_nn
      (fun t ht ↦ by change 0 < t; linarith) hB.isBigO
    let C₀ : ℝ := ∫ t in (2 : ℝ)..X₀, B t / (t * Real.log t ^ 2)
    obtain ⟨K, hK_pos, hK_ev⟩ := Chebyshev.integral_one_div_log_sq_isBigO.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hK_ev
    have h_int_tend : Tendsto (fun x : ℝ ↦
        (Real.log x / x) * ∫ t in (2 : ℝ)..x, B t / (t * Real.log t ^ 2)) atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
        (isLittleO_log_rpow_rpow_atTop (1 : ℝ) zero_lt_one).tendsto_div_nhds_zero.congr (by simp)
      refine squeeze_zero' ?_ ?_ (show Tendsto (fun x : ℝ ↦
          C₀ * (Real.log x / x) + M * K / Real.log x) atTop (𝓝 0) from by
        simpa using (tendsto_const_nhds.mul hlog_div).add
          (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop))
      · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
        exact mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
          (intervalIntegral.integral_nonneg hx fun t ht ↦
            div_nonneg (hB_nn t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)))
      · filter_upwards [Filter.eventually_ge_atTop X₀, hK_ev] with x hx hKx
        have hx2 : 2 ≤ x := hX₀_2.trans hx
        have hx_pos : 0 < x := by linarith
        have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hB_int le_rfl hX₀_2) (hB_int hX₀_2 hx)
        have h1 : ∫ t in X₀..x, B t / (t * Real.log t ^ 2) ≤
            M * ∫ t in X₀..x, 1 / Real.log t ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hx (hB_int hX₀_2 hx)
            ((Chebyshev.intervalIntegrable_one_div_log_sq (one_lt_two.trans_le hX₀_2)
              (one_lt_two.trans_le hx2)).const_mul M) fun t ht ↦ ?_
          have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          rw [div_le_iff₀ (mul_pos (by linarith [ht.1]) (sq_pos_of_pos hlogt_pos))]
          calc B t ≤ M * t := hBX₀ t ht.1
            _ = M * (1 / Real.log t ^ 2) * (t * Real.log t ^ 2) := by field_simp [hlogt_pos.ne']
        have h3 : ∫ t in X₀..x, 1 / Real.log t ^ 2 ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (Chebyshev.intervalIntegrable_one_div_log_sq one_lt_two (one_lt_two.trans_le hX₀_2))
            (Chebyshev.intervalIntegrable_one_div_log_sq (one_lt_two.trans_le hX₀_2)
              (one_lt_two.trans_le hx2))
          have h2X : 0 ≤ ∫ t in (2 : ℝ)..X₀, 1 / Real.log t ^ 2 :=
            intervalIntegral.integral_nonneg hX₀_2 fun _ _ ↦ by positivity
          linarith
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (intervalIntegral.integral_nonneg hx2 fun _ _ ↦ by positivity),
          abs_of_nonneg (div_nonneg hx_pos.le (sq_nonneg _))] at hKx
        have h_tot : ∫ t in (2 : ℝ)..x, B t / (t * Real.log t ^ 2) ≤
            C₀ + M * (K * (x / Real.log x ^ 2)) := by
          nlinarith [mul_le_mul_of_nonneg_left hKx hM_pos.le,
            mul_le_mul_of_nonneg_left h3 hM_pos.le]
        calc (Real.log x / x) * ∫ t in (2 : ℝ)..x, B t / (t * Real.log t ^ 2)
            ≤ (Real.log x / x) * (C₀ + M * (K * (x / Real.log x ^ 2))) :=
              mul_le_mul_of_nonneg_left h_tot (div_nonneg hlogx_pos.le hx_pos.le)
          _ = C₀ * (Real.log x / x) + M * K / Real.log x := by
              field_simp [hx_pos.ne', hlogx_pos.ne']
    refine (show Tendsto (fun x : ℝ ↦ B x / x + (Real.log x / x) *
        ∫ t in (2 : ℝ)..x, B t / (t * Real.log t ^ 2)) atTop (𝓝 1) from by
      simpa using hB_lim.add h_int_tend).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    simp only [B, Pi.div_apply]; rw [sum_Icc_two_eq_div_log_add_integral a ha0 ha1 hx]
    field_simp [(by linarith : x ≠ 0), (Real.log_pos (by linarith)).ne']

/-- Elementary equivalence `Chebyshev.theta ~[atTop] id ↔ Chebyshev.psi ~[atTop] id`
from Chebyshev's bound `|ψ(x) - θ(x)| ≤ 2 √x log x`, without invoking the PNT. -/
theorem theta_isEquiv_id_iff_psi_isEquiv_id :
    Chebyshev.theta ~[Filter.atTop] id ↔ Chebyshev.psi ~[Filter.atTop] id := by
  have h_bigO : (Chebyshev.psi - Chebyshev.theta) =O[Filter.atTop]
      (fun x : ℝ ↦ Real.sqrt x * Real.log x) := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Pi.sub_apply, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg hx))]
    simpa [mul_assoc] using Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
  have h_littleO_rhs : (fun x : ℝ ↦ Real.sqrt x * Real.log x) =o[Filter.atTop] id := by
    have h_log : Real.log =o[Filter.atTop] (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) := by
      simpa using isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
    refine ((isBigO_refl (fun x : ℝ ↦ Real.sqrt x) Filter.atTop).mul_isLittleO h_log).congr'
      EventuallyEq.rfl ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
  have h_littleO := h_bigO.trans_isLittleO h_littleO_rhs
  exact ⟨fun hθ ↦ (h_littleO.add_isEquivalent hθ).congr_left (Eventually.of_forall fun _ ↦ by simp),
    fun hψ ↦ (hψ.sub_isLittleO h_littleO).congr_left (Eventually.of_forall fun _ ↦ by simp)⟩

/-- **Abel equivalence of prime-counting asymptotics**:
`π(⌊x⌋) ~ x / log x`, `θ(x) ~ x`, and `ψ(x) ~ x` are pairwise equivalent, deduced strictly
from `abelSummation_primeCount_isEquiv_iff_theta` and `theta_isEquiv_id_iff_psi_isEquiv_id`. -/
theorem primeCounting_theta_psi_abelEquivalence :
    [(fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[Filter.atTop] (fun x : ℝ ↦ x / Real.log x),
      Chebyshev.theta ~[Filter.atTop] id,
      Chebyshev.psi ~[Filter.atTop] id].TFAE := by
  let a : ℕ → ℝ := fun n ↦ if n.Prime then 1 else 0
  have ha0 : a 0 = 0 := by simp [a, Nat.not_prime_zero]
  have ha1 : a 1 = 0 := by simp [a, Nat.not_prime_one]
  have h_Icc_zero_one : ∀ (f : ℕ → ℝ) (N : ℕ), f 0 = 0 → f 1 = 0 →
      ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.Icc 2 N, f n := fun f N hf0 hf1 ↦ by
    rw [← sum_Icc_zero_eq_Icc_two f hf0 hf1, show Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
      hf0, zero_add]
  have h_pi_eq : ∀ x : ℝ, ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n = (Nat.primeCounting ⌊x⌋₊ : ℝ) := fun x ↦ by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one,
      Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
      ← h_Icc_zero_one a ⌊x⌋₊ ha0 ha1]
  have h_theta_eq : ∀ x : ℝ,
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n * Real.log (n : ℝ) = Chebyshev.theta x := fun x ↦ by
    rw [Chebyshev.theta_eq_sum_primesLE, Nat.primesLE_eq_filter_Icc_one, Finset.sum_filter,
      ← h_Icc_zero_one (fun n ↦ a n * Real.log (n : ℝ)) ⌊x⌋₊ (by simp [ha0]) (by simp [ha1])]
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp [a]; split_ifs <;> simp
  have h12 :
      ((fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[Filter.atTop] (fun x : ℝ ↦ x / Real.log x)) ↔
        Chebyshev.theta ~[Filter.atTop] id := by
    simpa only [h_pi_eq, h_theta_eq] using abelSummation_primeCount_isEquiv_iff_theta a
      (fun n ↦ by dsimp [a]; split_ifs <;> norm_num) ha0 ha1
  exact List.tfae_cons_cons.mpr ⟨h12, List.tfae_cons_cons.mpr
    ⟨theta_isEquiv_id_iff_psi_isEquiv_id, List.tfae_singleton _⟩⟩

/-! ### Section 4: Explicit Uniform Error Constants for Mertens's Three Theorems -/

/-- **Explicit Mertens's first theorem (sharpened constant `4`)**:
for every `x ≥ 2`, `|∑_{p ≤ ⌊x⌋} log p / p - log x| ≤ 4`. -/
theorem mertensFirst_explicit_uniformBound {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ 4 := by
  set N : ℕ := ⌊x⌋₊
  have hsplit : (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)) =
      (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ)) +
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
    have h_part := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime
      (fun n ↦ ArithmeticFunction.vonMangoldt n / (n : ℝ))).symm
    have h_primes : ∑ p ∈ Nat.primesLE N, ArithmeticFunction.vonMangoldt p / (p : ℝ) =
        ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) := Finset.sum_congr rfl fun p hp ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
    rw [← Nat.primesLE_eq_filter_Icc_one, h_primes] at h_part; exact h_part
  have hH_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n / (n : ℝ) :=
    Finset.sum_nonneg fun n _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
  have hH_le := sum_Icc_nonprime_vonMangoldt_div_le N
  obtain ⟨hlo, hhi⟩ := vonMangoldt_div_bounds (by linarith : (1 : ℝ) ≤ x)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Asymptotic form of Mertens's first theorem: `∑_{p ≤ ⌊x⌋} log p / p - log x = O(1)`. -/
theorem mertensFirst_isBigO :
    (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)
      =O[Filter.atTop] fun _ ↦ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  simpa [Real.norm_eq_abs] using mertensFirst_explicit_uniformBound hx

/-- **Explicit Mertens's second theorem (sharpened constant `11`)**:
for every `x ≥ 2`,
`|∑_{p ≤ ⌊x⌋} p⁻¹ - log (log x) - EulerProduct.meisselMertensConstant| ≤ 11 / log x`. -/
theorem mertensSecond_explicit_uniformBound {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x) -
        EulerProduct.meisselMertensConstant| ≤ 11 / Real.log x := by
  have h_tau := TauCeti.LFunctions.abs_sum_primesLE_one_div_sub_log_log_sub_mertensConstant_le hx
  have h_sum_eq : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ := Finset.sum_congr rfl fun _ _ ↦ one_div _
  rw [← EulerProduct.meisselMertensConstant_eq_tauCeti_mertensConstant_rat, h_sum_eq] at h_tau
  exact h_tau.trans (div_le_div_of_nonneg_right (by linarith [log_four_lt_three_halves])
    (Real.log_pos (by linarith)).le)

/-- Closed-form expression for the Meissel–Mertens constant in terms of `γ`. -/
theorem meisselMertensConstant_eq_gamma_add_tsum :
    EulerProduct.meisselMertensConstant =
      Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1 - ((p : ℕ) : ℝ)⁻¹) + ((p : ℕ) : ℝ)⁻¹) :=
  EulerProduct.meisselMertensConstant_eq_eulerMascheroni_add_tsum

private lemma tsum_primeLogDefect_tail_le {x : ℝ} (hx : 2 ≤ x) :
    (∑' p : ℕ, EulerProduct.primeLogDefect p) -
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, EulerProduct.primeLogDefect p ≤ 3 / Real.log x := by
  set M : ℕ := ⌊x⌋₊ + 1
  have hsum := EulerProduct.summable_primeLogDefect
  have hsplit := hsum.sum_add_tsum_nat_add M
  have h_fin : ∑ p ∈ Finset.range M, EulerProduct.primeLogDefect p =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, EulerProduct.primeLogDefect p := by
    have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Finset.range M := fun p hp ↦ by
      have := Nat.le_of_mem_primesLE hp; rw [Finset.mem_range]; omega
    rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero fun p hp ↦ ?_, zero_add]
    rcases Finset.mem_sdiff.mp hp with ⟨hp_r, hp_n⟩
    exact EulerProduct.primeLogDefect_apply_of_not_prime
      fun hp' ↦ hp_n (Nat.mem_primesLE.mpr ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_r), hp'⟩)
  rw [show (∑' p : ℕ, EulerProduct.primeLogDefect p) -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, EulerProduct.primeLogDefect p =
      ∑' k : ℕ, EulerProduct.primeLogDefect (k + M) by linarith]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hshift := (summable_nat_add_iff M).mpr hsum
  have h_dom : ∀ {y : ℝ}, y ≤ x → ∑' k : ℕ, EulerProduct.primeLogDefect (k + M) ≤
      ∑' p : ℕ, (if p.Prime ∧ y < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := fun {y} hyx ↦ by
    let g : ℕ → ℝ := fun p ↦ if p.Prime ∧ y < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0
    have hg_sum := EulerProduct.summable_prime_gt_one_div_sq y
    have h1 : ∑' k : ℕ, EulerProduct.primeLogDefect (k + M) ≤ ∑' k : ℕ, g (k + M) := by
      refine hshift.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff M).mpr hg_sum)
      have hgt : y < ((k + M : ℕ) : ℝ) := hyx.trans_lt
        ((Nat.lt_floor_add_one x).trans_le (by push_cast [M]; exact_mod_cast Nat.le_add_left M k))
      by_cases hp : (k + M).Prime
      · simp only [g, hp, hgt, and_self, ↓reduceIte, EulerProduct.primeLogDefect_apply_of_prime hp]
        have hp2 : (2 : ℝ) ≤ ((k + M : ℕ) : ℝ) := by exact_mod_cast hp.two_le
        have hinv : 1 / ((k + M : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
        calc -Real.log (1 - 1 / ((k + M : ℕ) : ℝ)) - 1 / ((k + M : ℕ) : ℝ)
            ≤ (1 / ((k + M : ℕ) : ℝ)) ^ 2 / (2 * (1 - 1 / ((k + M : ℕ) : ℝ))) :=
              Real.neg_log_one_sub_sub_le (by positivity) (by linarith)
          _ ≤ (1 / ((k + M : ℕ) : ℝ)) ^ 2 := div_le_self (sq_nonneg _) (by linarith)
          _ = 1 / ((k + M : ℕ) : ℝ) ^ 2 := one_div_pow _ 2
      · rw [EulerProduct.primeLogDefect_apply_of_not_prime hp]
        dsimp only [g]; split_ifs <;> positivity
    have h_full := hg_sum.sum_add_tsum_nat_add M
    have h_nn : 0 ≤ ∑ p ∈ Finset.range M, g p :=
      Finset.sum_nonneg fun p _ ↦ by dsimp only [g]; split_ifs <;> positivity
    linarith
  by_cases hxe : Real.exp 1 < x
  · have hnum : 4 * Real.log 4 ≤ 6 := by linarith [log_four_lt_three_halves]
    have hden : 2 * Real.log x ≤ x * Real.log x := by nlinarith
    exact ((h_dom le_rfl).trans (EulerProduct.tsum_prime_gt_one_div_sq_le hxe)).trans
      ((div_le_div₀ (by norm_num) hnum (by positivity) hden).trans_eq (by ring))
  · push Not at hxe
    have hlog1 : Real.log x ≤ 1 := by
      simpa only [Real.log_exp] using Real.log_le_log (by linarith) hxe
    have h3 : (∑' p : ℕ, if p.Prime ∧ (2 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) ≤ 4 / 2 := by
      simpa only [one_div] using TauCeti.tsum_prime_inv_sq_gt_le (y := 2) (by norm_num)
    exact ((h_dom hx).trans h3).trans ((le_div_self (by norm_num) hlogx_pos hlog1).trans
      (div_le_div_of_nonneg_right (by norm_num) hlogx_pos.le))

/-- **Explicit Mertens's third theorem**: for every `x ≥ 2`, both the absolute error
`|(∏_{p ≤ ⌊x⌋} (1 - p⁻¹)) * log x - exp (-γ)| ≤ 190 / log x` and the relative error
`|(∏_{p ≤ ⌊x⌋} (1 - p⁻¹)) / (exp (-γ) / log x) - 1| ≤ 280 / log x` hold. -/
theorem mertensThird_explicit_uniformBound {x : ℝ} (hx : 2 ≤ x) :
    |(∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)) * Real.log x -
        Real.exp (-Real.eulerMascheroniConstant)| ≤ 190 / Real.log x ∧
      |(∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)) /
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log x) - 1| ≤ 280 / Real.log x := by
  set P : ℝ := ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)
  set L : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hL_pos : 0 < L := Real.exp_pos _
  have h_fac_pos : ∀ p ∈ Nat.primesLE ⌊x⌋₊, 0 < 1 - (p : ℝ)⁻¹ := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    linarith [inv_le_of_inv_le₀ (by norm_num) (by linarith : (1 / 2 : ℝ)⁻¹ ≤ (p : ℝ))]
  have hP_pos : 0 < P := Finset.prod_pos h_fac_pos
  have hterm : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      Real.log (1 - (p : ℝ)⁻¹) = -(p : ℝ)⁻¹ - EulerProduct.primeLogDefect p := fun p hp ↦ by
    rw [EulerProduct.primeLogDefect_apply_of_prime (Nat.prime_of_mem_primesLE hp), one_div]; ring
  have h_log_P : Real.log P = -(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, EulerProduct.primeLogDefect p := by
    rw [Real.log_prod fun p hp ↦ (h_fac_pos p hp).ne', Finset.sum_congr rfl hterm,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h_log_diff : Real.log (P * Real.log x) - Real.log L =
      -((∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x) -
          EulerProduct.meisselMertensConstant) +
        ((∑' p : ℕ, EulerProduct.primeLogDefect p) -
          ∑ p ∈ Nat.primesLE ⌊x⌋₊, EulerProduct.primeLogDefect p) := by
    rw [Real.log_mul hP_pos.ne' hlogx_pos.ne', h_log_P, Real.log_exp]
    linarith [EulerProduct.meisselMertensConstant_add_tsum_primeLogDefect]
  have h_tail_nn : 0 ≤ (∑' p : ℕ, EulerProduct.primeLogDefect p) -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, EulerProduct.primeLogDefect p := by
    linarith [EulerProduct.summable_primeLogDefect.sum_le_tsum (Nat.primesLE ⌊x⌋₊)
      fun p _ ↦ EulerProduct.primeLogDefect_nonneg p]
  have h_log_bd : |Real.log (P * Real.log x) - Real.log L| ≤ 14 / Real.log x := by
    have htri := abs_add_le
      (-((∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x) -
          EulerProduct.meisselMertensConstant))
      ((∑' p : ℕ, EulerProduct.primeLogDefect p) -
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, EulerProduct.primeLogDefect p)
    rw [abs_neg, abs_of_nonneg h_tail_nn, ← h_log_diff] at htri
    linarith [mertensSecond_explicit_uniformBound hx, tsum_primeLogDefect_tail_le hx,
      show (11 : ℝ) / Real.log x + 3 / Real.log x = 14 / Real.log x by ring]
  have h_ratio_eq : P / (L / Real.log x) = Real.exp (Real.log (P * Real.log x) - Real.log L) := by
    rw [Real.exp_sub, Real.exp_log (mul_pos hP_pos hlogx_pos), Real.exp_log hL_pos,
      div_div_eq_mul_div]
  have h_rel : |P / (L / Real.log x) - 1| ≤ 280 / Real.log x := by
    rw [h_ratio_eq]
    by_cases hlarge : 14 ≤ Real.log x
    · have hexp := Real.abs_exp_sub_one_le (h_log_bd.trans ((div_le_one hlogx_pos).mpr hlarge))
      have h28 : 2 * (14 / Real.log x) ≤ 280 / Real.log x :=
        (by ring : 2 * (14 / Real.log x) = 28 / Real.log x) ▸
          div_le_div_of_nonneg_right (by norm_num) hlogx_pos.le
      linarith
    · push Not at hlarge
      have hP_le_half : P ≤ 1 / 2 := by
        have h2mem : 2 ∈ Nat.primesLE ⌊x⌋₊ :=
          Nat.mem_primesLE.mpr ⟨Nat.le_floor hx, Nat.prime_two⟩
        dsimp only [P]; rw [← Finset.mul_prod_erase _ _ h2mem]
        have h_er_le : ∏ p ∈ (Nat.primesLE ⌊x⌋₊).erase 2, (1 - (p : ℝ)⁻¹) ≤ 1 :=
          Finset.prod_le_one₀ (fun p hp ↦ (h_fac_pos p (Finset.erase_subset _ _ hp)).le)
            fun p _ ↦ by linarith [(by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)]
        rw [show (1 : ℝ) - ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 by norm_num]; linarith
      have hL_inv_lt : L⁻¹ < 3 := by
        have he1 := Real.exp_lt_exp.mpr
          (Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num : (2 / 3 : ℝ) < 1))
        have he3 := Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)
        rw [show L⁻¹ = Real.exp Real.eulerMascheroniConstant by
          simp only [L, Real.exp_neg, inv_inv]]; linarith
      have h_ratio_pos : 0 < Real.exp (Real.log (P * Real.log x) - Real.log L) := Real.exp_pos _
      have h_ratio_ub : Real.exp (Real.log (P * Real.log x) - Real.log L) ≤ 21 := by
        rw [← h_ratio_eq, div_div_eq_mul_div, div_eq_mul_inv]
        exact (mul_le_mul (mul_le_mul hP_le_half hlarge.le hlogx_pos.le (by norm_num))
          hL_inv_lt.le (inv_pos.mpr hL_pos).le (by norm_num)).trans (by norm_num)
      have h1_le : 1 ≤ 14 / Real.log x := (one_le_div hlogx_pos).mpr hlarge.le
      rw [abs_le]; constructor <;> nlinarith [show 20 * (14 / Real.log x) =
        280 / Real.log x by ring]
  have hL_lt : L < 2 / 3 := by
    have h1 := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have h2 := Real.exp_lt_exp.mpr Real.one_half_lt_eulerMascheroniConstant
    rw [show L = (Real.exp Real.eulerMascheroniConstant)⁻¹ from Real.exp_neg _]
    exact ((inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith : (3 / 2 : ℝ) < Real.exp Real.eulerMascheroniConstant)).trans_eq (by norm_num)
  have h_abs : |P * Real.log x - L| ≤ 190 / Real.log x := by
    rw [show P * Real.log x - L = L * (P / (L / Real.log x) - 1) by
      field_simp [hL_pos.ne', hlogx_pos.ne'], abs_mul, abs_of_pos hL_pos]
    have hmul := mul_le_mul hL_lt.le h_rel (abs_nonneg _) (by norm_num)
    rw [show (2 / 3 : ℝ) * (280 / Real.log x) = ((2 / 3 : ℝ) * 280) / Real.log x by ring] at hmul
    exact hmul.trans (div_le_div_of_nonneg_right (by norm_num) hlogx_pos.le)
  exact ⟨h_abs, h_rel⟩

/-- **Unified Mertens–Meissel–Mertens convergence and explicit uniform error theorem**:
combines the explicit uniform bounds and limit/asymptotic forms of all three Mertens theorems
with the closed-form Meissel–Mertens constant identities. -/
theorem mertensThreeTheorems_meisselMertensConst_conv :
    (∀ x : ℝ, 2 ≤ x →
        |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ 4) ∧
      ((fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)
        =O[Filter.atTop] fun _ ↦ (1 : ℝ)) ∧
      (∀ x : ℝ, 2 ≤ x →
        |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x) -
            EulerProduct.meisselMertensConstant| ≤ 11 / Real.log x) ∧
      Filter.Tendsto
        (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x))
        Filter.atTop (𝓝 EulerProduct.meisselMertensConstant) ∧
      (∀ x : ℝ, 2 ≤ x →
        |(∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)) * Real.log x -
            Real.exp (-Real.eulerMascheroniConstant)| ≤ 190 / Real.log x ∧
          |(∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)) /
              (Real.exp (-Real.eulerMascheroniConstant) / Real.log x) - 1| ≤ 280 / Real.log x) ∧
      Filter.Tendsto
        (fun x : ℝ ↦ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)) * Real.log x)
        Filter.atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) ∧
      (EulerProduct.meisselMertensConstant = TauCeti.LFunctions.mertensConstant ℚ ∧
        EulerProduct.meisselMertensConstant = Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - ((p : ℕ) : ℝ)⁻¹) + ((p : ℕ) : ℝ)⁻¹)) :=
  ⟨fun _ hx ↦ mertensFirst_explicit_uniformBound hx, mertensFirst_isBigO,
    fun _ hx ↦ mertensSecond_explicit_uniformBound hx,
    by simpa only [EulerProduct.mertensSecondSum_eq, one_div] using
      EulerProduct.tendsto_mertensSecondSum_sub_log_log,
    fun _ hx ↦ mertensThird_explicit_uniformBound hx,
    by simpa only [← Nat.primesLE_eq_filter_Icc_one, one_div] using
      EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log,
    EulerProduct.meisselMertensConstant_eq_tauCeti_mertensConstant_rat,
    meisselMertensConstant_eq_gamma_add_tsum⟩

/-- Concrete non-vacuity witness at `x = 3` verifying the exact values of Mertens's three prime
sums and Euler product and the explicit first-theorem uniform bound. -/
private theorem mertensThreeTheorems_witness :
    (∑ p ∈ Nat.primesLE ⌊(3 : ℝ)⌋₊, Real.log (p : ℝ) / (p : ℝ) =
        Real.log 2 / 2 + Real.log 3 / 3) ∧
      (∑ p ∈ Nat.primesLE ⌊(3 : ℝ)⌋₊, (p : ℝ)⁻¹ = 5 / 6) ∧
      (∏ p ∈ Nat.primesLE ⌊(3 : ℝ)⌋₊, (1 - (p : ℝ)⁻¹) = 1 / 3) ∧
      |(∑ p ∈ Nat.primesLE ⌊(3 : ℝ)⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log 3| ≤ 4 := by
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hset : Nat.primesLE 3 = {2, 3} := by rw [Nat.primesLE_eq_filter_Icc_one]; decide
  refine ⟨by rw [hfl, hset, Finset.sum_pair (by decide)]; norm_num,
    by rw [hfl, hset, Finset.sum_pair (by decide)]; norm_num,
    by rw [hfl, hset, Finset.prod_pair (by decide)]; norm_num,
    mertensFirst_explicit_uniformBound (by norm_num : (2 : ℝ) ≤ 3)⟩

end PaperLib.NumberTheory.LargeSieveSelbergPiltz
