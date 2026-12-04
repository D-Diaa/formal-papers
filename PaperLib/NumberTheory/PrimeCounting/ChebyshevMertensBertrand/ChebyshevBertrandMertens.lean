module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chebyshev Functions, Bertrand's Postulate, Abel Summation, and Mertens's Theorems

This module develops a unified analytic number theory API for the Chebyshev prime-counting
functions `θ(x)` and `ψ(x)`, Legendre–de Polignac's exact factorial identity, the sharp
elementary Erdős–Chebyshev upper bound `ψ(x) ≤ (log 4) x` together with two-sided linear bounds,
Bertrand's postulate, Abel partial summation for the prime-counting function `π(x)`, and
Mertens's first, second, and third theorems.

## Main definitions

- `PaperLib.NumberTheory.ChebyshevRamanujanRabin.chebyshevTheta`: first Chebyshev function `θ(x)`.
- `PaperLib.NumberTheory.ChebyshevRamanujanRabin.chebyshevPsi`: second Chebyshev function `ψ(x)`.
- `PaperLib.NumberTheory.ChebyshevRamanujanRabin.meisselMertensConst`: the Meissel–Mertens constant
  `M`.

## Main results

- `log_factorial_eq_sum_chebyshevPsi` and `log_floor_factorial_eq_sum_chebyshevPsi`:
  Legendre–de Polignac exact factorial identities for integer and real arguments.
- `chebyshevPsi_le_log_four_mul` and `chebyshev_psi_twoSided_linearBounds`:
  the sharp Erdős–Chebyshev bound `ψ(x) ≤ (log 4) x` and two-sided linear bounds for `θ` and `ψ`.
- `bertrand_exists_prime` and `primeCounting_two_mul_gt`: Bertrand's postulate.
- `primeCounting_eq_chebyshevTheta_div_log_add_integral` and
  `primeCounting_twoSided_chebyshevBounds`: Abel partial summation and Chebyshev bounds for `π(x)`.
- `mertensFirst_explicit`, `mertensSecond_explicit`, `mertensFirstSecond_logPrimeSums`, and
  `mertensThird_prod_tendsto`: Mertens's first, second, and third theorems.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.NumberTheory.ChebyshevRamanujanRabin

open scoped Nat BigOperators Topology

/-! ## Section 1: Chebyshev's Functions `θ(x)` and `ψ(x)` -/

/-- The first Chebyshev function `θ(x) = ∑_{p ≤ x} log p`. -/
@[expose] noncomputable def chebyshevTheta (x : ℝ) : ℝ := Chebyshev.theta x

/-- The second Chebyshev function `ψ(x) = ∑_{1 ≤ n ≤ x} Λ(n)`. -/
@[expose] noncomputable def chebyshevPsi (x : ℝ) : ℝ := Chebyshev.psi x

/-- Unapplied definitional equality for `chebyshevTheta`. -/
theorem chebyshevTheta_def : chebyshevTheta = Chebyshev.theta := by
  funext x; unfold chebyshevTheta; rfl

/-- Unapplied definitional equality for `chebyshevPsi`. -/
theorem chebyshevPsi_def : chebyshevPsi = Chebyshev.psi := by
  funext x; unfold chebyshevPsi; rfl

/-- Pointwise evaluation of `chebyshevTheta` in terms of `Chebyshev.theta`. -/
theorem chebyshevTheta_apply (x : ℝ) : chebyshevTheta x = Chebyshev.theta x := by
  unfold chebyshevTheta; rfl

/-- Pointwise evaluation of `chebyshevPsi` in terms of `Chebyshev.psi`. -/
theorem chebyshevPsi_apply (x : ℝ) : chebyshevPsi x = Chebyshev.psi x := by
  unfold chebyshevPsi; rfl

/-- `θ(x)` equals the sum of `log p` over primes `p ≤ ⌊x⌋₊`. -/
theorem chebyshevTheta_eq_sum_primesLE (x : ℝ) :
    chebyshevTheta x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) :=
  Chebyshev.theta_eq_sum_primesLE x

/-- `ψ(x)` equals the sum of the von Mangoldt function `Λ(n)` over `1 ≤ n ≤ ⌊x⌋₊`. -/
theorem chebyshevPsi_eq_sum_vonMangoldt (x : ℝ) :
    chebyshevPsi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [chebyshevPsi_apply, Chebyshev.psi_eq_sum_Icc]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun n hn h ↦ ?_).symm
  obtain rfl : n = 0 := by simp only [Finset.mem_Icc] at hn h; omega
  exact ArithmeticFunction.map_zero

/-- `θ(x)` is nonnegative for every real `x`. -/
theorem chebyshevTheta_nonneg (x : ℝ) : 0 ≤ chebyshevTheta x := Chebyshev.theta_nonneg x

/-- `ψ(x)` is nonnegative for every real `x`. -/
theorem chebyshevPsi_nonneg (x : ℝ) : 0 ≤ chebyshevPsi x := Chebyshev.psi_nonneg x

/-- `θ` is monotone on `ℝ`. -/
theorem chebyshevTheta_mono : Monotone chebyshevTheta := Chebyshev.theta_mono

/-- `ψ` is monotone on `ℝ`. -/
theorem chebyshevPsi_mono : Monotone chebyshevPsi := Chebyshev.psi_mono

/-- `θ(x) ≤ ψ(x)` for every real `x`. -/
theorem chebyshevTheta_le_chebyshevPsi (x : ℝ) : chebyshevTheta x ≤ chebyshevPsi x :=
  Chebyshev.theta_le_psi x

/-- `θ(x) = 0` for all `x < 2`. -/
theorem chebyshevTheta_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : chebyshevTheta x = 0 :=
  Chebyshev.theta_eq_zero_of_lt_two hx

/-- `ψ(x) = 0` for all `x < 2`. -/
theorem chebyshevPsi_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : chebyshevPsi x = 0 :=
  Chebyshev.psi_eq_zero_of_lt_two hx

/-- `θ(0) = 0`. -/
@[simp] theorem chebyshevTheta_zero : chebyshevTheta 0 = 0 := Chebyshev.theta_zero

/-- `ψ(0) = 0`. -/
@[simp] theorem chebyshevPsi_zero : chebyshevPsi 0 = 0 := Chebyshev.psi_zero

/-- `θ(1) = 0`. -/
@[simp] theorem chebyshevTheta_one : chebyshevTheta 1 = 0 := Chebyshev.theta_one

/-- `ψ(1) = 0`. -/
@[simp] theorem chebyshevPsi_one : chebyshevPsi 1 = 0 := Chebyshev.psi_one

/-- `θ(x)` depends only on the natural floor `⌊x⌋₊`. -/
theorem chebyshevTheta_eq_floor (x : ℝ) : chebyshevTheta x = chebyshevTheta ⌊x⌋₊ :=
  Chebyshev.theta_eq_theta_coe_floor x

/-- `ψ(x)` depends only on the natural floor `⌊x⌋₊`. -/
theorem chebyshevPsi_eq_floor (x : ℝ) : chebyshevPsi x = chebyshevPsi ⌊x⌋₊ :=
  Chebyshev.psi_eq_psi_coe_floor x

/-- Concrete evaluation `θ(2) = log 2`. -/
theorem chebyshevTheta_two : chebyshevTheta 2 = Real.log 2 := by
  rw [chebyshevTheta_eq_sum_primesLE, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num,
    show Nat.primesLE 2 = {2} by rw [Nat.primesLE_eq_filter_range]; decide, Finset.sum_singleton]
  norm_num

/-- Concrete evaluation `ψ(2) = log 2`. -/
theorem chebyshevPsi_two : chebyshevPsi 2 = Real.log 2 := by
  rw [chebyshevPsi_eq_sum_vonMangoldt, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  simp [ArithmeticFunction.vonMangoldt_apply_one,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

/-- Concrete evaluation `θ(5) = log 2 + log 3 + log 5`. -/
theorem chebyshevTheta_five : chebyshevTheta 5 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [chebyshevTheta_eq_sum_primesLE, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num,
    show Nat.primesLE 5 = {2, 3, 5} by rw [Nat.primesLE_eq_filter_range]; decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [add_assoc]

/-- Concrete evaluation `ψ(4) = 2 log 2 + log 3`. -/
theorem chebyshevPsi_four : chebyshevPsi 4 = 2 * Real.log 2 + Real.log 3 := by
  rw [chebyshevPsi_eq_sum_vonMangoldt, show ⌊(4 : ℝ)⌋₊ = 4 by norm_num,
    show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ArithmeticFunction.vonMangoldt_apply_one, ArithmeticFunction.vonMangoldt_apply_prime
      Nat.prime_two, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three,
    show ArithmeticFunction.vonMangoldt 4 = Real.log 2 from by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]; norm_num]; ring

/-! ## Section 2: Legendre–de Polignac Exact Factorial Identity -/

private lemma log_factorial_eq_sum_log (n : ℕ) :
    Real.log (n !) = ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, add_comm]

private lemma sum_log_eq_double_sum_vonMangoldt (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) = ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
      if d * m ≤ n then ArithmeticFunction.vonMangoldt d else 0 := by
  have h1 : ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) = ∑ k ∈ Finset.Icc 1 n,
      ∑ d ∈ Finset.Icc 1 n, if d ∣ k then ArithmeticFunction.vonMangoldt d else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_; have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext d; simp only [Nat.mem_divisors, Finset.mem_filter,
      Finset.mem_Icc, ne_eq, hk_pos.ne', not_false_eq_true, and_true]; exact ⟨fun hd ↦
        ⟨⟨Nat.pos_of_dvd_of_pos hd hk_pos, (Nat.le_of_dvd hk_pos hd).trans
          (Finset.mem_Icc.mp hk).2⟩, hd⟩, (·.2)⟩) fun _ _ ↦ rfl
  rw [h1, Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_; have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  exact (Finset.sum_bij (fun m _ ↦ d * m) (fun m hm ↦ by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨⟨Nat.mul_pos hd_pos hm.1.1, hm.2⟩, dvd_mul_right d m⟩)
    (fun _ _ _ _ h ↦ Nat.mul_left_cancel hd_pos h) (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk; rcases hk.2 with ⟨m, rfl⟩
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; omega
      exact ⟨m, by simp only [Finset.mem_filter, Finset.mem_Icc]; exact
        ⟨⟨hm_pos, Nat.le_trans (Nat.le_mul_of_pos_left m hd_pos) hk.1.2⟩, hk.1.2⟩, rfl⟩)
    fun _ _ ↦ rfl).symm

private lemma log_factorial_eq_sum_div_mul_vonMangoldt (n : ℕ) : Real.log (n !) =
    ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
  rw [log_factorial_eq_sum_log, sum_log_eq_double_sum_vonMangoldt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_; have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, show (Finset.Icc 1 n).filter (d * · ≤ n) = Finset.Icc 1 (n / d) from by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact h2)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (Nat.div_le_self n d)⟩,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp h2⟩⟩,
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Legendre–de Polignac exact factorial identity for natural arguments:
`log(n!) = ∑_{m=1}^{n} ψ(n / m)`. -/
theorem log_factorial_eq_sum_chebyshevPsi (n : ℕ) :
    Real.log (n !) = ∑ m ∈ Finset.Icc 1 n, chebyshevPsi ((n : ℝ) / m) := by
  rw [log_factorial_eq_sum_log, sum_log_eq_double_sum_vonMangoldt]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
  rw [chebyshevPsi_eq_sum_vonMangoldt, Nat.floor_div_eq_div, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext d; simp only [Finset.mem_filter, Finset.mem_Icc]; exact
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, (Nat.le_div_iff_mul_le hm_pos).mpr h2⟩, fun ⟨h1, h2⟩ ↦
      ⟨⟨h1, h2.trans (Nat.div_le_self n m)⟩, (Nat.le_div_iff_mul_le hm_pos).mp h2⟩⟩) fun _ _ ↦ rfl

/-- Real-argument Legendre–de Polignac identity:
for `x ≥ 0`, `log(⌊x⌋₊!) = ∑_{m=1}^{⌊x⌋₊} ψ(x / m)`. -/
theorem log_floor_factorial_eq_sum_chebyshevPsi {x : ℝ} (hx : 0 ≤ x) :
    Real.log (⌊x⌋₊ !) = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, chebyshevPsi (x / m) := by
  rw [log_factorial_eq_sum_chebyshevPsi ⌊x⌋₊]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_nat : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hm).1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_nat
  have hfl : ⌊(⌊x⌋₊ : ℝ) / (m : ℝ)⌋₊ = ⌊x / (m : ℝ)⌋₊ := by
    rw [Nat.floor_div_eq_div]; symm; rw [Nat.floor_eq_iff (div_nonneg hx hm_pos.le)]
    refine ⟨(le_div_iff₀ hm_pos).mpr (le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ m)
      (Nat.floor_le hx)), (div_lt_iff₀ hm_pos).mpr (lt_of_lt_of_le (Nat.lt_floor_add_one x) ?_)⟩
    have := Nat.div_add_mod ⌊x⌋₊ m; have := Nat.mod_lt ⌊x⌋₊ hm_nat; exact_mod_cast (by nlinarith)
  rw [chebyshevPsi_eq_floor ((⌊x⌋₊ : ℝ) / m), chebyshevPsi_eq_floor (x / m), hfl]

/-! ## Section 3: Erdős–Chebyshev Explicit Two-Sided Bounds -/

private lemma choose_two_mul_add_one_le_four_pow (n : ℕ) : (2 * n + 1).choose n ≤ 4 ^ n := by
  have hsymm : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    simpa [two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Nat.choose_symm_add (a := n) (b := n + 1)).symm
  have hsum : (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) ≤ 2 ^ (2 * n + 1) := by
    rw [← Finset.sum_pair (Nat.lt_succ_self n).ne, ← Nat.sum_range_choose (2 * n + 1)]
    exact Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_range.mpr (by omega),
        Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))⟩)
  rw [hsymm, show 2 ^ (2 * n + 1) = 2 * 4 ^ n by rw [pow_succ, pow_mul]; ring] at hsum; omega

private lemma nat_log_sub_le_factorization_choose {p a b : ℕ} (hp : p.Prime) (hab : a ≤ b) :
    Nat.log p (a + b) - Nat.log p b ≤ ((a + b).choose a).factorization p := by
  have hfact : ((a + b).choose a).factorization p = ((Finset.Ico 1 (Nat.log p (a + b) + 1)).filter
      (fun i ↦ p ^ i ≤ a % p ^ i + b % p ^ i)).card := by
    simpa [Nat.add_comm] using Nat.factorization_choose' (p := p) (n := b) (k := a)
      (b := Nat.log p (a + b) + 1) hp (by rw [Nat.add_comm]; exact Nat.lt_succ_self _)
  rw [hfact]; refine (by rw [Nat.card_Ico]; omega : Nat.log p (a + b) - Nat.log p b =
    (Finset.Ico (Nat.log p b + 1) (Nat.log p (a + b) + 1)).card).trans_le
    (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_Ico] at hi; rw [Finset.mem_filter, Finset.mem_Ico]
  have hb_lt : b < p ^ i :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt b) (Nat.pow_le_pow_right hp.pos hi.1)
  have hab_ne : a + b ≠ 0 := by
    intro h0; have : a = 0 ∧ b = 0 := by omega
    simp [this.1, this.2] at hi; omega
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hab hb_lt), Nat.mod_eq_of_lt hb_lt]
  exact ⟨⟨by omega, hi.2⟩, le_trans (Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp hi.2))
    (Nat.pow_log_le_self p hab_ne)⟩

private lemma log_choose_eq_sum_primesLE {m k : ℕ} (hkm : k ≤ m) :
    Real.log ((m.choose k : ℕ) : ℝ) =
      ∑ p ∈ Nat.primesLE m, ((m.choose k).factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ Nat.primesLE m, p ^ (m.choose k).factorization p = m.choose k := by
    rw [Nat.primesLE_eq_filter_range]; conv_rhs => rw [← Nat.prod_pow_factorization_choose m k hkm]
    exact Finset.prod_subset (Finset.filter_subset Nat.Prime (Finset.range (m + 1))) fun p hp h ↦
      by rw [Nat.factorization_eq_zero_of_not_prime (m.choose k)
        (fun hp' ↦ h (Finset.mem_filter.mpr ⟨hp, hp'⟩)), pow_zero]
  have hcast : ((m.choose k : ℕ) : ℝ) =
      ∏ p ∈ Nat.primesLE m, ((p : ℝ) ^ (m.choose k).factorization p) := by
    conv_lhs => rw [← hprod]
    push_cast; rfl
  rw [hcast, Real.log_prod fun p hp ↦
    pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos.ne')]
  exact Finset.sum_congr rfl fun _ _ ↦ Real.log_pow _ _

private lemma chebyshevPsi_sub_le_log_choose {a b : ℕ} (hab : a ≤ b) :
    chebyshevPsi (a + b : ℕ) - chebyshevPsi b ≤ Real.log (((a + b).choose a : ℕ) : ℝ) := by
  rw [chebyshevPsi_apply, chebyshevPsi_apply, Chebyshev.psi_eq_sum_mul_log_prime (a + b),
    Chebyshev.psi_eq_sum_mul_log_prime b, log_choose_eq_sum_primesLE (Nat.le_add_right a b)]
  have hsum_b : ∑ p ∈ Nat.primesLE b, (Nat.log p b : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ Nat.primesLE (a + b), (Nat.log p b : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_subset (Nat.primesLE_mono (Nat.le_add_left b a)) fun p hp hpnot ↦ ?_
    have hlt : b < p := by
      by_contra hle; push Not at hle
      exact hpnot (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hp⟩)
    rw [Nat.log_of_lt hlt, Nat.cast_zero, zero_mul]
  rw [hsum_b, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primesLE hp
  rw [← sub_mul, ← Nat.cast_sub (Nat.log_mono_right (Nat.le_add_left b a))]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast nat_log_sub_le_factorization_choose hp' hab)
    (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))

private lemma chebyshevPsi_nat_le_log_four_mul (m : ℕ) :
    chebyshevPsi m ≤ Real.log 4 * (m : ℝ) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm2 : m < 2
    · rw [chebyshevPsi_eq_zero_of_lt_two (by exact_mod_cast hm2)]; positivity
    · push Not at hm2; rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
      · have hih := ih n (by omega)
        have hinc : chebyshevPsi ((2 * n : ℕ) : ℝ) - chebyshevPsi n ≤
            Real.log (((2 * n).choose n : ℕ) : ℝ) := by
          simpa [two_mul] using chebyshevPsi_sub_le_log_choose (a := n) (b := n) le_rfl
        have hcb : (2 * n).choose n ≤ 4 ^ n :=
          Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_le_four_pow n
        have hlog_le : Real.log (((2 * n).choose n : ℕ) : ℝ) ≤ (n : ℝ) * Real.log 4 :=
          (Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n))
            (by exact_mod_cast hcb)).trans_eq (Real.log_pow 4 n)
        push_cast at hinc ⊢; linarith
      · have hih := ih (n + 1) (by omega)
        have hinc : chebyshevPsi ((2 * n + 1 : ℕ) : ℝ) - chebyshevPsi ((n + 1 : ℕ) : ℝ) ≤
            Real.log (((2 * n + 1).choose n : ℕ) : ℝ) := by
          simpa [show n + (n + 1) = 2 * n + 1 by omega] using
            chebyshevPsi_sub_le_log_choose (a := n) (b := n + 1) (Nat.le_succ n)
        have hlog_le : Real.log (((2 * n + 1).choose n : ℕ) : ℝ) ≤ (n : ℝ) * Real.log 4 :=
          (Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n + 1))
            (by exact_mod_cast choose_two_mul_add_one_le_four_pow n)).trans_eq (Real.log_pow 4 n)
        push_cast at hinc hih ⊢; linarith

/-- Sharp elementary Erdős–Chebyshev upper bound: `ψ(x) ≤ (log 4) x` for all `x ≥ 0`. -/
theorem chebyshevPsi_le_log_four_mul {x : ℝ} (hx : 0 ≤ x) :
    chebyshevPsi x ≤ Real.log 4 * x := by
  rw [chebyshevPsi_eq_floor x]; exact (chebyshevPsi_nat_le_log_four_mul ⌊x⌋₊).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (Real.log_nonneg (by norm_num)))

/-- Sharp elementary Chebyshev upper bound: `θ(x) ≤ (log 4) x` for all `x ≥ 0`. -/
theorem chebyshevTheta_le_log_four_mul {x : ℝ} (hx : 0 ≤ x) :
    chebyshevTheta x ≤ Real.log 4 * x := Chebyshev.theta_le_log4_mul_x hx

/-- Two-sided linear Chebyshev bounds with the sharp upper constant `log 4`:
there exists `c₁ > 0` such that `c₁ x ≤ θ(x) ≤ ψ(x) ≤ (log 4) x` for all `x ≥ 2`. -/
theorem chebyshev_psi_twoSided_linearBounds :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 2 ≤ x →
      c₁ * x ≤ chebyshevTheta x ∧
      chebyshevTheta x ≤ chebyshevPsi x ∧ chebyshevPsi x ≤ Real.log 4 * x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Filter.eventually_atTop.mp
    (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by positivity : 0 < Real.log 2 / 16)).and
    (((isLittleO_log_rpow_atTop one_pos).bound (by positivity : 0 < Real.log 2 / 8)).and
      (Filter.eventually_ge_atTop (8 : ℝ)))) with ⟨X₀, hX₀⟩
  have hX₀_ge : 2 ≤ X₀ := by linarith [(hX₀ X₀ le_rfl).2.2]
  let c₁ : ℝ := min (Real.log 2 / 4) (Real.log 2 / X₀)
  refine ⟨c₁, lt_min (by positivity) (div_pos hlog2_pos (by linarith)), fun x hx ↦
    ⟨?_, chebyshevTheta_le_chebyshevPsi x, chebyshevPsi_le_log_four_mul (by linarith)⟩⟩
  rcases le_or_gt X₀ x with hx_ge | hx_lt
  · rcases hX₀ x hx_ge with ⟨h1, h2, hx8⟩; have hx_pos : 0 < x := by linarith
    have hsqrt_le : 2 * Real.sqrt x * Real.log x ≤ Real.log 2 / 8 * x := by
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), ← Real.sqrt_eq_rpow] at h1
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by
        rw [mul_assoc, mul_left_comm (Real.sqrt x) _ (Real.sqrt x), Real.mul_self_sqrt hx_pos.le]
        ring)
    have hlogx2_le : Real.log (x + 2) ≤ Real.log 2 / 4 * x := by
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.rpow_one,
        Real.norm_of_nonneg hx_pos.le] at h2
      have := (Real.log_le_log (by linarith) (by linarith : x + 2 ≤ 2 * x)).trans_eq
        (Real.log_mul (by norm_num) hx_pos.ne')
      linarith [show Real.log 2 ≤ Real.log 2 / 8 * x by nlinarith]
    have hcheb := Chebyshev.theta_ge' (by linarith : 1 ≤ x); rw [chebyshevTheta_apply]
    linarith [mul_le_mul_of_nonneg_right (min_le_left (Real.log 2 / 4) (Real.log 2 / X₀))
      hx_pos.le, show (x - 1) * Real.log 2 ≥ 3 / 4 * Real.log 2 * x by nlinarith]
  · have hmono : Real.log 2 ≤ chebyshevTheta x := chebyshevTheta_two ▸ chebyshevTheta_mono hx
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
      ((mul_le_mul_of_nonneg_left hx_lt.le (div_nonneg hlog2_pos.le (by linarith))).trans
        ((div_mul_cancel₀ _ (by linarith)).le.trans hmono))

/-! ## Section 4: Bertrand's Postulate -/

/-- Bertrand's postulate: for every `n ≥ 1`, there exists a prime `p` with `n < p ≤ 2n`. -/
theorem bertrand_exists_prime {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n :=
  Nat.exists_prime_lt_and_le_two_mul n (by omega)

/-- Prime-counting formulation of Bertrand's postulate: `π(n) < π(2n)` for every `n ≥ 1`. -/
theorem primeCounting_two_mul_gt {n : ℕ} (hn : 1 ≤ n) :
    Nat.primeCounting n < Nat.primeCounting (2 * n) := by
  rcases bertrand_exists_prime hn with ⟨p, hp, hnp, hp2n⟩
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_lt_card (Finset.ssubset_def.mpr ⟨Nat.primesLE_mono (by omega), fun hsub ↦
    Nat.not_lt.mpr (Nat.le_of_mem_primesLE (hsub (Nat.mem_primesLE.mpr ⟨hp2n, hp⟩))) hnp⟩)

/-! ## Section 5: Abel Partial Summation and Chebyshev Bounds for `π(x)` -/

private lemma abel_inv_log (c : ℕ → ℝ) (hc0 : c 0 = 0) (hc1 : c 1 = 0) (x : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k =
      (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k) / Real.log x +
        ∫ t in Set.Ioc 2 x, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) / (t * Real.log t ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  have hf_hasDeriv : ∀ t ∈ Set.Icc (2 : ℝ) x, HasDerivAt f (-(t * Real.log t ^ 2)⁻¹) t :=
    fun t ht ↦ by
      convert (Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).inv
        (Real.log_pos (by linarith [ht.1])).ne' using 1; field_simp
  have hf_cont : ContinuousOn (fun t : ℝ ↦ -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 x) :=
    ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_id.mul
      ((Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (by linarith [ht.1])).pow 2))
      fun t ht ↦ mul_ne_zero (by linarith [ht.1])
        (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'))
  have habel := sum_mul_eq_sub_integral_mul₁ (f := f) (c := c) hc0 hc1 x
    (fun t ht ↦ (hf_hasDeriv t ht).differentiableAt) ((hf_cont.integrableOn_Icc).congr_fun
      (fun t ht ↦ (hf_hasDeriv t ht).deriv.symm) measurableSet_Icc)
  rw [show ∫ t in Set.Ioc 2 x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -(∫ t in Set.Ioc 2 x, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) / (t * Real.log t ^ 2)) from by
    rw [← MeasureTheory.integral_neg]; refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      fun t ht ↦ ?_; rw [(hf_hasDeriv t ⟨ht.1.le, ht.2⟩).deriv]; ring,
    show f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k =
      (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k) / Real.log x by dsimp [f]; ring] at habel; linarith

/-- Abel partial summation expressing `π(⌊x⌋₊)` in terms of `θ`:
for `x ≥ 2`, `π(⌊x⌋₊) = θ(x) / log x + ∫_{t ∈ (2, x]} θ(t) / (t (log t)²)\,dt`. -/
theorem primeCounting_eq_chebyshevTheta_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) =
      chebyshevTheta x / Real.log x +
        ∫ t in Set.Ioc 2 x, chebyshevTheta t / (t * Real.log t ^ 2) := by
  rw [chebyshevTheta_def, Chebyshev.primeCounting_eq_theta_div_log_add_integral hx,
    intervalIntegral.integral_of_le hx]

/-- Chebyshev's two-sided bounds on the prime-counting function `π(⌊x⌋₊)`:
there exist `c₁, c₂ > 0` such that `c₁ x / log x ≤ π(⌊x⌋₊) ≤ c₂ x / log x` for all `x ≥ 2`. -/
theorem primeCounting_twoSided_chebyshevBounds :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ x : ℝ, 2 ≤ x →
      c₁ * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ c₂ * x / Real.log x := by
  rcases chebyshev_psi_twoSided_linearBounds with ⟨c₁, hc₁, hbounds⟩
  refine ⟨c₁, hc₁, 2 * Real.log 4 + 2, by positivity, fun x hx ↦
    ⟨(div_le_iff₀ (Real.log_pos (by linarith))).mpr
      (le_trans (hbounds x hx).1 (Chebyshev.theta_le_pi_mul_log' x)), ?_⟩⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_le_log4_mul_div (by linarith : 1 < x)
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
  have h1 : Real.log 4 * x / Real.log (Real.sqrt x) = 2 * Real.log 4 * x / Real.log x := by
    rw [hlog_sqrt]; field_simp [hlog_pos.ne']
  have hsqrt_le : Real.sqrt x ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hlog_pos]
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos, hlog_sqrt]
    exact (mul_le_mul_of_nonneg_left hlog_le hsqrt_pos.le).trans_eq
      (by rw [mul_left_comm, Real.mul_self_sqrt (by linarith)])
  rw [show (2 * Real.log 4 + 2) * x / Real.log x =
    2 * Real.log 4 * x / Real.log x + 2 * x / Real.log x by ring]; linarith

/-! ## Section 6: Mertens's First, Second, and Third Theorems -/

private lemma mul_log_sub_self_le_log_factorial (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n !) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlog_step : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        rwa [Real.log_div hn1_pos.ne' hn_pos.ne',
          show ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) by field_simp; ring] at h
      have hmul := (mul_le_mul_of_nonneg_left hlog_step hn_pos.le).trans_eq
        (mul_one_div_cancel hn_pos.ne')
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]; nlinarith

private lemma log_factorial_le_mul_log (n : ℕ) :
    Real.log (n !) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · rw [log_factorial_eq_sum_log]
    have hle : ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ≤
        ∑ _k ∈ Finset.Icc 1 n, Real.log (n : ℝ) := Finset.sum_le_sum fun k hk ↦ Real.log_le_log
      (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hk).1)
      (by exact_mod_cast (Finset.mem_Icc.mp hk).2)
    exact hle.trans_eq (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])

private lemma sum_Icc_two_inv_pow_eq (p M : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.Icc 2 M, ((p : ℝ) ^ k)⁻¹ =
      ((p : ℝ) * ((p : ℝ) - 1))⁻¹ - ((p : ℝ) ^ max 1 M * ((p : ℝ) - 1))⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < p))
  induction M with
  | zero => simp
  | succ m ihm =>
    rcases Nat.lt_or_ge m 1 with hm | hm
    · rw [Nat.lt_one_iff.mp hm]; simp
    · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ihm, Nat.max_eq_right hm,
        Nat.max_eq_right (Nat.le_succ_of_le hm), pow_succ]
      field_simp [hp_pos.ne', hp1_pos.ne', pow_ne_zero m hp_pos.ne']; ring

private lemma sum_Icc_telescope_inv_sqrt (n : ℕ) :
    ∑ k ∈ Finset.Icc 3 n, ((Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (k : ℝ))⁻¹) ≤ 3 / 4 := by
  have hformula : ∀ m : ℕ, ∑ k ∈ Finset.Icc 3 m, ((Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ -
      (Real.sqrt (k : ℝ))⁻¹) = if m < 3 then 0 else (Real.sqrt 2)⁻¹ - (Real.sqrt (m : ℝ))⁻¹ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rcases lt_trichotomy m 2 with hm | rfl | hm
      · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]; split_ifs <;> [rfl; omega]
      · simp
      · rw [Finset.sum_Icc_succ_top (by omega), ih]; split_ifs <;> try omega
        simp only [Nat.add_sub_cancel]; push_cast; ring
  have hsqrt2 : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
    have h4 : 4 ≤ 3 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2,
      show (3 * Real.sqrt 2) ^ 2 = 18 by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
  rw [hformula n]; split_ifs <;> [norm_num; linarith [inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ))]]

private lemma sum_vonMangoldt_div_sub_primesLE_le {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
          (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) ∧
    (∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
        (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) ≤ 5 := by
  let M : ℕ := ⌊Real.log (n : ℝ) / Real.log 2⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by
    exact_mod_cast (one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn : (2 : ℝ) ≤ n)))
  have hIcc1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hpp : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) =
      (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) +
        ∑ k ∈ Finset.Icc 2 M, ∑ p ∈ Finset.Ioc 0 ⌊(n : ℝ) ^ (1 / (k : ℝ))⌋₊ with p.Prime,
          Real.log (p : ℝ) / (p : ℝ) ^ k := by
    rw [show ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) =
        ∑ d ∈ Finset.Ioc 0 ⌊(n : ℝ)⌋₊ with IsPrimePow d,
          ArithmeticFunction.vonMangoldt d / (d : ℝ) from by
      rw [Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc, zero_add, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs with hd <;> [rfl; rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hd, zero_div]],
      Chebyshev.sum_PrimePow_eq_sum_sum _ (Nat.cast_nonneg n), hIcc1, Finset.sum_insert (by simp)]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun p hp ↦ ?_)
    · rw [Nat.cast_one, div_one, Real.rpow_one, Nat.floor_natCast,
        ← Nat.primesLE_eq_filter_Ioc_zero]
      exact Finset.sum_congr rfl fun p hp ↦ by
        rw [pow_one, ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
    · rw [ArithmeticFunction.vonMangoldt_apply_pow (by have := (Finset.mem_Icc.mp hk).1; omega),
        ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2, Nat.cast_pow]
  rw [hpp, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
  have hle_sum : ∑ k ∈ Finset.Icc 2 M, ∑ p ∈ Finset.Ioc 0 ⌊(n : ℝ) ^ (1 / (k : ℝ))⌋₊ with p.Prime,
        Real.log (p : ℝ) / (p : ℝ) ^ k ≤
      ∑ p ∈ Nat.primesLE n, ∑ k ∈ Finset.Icc 2 M, Real.log (p : ℝ) / (p : ℝ) ^ k := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 1 ≤ k)
    have hpow := Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)
      (div_le_one_of_le₀ hk1 (by positivity))
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.floor_le_floor hpow).trans_eq (Nat.floor_natCast n) |>.trans' hp.1.2, hp.2⟩
  have hgeom : ∑ p ∈ Nat.primesLE n, ∑ k ∈ Finset.Icc 2 M, Real.log (p : ℝ) / (p : ℝ) ^ k ≤
      ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp' := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
    simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by linarith))
    rw [sum_Icc_two_inv_pow_eq p M hp'.two_le]
    linarith [inv_nonneg.mpr (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ p) (max 1 M))
      (by linarith : 0 ≤ (p : ℝ) - 1))]
  have hsum_full : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ k ∈ insert 2 (Finset.Icc 3 n), Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
      have := (Nat.prime_of_mem_primesLE hp).two_le; have := Nat.le_of_mem_primesLE hp
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega) fun k hk _ ↦ by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
        simp only [Finset.mem_insert, Finset.mem_Icc] at hk
        exact_mod_cast (by rcases hk with rfl | ⟨_, _⟩ <;> omega : 2 ≤ k)
      exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hterm_ge3 : ∑ k ∈ Finset.Icc 3 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      6 * ∑ k ∈ Finset.Icc 3 n, ((Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (k : ℝ))⁻¹) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_nat : 3 ≤ k := (Finset.mem_Icc.mp hk).1; have hk3 : (3 : ℝ) ≤ k := by
      exact_mod_cast hk_nat
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    let s1 : ℝ := Real.sqrt ((k - 1 : ℕ) : ℝ); let s2 : ℝ := Real.sqrt (k : ℝ)
    have hs1 : 0 < s1 := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k - 1))
    have hs2 : 0 < s2 := Real.sqrt_pos.mpr hk_pos
    have hs1_sq : s1 ^ 2 = (k : ℝ) - 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hs2_sq : s2 ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have hstep1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 3 * ((k : ℝ) * s2)⁻¹ := by
      have hlog_le : Real.log (k : ℝ) ≤ 2 * s2 := by
        linarith [Real.log_sqrt hk_pos.le, Real.log_le_sub_one_of_pos hs2]
      exact (div_le_div₀ (by positivity) hlog_le (by positivity)
        (by nlinarith : (2 : ℝ) / 3 * (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1))).trans_eq
        (by field_simp [hk_pos.ne', hs2.ne']; rw [hs2_sq])
    have hid : s1⁻¹ - s2⁻¹ = (s1 * s2 * (s2 + s1))⁻¹ := by
      have hdiff : (s2 - s1) * (s2 + s1) = 1 := by nlinarith [hs1_sq, hs2_sq]
      rw [show s1⁻¹ - s2⁻¹ = ((s2 - s1) * (s2 + s1)) / (s1 * s2 * (s2 + s1)) from by
        field_simp [hs1.ne', hs2.ne', (by linarith : s2 + s1 ≠ 0)], hdiff, one_div]
    have hden : s1 * s2 * (s2 + s1) ≤ 2 * ((k : ℝ) * s2) := by
      have hs12 := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1 : ((k - 1 : ℕ) : ℝ) ≤ k)
      have : s2 * s2 * s2 = (k : ℝ) * s2 := by rw [← hs2_sq]; ring
      nlinarith [mul_le_mul_of_nonneg_right hs12 hs2.le]
    have hinv : (2 * ((k : ℝ) * s2))⁻¹ ≤ s1⁻¹ - s2⁻¹ := hid ▸ inv_anti₀ (by positivity) hden
    linarith [show (2 * ((k : ℝ) * s2))⁻¹ = 2⁻¹ * ((k : ℝ) * s2)⁻¹ by ring]
  exact (((hle_sum.trans hgeom).trans hsum_full).trans_eq (Finset.sum_insert (by simp))).trans
    (by linarith [sum_Icc_telescope_inv_sqrt n,
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)] :
        Real.log (2 : ℝ) / ((2 : ℝ) * ((2 : ℝ) - 1)) ≤ 1 / 2)])

/-- Mertens's first theorem in explicit form:
for every `x ≥ 2`, `|∑_{p ≤ x} (log p) / p - log x| ≤ 7`. -/
theorem mertensFirst_explicit {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ 7 := by
  let N : ℕ := ⌊x⌋₊; have hN2 : 2 ≤ N := Nat.le_floor hx
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let T : ℝ := ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)
  have hT_bounds : (N : ℝ) * T - chebyshevPsi N ≤ Real.log (N !) ∧
      Real.log (N !) ≤ (N : ℝ) * T := by
    rw [log_factorial_eq_sum_div_mul_vonMangoldt, chebyshevPsi_eq_sum_vonMangoldt,
      Nat.floor_natCast, show (N : ℝ) * T =
        ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / d) * ArithmeticFunction.vonMangoldt d from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← Finset.sum_sub_distrib]
    refine ⟨Finset.sum_le_sum fun d hd ↦ ?_, Finset.sum_le_sum fun d hd ↦ ?_⟩
    · have hd_nat : 0 < d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_nat
      have hlt : (N : ℝ) / (d : ℝ) - 1 < ((N / d : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
        have := Nat.div_add_mod N d; have := Nat.mod_lt N hd_nat; exact_mod_cast (by nlinarith)
      linarith [mul_le_mul_of_nonneg_right hlt.le (ArithmeticFunction.vonMangoldt_nonneg (n := d))]
    · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by exact_mod_cast (Finset.mem_Icc.mp hd).1 :
        (0 : ℝ) < d)).mpr (by exact_mod_cast Nat.div_mul_le_self N d))
        (ArithmeticFunction.vonMangoldt_nonneg (n := d))
  have hT_range : Real.log (N : ℝ) - 1 ≤ T ∧ T ≤ Real.log (N : ℝ) + Real.log 4 :=
    ⟨(mul_le_mul_iff_of_pos_left hN_pos).mp (by linarith [mul_log_sub_self_le_log_factorial N]),
      (mul_le_mul_iff_of_pos_left hN_pos).mp
        (by linarith [log_factorial_le_mul_log N, chebyshevPsi_le_log_four_mul hN_pos.le])⟩
  have hTS := sum_vonMangoldt_div_sub_primesLE_le hN2
  have hlog_x_N : 0 ≤ Real.log x - Real.log (N : ℝ) ∧ Real.log x - Real.log (N : ℝ) ≤ 1 / 2 := by
    refine ⟨sub_nonneg.mpr (Real.log_le_log hN_pos (Nat.floor_le (by linarith))), ?_⟩
    rw [← Real.log_div (by linarith) hN_pos.ne']
    have h2 : x / (N : ℝ) - 1 ≤ 1 / (N : ℝ) := by
      rw [div_sub_one hN_pos.ne']
      exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one x]) hN_pos.le
    linarith [Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x) hN_pos),
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN2 : (2 : ℝ) ≤ N)]
  rw [abs_le]; constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private noncomputable def mertensFirstSum (t : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) / (p : ℝ)

private noncomputable def mertensFirstRem (t : ℝ) : ℝ := mertensFirstSum t - Real.log t

private lemma integrableOn_mertensFirstRem_div_Ioi {a : ℝ} (ha : 2 ≤ a) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ mertensFirstRem t / (t * Real.log t ^ 2)) (Set.Ioi a) := by
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦
      mertensFirstRem t / (t * Real.log t ^ 2)) (MeasureTheory.volume.restrict (Set.Ioi a)) :=
    ((((measurable_from_top (f := fun n : ℕ ↦ ∑ p ∈ Nat.primesLE n,
      Real.log (p : ℝ) / (p : ℝ))).comp (Monotone.measurable fun _ _ h ↦
        Nat.floor_mono h)).sub Real.measurable_log).div
      (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable
  refine ((integrableOn_inv_div_log_sq_Ioi (by linarith)).const_mul 7).mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := le_trans ha (le_of_lt (Set.mem_Ioi.mp ht))
  rw [Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos (by linarith) (pow_pos (Real.log_pos (by linarith)) 2)),
    show 7 * (t⁻¹ / Real.log t ^ 2) = 7 / (t * Real.log t ^ 2) by ring]
  exact div_le_div_of_nonneg_right (mertensFirst_explicit ht2) (by positivity)

/-- The Meissel–Mertens constant `M = lim_{x → ∞} (∑_{p ≤ x} 1 / p - log log x)`. -/
noncomputable def meisselMertensConst : ℝ :=
  1 - Real.log (Real.log 2) + ∫ t in Set.Ioi (2 : ℝ), mertensFirstRem t / (t * Real.log t ^ 2)

private lemma sum_inv_primesLE_sub_log_log_sub_const {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - meisselMertensConst =
      mertensFirstRem x / Real.log x -
        ∫ t in Set.Ioi x, mertensFirstRem t / (t * Real.log t ^ 2) := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = mertensFirstSum t := fun t ↦ by
    rw [mertensFirstSum, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  have habel := abel_inv_log c (by simp [c]) (by simp [c]) x
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ) := by
    rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.Prime
    · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk.one_lt
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.pos
      simp only [c, hk, ↓reduceIte]; field_simp [(Real.log_pos hk1).ne', hk_pos.ne']
    · simp [c, hk]
  rw [hlhs, hsum_c x] at habel
  have hcont : ContinuousOn (fun t : ℝ ↦ (t * Real.log t)⁻¹) (Set.Icc 2 x) :=
    ContinuousOn.inv₀ (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦
      ne_of_gt (lt_of_lt_of_le (by norm_num) ht.1))) fun t ht ↦ mul_ne_zero
        (ne_of_gt (lt_of_lt_of_le (by norm_num) ht.1))
        (Real.log_pos (lt_of_lt_of_le (by norm_num) ht.1)).ne'
  have hint_log :
      ∫ t in Set.Ioc 2 x, (t * Real.log t)⁻¹ = Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Real.log (Real.log t))
      (fun t ht ↦ ?_) ((Set.uIcc_of_le hx).symm ▸ hcont).intervalIntegrable
    rw [Set.uIcc_of_le hx] at ht; have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_pos := Real.log_pos (by linarith [ht.1] : 1 < t)
    convert (Real.hasDerivAt_log ht_pos.ne').log hlog_pos.ne' using 1
    field_simp [ht_pos.ne', hlog_pos.ne']
  have hint_Ioc := (integrableOn_mertensFirstRem_div_Ioi (by norm_num : (2 : ℝ) ≤ 2)).mono_set
    (Set.Ioc_subset_Ioi_self : Set.Ioc 2 x ⊆ Set.Ioi 2)
  have hint_sum : ∫ t in Set.Ioc 2 x, mertensFirstSum t / (t * Real.log t ^ 2) =
      (∫ t in Set.Ioc 2 x, (t * Real.log t)⁻¹) +
        ∫ t in Set.Ioc 2 x, mertensFirstRem t / (t * Real.log t ^ 2) := by
    rw [← MeasureTheory.integral_add (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      hint_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    dsimp [Pi.add_def, mertensFirstRem]
    field_simp [(by linarith [ht.1] : t ≠ 0), (Real.log_pos (by linarith [ht.1] : 1 < t)).ne']; ring
  have hint_union : ∫ t in Set.Ioi (2 : ℝ), mertensFirstRem t / (t * Real.log t ^ 2) =
      (∫ t in Set.Ioc 2 x, mertensFirstRem t / (t * Real.log t ^ 2)) +
        ∫ t in Set.Ioi x, mertensFirstRem t / (t * Real.log t ^ 2) := by
    rw [← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc
      (integrableOn_mertensFirstRem_div_Ioi hx), Set.Ioc_union_Ioi_eq_Ioi hx]
  have hm_sum : mertensFirstSum x / Real.log x = 1 + mertensFirstRem x / Real.log x := by
    rw [mertensFirstRem, sub_div, div_self (Real.log_pos (by linarith)).ne']; ring
  simp_rw [hsum_c] at habel
  rw [habel, hm_sum, hint_sum, hint_log, meisselMertensConst, hint_union]; ring

/-- Mertens's second theorem in explicit form:
for every `x ≥ 2`, `|∑_{p ≤ x} 1 / p - log log x - M| ≤ 15 / log x`. -/
theorem mertensSecond_explicit {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) -
      meisselMertensConst| ≤ 15 / Real.log x := by
  rw [sum_inv_primesLE_sub_log_log_sub_const hx]
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hterm1 : |mertensFirstRem x / Real.log x| ≤ 7 / Real.log x := by
    rw [abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right (mertensFirst_explicit hx) hlog_pos.le
  have hint_bound : |∫ t in Set.Ioi x, mertensFirstRem t / (t * Real.log t ^ 2)| ≤
      7 / Real.log x := by
    refine MeasureTheory.abs_integral_le_integral_abs.trans ((MeasureTheory.setIntegral_mono_on
      (integrableOn_mertensFirstRem_div_Ioi hx).abs
      ((integrableOn_inv_div_log_sq_Ioi (by linarith)).const_mul 7) measurableSet_Ioi
      fun t ht ↦ ?_).trans_eq (by
        rw [MeasureTheory.integral_const_mul, integral_inv_div_log_sq_Ioi (by linarith)]; ring))
    have ht2 : 2 ≤ t := le_trans hx (le_of_lt (Set.mem_Ioi.mp ht))
    rw [abs_div, abs_of_pos (mul_pos (by linarith) (pow_pos (Real.log_pos (by linarith)) 2)),
      show 7 * (t⁻¹ / Real.log t ^ 2) = 7 / (t * Real.log t ^ 2) by ring]
    exact div_le_div_of_nonneg_right (mertensFirst_explicit ht2) (by positivity)
  exact (abs_sub _ _).trans ((add_le_add hterm1 hint_bound).trans
    ((by ring : 7 / Real.log x + 7 / Real.log x = 14 / Real.log x).symm ▸
      div_le_div_of_nonneg_right (by norm_num) hlog_pos.le))

/-- Limit characterization of `meisselMertensConst`. -/
theorem meisselMertensConst_tendsto :
    Filter.Tendsto
      (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x))
      Filter.atTop (nhds meisselMertensConst) := by
  have hzero : Filter.Tendsto (fun x : ℝ ↦ 15 / Real.log x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  rw [Metric.tendsto_nhds] at hzero ⊢; intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hzero ε hε] with x hx hdist
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by norm_num)
    (Real.log_pos (by linarith)))] at hdist
  rw [Real.dist_eq]; exact lt_of_le_of_lt (mertensSecond_explicit hx) hdist

/-- Combined statement of Mertens's first and second theorems for logarithmically weighted
and reciprocal prime sums. -/
theorem mertensFirstSecond_logPrimeSums :
    (∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ 7) ∧
    ∃ M : ℝ,
      (∀ x : ℝ, 2 ≤ x →
        |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - M| ≤
          15 / Real.log x) ∧
      Filter.Tendsto
        (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x))
        Filter.atTop (nhds M) :=
  ⟨fun _ hx ↦ mertensFirst_explicit hx, meisselMertensConst,
    fun _ hx ↦ mertensSecond_explicit hx, meisselMertensConst_tendsto⟩

private lemma neg_log_one_sub_sub_nonneg {u : ℝ} (hu1 : u < 1) : 0 ≤ -Real.log (1 - u) - u := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - u)]

private lemma neg_log_one_sub_sub_le {u : ℝ} (hu1 : u < 1) :
    -Real.log (1 - u) - u ≤ u ^ 2 / (1 - u) := by
  have h1u : 0 < 1 - u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u); rw [Real.log_inv] at h
  linarith [show (1 - u)⁻¹ - 1 - u = u ^ 2 / (1 - u) by field_simp [h1u.ne']; ring]

private lemma neg_log_one_sub_sub_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    -Real.log (1 - a) - a ≤ -Real.log (1 - b) - b := by
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  have hdiv := Real.log_le_sub_one_of_pos (div_pos hb1 ha1)
  rw [Real.log_div hb1.ne' ha1.ne', div_sub_one ha1.ne'] at hdiv
  linarith [le_div_self (by linarith : 0 ≤ b - a) ha1 (by linarith : 1 - a ≤ 1),
    show (1 - b - (1 - a)) / (1 - a) = -((b - a) / (1 - a)) by ring]

private lemma summable_rpow_neg_primes {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-s)) :=
  ((Real.summable_nat_rpow_inv.mpr hs).subtype Nat.Prime).congr fun p ↦ by
    rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]

private lemma summable_defect_primes :
    Summable (fun p : Nat.Primes ↦ -Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) := by
  have hp2 : ∀ p : Nat.Primes, (2 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p ↦ by exact_mod_cast p.2.two_le
  have hinv : Summable (fun p : Nat.Primes ↦ (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))⁻¹) :=
    ((summable_rpow_neg_primes (by norm_num : (1 : ℝ) < 2)).mul_left 2).of_nonneg_of_le
      (fun p ↦ inv_nonneg.mpr (mul_nonneg (by linarith [hp2 p]) (by linarith [hp2 p])))
      fun p ↦ by
        have hle := inv_anti₀ (by have := hp2 p; positivity)
          (by nlinarith [hp2 p] : ((p : ℝ) ^ 2) / 2 ≤ p * (p - 1))
        rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
        linarith [show (((p : ℝ) ^ 2) / 2)⁻¹ = 2 * ((p : ℝ) ^ 2)⁻¹ by ring]
  refine hinv.of_nonneg_of_le
    (fun p ↦ neg_log_one_sub_sub_nonneg (inv_lt_one_of_one_lt₀ (by linarith [hp2 p]))) fun p ↦ ?_
  have hle := neg_log_one_sub_sub_le (inv_lt_one_of_one_lt₀ (by linarith [hp2 p] : 1 < (p : ℝ)))
  have heq : (((p : ℕ) : ℝ)⁻¹) ^ 2 / (1 - ((p : ℕ) : ℝ)⁻¹) =
      (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))⁻¹ := by
    field_simp [(by linarith [hp2 p] : (p : ℝ) ≠ 0), (by linarith [hp2 p] : (p : ℝ) - 1 ≠ 0)]
  linarith

private lemma summable_neg_log_one_sub_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes ↦ -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) := by
  have hp2 : ∀ p : Nat.Primes, (2 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p ↦ by exact_mod_cast p.2.two_le
  refine ((summable_rpow_neg_primes hs).mul_left 2).of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · have hu := Real.rpow_lt_one_of_one_lt_of_neg
      (by linarith [hp2 p] : (1 : ℝ) < p) (by linarith : -s < 0)
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - ((p : ℕ) : ℝ) ^ (-s)),
      Real.rpow_nonneg (Nat.cast_nonneg (p : ℕ)) (-s)]
  · have hu_le : ((p : ℕ) : ℝ) ^ (-s) ≤ 1 / 2 :=
      ((Real.rpow_le_rpow_of_exponent_le (by linarith [hp2 p]) (by linarith)).trans_eq
        (Real.rpow_neg_one _)).trans
        (by simpa [one_div] using one_div_le_one_div_of_le (by norm_num) (hp2 p))
    have hpos : 0 < 1 - ((p : ℕ) : ℝ) ^ (-s) := by linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at h
    have hdiv : (1 - ((p : ℕ) : ℝ) ^ (-s))⁻¹ - 1 ≤ 2 * ((p : ℕ) : ℝ) ^ (-s) := by
      rw [show (1 - ((p : ℕ) : ℝ) ^ (-s))⁻¹ - 1 = ((p : ℕ) : ℝ) ^ (-s) /
        (1 - ((p : ℕ) : ℝ) ^ (-s)) by field_simp [hpos.ne']; ring, div_le_iff₀ hpos]
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (p : ℕ)) (-s)]
    exact le_trans h hdiv

private lemma tendsto_sum_primesLE_of_summable (g : ℕ → ℝ)
    (hg : Summable (fun p : Nat.Primes ↦ g p)) : Filter.Tendsto
      (fun n : ℕ ↦ ∑ p ∈ Nat.primesLE n, g p) Filter.atTop (nhds (∑' p : Nat.Primes, g p)) :=
  (hg.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun S ↦ ⟨S.sup Subtype.val, fun _ hn p hp ↦
    Finset.mem_subtype.mpr (Nat.mem_primesLE.mpr ⟨le_trans (Finset.le_sup hp) hn, p.2⟩)⟩)).congr
      fun _ ↦ Finset.sum_subtype_of_mem g fun _ hp ↦ Nat.prime_of_mem_primesLE hp

private lemma tendsto_sum_primesBelow_of_summable (g : ℕ → ℝ)
    (hg : Summable (fun p : Nat.Primes ↦ g p)) : Filter.Tendsto
      (fun n : ℕ ↦ ∑ p ∈ Nat.primesBelow n, g p) Filter.atTop (nhds (∑' p : Nat.Primes, g p)) :=
  (hg.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun S ↦ ⟨S.sup Subtype.val + 1,
    fun _ hn p hp ↦ Finset.mem_subtype.mpr (Nat.mem_primesBelow.mpr
      ⟨lt_of_le_of_lt (Finset.le_sup hp) (by omega), p.2⟩)⟩)).congr fun _ ↦
    Finset.sum_subtype_of_mem g fun _ hp ↦ Nat.prime_of_mem_primesBelow hp

private noncomputable def rpowHom (s : ℝ) (hs : s ≠ 0) : ℕ →*₀ ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_zero' := by simp [neg_ne_zero.mpr hs]
  map_one' := by simp
  map_mul' m n := by rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

private lemma tsum_neg_log_one_sub_rpow_eq_log_zeta {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) =
      Real.log (∑' n : ℕ, (n : ℝ) ^ (-s)) := by
  have hs0 : s ≠ 0 := by linarith
  have hf_sum : Summable (fun n : ℕ ↦ ‖rpowHom s hs0 n‖) :=
    (Real.summable_nat_rpow_inv.mpr hs).congr fun n ↦ by
      change ((n : ℝ) ^ s)⁻¹ = ‖(n : ℝ) ^ (-s)‖
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        Real.rpow_neg (Nat.cast_nonneg n)]
  have hzeta_ge : 1 ≤ ∑' n : ℕ, rpowHom s hs0 n := by
    simpa [rpowHom] using hf_sum.of_norm.le_tsum 1
      (fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-s))
  have hprod_log : ∀ N : ℕ, Real.log (∏ p ∈ Nat.primesBelow N, (1 - rpowHom s hs0 p)⁻¹) =
      ∑ p ∈ Nat.primesBelow N, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) := fun N ↦ by
    refine (Real.log_prod fun p hp ↦ ?_).trans (Finset.sum_congr rfl fun _ _ ↦ Real.log_inv _)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg (by linarith : (1 : ℝ) < p) (by linarith : -s < 0)
    exact inv_ne_zero (by change 1 - (p : ℝ) ^ (-s) ≠ 0; linarith)
  exact tendsto_nhds_unique (tendsto_sum_primesBelow_of_summable
    (fun p : ℕ ↦ -Real.log (1 - (p : ℝ) ^ (-s))) (summable_neg_log_one_sub_rpow hs))
    (((Real.continuousAt_log (by linarith)).tendsto.comp
      (EulerProduct.eulerProduct_completely_multiplicative hf_sum)).congr hprod_log)

private lemma zeta_rpow_bounds {s : ℝ} (hs : 1 < s) :
    (s - 1)⁻¹ ≤ (∑' n : ℕ, (n : ℝ) ^ (-s)) ∧ (∑' n : ℕ, (n : ℝ) ^ (-s)) ≤ 1 + (s - 1)⁻¹ := by
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s)) :=
    (Real.summable_nat_rpow_inv.mpr hs).congr fun n ↦ (Real.rpow_neg (Nat.cast_nonneg n) s).symm
  have hanti : ∀ M : ℕ, 1 ≤ M →
      AntitoneOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc ((1 : ℕ) : ℝ) (M : ℝ)) := fun _ _ _ hx _ _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℕ)) hx.1)
      hxy (by linarith)
  have hint_val : ∀ M : ℕ, 1 ≤ M →
      ∫ t in ((1 : ℕ) : ℝ)..(M : ℝ), t ^ (-s) = (1 - (M : ℝ) ^ (1 - s)) / (s - 1) := fun M hM ↦ by
    have h0 : (0 : ℝ) ∉ Set.uIcc ((1 : ℕ) : ℝ) (M : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hM)]
      exact fun h ↦ by have h1 : ((1 : ℕ) : ℝ) ≤ 0 := h.1; norm_num at h1
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), Nat.cast_one, Real.one_rpow]
    have h1s : -s + 1 ≠ 0 := by linarith
    rw [show -s + 1 = 1 - s by ring] at h1s ⊢; field_simp [h1s, (by linarith : s - 1 ≠ 0)]; ring
  have hlow_ev : ∀ M : ℕ, 1 ≤ M →
      (1 - (M : ℝ) ^ (1 - s)) / (s - 1) ≤ ∑ k ∈ Finset.range M, (k : ℝ) ^ (-s) := fun M hM ↦ by
    have hle := (hanti M hM).integral_le_sum_Ico hM; rw [hint_val M hM] at hle
    refine hle.trans_eq (Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
      (Finset.mem_Ico.mp hk).2) fun k hk hnot ↦ ?_)
    obtain rfl : k = 0 := by simp only [Finset.mem_range, Finset.mem_Ico] at hk hnot; omega
    simp [Real.zero_rpow (show -s ≠ 0 by linarith)]
  have hup_ev : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.range (M + 1), (k : ℝ) ^ (-s) ≤ 1 + (s - 1)⁻¹ := fun M hM ↦ by
    have hle := (hanti M hM).sum_le_integral_Ico hM; rw [hint_val M hM] at hle
    have hsplit : ∑ k ∈ Finset.range (M + 1), (k : ℝ) ^ (-s) =
        1 + ∑ i ∈ Finset.Ico 1 M, ((i + 1 : ℕ) : ℝ) ^ (-s) := by
      rw [Finset.sum_range_succ' _ M, Nat.cast_zero, Real.zero_rpow (by linarith), add_zero,
        Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hM]; simp
    have hdiv : (1 - (M : ℝ) ^ (1 - s)) / (s - 1) ≤ (s - 1)⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity)
        (by linarith [Real.rpow_nonneg (Nat.cast_nonneg M) (1 - s)])
    linarith
  have htend_int : Filter.Tendsto (fun M : ℕ ↦ (1 - (M : ℝ) ^ (1 - s)) / (s - 1))
      Filter.atTop (nhds ((s - 1)⁻¹)) := by
    simpa [Function.comp_def, neg_sub, one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_rpow_neg_atTop (by linarith : 0 < s - 1)).comp
        tendsto_natCast_atTop_atTop)).div_const (s - 1)
  exact ⟨le_of_tendsto_of_tendsto htend_int hsum.hasSum.tendsto_sum_nat
      (Filter.eventually_atTop.mpr ⟨1, hlow_ev⟩),
    le_of_tendsto (hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
      (Filter.eventually_atTop.mpr ⟨1, hup_ev⟩)⟩

private lemma tendsto_log_zeta_add_log_sub_one :
    Filter.Tendsto (fun s : ℝ ↦ Real.log (∑' n : ℕ, (n : ℝ) ^ (-s)) + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hbounds : ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      1 ≤ (s - 1) * (∑' n : ℕ, (n : ℝ) ^ (-s)) ∧ (s - 1) * (∑' n : ℕ, (n : ℝ) ^ (-s)) ≤ s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rcases zeta_rpow_bounds (Set.mem_Ioi.mp hs) with ⟨hlow, hup⟩
    have hs_pos : 0 < s - 1 := by linarith [Set.mem_Ioi.mp hs]
    exact ⟨(mul_inv_cancel₀ hs_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlow hs_pos.le),
      (mul_le_mul_of_nonneg_left hup hs_pos.le).trans_eq
        (by rw [mul_add, mul_one, mul_inv_cancel₀ hs_pos.ne']; ring)⟩
  have hlog_tend : Filter.Tendsto (fun s : ℝ ↦ Real.log ((s - 1) * (∑' n : ℕ, (n : ℝ) ^ (-s))))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    simpa [Real.log_one, Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2))
  refine hlog_tend.congr' ?_; filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : 1 < s := Set.mem_Ioi.mp hs
  have hpos := lt_of_lt_of_le (inv_pos.mpr (by linarith)) (zeta_rpow_bounds hs1).1
  rw [Real.log_mul (by linarith) hpos.ne', add_comm]

private lemma tendsto_defect_primes_rpow :
    Filter.Tendsto
      (fun s : ℝ ↦ ∑' p : Nat.Primes,
        (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) - ((p : ℕ) : ℝ) ^ (-s)))
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds (∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹))) := by
  refine tendsto_tsum_of_dominated_convergence summable_defect_primes (fun p ↦ ?_) ?_
  · have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hrpow : Filter.Tendsto (fun s : ℝ ↦ ((p : ℕ) : ℝ) ^ (-s))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (((p : ℕ) : ℝ)⁻¹)) := by
      simpa [Real.rpow_neg_one, Function.comp_def] using
        ((@Real.continuousAt_const_rpow ((p : ℕ) : ℝ) (-1) (by linarith)).comp
          (continuousAt_neg (x := (1 : ℝ)))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 1))
    have h1p : 1 - ((p : ℕ) : ℝ)⁻¹ ≠ 0 := by
      linarith [one_div_le_one_div_of_le (by norm_num) hp2, one_div ((p : ℕ) : ℝ)]
    exact ((Real.continuousAt_log h1p).neg.tendsto.comp (tendsto_const_nhds.sub hrpow)).sub hrpow
  · filter_upwards [self_mem_nhdsWithin] with s hs p
    have hs1 : 1 < s := Set.mem_Ioi.mp hs
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hu_nn : 0 ≤ ((p : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hu_le : ((p : ℕ) : ℝ) ^ (-s) ≤ ((p : ℕ) : ℝ)⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_neg_one _)
    have hu1 : ((p : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [Real.norm_of_nonneg (neg_log_one_sub_sub_nonneg (lt_of_le_of_lt hu_le hu1))]
    exact neg_log_one_sub_sub_mono hu_nn hu_le hu1

private noncomputable def mertensSecondSum (t : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊t⌋₊, (1 : ℝ) / (p : ℝ)

private lemma tsum_primes_rpow_eq_integral {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s)) =
      (s - 1) * ∫ t in Set.Ioi (1 : ℝ), mertensSecondSum t * t ^ (-s) := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then (1 : ℝ) / (n : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ t ^ (-(s - 1))
  have hf_hasDeriv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt f (-(s - 1) * t ^ (-s)) t := fun t ht ↦ by
    convert Real.hasDerivAt_rpow_const (p := -(s - 1))
      (Or.inl (by linarith [Set.mem_Ici.mp ht] : t ≠ 0)) using 1
    rw [show -(s - 1) - 1 = -s by ring]
  have hf_int : MeasureTheory.LocallyIntegrableOn (deriv f) (Set.Ici 1) :=
    ((continuousOn_const.mul (continuousOn_id.rpow continuousOn_const fun t ht ↦
      Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht)))).locallyIntegrableOn
      measurableSet_Ici).congr (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici
        fun t ht ↦ (hf_hasDeriv t ht).deriv.symm)
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = mertensSecondSum t := fun t ↦ by
    rw [mertensSecondSum, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  have hsum_nat : ∀ n : ℕ, ∑ k ∈ Finset.Icc 0 n, c k = mertensSecondSum n := fun n ↦ by
    rw [← hsum_c n, Nat.floor_natCast]
  let C : ℝ := |meisselMertensConst| + 15 / Real.log 2 + 2
  have hA_ev : ∀ᶠ t : ℝ in Filter.atTop,
      0 ≤ mertensSecondSum t ∧ mertensSecondSum t ≤ C * t ^ ((s - 1) / 2) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), (isLittleO_log_rpow_atTop
      (by linarith : 0 < (s - 1) / 2)).bound (by norm_num : (0 : ℝ) < 1)] with t ht2 hlog_t
    have hloglog : Real.log (Real.log t) ≤ Real.log t :=
      le_trans (Real.log_le_sub_one_of_pos (Real.log_pos (by linarith))) (by linarith)
    have h15 : 15 / Real.log t ≤ 15 / Real.log 2 := div_le_div_of_nonneg_left (by norm_num)
      (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) ht2)
    have h2 := (abs_le.mp (mertensSecond_explicit ht2)).2
    have hlog_le : Real.log t ≤ t ^ ((s - 1) / 2) := by
      have h1 := le_trans (le_abs_self _) hlog_t
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at h1
    have hconst := mul_le_mul_of_nonneg_left
      (Real.one_le_rpow (by linarith : 1 ≤ t) (by linarith : 0 ≤ (s - 1) / 2))
      (by positivity : 0 ≤ |meisselMertensConst| + 15 / Real.log 2 + 1)
    refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
    dsimp [mertensSecondSum] at h2 ⊢; linarith [le_abs_self meisselMertensConst]
  have hlim0 : Filter.Tendsto (fun n : ℕ ↦ f n * ∑ k ∈ Finset.Icc 0 n, c k)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < (s - 1) / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul C) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n _; rw [hsum_nat n]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1,
        tendsto_natCast_atTop_atTop.eventually hA_ev] with n hn hAn
      rw [hsum_nat n]; have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hpow : (n : ℝ) ^ (-(s - 1)) * (n : ℝ) ^ ((s - 1) / 2) =
          (n : ℝ) ^ (-((s - 1) / 2)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      exact (mul_le_mul_of_nonneg_left hAn.2 (Real.rpow_nonneg hn_pos.le _)).trans_eq
        (by rw [← hpow]; ring)
  have hg_dom : (fun t ↦ deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =O[Filter.atTop]
      (fun t : ℝ ↦ t ^ (-(s + 1) / 2)) := by
    refine Asymptotics.IsBigO.of_bound ((s - 1) * C) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hA_ev] with t ht1 hAt
    have ht_pos : 0 < t := by linarith
    rw [hsum_c t, (hf_hasDeriv t ht1).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by linarith : 0 < s - 1), abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
      abs_of_nonneg hAt.1, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    have hpow : t ^ (-s) * t ^ ((s - 1) / 2) = t ^ (-(s + 1) / 2) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    exact (mul_le_mul_of_nonneg_left hAt.2 (mul_nonneg (by linarith)
      (Real.rpow_nonneg ht_pos.le _))).trans_eq (by rw [← hpow]; ring)
  have habel := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ c (by simp [c])
    (fun t ht ↦ (hf_hasDeriv t ht).differentiableAt) hf_int hlim0 hg_dom
    ⟨Set.Ioi 1, Filter.Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one⟩
  rw [show 0 - ∫ t in Set.Ioi (1 : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      (s - 1) * ∫ t in Set.Ioi (1 : ℝ), mertensSecondSum t * t ^ (-s) from by
    rw [show ∫ t in Set.Ioi (1 : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -(s - 1) * ∫ t in Set.Ioi (1 : ℝ), mertensSecondSum t * t ^ (-s) from by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [hsum_c t, (hf_hasDeriv t (Set.mem_Ioi.mp ht).le).deriv]; ring]; ring] at habel
  refine tendsto_nhds_unique ((tendsto_sum_primesLE_of_summable (fun p : ℕ ↦ (p : ℝ) ^ (-s))
    (summable_rpow_neg_primes hs)).congr fun n ↦ ?_) habel
  rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.Prime
  · simp only [f, c, hk, ↓reduceIte, one_div]
    rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add (by exact_mod_cast hk.pos),
      show -(s - 1) + -1 = -s by ring]
  · simp [c, hk]

private lemma integrableOn_mertensSecond_pieces {s : ℝ} (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.log (Real.log t) * t ^ (-s)) (Set.Ioi 2) ∧
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ meisselMertensConst * t ^ (-s)) (Set.Ioi 2) ∧
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (mertensSecondSum t - Real.log (Real.log t) - meisselMertensConst) * t ^ (-s))
      (Set.Ioi 2) := by
  have hE_meas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦
      (mertensSecondSum t - Real.log (Real.log t) - meisselMertensConst) * t ^ (-s))
      (MeasureTheory.volume.restrict (Set.Ioi 2)) :=
    (((((measurable_from_top (f := fun n : ℕ ↦ ∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p : ℝ))).comp
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)).sub
        (Real.measurable_log.comp Real.measurable_log)).sub measurable_const).mul
          (measurable_id.pow_const (-s))).aestronglyMeasurable
  refine ⟨(Real.integrableOn_log_log_mul_rpow hs).mono_set (Set.Ioi_subset_Ioi one_le_two),
    (integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) zero_lt_two).const_mul meisselMertensConst,
    ((integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) zero_lt_two).const_mul
      (15 / Real.log 2)).mono' hE_meas ?_⟩
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
  have ht_nn : 0 ≤ t ^ (-s) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_nn]
  exact mul_le_mul_of_nonneg_right ((mertensSecond_explicit ht2).trans (div_le_div_of_nonneg_left
    (by norm_num) (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) ht2))) ht_nn

private lemma integral_const_mul_rpow_Ioi {a s : ℝ} (ha : 0 < a) (hs : 1 < s) (c : ℝ) :
    (s - 1) * ∫ t in Set.Ioi a, c * t ^ (-s) = c * a ^ (1 - s) := by
  rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ha]
  have h1s : -s + 1 ≠ 0 := by linarith
  rw [show -s + 1 = 1 - s by ring] at h1s ⊢; field_simp [h1s, (by linarith : s - 1 ≠ 0)]; ring

private lemma tendsto_gamma_piece_Ioi_two :
    Filter.Tendsto (fun s : ℝ ↦ (s - 1) * (∫ t in Set.Ioi (2 : ℝ),
        Real.log (Real.log t) * t ^ (-s)) + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-Real.eulerMascheroniConstant)) := by
  have hgamma : ∀ s : ℝ, 1 < s → (s - 1) * (∫ t in Set.Ioi (2 : ℝ),
        Real.log (Real.log t) * t ^ (-s)) + Real.log (s - 1) = -Real.eulerMascheroniConstant -
          (s - 1) * ∫ t in Set.Ioc (1 : ℝ) 2, Real.log (Real.log t) * t ^ (-s) := fun s hs ↦ by
    have hint1 := Real.integrableOn_log_log_mul_rpow hs
    rw [Real.eulerMascheroniConstant_eq_neg_integral_log_log hs,
      ← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2),
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint1.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 1))
        (hint1.mono_set (Set.Ioi_subset_Ioi one_le_two))]; ring
  let K : ℝ := 4 * ∫ t in Set.Ioc (1 : ℝ) 2, |Real.log (Real.log t) * t ^ (-2 : ℝ)|
  have hint2 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ |Real.log (Real.log t) * t ^ (-2 : ℝ)|)
      (Set.Ioc 1 2) := ((Real.integrableOn_log_log_mul_rpow (by norm_num : (1 : ℝ) < 2)).mono_set
        (Set.Ioc_subset_Ioi_self : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 1)).abs
  have hbound : ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      |(s - 1) * ∫ t in Set.Ioc (1 : ℝ) 2, Real.log (Real.log t) * t ^ (-s)| ≤ (s - 1) * K := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s hs
    have hIoc_s := (Real.integrableOn_log_log_mul_rpow hs.1).mono_set
      (Set.Ioc_subset_Ioi_self : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 1)
    rw [abs_mul, abs_of_pos (by linarith [hs.1] : 0 < s - 1)]
    refine mul_le_mul_of_nonneg_left (MeasureTheory.abs_integral_le_integral_abs.trans
      ((MeasureTheory.setIntegral_mono_on hIoc_s.abs (hint2.const_mul 4) measurableSet_Ioc
        fun t ht ↦ ?_).trans_eq (MeasureTheory.integral_const_mul _ _))) (by linarith [hs.1])
    have ht_pos : 0 < t := by linarith [ht.1]
    have hpow : t ^ (-s) ≤ 4 * t ^ (-2 : ℝ) := by
      rw [show t ^ (-s) = t ^ (2 - s) * t ^ (-2 : ℝ) by rw [← Real.rpow_add ht_pos]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right (((Real.rpow_le_rpow ht_pos.le ht.2
        (by linarith [hs.2] : 0 ≤ 2 - s)).trans (Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith [hs.1] : 2 - s ≤ 2))).trans_eq
        (by rw [Real.rpow_two]; norm_num : (2 : ℝ) ^ (2 : ℝ) = 4)) (Real.rpow_nonneg ht_pos.le _)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    linarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg (Real.log (Real.log t)))]
  have hK_tend : Filter.Tendsto (fun s : ℝ ↦ (s - 1) * K) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    simpa using ((by fun_prop : Continuous fun s : ℝ ↦ (s - 1) * K).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hrem := (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK_tend
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbound)
  have hsub := (tendsto_const_nhds (x := -Real.eulerMascheroniConstant)).sub hrem
  rw [sub_zero] at hsub; refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs; exact (hgamma s (Set.mem_Ioi.mp hs)).symm

private lemma tendsto_tail_error_Ioi_two :
    Filter.Tendsto (fun s : ℝ ↦ (s - 1) * ∫ t in Set.Ioi (2 : ℝ),
        (mertensSecondSum t - Real.log (Real.log t) - meisselMertensConst) * t ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  let E : ℝ → ℝ := fun t ↦ mertensSecondSum t - Real.log (Real.log t) - meisselMertensConst
  rw [Metric.tendsto_nhds]; intro ε hε
  rcases Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp (by
    simpa [E, mertensSecondSum] using meisselMertensConst_tendsto.sub_const meisselMertensConst :
      Filter.Tendsto E Filter.atTop (nhds 0)) (ε / 2) (by positivity)) with ⟨T₀, hT₀⟩
  let T : ℝ := max 2 T₀; have hT2 : 2 ≤ T := le_max_left _ _
  let C : ℝ := (T - 2) * (15 / Real.log 2) + 1
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos
    (mul_nonneg (by linarith) (div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)) one_pos
  have hs_small : ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1), s - 1 < (ε / 2) / C := by
    have hc : Continuous (fun s : ℝ ↦ s - 1) := by fun_prop
    exact (by simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds : Filter.Tendsto
      (fun s : ℝ ↦ s - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0))
      (Iio_mem_nhds (div_pos (by positivity) hC_pos))
  filter_upwards [self_mem_nhdsWithin, hs_small] with s hs hs_eps
  have hs1 : 1 < s := Set.mem_Ioi.mp hs
  rcases integrableOn_mertensSecond_pieces hs1 with ⟨_, _, hE_int2⟩
  have hE_Ioc := hE_int2.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc 2 T ⊆ Set.Ioi 2)
  have hE_IoiT := hE_int2.mono_set (Set.Ioi_subset_Ioi hT2)
  have hIoc_bound : |(s - 1) * ∫ t in Set.Ioc 2 T, E t * t ^ (-s)| < ε / 2 := by
    have h1 : |∫ t in Set.Ioc 2 T, E t * t ^ (-s)| ≤ (T - 2) * (15 / Real.log 2) :=
      MeasureTheory.abs_integral_le_integral_abs.trans ((MeasureTheory.setIntegral_mono_on
        hE_Ioc.abs (MeasureTheory.integrableOn_const (C := 15 / Real.log 2) measure_Ioc_lt_top.ne)
        measurableSet_Ioc fun t ht ↦ by
          have h15 : 15 / Real.log t ≤ 15 / Real.log 2 := div_le_div_of_nonneg_left
            (by norm_num) (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) ht.1.le)
          have hpow_nn : 0 ≤ t ^ (-s) := Real.rpow_nonneg (by linarith [ht.1]) _
          rw [abs_mul, abs_of_nonneg hpow_nn]
          exact (mul_le_mul (le_trans (mertensSecond_explicit ht.1.le) h15)
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith))
            hpow_nn (by positivity)).trans_eq (mul_one _)).trans_eq
        (by rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT2]))
    rw [abs_mul, abs_of_pos (by linarith : 0 < s - 1)]
    exact ((mul_le_mul_of_nonneg_left h1 (by linarith)).trans_lt (mul_lt_mul' hs_eps.le
      (by linarith : (T - 2) * (15 / Real.log 2) < C) (by positivity) (by positivity))).trans_eq
      (div_mul_cancel₀ _ hC_pos.ne')
  have hIoiT_bound : |(s - 1) * ∫ t in Set.Ioi T, E t * t ^ (-s)| ≤ ε / 2 := by
    have h1 : |∫ t in Set.Ioi T, E t * t ^ (-s)| ≤ ∫ t in Set.Ioi T, (ε / 2) * t ^ (-s) :=
      MeasureTheory.abs_integral_le_integral_abs.trans (MeasureTheory.setIntegral_mono_on
        hE_IoiT.abs ((integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) (by linarith)).const_mul
          _) measurableSet_Ioi fun t ht ↦ by
          have hEt : |E t| < ε / 2 := by
            simpa [Real.dist_eq] using hT₀ t (le_trans (le_max_right 2 T₀) (Set.mem_Ioi.mp ht).le)
          have hpow_nn : 0 ≤ t ^ (-s) := Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht, hT2]) _
          rw [abs_mul, abs_of_nonneg hpow_nn]; exact mul_le_mul_of_nonneg_right hEt.le hpow_nn)
    rw [abs_mul, abs_of_pos (by linarith : 0 < s - 1)]
    exact ((mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq
      (integral_const_mul_rpow_Ioi (by linarith) hs1 (ε / 2))).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ T)
        (by linarith : 1 - s ≤ 0)) (by positivity)).trans_eq (mul_one _))
  rw [Real.dist_eq, sub_zero, ← Set.Ioc_union_Ioi_eq_Ioi hT2,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hE_Ioc hE_IoiT,
    mul_add]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [hIoc_bound, hIoiT_bound])

private lemma tendsto_primes_rpow_add_log_sub_one :
    Filter.Tendsto (fun s : ℝ ↦ (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s)) + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (meisselMertensConst - Real.eulerMascheroniConstant)) := by
  let E : ℝ → ℝ := fun t ↦ mertensSecondSum t - Real.log (Real.log t) - meisselMertensConst
  have heq_Ioi : ∀ s : ℝ, 1 < s → (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s)) + Real.log (s - 1) =
      ((s - 1) * (∫ t in Set.Ioi (2 : ℝ), Real.log (Real.log t) * t ^ (-s)) + Real.log (s - 1)) +
      (s - 1) * (∫ t in Set.Ioi (2 : ℝ), meisselMertensConst * t ^ (-s)) +
      (s - 1) * ∫ t in Set.Ioi (2 : ℝ), E t * t ^ (-s) := by
    intro s hs; rw [tsum_primes_rpow_eq_integral hs]
    rcases integrableOn_mertensSecond_pieces hs with ⟨hll, hc, hE⟩
    have hIoo_fn : ∀ t ∈ Set.Ioo (1 : ℝ) 2, mertensSecondSum t * t ^ (-s) = 0 := fun t ht ↦ by
      have hfl : ⌊t⌋₊ = 1 := (Nat.floor_eq_iff (by linarith [ht.1])).mpr
        ⟨by exact_mod_cast ht.1.le, by exact_mod_cast ht.2⟩
      have hprimes : Nat.primesLE 1 = ∅ := Finset.eq_empty_of_forall_notMem fun p hp ↦ by
        have := Nat.le_of_mem_primesLE hp; have := (Nat.prime_of_mem_primesLE hp).two_le; omega
      simp [mertensSecondSum, hfl, hprimes]
    have hsplit1 : ∫ t in Set.Ioi (1 : ℝ), mertensSecondSum t * t ^ (-s) =
        ∫ t in Set.Ioi (2 : ℝ), mertensSecondSum t * t ^ (-s) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2),
        MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((MeasureTheory.integrableOn_zero.congr_fun (fun t ht ↦ (hIoo_fn t ht).symm)
            measurableSet_Ioo).congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm)
          (((hll.add hc).add hE).congr_fun (fun t _ ↦ by dsimp [Pi.add_def, E]; ring)
            measurableSet_Ioi),
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hIoo_fn, zero_add]
    have h12 := MeasureTheory.integral_add hll hc
    have h123 := MeasureTheory.integral_add (hll.add hc) hE
    dsimp only [Pi.add_def] at h123
    rw [hsplit1, show ∫ t in Set.Ioi (2 : ℝ), mertensSecondSum t * t ^ (-s) =
      ∫ t in Set.Ioi (2 : ℝ),
        ((Real.log (Real.log t) * t ^ (-s) + meisselMertensConst * t ^ (-s)) + E t * t ^ (-s)) from
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [E]; ring,
      h123, h12]; ring
  have h2 : Filter.Tendsto (fun s : ℝ ↦ (s - 1) * ∫ t in Set.Ioi (2 : ℝ),
      meisselMertensConst * t ^ (-s)) (nhdsWithin 1 (Set.Ioi 1)) (nhds meisselMertensConst) := by
    have hc : Continuous (fun s : ℝ ↦ meisselMertensConst * (2 : ℝ) ^ (1 - s)) :=
      continuous_const.mul (continuous_const.rpow (by fun_prop) fun _ ↦ Or.inl (by norm_num))
    refine (by simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds : Filter.Tendsto
      (fun s : ℝ ↦ meisselMertensConst * (2 : ℝ) ^ (1 - s))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds meisselMertensConst)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (integral_const_mul_rpow_Ioi zero_lt_two (Set.mem_Ioi.mp hs) meisselMertensConst).symm
  have hsum_tend := (tendsto_gamma_piece_Ioi_two.add h2).add tendsto_tail_error_Ioi_two
  rw [show -Real.eulerMascheroniConstant + meisselMertensConst + 0 =
    meisselMertensConst - Real.eulerMascheroniConstant by ring] at hsum_tend
  refine hsum_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs; exact (heq_Ioi s (Set.mem_Ioi.mp hs)).symm

private lemma meisselMertensConst_add_defect_eq_eulerMascheroni :
    meisselMertensConst + (∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)) =
      Real.eulerMascheroniConstant := by
  have heq : ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      Real.log (∑' n : ℕ, (n : ℝ) ^ (-s)) + Real.log (s - 1) =
        (∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) - ((p : ℕ) : ℝ) ^ (-s))) +
          ((∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s)) + Real.log (s - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs; have hs1 : 1 < s := Set.mem_Ioi.mp hs
    have hadd := ((summable_neg_log_one_sub_rpow hs1).sub (summable_rpow_neg_primes hs1)).tsum_add
      (summable_rpow_neg_primes hs1)
    simp_rw [sub_add_cancel, tsum_neg_log_one_sub_rpow_eq_log_zeta hs1] at hadd; linarith
  linarith [tendsto_nhds_unique tendsto_log_zeta_add_log_sub_one
    ((tendsto_defect_primes_rpow.add tendsto_primes_rpow_add_log_sub_one).congr'
      (heq.mono fun _ h ↦ h.symm))]

/-- Mertens's third theorem:
`lim_{x → ∞} (∏_{p ≤ x} (1 - 1 / p)) * log x = exp(-γ)`. -/
theorem mertensThird_prod_tendsto :
    Filter.Tendsto
      (fun x : ℝ ↦ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * Real.log x)
      Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hdef_tend := (tendsto_sum_primesLE_of_summable
    (fun p : ℕ ↦ -Real.log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹) summable_defect_primes).comp
    (Filter.tendsto_atTop_atTop.mpr fun n ↦ ⟨(n : ℝ), fun _ hx ↦ Nat.le_floor hx⟩)
  have hexp_arg : Filter.Tendsto (fun x : ℝ ↦
      -((∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x)) -
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)))
      Filter.atTop (nhds (-Real.eulerMascheroniConstant)) := by
    simpa [show -meisselMertensConst - ∑' p : Nat.Primes,
      (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) = -Real.eulerMascheroniConstant by
        linarith [meisselMertensConst_add_defect_eq_eulerMascheroni]] using
      (meisselMertensConst_tendsto.neg).sub hdef_tend
  refine (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hprod_eq : ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) =
      Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - ((p : ℕ) : ℝ)⁻¹)) := by
    rw [Real.exp_sum]; refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    rw [Real.exp_log (by linarith [one_div_le_one_div_of_le (by norm_num) hp2, one_div (p : ℝ)]),
      one_div]
  have hsum_eq : ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - ((p : ℕ) : ℝ)⁻¹) =
      -(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) -
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [one_div]; ring
  dsimp only [Function.comp_def]
  rw [hprod_eq, ← Real.exp_log hlog_pos, ← Real.exp_add, hsum_eq, Real.log_exp]; ring

/-- Two-sided Chebyshev-scale bounds for the Euler product in Mertens's third theorem. -/
theorem mertensThird_twoSided_bounds :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, 2 ≤ x →
      a / Real.log x ≤ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ∧
      (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ≤ b / Real.log x := by
  let L : ℝ := Real.exp (-Real.eulerMascheroniConstant); have hL_pos : 0 < L := Real.exp_pos _
  rcases Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp mertensThird_prod_tendsto (L / 2)
    (by positivity)).and (Filter.eventually_ge_atTop (2 : ℝ))) with ⟨X₀, hX₀⟩
  let P₀ : ℝ := ∏ p ∈ Nat.primesLE ⌊X₀⌋₊, (1 - 1 / (p : ℝ))
  have hfactor : ∀ p : ℕ, p.Prime → 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := fun p hp ↦
    ⟨sub_nonneg.mpr (div_le_self zero_le_one (by exact_mod_cast hp.one_lt.le)),
      sub_le_self _ (by positivity)⟩
  have hP₀_pos : 0 < P₀ := Finset.prod_pos fun p hp ↦ sub_pos.mpr
    ((div_lt_one (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos)).mpr
      (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a : ℝ := min (L / 2) (P₀ * Real.log 2); let b : ℝ := max (3 * L / 2) (Real.log X₀)
  refine ⟨a, lt_min (by positivity) (mul_pos hP₀_pos hlog2_pos),
    b, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [div_le_iff₀ hlog_pos, le_div_iff₀ hlog_pos]
  rcases le_or_gt X₀ x with hx_ge | hx_lt
  · have hdist := (hX₀ x hx_ge).1; rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨by linarith [min_le_left (L / 2) (P₀ * Real.log 2)],
      by linarith [le_max_left (3 * L / 2) (Real.log X₀)]⟩
  · have hprod_le : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ 1 :=
      fun S hS ↦ Finset.prod_le_one₀ (fun p hp ↦ (hfactor p (hS p hp)).1)
        (fun p hp ↦ (hfactor p (hS p hp)).2)
    have hprod_ge : P₀ ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) := by
      dsimp [P₀]; rw [← Finset.prod_sdiff (Nat.primesLE_mono (Nat.floor_mono hx_lt.le))]
      exact (mul_le_mul_of_nonneg_right (hprod_le _ fun p hp ↦ Nat.prime_of_mem_primesLE
        (Finset.mem_sdiff.mp hp).1) (Finset.prod_nonneg fun p hp ↦
          (hfactor p (Nat.prime_of_mem_primesLE hp)).1)).trans_eq (one_mul _)
    exact ⟨le_trans (min_le_right _ _) (mul_le_mul hprod_ge (Real.log_le_log (by norm_num) hx)
        hlog2_pos.le (le_trans hP₀_pos.le hprod_ge)),
      (mul_le_mul_of_nonneg_right (hprod_le _ fun _ ↦ Nat.prime_of_mem_primesLE)
        hlog_pos.le).trans (by
          rw [one_mul]; exact (Real.log_le_log (by linarith) hx_lt.le).trans (le_max_right _ _))⟩

end PaperLib.NumberTheory.ChebyshevRamanujanRabin
