/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Data.Nat.Choose.Factorization
import TauCeti.NumberTheory.LcmUpto

/-!
# Elementary Upper Bounds for $\mathrm{lcm}(1, \dots, n)$

This module establishes elementary exponential upper bounds on `Nat.lcmUpto n` under standard Lean
axioms:

1. **Chebyshev's $4^n$ bound (`Nat.lcmUpto_le_four_pow`)**: proves
   $\mathrm{lcm}(1, \dots, n) \le 4^n$ for all $n \in \mathbb{N}$ via the central binomial
   divisibilities $\mathrm{lcm}(1, \dots, 2m) \mid \mathrm{lcm}(1, \dots, m) \binom{2m}{m}$ and
   $\mathrm{lcm}(1, \dots, 2m+1) \mid \mathrm{lcm}(1, \dots, m+1) \binom{2m+1}{m}$.
2. **Sylvester-triple $(16/5)^n$ bound (`Nat.five_pow_mul_lcmUpto_le_sixteen_pow`)**: proves
   $5^n \cdot \mathrm{lcm}(1, \dots, n) \le 16^n$ for all $n \in \mathbb{N}$ by combining the
   $\{2, 3, 7\}$ multinomial divisibility
   $\mathrm{lcm}(1, \dots, n) \lfloor n/2 \rfloor! \lfloor n/3 \rfloor! \lfloor n/7 \rfloor! r_n!
   \mid n! \mathrm{lcm}(1, \dots, r_n)$ with `Nat.lcmUpto_le_four_pow`.

## Main declarations

* `Nat.lcmUpto_le_four_pow`
* `Nat.five_pow_mul_lcmUpto_le_sixteen_pow`
-/

@[expose] public section

namespace Nat

private lemma lcmUpto_two_mul_dvd (m : ℕ) :
    Nat.lcmUpto (2 * m) ∣ Nat.lcmUpto m * (2 * m).choose m := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero (2 * m))
    (mul_ne_zero (Nat.lcmUpto_ne_zero m) (Nat.choose_ne_zero (by omega)))]
  intro p hp
  rw [Nat.factorization_lcmUpto (2 * m) hp,
    Nat.factorization_mul (Nat.lcmUpto_ne_zero m) (Nat.choose_ne_zero (by omega)),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_lcmUpto m hp]
  rcases le_or_gt (Nat.log p (2 * m)) (Nat.log p m) with hle | hlt
  · omega
  · have hm_pos : 0 < m := by
      by_contra! hm0
      have : m = 0 := by omega
      subst this
      simp at hlt
    set a := Nat.log p (2 * m)
    have hpa_le : p ^ a ≤ 2 * m := Nat.pow_log_le_self p (by omega)
    have hm_lt : m < p ^ a := Nat.lt_pow_of_log_lt hp.one_lt hlt
    have ha_pos : 0 < a := by
      by_contra! ha0
      have : a = 0 := by omega
      rw [this, pow_zero] at hm_lt
      omega
    have hpa1_le : p ^ (a - 1) ≤ m := by
      by_contra! hgt
      have h1 : 2 * m < 2 * p ^ (a - 1) := by omega
      have h2 : 2 * p ^ (a - 1) ≤ p * p ^ (a - 1) := Nat.mul_le_mul_right _ hp.two_le
      have h3 : p * p ^ (a - 1) = p ^ a := by
        rw [← _root_.pow_succ', Nat.sub_add_cancel ha_pos]
      omega
    have ha_eq : a = Nat.log p m + 1 := by
      have hle' : a - 1 ≤ Nat.log p m := Nat.le_log_of_pow_le hp.one_lt hpa1_le
      omega
    have hdvd_choose : p ∣ (2 * m).choose m := by
      have hchoose_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
      have hpos_val : 0 < ((2 * m).choose m).factorization p := by
        rw [Nat.factorization_choose hp (by omega) (Nat.lt_add_one a)]
        refine Finset.card_pos.mpr
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha_pos, by omega⟩, ?_⟩⟩
        have hmod2 : m % p ^ a = m := Nat.mod_eq_of_lt hm_lt
        have hsub : 2 * m - m = m := by omega
        rw [hsub, hmod2]
        omega
      exact (hp.dvd_iff_one_le_factorization hchoose_pos.ne').mpr hpos_val
    have h1 : 1 ≤ ((2 * m).choose m).factorization p :=
      (hp.dvd_iff_one_le_factorization (Nat.choose_ne_zero (by omega))).mp hdvd_choose
    omega

private lemma lcmUpto_two_mul_add_one_dvd (m : ℕ) :
    Nat.lcmUpto (2 * m + 1) ∣ Nat.lcmUpto (m + 1) * (2 * m + 1).choose m := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero (2 * m + 1))
    (mul_ne_zero (Nat.lcmUpto_ne_zero (m + 1)) (Nat.choose_ne_zero (by omega)))]
  intro p hp
  rw [Nat.factorization_lcmUpto (2 * m + 1) hp,
    Nat.factorization_mul (Nat.lcmUpto_ne_zero (m + 1)) (Nat.choose_ne_zero (by omega)),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_lcmUpto (m + 1) hp]
  rcases le_or_gt (Nat.log p (2 * m + 1)) (Nat.log p (m + 1)) with hle | hlt
  · omega
  · set a := Nat.log p (2 * m + 1)
    have hpa_le : p ^ a ≤ 2 * m + 1 := Nat.pow_log_le_self p (by omega)
    have hm1_lt : m + 1 < p ^ a := Nat.lt_pow_of_log_lt hp.one_lt hlt
    have ha_pos : 0 < a := by
      by_contra! ha0
      have : a = 0 := by omega
      rw [this, pow_zero] at hm1_lt
      omega
    have hpa1_le : p ^ (a - 1) ≤ m + 1 := by
      by_contra! hgt
      have h1 : 2 * m + 1 < 2 * p ^ (a - 1) := by omega
      have h2 : 2 * p ^ (a - 1) ≤ p * p ^ (a - 1) := Nat.mul_le_mul_right _ hp.two_le
      have h3 : p * p ^ (a - 1) = p ^ a := by
        rw [← _root_.pow_succ', Nat.sub_add_cancel ha_pos]
      omega
    have ha_eq : a = Nat.log p (m + 1) + 1 := by
      have hle' : a - 1 ≤ Nat.log p (m + 1) := Nat.le_log_of_pow_le hp.one_lt hpa1_le
      omega
    have hdvd_choose : p ∣ (2 * m + 1).choose m := by
      have hchoose_pos : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
      have hpos_val : 0 < ((2 * m + 1).choose m).factorization p := by
        rw [Nat.factorization_choose hp (by omega) (Nat.lt_add_one a)]
        refine Finset.card_pos.mpr
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha_pos, by omega⟩, ?_⟩⟩
        have hmod2 : m % p ^ a = m := Nat.mod_eq_of_lt (by omega)
        have hmod3 : (m + 1) % p ^ a = m + 1 := Nat.mod_eq_of_lt hm1_lt
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rw [hsub, hmod2, hmod3]
        omega
      exact (hp.dvd_iff_one_le_factorization hchoose_pos.ne').mpr hpos_val
    have h1 : 1 ≤ ((2 * m + 1).choose m).factorization p :=
      (hp.dvd_iff_one_le_factorization (Nat.choose_ne_zero (by omega))).mp hdvd_choose
    omega

/-- Elementary Chebyshev bound: $\mathrm{lcm}(1, \dots, n) \le 4^n$ for all $n \in \mathbb{N}$. -/
theorem lcmUpto_le_four_pow (n : ℕ) : Nat.lcmUpto n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases eq_or_ne m 0 with rfl | hm
      · simp [Nat.lcmUpto_zero]
      have hdvd := lcmUpto_two_mul_dvd m
      have hle : Nat.lcmUpto (2 * m) ≤ Nat.lcmUpto m * (2 * m).choose m :=
        Nat.le_of_dvd (mul_pos (Nat.lcmUpto_pos m) (Nat.choose_pos (by omega))) hdvd
      have h1 : Nat.lcmUpto m ≤ 4 ^ m := ihn m (by omega)
      have h2 : (2 * m).choose m ≤ 4 ^ m := by
        have hsum : (2 * m).choose m ≤ ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        rw [Nat.sum_range_choose, show 2 ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num] at hsum
        exact hsum
      calc
        Nat.lcmUpto (2 * m) ≤ Nat.lcmUpto m * (2 * m).choose m := hle
        _ ≤ 4 ^ m * 4 ^ m := Nat.mul_le_mul h1 h2
        _ = 4 ^ (2 * m) := by rw [← pow_add, two_mul]
    · rcases eq_or_ne m 0 with rfl | hm
      · decide
      have hdvd := lcmUpto_two_mul_add_one_dvd m
      have hle : Nat.lcmUpto (2 * m + 1) ≤ Nat.lcmUpto (m + 1) * (2 * m + 1).choose m :=
        Nat.le_of_dvd (mul_pos (Nat.lcmUpto_pos (m + 1)) (Nat.choose_pos (by omega))) hdvd
      have h1 : Nat.lcmUpto (m + 1) ≤ 4 ^ (m + 1) := ihn (m + 1) (by omega)
      have h2 : (2 * m + 1).choose m ≤ 4 ^ m := Nat.choose_middle_le_pow m
      calc
        Nat.lcmUpto (2 * m + 1) ≤ Nat.lcmUpto (m + 1) * (2 * m + 1).choose m := hle
        _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h1 h2
        _ = 4 ^ (2 * m + 1) := by rw [← pow_add, add_right_comm, two_mul]

private lemma lcmUpto_succ (n : ℕ) : Nat.lcmUpto (n + 1) = Nat.lcm (Nat.lcmUpto n) (n + 1) := by
  rw [Nat.lcmUpto, Nat.lcmUpto]
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.lcm_insert]
  change Nat.lcm (n + 1) ((Finset.Icc 1 n).lcm id) = Nat.lcm ((Finset.Icc 1 n).lcm id) (n + 1)
  exact Nat.lcm_comm _ _

private def checkLcmBoundAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | steps + 1, k, acc =>
      (5 ^ k * acc ≤ 16 ^ k) && checkLcmBoundAux steps (k + 1) (Nat.lcm acc (k + 1))

private lemma checkLcmBoundAux_spec :
    ∀ (steps k acc : ℕ), acc = Nat.lcmUpto k →
      checkLcmBoundAux steps k acc = true →
      ∀ n, k ≤ n → n < k + steps → 5 ^ n * Nat.lcmUpto n ≤ 16 ^ n
  | 0, k, _, _, _, n, hkn, hnk => by omega
  | steps + 1, k, acc, hacc, hcheck, n, hkn, hnk => by
    simp only [checkLcmBoundAux, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases eq_or_lt_of_le hkn with rfl | hk_lt
    · exact hacc ▸ hcheck.1
    · exact checkLcmBoundAux_spec steps (k + 1) (Nat.lcm acc (k + 1))
        (by rw [hacc, lcmUpto_succ]) hcheck.2 n hk_lt (by omega)

private lemma five_pow_mul_lcmUpto_le_small :
    ∀ n < 210, 5 ^ n * Nat.lcmUpto n ≤ 16 ^ n := by
  have hcheck : checkLcmBoundAux 210 0 1 = true := by decide
  intro n hn
  exact checkLcmBoundAux_spec 210 0 1 (by simp [Nat.lcmUpto_zero]) hcheck n (Nat.zero_le n) hn

private lemma sylvester_triple_gap (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ N - N / 2 - N / 3 - N / 7 := by
  omega

private lemma sylvester_triple_rem_le (n : ℕ) :
    42 * (n - n / 2 - n / 3 - n / 7) ≤ n + 85 := by
  omega

private lemma lcmUpto_dvd_multinomial_triple (n : ℕ) (hn : 1 ≤ n) :
    let r := n - n / 2 - n / 3 - n / 7
    Nat.lcmUpto n * (Nat.factorial (n / 2) * Nat.factorial (n / 3) *
      Nat.factorial (n / 7) * Nat.factorial r) ∣
      Nat.factorial n * Nat.lcmUpto r := by
  intro r
  have hsum : n / 2 + n / 3 + n / 7 + r = n := by omega
  have hden_ne : Nat.factorial (n / 2) * Nat.factorial (n / 3) *
      Nat.factorial (n / 7) * Nat.factorial r ≠ 0 := by positivity
  have hnum_ne : Nat.factorial n * Nat.lcmUpto r ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero n) (Nat.lcmUpto_ne_zero r)
  rw [← Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (Nat.lcmUpto_ne_zero n) hden_ne) hnum_ne]
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero n) hden_ne,
    Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.lcmUpto_ne_zero r),
    Nat.factorization_mul
      (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero r),
    Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_lcmUpto _ hp]
  set B := Nat.log p n + 1
  have hBn : Nat.log p n < B := Nat.lt_add_one _
  have hB2 : Nat.log p (n / 2) < B := (Nat.log_mono_right (Nat.div_le_self n 2)).trans_lt hBn
  have hB3 : Nat.log p (n / 3) < B := (Nat.log_mono_right (Nat.div_le_self n 3)).trans_lt hBn
  have hB7 : Nat.log p (n / 7) < B := (Nat.log_mono_right (Nat.div_le_self n 7)).trans_lt hBn
  have hBr : Nat.log p r < B := (Nat.log_mono_right (by omega : r ≤ n)).trans_lt hBn
  rw [Nat.factorization_factorial hp hBn, Nat.factorization_factorial hp hB2,
    Nat.factorization_factorial hp hB3, Nat.factorization_factorial hp hB7,
    Nat.factorization_factorial hp hBr]
  have hdiv_ge : ∀ j ∈ Finset.Ico 1 B,
      (n / 2) / p ^ j + (n / 3) / p ^ j + (n / 7) / p ^ j + r / p ^ j ≤ n / p ^ j := fun j _ ↦ by
    have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
    have hmul : ((n / 2) / p ^ j + (n / 3) / p ^ j + (n / 7) / p ^ j + r / p ^ j) * p ^ j ≤ n := by
      calc
        ((n / 2) / p ^ j + (n / 3) / p ^ j + (n / 7) / p ^ j + r / p ^ j) * p ^ j
          = ((n / 2) / p ^ j) * p ^ j + ((n / 3) / p ^ j) * p ^ j +
              ((n / 7) / p ^ j) * p ^ j + (r / p ^ j) * p ^ j := by ring
        _ ≤ n / 2 + n / 3 + n / 7 + r :=
          add_le_add (add_le_add (add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _))
            (Nat.div_mul_le_self _ _)) (Nat.div_mul_le_self _ _)
        _ = n := hsum
    exact (Nat.le_div_iff_mul_le hpj_pos).mpr hmul
  have hterm_ge : ∀ j ∈ Finset.Ico 1 B,
      (if Nat.log p r < j ∧ j ≤ Nat.log p n then 1 else 0) +
        ((n / 2) / p ^ j + (n / 3) / p ^ j + (n / 7) / p ^ j + r / p ^ j) ≤ n / p ^ j := by
    intro j hj
    split_ifs with hcond
    · have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
      have hpj_le_n : p ^ j ≤ n := (Nat.pow_le_pow_right hp.pos hcond.2).trans
        (Nat.pow_log_le_self p (by omega))
      have hr_lt_pj : r < p ^ j := Nat.lt_pow_of_log_lt hp.one_lt hcond.1
      have hr_div_zero : r / p ^ j = 0 := Nat.div_eq_of_lt hr_lt_pj
      set A := n / p ^ j
      have hA_pos : 1 ≤ A := (Nat.one_le_div_iff hpj_pos).mpr hpj_le_n
      have h2 : (n / 2) / p ^ j = A / 2 := by
        rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
      have h3 : (n / 3) / p ^ j = A / 3 := by
        rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
      have h7 : (n / 7) / p ^ j = A / 7 := by
        rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hr_div_zero, h2, h3, h7, add_zero]
      have hgap := sylvester_triple_gap A hA_pos
      omega
    · rw [zero_add]
      exact hdiv_ge j hj
  have hsum_le := Finset.sum_le_sum hterm_ge
  simp only [Finset.sum_add_distrib] at hsum_le
  have hcount :
      Nat.log p n ≤
        (∑ j ∈ Finset.Ico 1 B, if Nat.log p r < j ∧ j ≤ Nat.log p n then 1 else 0) +
          Nat.log p r := by
    have hlog_le : Nat.log p r ≤ Nat.log p n := Nat.log_mono_right (by omega : r ≤ n)
    have hsub : Finset.Ico (Nat.log p r + 1) (Nat.log p n + 1) ⊆
        Finset.filter (fun j ↦ Nat.log p r < j ∧ j ≤ Nat.log p n) (Finset.Ico 1 B) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      omega
    have hcard : Nat.log p n - Nat.log p r ≤
        ∑ j ∈ Finset.Ico 1 B, if Nat.log p r < j ∧ j ≤ Nat.log p n then 1 else 0 := by
      rw [← Finset.card_filter]
      calc
        Nat.log p n - Nat.log p r
          = (Nat.log p n + 1) - (Nat.log p r + 1) := by omega
        _ = (Finset.Ico (Nat.log p r + 1) (Nat.log p n + 1)).card := (Nat.card_Ico _ _).symm
        _ ≤ (Finset.filter (fun j ↦ Nat.log p r < j ∧ j ≤ Nat.log p n) (Finset.Ico 1 B)).card :=
          Finset.card_le_card hsub
    omega
  omega

private lemma choose_mul_pow_le_add_pow (m k x y : ℕ) (hk : k ≤ m) :
    m.choose k * x ^ k * y ^ (m - k) ≤ (x + y) ^ m := by
  rw [add_pow]
  have hsingle := Finset.single_le_sum
    (f := fun j ↦ x ^ j * y ^ (m - j) * m.choose j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hcomm : m.choose k * x ^ k * y ^ (m - k) = x ^ k * y ^ (m - k) * m.choose k := by ring
  exact hcomm ▸ hsingle

private lemma multinomial_triple_le (n : ℕ) :
    let r := n - n / 2 - n / 3 - n / 7
    Nat.factorial n ≤
      (Nat.factorial (n / 2) * Nat.factorial (n / 3) * Nat.factorial (n / 7) * Nat.factorial r) *
        (2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 42 ^ r) := by
  intro r
  set a := n / 2
  set b := n / 3
  set c := n / 7
  have hsum : a + b + c + r = n := by omega
  have ha_le : a ≤ n := by omega
  have hb_le : b ≤ n - a := by omega
  have hc_le : c ≤ n - a - b := by omega
  have hr_eq : (n - a - b) - c = r := by omega
  have h1 : Nat.factorial a * Nat.factorial (n - a) * n.choose a = Nat.factorial n := by
    rw [mul_comm, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial ha_le]
  have h2 :
      Nat.factorial b * Nat.factorial (n - a - b) * (n - a).choose b = Nat.factorial (n - a) := by
    rw [mul_comm, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hb_le]
  have h3 :
      Nat.factorial c * Nat.factorial r * (n - a - b).choose c = Nat.factorial (n - a - b) := by
    rw [← hr_eq, mul_comm, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hc_le]
  set M := n.choose a * (n - a).choose b * (n - a - b).choose c
  have hfact_eq :
      (Nat.factorial a * Nat.factorial b * Nat.factorial c * Nat.factorial r) * M =
        Nat.factorial n := by
    calc
      (Nat.factorial a * Nat.factorial b * Nat.factorial c * Nat.factorial r) *
          (n.choose a * (n - a).choose b * (n - a - b).choose c)
        = Nat.factorial a *
            (Nat.factorial b * (Nat.factorial c * Nat.factorial r * (n - a - b).choose c) *
              (n - a).choose b) * n.choose a := by ring
      _ = Nat.factorial a *
            (Nat.factorial b * Nat.factorial (n - a - b) * (n - a).choose b) * n.choose a := by
          rw [h3]
      _ = Nat.factorial a * Nat.factorial (n - a) * n.choose a := by rw [h2]
      _ = Nat.factorial n := h1
  have hb1 : n.choose a * 21 ^ a * 21 ^ (n - a) ≤ 42 ^ n := by
    simpa [show 21 + 21 = 42 by norm_num] using choose_mul_pow_le_add_pow n a 21 21 ha_le
  have hb2 : (n - a).choose b * 14 ^ b * 7 ^ (n - a - b) ≤ 21 ^ (n - a) := by
    simpa [show 14 + 7 = 21 by norm_num] using choose_mul_pow_le_add_pow (n - a) b 14 7 hb_le
  have hb3 : (n - a - b).choose c * 6 ^ c * 1 ^ r ≤ 7 ^ (n - a - b) := by
    simpa [hr_eq, show 6 + 1 = 7 by norm_num] using
      choose_mul_pow_le_add_pow (n - a - b) c 6 1 hc_le
  have hM_bound : M * (21 ^ a * 14 ^ b * 6 ^ c * 1 ^ r) ≤ 42 ^ n := by
    calc
      (n.choose a * (n - a).choose b * (n - a - b).choose c) * (21 ^ a * 14 ^ b * 6 ^ c * 1 ^ r)
        = (n.choose a * 21 ^ a) * ((n - a).choose b * 14 ^ b) *
            ((n - a - b).choose c * 6 ^ c * 1 ^ r) := by ring
      _ ≤ (n.choose a * 21 ^ a) * ((n - a).choose b * 14 ^ b) * 7 ^ (n - a - b) :=
          Nat.mul_le_mul_left _ hb3
      _ = (n.choose a * 21 ^ a) * ((n - a).choose b * 14 ^ b * 7 ^ (n - a - b)) := by ring
      _ ≤ (n.choose a * 21 ^ a) * 21 ^ (n - a) := Nat.mul_le_mul_left _ hb2
      _ = n.choose a * 21 ^ a * 21 ^ (n - a) := by ring
      _ ≤ 42 ^ n := hb1
  have h42_split :
      42 ^ n = (21 ^ a * 14 ^ b * 6 ^ c * 1 ^ r) * (2 ^ a * 3 ^ b * 7 ^ c * 42 ^ r) := by
    calc
      42 ^ n = 42 ^ (a + b + c + r) := by rw [hsum]
      _ = 42 ^ a * 42 ^ b * 42 ^ c * 42 ^ r := by simp only [pow_add]
      _ = (21 * 2) ^ a * (14 * 3) ^ b * (6 * 7) ^ c * (1 * 42) ^ r := by norm_num
      _ = (21 ^ a * 14 ^ b * 6 ^ c * 1 ^ r) * (2 ^ a * 3 ^ b * 7 ^ c * 42 ^ r) := by
          simp only [mul_pow]; ring
  set C := 21 ^ a * 14 ^ b * 6 ^ c * 1 ^ r
  have hC_pos : 0 < C := by positivity
  have hM_le : M ≤ 2 ^ a * 3 ^ b * 7 ^ c * 42 ^ r := by
    have hMC : M * C ≤ (2 ^ a * 3 ^ b * 7 ^ c * 42 ^ r) * C := by
      calc
        M * C ≤ 42 ^ n := hM_bound
        _ = C * (2 ^ a * 3 ^ b * 7 ^ c * 42 ^ r) := h42_split
        _ = (2 ^ a * 3 ^ b * 7 ^ c * 42 ^ r) * C := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hMC hC_pos
  calc
    Nat.factorial n =
        (Nat.factorial a * Nat.factorial b * Nat.factorial c * Nat.factorial r) * M :=
      hfact_eq.symm
    _ ≤ (Nat.factorial a * Nat.factorial b * Nat.factorial c * Nat.factorial r) *
          (2 ^ a * 3 ^ b * 7 ^ c * 42 ^ r) :=
        Nat.mul_le_mul_left _ hM_le

private lemma lcmUpto_triple_bound (n : ℕ) (hn : 1 ≤ n) :
    let r := n - n / 2 - n / 3 - n / 7
    Nat.lcmUpto n ≤ 2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 42 ^ r * Nat.lcmUpto r := by
  intro r
  set D := Nat.factorial (n / 2) * Nat.factorial (n / 3) * Nat.factorial (n / 7) * Nat.factorial r
  have hD_pos : 0 < D := by positivity
  have hdvd := lcmUpto_dvd_multinomial_triple n hn
  have hle1 : Nat.lcmUpto n * D ≤ Nat.factorial n * Nat.lcmUpto r :=
    Nat.le_of_dvd (mul_pos (Nat.factorial_pos n) (Nat.lcmUpto_pos r)) hdvd
  have hmult := multinomial_triple_le n
  have hle2 : Nat.lcmUpto n * D ≤
      (2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 42 ^ r * Nat.lcmUpto r) * D := by
    calc
      Nat.lcmUpto n * D ≤ Nat.factorial n * Nat.lcmUpto r := hle1
      _ ≤ (D * (2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 42 ^ r)) * Nat.lcmUpto r :=
        Nat.mul_le_mul_right _ hmult
      _ = (2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 42 ^ r * Nat.lcmUpto r) * D := by ring
  exact Nat.le_of_mul_le_mul_right hle2 hD_pos

/-- Sharper elementary Chebyshev bound: $5^n \cdot \mathrm{lcm}(1, \dots, n) \le 16^n$
(i.e. $\mathrm{lcm}(1, \dots, n) \le (16/5)^n$) for all $n \in \mathbb{N}$. -/
theorem five_pow_mul_lcmUpto_le_sixteen_pow (n : ℕ) :
    5 ^ n * Nat.lcmUpto n ≤ 16 ^ n := by
  by_cases hn : n < 210
  · exact five_pow_mul_lcmUpto_le_small n hn
  have hn210 : 210 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  set r := n - n / 2 - n / 3 - n / 7
  have htriple := lcmUpto_triple_bound n hn1
  have hlcm_r : Nat.lcmUpto r ≤ 4 ^ r := lcmUpto_le_four_pow r
  have h42_pow :
      (5 ^ n * Nat.lcmUpto n) ^ 42 ≤
        (5 ^ n * (2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 168 ^ r)) ^ 42 := by
    refine Nat.pow_le_pow_left (Nat.mul_le_mul_left (5 ^ n) ?_) 42
    calc
      Nat.lcmUpto n ≤ 2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 42 ^ r * Nat.lcmUpto r := htriple
      _ ≤ 2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 42 ^ r * 4 ^ r :=
        Nat.mul_le_mul_left _ hlcm_r
      _ = 2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 168 ^ r := by
        rw [mul_assoc, ← mul_pow]; norm_num
  have h2_le : (2 ^ (n / 2)) ^ 42 ≤ 2 ^ (21 * n) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3_le : (3 ^ (n / 3)) ^ 42 ≤ 3 ^ (14 * n) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7_le : (7 ^ (n / 7)) ^ 42 ≤ 7 ^ (6 * n) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hr_le : 42 * r ≤ n + 85 := sylvester_triple_rem_le n
  have h168_le : (168 ^ r) ^ 42 ≤ 168 ^ (n + 85) := by
    rw [← pow_mul, mul_comm r 42]
    exact Nat.pow_le_pow_right (by norm_num) hr_le
  have hbase : (5 ^ 42 * 2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 168 : ℕ) ^ n * 168 ^ 85 ≤
      (16 ^ 42 : ℕ) ^ n := by
    have hsplit : n = 210 + (n - 210) := by omega
    have h210_check :
        (5 ^ 42 * 2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 168 : ℕ) ^ 210 * 168 ^ 85 ≤
          (16 ^ 42 : ℕ) ^ 210 := by
      decide
    have h1_check :
        (5 ^ 42 * 2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 168 : ℕ) ≤ 16 ^ 42 := by
      decide
    conv_lhs => rw [hsplit, pow_add, mul_assoc, mul_comm _ (168 ^ 85), ← mul_assoc]
    conv_rhs => rw [hsplit, pow_add]
    exact Nat.mul_le_mul h210_check (Nat.pow_le_pow_left h1_check (n - 210))
  have hpow42 : (5 ^ n * Nat.lcmUpto n) ^ 42 ≤ (16 ^ n) ^ 42 := by
    calc
      (5 ^ n * Nat.lcmUpto n) ^ 42
        ≤ (5 ^ n * (2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 168 ^ r)) ^ 42 := h42_pow
      _ = (5 ^ 42) ^ n * (2 ^ (n / 2)) ^ 42 * (3 ^ (n / 3)) ^ 42 *
            (7 ^ (n / 7)) ^ 42 * (168 ^ r) ^ 42 := by
          simp only [mul_pow, ← pow_mul, mul_comm 42 n]
          ring
      _ ≤ (5 ^ 42) ^ n * 2 ^ (21 * n) * 3 ^ (14 * n) * 7 ^ (6 * n) * 168 ^ (n + 85) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2_le) h3_le)
            h7_le) h168_le
      _ = (5 ^ 42 * 2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 168 : ℕ) ^ n * 168 ^ 85 := by
          simp only [pow_add, pow_mul, mul_pow]
          ring
      _ ≤ (16 ^ 42 : ℕ) ^ n := hbase
      _ = (16 ^ n) ^ 42 := by rw [← pow_mul, ← pow_mul, mul_comm 42 n]
  exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) hpow42

end Nat
