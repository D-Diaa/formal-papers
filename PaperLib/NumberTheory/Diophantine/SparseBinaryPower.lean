module

public import PaperLib.Data.Nat.Popcount

import PaperLib.NumberTheory.Diophantine.BinomialPade
import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
import PaperLib.NumberTheory.Diophantine.DyadicFixedPower
import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLogarithms
import TauCeti.NumberTheory.Height.NumberField

/-!
# Corvaja–Zannier's Four-Binary-Digit Perfect Power Theorem and Sharpness

This module formalizes **Corvaja–Zannier's four-binary-digit perfect power theorem**
(Pietro Corvaja and Umberto Zannier, *Finiteness of odd perfect powers with four nonzero binary
digits*, Ann. Inst. Fourier 63(2) (2013), 715–731, Theorem 1.1) unconditionally from standard Lean
axioms, derives its Diophantine-tuple, binary-Hamming-weight, odd-square, and fixed-exponent
`2 ^ (m * d)`-scaling corollaries, and proves base-case classifications, non-vacuity, and
hypothesis-sharpness counterexamples across every assumption of the theorem.

## Main declarations

- `Nat.corvajaZannier_finite_odd_perfectPower_four_binary_digits`: unconditional theorem (from
  standard Lean axioms) stating that
  `{n : ℕ | Odd n ∧ (∃ y d : ℕ, 2 ≤ d ∧ y ^ d = n) ∧ (Nat.digits 2 n).countP (· ≠ 0) = 4}` is
  finite.
- `Nat.finite_four_binary_digit_diophantine_tuples`,
  `Nat.finite_odd_perfectPower_popcount_eq_four`,
  `Nat.finite_odd_sq_four_binary_digits`,
  `Nat.exists_finset_dthPower_eq_four_binary_digits`: consequences deducing finiteness of
  Diophantine tuples `(y, d, m₁, m₂, m₃)` with `2 ≤ y`, `2 ≤ d`, `0 < m₁ < m₂ < m₃`, and
  `y ^ d = 1 + 2 ^ m₁ + 2 ^ m₂ + 2 ^ m₃`, finiteness in `Nat.popcount` form, finiteness of odd
  squares with four nonzero binary digits, and the finite `2 ^ (m * d)` scaling parameterization of
  `d`-th powers (`2 ≤ d`) with four nonzero binary digits.
- `Nat.odd_perfectPower_one_binary_digit_eq_singleton`,
  `Nat.odd_perfectPower_two_binary_digits_eq_singleton`,
  `Nat.two_hundred_twenty_five_mem_odd_perfectPower_four_binary_digits`: base cases (under standard
  Lean axioms) classifying odd perfect powers with `1` (`{1}`) or `2` (`{9}`) nonzero binary digits
  and exhibiting `225 = 15 ^ 2 = 1 + 2 ^ 5 + 2 ^ 6 + 2 ^ 7` in Corvaja–Zannier's finite set.
- `Nat.infinite_even_perfectPower_four_binary_digits`,
  `Nat.infinite_odd_first_power_four_binary_digits`,
  `Nat.infinite_odd_sq_three_binary_digits`,
  `Nat.infinite_not_dvd_cube_four_digits_of_three_le`: hypothesis-sharpness (under standard Lean
  axioms) counterexamples showing that dropping `Odd n`, weakening `2 ≤ d` to `1 ≤ d`, replacing `4`
  by `3` binary digits, or replacing binary radix `2` by any radix `b ≥ 3` yields an infinite set.
-/

public section

namespace Nat

/-! ### Private Helpers on Sparse Radix Digit Counts -/

private lemma list_countP_ne_zero_eq_sum_of_lt_two :
    ∀ {L : List ℕ}, (∀ d ∈ L, d < 2) → L.countP (· ≠ 0) = L.sum
  | [], _ => rfl
  | d :: L, hL => by
    have hd : d < 2 := hL d List.mem_cons_self
    have htail : ∀ x ∈ L, x < 2 := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    rw [List.countP_cons, List.sum_cons, list_countP_ne_zero_eq_sum_of_lt_two htail]
    interval_cases d <;> simp [Nat.add_comm]

private lemma countP_digits_two_eq_popcount (n : ℕ) :
    (Nat.digits 2 n).countP (· ≠ 0) = n.popcount := by
  rw [popcount_eq_sum_digits_two]
  exact list_countP_ne_zero_eq_sum_of_lt_two fun d hd ↦ Nat.digits_lt_base (by decide) hd

private lemma countP_digits_add_mul {b d q : ℕ} (hb : 2 ≤ b) (hd : d < b) :
    (Nat.digits b (d + b * q)).countP (· ≠ 0) =
      (if d = 0 then 0 else 1) + (Nat.digits b q).countP (· ≠ 0) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · rw [Nat.digits_add b hb 0 q hd (Or.inr hq0), List.countP_cons]
      simp
  · rw [Nat.digits_add b hb d q hd (Or.inl hd0), List.countP_cons]
    simp [hd0, Nat.add_comm]

private lemma countP_digits_of_lt {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hcb : c < b) :
    (Nat.digits b c).countP (· ≠ 0) = 1 := by
  have h := countP_digits_add_mul (q := 0) hb hcb
  have hc0 : c ≠ 0 := by omega
  simpa [hc0] using h

private lemma countP_digits_add_pow_mul {b k : ℕ} (hb : 2 ≤ b) :
    ∀ {r : ℕ}, r < b ^ k → ∀ q : ℕ,
      (Nat.digits b (r + b ^ k * q)).countP (· ≠ 0) =
        (Nat.digits b r).countP (· ≠ 0) + (Nat.digits b q).countP (· ≠ 0) := by
  induction k with
  | zero =>
    intro r hr q
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp
  | succ k ih =>
    intro r hr q
    have hb_pos : 0 < b := by omega
    have hmod : r % b < b := Nat.mod_lt r hb_pos
    have hdiv : r / b < b ^ k := by
      apply Nat.div_lt_of_lt_mul
      simpa [pow_succ'] using hr
    have hsplit : r + b ^ (k + 1) * q = r % b + b * (r / b + b ^ k * q) := by
      have h1 : r % b + b * (r / b) = r := Nat.mod_add_div r b
      calc r + b ^ (k + 1) * q
        _ = (r % b + b * (r / b)) + b * b ^ k * q := by rw [h1, pow_succ']
        _ = r % b + b * (r / b + b ^ k * q) := by ring
    have hr_eq : (Nat.digits b r).countP (· ≠ 0) =
        (if r % b = 0 then 0 else 1) + (Nat.digits b (r / b)).countP (· ≠ 0) := by
      conv_lhs => rw [← Nat.mod_add_div r b]
      exact countP_digits_add_mul hb hmod
    rw [hsplit, countP_digits_add_mul hb hmod, ih hdiv q, hr_eq, Nat.add_assoc]

private lemma countP_digits_nested_three {b c₀ c₁ c₂ d₁ d₂ : ℕ}
    (hb : 2 ≤ b)
    (hc₀ : 1 ≤ c₀) (hc₀b : c₀ < b)
    (hc₁ : 1 ≤ c₁) (hc₁b : c₁ < b)
    (hc₂ : 1 ≤ c₂) (hc₂b : c₂ < b)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    (Nat.digits b (c₀ + b ^ d₁ * (c₁ + b ^ d₂ * c₂))).countP (· ≠ 0) = 3 := by
  have hlt₁ : c₀ < b ^ d₁ := hc₀b.trans_le (Nat.le_self_pow (by omega) b)
  have hlt₂ : c₁ < b ^ d₂ := hc₁b.trans_le (Nat.le_self_pow (by omega) b)
  rw [countP_digits_add_pow_mul hb hlt₁, countP_digits_add_pow_mul hb hlt₂,
    countP_digits_of_lt hb hc₀ hc₀b, countP_digits_of_lt hb hc₁ hc₁b,
    countP_digits_of_lt hb hc₂ hc₂b]

private lemma countP_digits_nested_four {b c₀ c₁ c₂ c₃ d₁ d₂ d₃ : ℕ}
    (hb : 2 ≤ b)
    (hc₀ : 1 ≤ c₀) (hc₀b : c₀ < b)
    (hc₁ : 1 ≤ c₁) (hc₁b : c₁ < b)
    (hc₂ : 1 ≤ c₂) (hc₂b : c₂ < b)
    (hc₃ : 1 ≤ c₃) (hc₃b : c₃ < b)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃) :
    (Nat.digits b (c₀ + b ^ d₁ * (c₁ + b ^ d₂ * (c₂ + b ^ d₃ * c₃)))).countP (· ≠ 0) = 4 := by
  have hlt₁ : c₀ < b ^ d₁ := hc₀b.trans_le (Nat.le_self_pow (by omega) b)
  rw [countP_digits_add_pow_mul hb hlt₁, countP_digits_of_lt hb hc₀ hc₀b,
    countP_digits_nested_three hb hc₁ hc₁b hc₂ hc₂b hc₃ hc₃b hd₂ hd₃]

private lemma exists_two_pow_add_mul_of_popcount_eq_succ {m k : ℕ}
    (hm : m.popcount = k + 1) :
    ∃ a v : ℕ, v.popcount = k ∧ m = 2 ^ a + 2 ^ (a + 1) * v := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨a, u, ⟨v, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  rw [popcount_two_pow_mul, popcount_two_mul_add_one] at hm
  exact ⟨a, v, by omega, by rw [pow_succ]; ring⟩

private lemma exists_ordered_exponents_of_odd_countP_eq_four {n : ℕ}
    (hodd : Odd n) (hcnt : (Nat.digits 2 n).countP (· ≠ 0) = 4) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ n = 1 + 2 ^ a + 2 ^ b + 2 ^ c := by
  obtain ⟨m, rfl⟩ := hodd
  rw [countP_digits_two_eq_popcount, popcount_two_mul_add_one] at hcnt
  have hm3 : m.popcount = 2 + 1 := by omega
  obtain ⟨d₁, v₁, hv₁, rfl⟩ := exists_two_pow_add_mul_of_popcount_eq_succ hm3
  obtain ⟨d₂, v₂, hv₂, rfl⟩ := exists_two_pow_add_mul_of_popcount_eq_succ hv₁
  obtain ⟨d₃, rfl⟩ := popcount_eq_one_iff.mp hv₂
  refine ⟨d₁ + 1, d₁ + d₂ + 2, d₁ + d₂ + d₃ + 3, by omega, by omega, by omega, ?_⟩
  simp only [pow_add, pow_one]
  ring

end Nat

section UnboundedExponentHelpers

private lemma le_mul_sq_of_le_mul_log_sq {x K : ℝ} (hx : 1 ≤ x) (hK : 0 ≤ K)
    (hle : x ≤ K * (Real.log x) ^ 2) : x ≤ 256 * K ^ 2 := by
  have hx_pos : 0 < x := by positivity
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog4 : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hx_pos] at h1
    linarith
  have hsq : (Real.log x) ^ 2 ≤ 16 * x ^ (1 / 2 : ℝ) := by
    calc (Real.log x) ^ 2
      _ ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog4 2
      _ = 16 * (x ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
      _ = 16 * x ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]
          norm_num
  have hhalf : x ≤ 16 * K * x ^ (1 / 2 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hK]
  have hsq2 : x ^ 2 ≤ (16 * K) ^ 2 * x := by
    calc x ^ 2
      _ ≤ (16 * K * x ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hx_pos.le hhalf 2
      _ = (16 * K) ^ 2 * (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by ring
      _ = (16 * K) ^ 2 * x := by
          rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]
          norm_num
  nlinarith

private lemma log_two_and_three_bounds :
    (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 ∧ 1 < Real.log 3 ∧ Real.log 3 < 2 := by
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h2_lt_exp : (2 : ℝ) < Real.exp 1 := by
    have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hsq : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hhalf 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlt := Real.log_lt_log (Real.exp_pos 1) (hexp_lt3.trans (by norm_num : (3 : ℝ) < 2 ^ 2))
    rw [Real.log_exp, Real.log_pow] at hlt
    norm_num at hlt
    linarith
  · have hlt := Real.log_lt_log (by norm_num) h2_lt_exp
    rwa [Real.log_exp] at hlt
  · have hlt := Real.log_lt_log (Real.exp_pos 1) hexp_lt3
    rwa [Real.log_exp] at hlt
  · have hsq : (2 : ℝ) ^ 2 < Real.exp 1 ^ 2 := pow_lt_pow_left₀ h2_lt_exp (by norm_num) (by decide)
    rw [← Real.exp_nat_mul] at hsq
    have h3 : (3 : ℝ) < Real.exp 2 := by norm_num at hsq; linarith
    have hlt := Real.log_lt_log (by norm_num) h3
    rwa [Real.log_exp] at hlt

private lemma isMulIndepPair_odd_two {z : ℕ} (hz : Odd z) (hz3 : 3 ≤ z) :
    PaperLib.Real.IsMulIndepPair (z : ℝ) 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [PaperLib.Real.isMulIndepPair_iff]
  refine ⟨by positivity, by norm_num, fun k₁ k₂ hmul ↦ ?_⟩
  have hmulQ : (z : ℚ) ^ k₁ * (2 : ℚ) ^ k₂ = 1 := by
    apply Rat.cast_injective (α := ℝ)
    simpa using hmul
  have hzQ_ne : (z : ℚ) ≠ 0 := by positivity
  have hndvd : ¬ 2 ∣ z := even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hz)
  have hv_z : padicValRat 2 (z : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hndvd]
    rfl
  have hv_2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by norm_num)
  have hv_prod := congrArg (padicValRat 2) hmulQ
  rw [padicValRat.mul (zpow_ne_zero _ hzQ_ne) (by positivity),
    padicValRat.zpow, padicValRat.zpow, hv_z, hv_2, mul_zero, mul_one, zero_add,
    padicValRat.one] at hv_prod
  subst hv_prod
  simp only [zpow_zero, mul_one] at hmul
  have hlog := congrArg Real.log hmul
  rw [Real.log_zpow, Real.log_one] at hlog
  have hlog_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hk₁0 : (k₁ : ℝ) = 0 := (mul_eq_zero.mp hlog).resolve_right hlog_pos.ne'
  exact ⟨Int.cast_eq_zero.mp hk₁0, rfl⟩

private lemma elementary_odd_prime_bounds {q z a b c : ℕ}
    (hq5 : 5 ≤ q) (hq_odd : Odd q) (hz : Odd z) (hab : a < b) (hbc : b < c)
    (heq : z ^ q = 1 + 2 ^ a + 2 ^ b + 2 ^ c) :
    3 ≤ z ∧ z ^ q < 2 ^ (c + 2) ∧ q * a ≤ c + 1 ∧ q < c := by
  have hz3 : 3 ≤ z := by
    obtain ⟨kz, rfl⟩ := hz
    rcases eq_or_ne kz 0 with rfl | hkz
    · norm_num at heq
      have : 0 < 2 ^ a + 2 ^ b + 2 ^ c := by positivity
      omega
    · omega
  have hzq_lt : z ^ q < 2 ^ (c + 2) := by
    have ha_lt : 2 ^ a < 2 ^ c := Nat.pow_lt_pow_right (by norm_num) (hab.trans hbc)
    have hb_lt : 2 ^ b < 2 ^ c := Nat.pow_lt_pow_right (by norm_num) hbc
    have h1_le : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by norm_num)
    have hc2 : 2 ^ (c + 2) = 4 * 2 ^ c := by rw [pow_add]; ring
    omega
  have hqa : q * a ≤ c + 1 := by
    have hfac : (z : ℤ) ^ q - 1 = ((z : ℤ) - 1) * ∑ j ∈ Finset.range q, (z : ℤ) ^ j := by
      rw [mul_comm]; exact (geom_sum_mul (z : ℤ) q).symm
    have hdvd_rhs : (2 : ℤ) ^ a ∣ (z : ℤ) ^ q - 1 := by
      refine ⟨1 + (2 : ℤ) ^ (b - a) + (2 : ℤ) ^ (c - a), ?_⟩
      have hb_eq : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add]; congr 1; omega
      have hc_eq : 2 ^ c = 2 ^ a * 2 ^ (c - a) := by rw [← pow_add]; congr 1; omega
      have heqZ : (z : ℤ) ^ q = 1 + ((2 ^ a : ℕ) : ℤ) + ((2 ^ b : ℕ) : ℤ) + ((2 ^ c : ℕ) : ℤ) := by
        exact_mod_cast heq
      rw [heqZ, hb_eq, hc_eq]; push_cast; ring
    have hsum_odd : Odd (∑ j ∈ Finset.range q, (z : ℤ) ^ j) := by
      have hzZ : Odd (z : ℤ) := by obtain ⟨u, rfl⟩ := hz; exact ⟨u, by push_cast; ring⟩
      have hmod2 : (∑ j ∈ Finset.range q, (z : ℤ) ^ j) % 2 = 1 := by
        have hterm : ∀ j ∈ Finset.range q, (z : ℤ) ^ j % 2 = 1 := fun j _ ↦
          Int.odd_iff.mp hzZ.pow
        rw [Finset.sum_int_mod, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.odd_iff.mp hq_odd
      exact Int.odd_iff.mpr hmod2
    have hcop : IsCoprime ((2 : ℤ) ^ a) (∑ j ∈ Finset.range q, (z : ℤ) ^ j) := by
      have hcop2 : IsCoprime (2 : ℤ) (∑ j ∈ Finset.range q, (z : ℤ) ^ j) := by
        obtain ⟨k_o, hk_o⟩ := hsum_odd
        exact ⟨-(k_o : ℤ), 1, by rw [hk_o]; ring⟩
      exact hcop2.pow_left
    have hdvd_z1 : ((2 ^ a : ℕ) : ℤ) ∣ ((z - 1 : ℕ) : ℤ) := by
      have hcast1 : ((2 ^ a : ℕ) : ℤ) = (2 : ℤ) ^ a := by push_cast; rfl
      have hcast2 : ((z - 1 : ℕ) : ℤ) = (z : ℤ) - 1 := by omega
      rw [hcast1, hcast2]
      exact hcop.dvd_of_dvd_mul_right (hfac ▸ hdvd_rhs)
    have hle_z1 : 2 ^ a ≤ z - 1 := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hdvd_z1)
    have hpow_lt : 2 ^ (q * a) < 2 ^ (c + 2) := by
      calc 2 ^ (q * a)
        _ = (2 ^ a) ^ q := by rw [mul_comm q a, pow_mul]
        _ < z ^ q := Nat.pow_lt_pow_left (by omega) (by omega)
        _ < 2 ^ (c + 2) := hzq_lt
    have : q * a < c + 2 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow_lt
    omega
  have hq_lt_c : q < c := by
    have h23 : ∀ m ≥ 5, 2 ^ (m + 2) < 3 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m _ ih =>
        calc 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
          _ < 3 * 3 ^ m := by omega
          _ = 3 ^ (m + 1) := by ring
    have hlt_pow : 2 ^ (q + 2) < 2 ^ (c + 2) :=
      (h23 q hq5).trans_le ((Nat.pow_le_pow_left hz3 q).trans hzq_lt.le)
    have : q + 2 < c + 2 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt_pow
    omega
  exact ⟨hz3, hzq_lt, hqa, hq_lt_c⟩

private lemma three_mul_lt_four_mul_of_large_prime {q z a b c : ℕ}
    (hq32 : 32 ≤ q) (hq_big : 256 * (400000 : ℕ) ^ 2 < q)
    (hz : Odd z) (hz3 : 3 ≤ z) (hab : a < b) (hbc : b < c)
    (hzq_lt : z ^ q < 2 ^ (c + 2)) (hq_lt_c : q < c)
    (heq : z ^ q = 1 + 2 ^ a + 2 ^ b + 2 ^ c) :
    3 * c < 4 * b := by
  by_contra hle4b
  push Not at hle4b
  obtain ⟨hlog2_gt, hlog2_lt, hlog3_gt, hlog3_lt⟩ := log_two_and_three_bounds
  let E : IntermediateField ℚ ℝ := ⊥
  have hD : Module.finrank ℚ E = 1 := IntermediateField.finrank_bot
  let γ₁ : E := ⟨(z : ℝ), E.natCast_mem z⟩
  have h2_mem : (2 : ℝ) ∈ E := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact E.add_mem E.one_mem E.one_mem
  let γ₂ : E := ⟨(2 : ℝ), h2_mem⟩
  have hγ₁_val : (γ₁ : ℝ) = (z : ℝ) := rfl
  have hγ₂_val : (γ₂ : ℝ) = (2 : ℝ) := rfl
  have hlogz_gt1 : 1 < Real.log (z : ℝ) :=
    hlog3_gt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hz3))
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hcR_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
  have h2c_lt_zq : 2 ^ c < z ^ q := by
    rw [heq]
    have : 0 < 2 ^ a + 2 ^ b := by positivity
    omega
  have hlogz_lb : (c : ℝ) * Real.log 2 / (q : ℝ) < Real.log (z : ℝ) := by
    have h2c : (2 : ℝ) ^ c < (z : ℝ) ^ q := by exact_mod_cast h2c_lt_zq
    have hlog := Real.log_lt_log (by positivity) h2c
    rw [Real.log_pow, Real.log_pow] at hlog
    rwa [div_lt_iff₀ hqR_pos, mul_comm (Real.log (z : ℝ))]
  have hlogz_ub : Real.log (z : ℝ) ≤ 2 * (c : ℝ) / (q : ℝ) := by
    have hzqR : (z : ℝ) ^ q ≤ (2 : ℝ) ^ (c + 2) := by exact_mod_cast hzq_lt.le
    have hlog := Real.log_le_log (by positivity) hzqR
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [le_div_iff₀ hqR_pos, mul_comm (Real.log (z : ℝ))]
    have hc2 : ((c + 2 : ℕ) : ℝ) * Real.log 2 ≤ 2 * (c : ℝ) := by
      push_cast; have : (32 : ℝ) ≤ c := by exact_mod_cast hq32.trans hq_lt_c.le
      nlinarith
    linarith
  have hlogB₁ : PaperLib.Real.lmnLogBound (Module.finrank ℚ E) (γ₁ : ℝ) ≤ Real.log (z : ℝ) := by
    rw [hD, hγ₁_val, PaperLib.Real.lmnLogBound_def, NumberField.absLogHeight₁_natCast,
      abs_of_pos hlogz_pos]
    simp only [Nat.cast_one, div_one]
    exact max_le le_rfl (max_le le_rfl hlogz_gt1.le)
  have hlogB₂ :
      PaperLib.Real.lmnLogBound (Module.finrank ℚ E) (γ₂ : ℝ) ≤ Real.log (Real.exp 1) := by
    rw [hD, hγ₂_val, Real.log_exp, PaperLib.Real.lmnLogBound_def,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, NumberField.absLogHeight₁_natCast,
      Nat.cast_ofNat, abs_of_pos (by linarith)]
    simp only [Nat.cast_one, div_one]
    exact max_le hlog2_lt.le (max_le hlog2_lt.le le_rfl)
  let b₂_z : ℤ := -(c : ℤ)
  have hub_lin :
      |((q : ℤ) : ℝ) * Real.log (γ₁ : ℝ) + (b₂_z : ℝ) * Real.log (γ₂ : ℝ)| ≤
        3 * (2 : ℝ) ^ (-((c - b : ℕ) : ℝ)) := by
    dsimp only [b₂_z]
    rw [hγ₁_val, hγ₂_val, Int.cast_natCast, Int.cast_neg, Int.cast_natCast]
    set X_rat : ℝ := (z : ℝ) ^ q / (2 : ℝ) ^ c
    have hX_gt1 : 1 < X_rat := (one_lt_div (by positivity)).mpr (by exact_mod_cast h2c_lt_zq)
    have hX_sub : X_rat - 1 ≤ 3 * (2 : ℝ) ^ (-((c - b : ℕ) : ℝ)) := by
      dsimp [X_rat]
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      have hsub_le : z ^ q - 2 ^ c ≤ 3 * 2 ^ b := by
        have ha_lt : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
        have h1_le : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
        omega
      have hsubR : (z : ℝ) ^ q - (2 : ℝ) ^ c ≤ 3 * (2 : ℝ) ^ b := by
        have hle : z ^ q ≤ 3 * 2 ^ b + 2 ^ c := by omega
        have hleR : (z : ℝ) ^ q ≤ 3 * (2 : ℝ) ^ b + (2 : ℝ) ^ c := by exact_mod_cast hle
        linarith
      have hpow_eq : (3 : ℝ) * (2 : ℝ) ^ (-((c - b : ℕ) : ℝ)) * (2 : ℝ) ^ c = 3 * (2 : ℝ) ^ b := by
        rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) c, ← Real.rpow_add (by norm_num),
          show -((c - b : ℕ) : ℝ) + (c : ℝ) = (b : ℝ) by push_cast [hbc.le]; ring,
          Real.rpow_natCast]
      linarith
    have hlogX : Real.log X_rat = (q : ℝ) * Real.log (z : ℝ) + -(c : ℝ) * Real.log 2 := by
      dsimp [X_rat]
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    rw [← hlogX, abs_of_pos (Real.log_pos hX_gt1)]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans hX_sub
  have hlmn := PaperLib.Real.mul_log_sub_log_lt_of_lmn E (γ₁ := γ₁) (γ₂ := γ₂)
    (b₁ := (q : ℤ)) (b₂ := b₂_z) (B₁ := (z : ℝ)) (B₂ := Real.exp 1)
    (C := 3) (ρ := 2) (x := ((c - b : ℕ) : ℝ))
    (by rw [hγ₁_val]; positivity) (by rw [hγ₂_val]; norm_num)
    (by rw [hγ₁_val, hγ₂_val]; exact isMulIndepPair_odd_two hz hz3)
    (by positivity) (by dsimp only [b₂_z]; omega) (by exact_mod_cast (by omega : 1 < z))
    (Real.one_lt_exp_iff.mpr zero_lt_one) hlogB₁ hlogB₂ (by norm_num) (by norm_num) hub_lin
  have hb'_le :
      PaperLib.Real.lmnCoeffBound 1 (z : ℝ) (Real.exp 1) (q : ℤ) (-(c : ℤ)) ≤ 3 * (q : ℝ) := by
    rw [PaperLib.Real.lmnCoeffBound_def, Real.log_exp]
    simp only [Nat.cast_one, one_mul, mul_one, Int.cast_natCast, Int.cast_neg, abs_neg,
      Nat.abs_cast, div_one]
    have hdiv_lt : (c : ℝ) / Real.log (z : ℝ) ≤ 2 * (q : ℝ) := by
      rw [div_le_iff₀ hlogz_pos]
      have h1 := mul_lt_mul_of_pos_right hlogz_lb hqR_pos
      rw [div_mul_cancel₀ _ hqR_pos.ne'] at h1
      nlinarith
    linarith
  have hlogq_ge3 : 3 ≤ Real.log (q : ℝ) := by
    have h27 : (3 : ℝ) ^ 3 ≤ (q : ℝ) := by norm_num; exact_mod_cast (by omega : 27 ≤ q)
    have hle := Real.log_le_log (by norm_num) h27
    rw [Real.log_pow] at hle
    norm_num at hle
    linarith
  have hmax_le :
      max (Real.log (PaperLib.Real.lmnCoeffBound 1 (z : ℝ) (Real.exp 1) (q : ℤ) (-(c : ℤ))) +
        0.14) (max (21 / (1 : ℝ)) (1 / 2)) ≤ 7 * Real.log (q : ℝ) := by
    refine max_le ?_ (max_le (by linarith) (by linarith))
    have hb'_pos :
        0 < PaperLib.Real.lmnCoeffBound 1 (z : ℝ) (Real.exp 1) (q : ℤ) (-(c : ℤ)) := by
      rw [PaperLib.Real.lmnCoeffBound_def, Real.log_exp]
      simp only [Nat.cast_one, one_mul, mul_one, Int.cast_natCast, Int.cast_neg, abs_neg,
        Nat.abs_cast, div_one]
      positivity
    have hlog_b' :
        Real.log (PaperLib.Real.lmnCoeffBound 1 (z : ℝ) (Real.exp 1) (q : ℤ) (-(c : ℤ))) ≤
          Real.log 3 + Real.log (q : ℝ) := by
      rw [← Real.log_mul (by norm_num) hqR_pos.ne']
      exact Real.log_le_log hb'_pos hb'_le
    linarith
  have hrhs_le :
      PaperLib.Real.lmnLowerBoundRHS (Module.finrank ℚ E) (z : ℝ) (Real.exp 1) (q : ℤ)
          (-(c : ℤ)) ≤
        2500 * (Real.log (q : ℝ)) ^ 2 * ((c : ℝ) / (q : ℝ)) := by
    rw [hD, PaperLib.Real.lmnLowerBoundRHS_def, Real.log_exp]
    simp only [Nat.cast_one, one_pow, mul_one]
    have hsq_le :
        (max (Real.log (PaperLib.Real.lmnCoeffBound 1 (z : ℝ) (Real.exp 1) (q : ℤ) (-(c : ℤ))) +
            0.14)
          (max (21 / (1 : ℝ)) (1 / 2))) ^ 2 ≤ 49 * (Real.log (q : ℝ)) ^ 2 := by
      calc _ ≤ (7 * Real.log (q : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _)))
              hmax_le 2
        _ = 49 * (Real.log (q : ℝ)) ^ 2 := by ring
    calc 24.34 * _ ^ 2 * Real.log (z : ℝ)
      _ ≤ 24.34 * (49 * (Real.log (q : ℝ)) ^ 2) * (2 * (c : ℝ) / (q : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hlogz_ub
            hlogz_pos.le (by positivity)
      _ ≤ 2500 * (Real.log (q : ℝ)) ^ 2 * ((c : ℝ) / (q : ℝ)) := by
          rw [mul_div_assoc (2 : ℝ)]
          have : 0 ≤ (Real.log (q : ℝ)) ^ 2 * ((c : ℝ) / (q : ℝ)) := by positivity
          linarith
  have hlhs_ge : (c : ℝ) / 16 ≤ ((c - b : ℕ) : ℝ) * Real.log 2 - Real.log 3 := by
    have hcb4 : c ≤ 4 * (c - b) := by omega
    have hcbR : (c : ℝ) / 4 ≤ ((c - b : ℕ) : ℝ) := by
      have : (c : ℝ) ≤ 4 * ((c - b : ℕ) : ℝ) := by exact_mod_cast hcb4
      linarith
    have hc32 : (32 : ℝ) ≤ c := by exact_mod_cast hq32.trans hq_lt_c.le
    nlinarith
  have hineq : (c : ℝ) / 16 < 2500 * (Real.log (q : ℝ)) ^ 2 * ((c : ℝ) / (q : ℝ)) :=
    hlhs_ge.trans_lt (hlmn.trans_le hrhs_le)
  have hq_le_log : (q : ℝ) ≤ 400000 * (Real.log (q : ℝ)) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hineq hqR_pos
    rw [mul_assoc, div_mul_cancel₀ _ hqR_pos.ne'] at hmul
    have h1 : (c : ℝ) * ((q : ℝ) / 16) < (c : ℝ) * (2500 * (Real.log (q : ℝ)) ^ 2) := by
      linarith
    have h2 := lt_of_mul_lt_mul_left h1 hcR_pos.le
    linarith
  have hq_bound := le_mul_sq_of_le_mul_log_sq (by exact_mod_cast (by omega : 1 ≤ q))
    (by norm_num) hq_le_log
  have hq_gtR : (256 : ℝ) * (400000 : ℝ) ^ 2 < (q : ℝ) := by exact_mod_cast hq_big
  linarith

private lemma two_pow_le_of_three_mul_lt_four_mul {q z a b c : ℕ}
    (hq25 : 25 ≤ q) (hq_odd : Odd q) (hz : Odd z) (ha : 0 < a) (hbc : b < c)
    (hqa : q * a ≤ c + 1) (h3c4b : 3 * c < 4 * b)
    (hzq_lt : z ^ q < 2 ^ (c + 2)) (heq : z ^ q = 1 + 2 ^ a + 2 ^ b + 2 ^ c) :
    2 ^ a ≤ 1024 * q ^ 6 := by
  have hb18 : 18 * a ≤ b := by
    have h25a : 25 * a ≤ q * a := Nat.mul_le_mul_right a hq25
    omega
  have hdiv_ge3 : 3 ≤ b / (6 * a) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  obtain ⟨m', hm'_eq⟩ : ∃ m', b / (6 * a) = m' + 3 :=
    ⟨b / (6 * a) - 3, (Nat.sub_add_cancel hdiv_ge3).symm⟩
  set m : ℕ := m' + 3
  set p₀ : ℕ := 2 * m' + 5
  set q₀ : ℕ := m' + 3
  set N : ℕ := p₀ + q₀ + 1
  have hN_eq : N = 3 * m := by dsimp only [N, p₀, q₀, m]; ring
  have hM_le_b : (p₀ + q₀ + 2) * a ≤ b := by
    have h1 : m * (6 * a) ≤ b := by
      rw [show m = b / (6 * a) from hm'_eq.symm]
      exact Nat.div_mul_le_self b (6 * a)
    have h2 : p₀ + q₀ + 2 ≤ 6 * m := by dsimp only [p₀, q₀, m]; omega
    exact (Nat.mul_le_mul_right a h2).trans (by linarith)
  have hz_le : z ≤ 2 ^ (m * a) := by
    by_contra hgt; push Not at hgt
    have hdiv : b < 6 * a * (m + 1) := by
      rw [show m = b / (6 * a) from hm'_eq.symm]
      exact Nat.lt_mul_div_succ b (by omega)
    have hm_bound : 6 * a * (m + 1) ≤ 8 * (m * a) := by
      have : 6 * (m + 1) ≤ 8 * m := by dsimp only [m]; omega
      calc 6 * a * (m + 1) = 6 * (m + 1) * a := by ring
        _ ≤ 8 * m * a := Nat.mul_le_mul_right a this
        _ = 8 * (m * a) := by ring
    have hc_lt : c + 2 ≤ q * (m * a) := by
      have h75 : 75 * (m * a) ≤ 3 * q * (m * a) :=
        Nat.mul_le_mul_right (m * a) (by omega)
      have hma_pos : 3 ≤ m * a := by
        have : 3 ≤ m := by dsimp only [m]; omega
        nlinarith
      linarith
    have hpow_ge : 2 ^ (c + 2) ≤ z ^ q := by
      calc 2 ^ (c + 2)
        _ ≤ 2 ^ (q * (m * a)) := Nat.pow_le_pow_right (by norm_num) hc_lt
        _ = (2 ^ (m * a)) ^ q := by rw [mul_comm q _, pow_mul]
        _ ≤ z ^ q := Nat.pow_le_pow_left hgt.le q
    omega
  have hdvd : ((2 ^ b : ℕ) : ℤ) ∣ (z : ℤ) ^ q - (1 + (2 ^ a : ℕ)) := by
    refine ⟨1 + (2 : ℤ) ^ (c - b), ?_⟩
    have hc_eq : 2 ^ c = 2 ^ b * 2 ^ (c - b) := by rw [← pow_add]; congr 1; omega
    have heqZ : (z : ℤ) ^ q = 1 + ((2 ^ a : ℕ) : ℤ) + ((2 ^ b : ℕ) : ℤ) + ((2 ^ c : ℕ) : ℤ) := by
      exact_mod_cast heq
    rw [heqZ, hc_eq]; push_cast; ring
  have hpade :=
    Nat.dyadic_binomialPade_obstruction_odd (by omega : 3 ≤ q) hq_odd hz ha p₀ q₀ hM_le_b hdvd
  have hrhs_le :
      2 ^ ((p₀ + 1) * a + 3 * N + 1) + z * 2 ^ (q₀ * a + 3 * N + 1) ≤
        2 ^ (2 * m * a) * 2 ^ (10 * m) := by
    have hp1 : (p₀ + 1) * a = 2 * m * a := by
      have : p₀ + 1 = 2 * m := by dsimp only [p₀, m]; ring
      rw [this]
    have hmq : m * a + (q₀ * a + 3 * N + 1) = 2 * m * a + 3 * N + 1 := by
      dsimp only [q₀, m]; ring
    have ht2 : z * 2 ^ (q₀ * a + 3 * N + 1) ≤ 2 ^ (2 * m * a + 3 * N + 1) := by
      calc z * 2 ^ (q₀ * a + 3 * N + 1)
        _ ≤ 2 ^ (m * a) * 2 ^ (q₀ * a + 3 * N + 1) := Nat.mul_le_mul_right _ hz_le
        _ = 2 ^ (m * a + (q₀ * a + 3 * N + 1)) := (pow_add _ _ _).symm
        _ = 2 ^ (2 * m * a + 3 * N + 1) := by rw [hmq]
    have hsum :
        2 ^ ((p₀ + 1) * a + 3 * N + 1) + z * 2 ^ (q₀ * a + 3 * N + 1) ≤
          2 ^ (2 * m * a + 3 * N + 2) := by
      rw [hp1, show 2 * m * a + 3 * N + 2 = (2 * m * a + 3 * N + 1) + 1 by omega, pow_succ]
      omega
    refine hsum.trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [hN_eq]; dsimp only [m]; omega)
  have hpow_m : 2 ^ (2 * m * a) * (2 ^ a) ^ m ≤ 2 ^ (2 * m * a) * (1024 * q ^ 6) ^ m := by
    calc 2 ^ (2 * m * a) * (2 ^ a) ^ m
      _ = 2 ^ (N * a) := by
          rw [← pow_mul, ← pow_add, hN_eq]; congr 1; ring
      _ ≤ q ^ (2 * N) * (2 ^ ((p₀ + 1) * a + 3 * N + 1) + z * 2 ^ (q₀ * a + 3 * N + 1)) := hpade
      _ ≤ q ^ (2 * N) * (2 ^ (2 * m * a) * 2 ^ (10 * m)) := Nat.mul_le_mul_left _ hrhs_le
      _ = 2 ^ (2 * m * a) * ((2 ^ 10) ^ m * (q ^ 6) ^ m) := by
          rw [hN_eq, ← pow_mul 2 10 m, ← pow_mul q 6 m,
            show 2 * (3 * m) = 6 * m by ring]; ring
      _ = 2 ^ (2 * m * a) * (1024 * q ^ 6) ^ m := by
          rw [← mul_pow]; norm_num
  have hm_le : (2 ^ a) ^ m ≤ (1024 * q ^ 6) ^ m :=
    Nat.le_of_mul_le_mul_left hpow_m (by positivity)
  exact (Nat.pow_le_pow_iff_left (by omega : m ≠ 0)).mp hm_le

private lemma exists_odd_prime_bound_four_binary_digits :
    ∃ Q₀ : ℕ, ∀ {q z a b c : ℕ},
      q.Prime → Odd q → Odd z → 0 < a → a < b → b < c →
        z ^ q = 1 + 2 ^ a + 2 ^ b + 2 ^ c → q ≤ Q₀ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set C_Yu : ℝ := NumberField.yuPadicConst 2 1 1 1 2
  set Q₁ : ℕ := 256 * (400000 : ℕ) ^ 2 + 32
  set Q₀ : ℕ := max Q₁ ⌈256 * (24 * C_Yu) ^ 2⌉₊
  refine ⟨Q₀, fun {q z a b c} hq hq_odd hz ha hab hbc heq ↦ ?_⟩
  by_contra hgt_Q₀
  push Not at hgt_Q₀
  have hq_gt_Q₁ : Q₁ < q := lt_of_le_of_lt (le_max_left _ _) hgt_Q₀
  have hq32 : 32 ≤ q := by dsimp [Q₁] at hq_gt_Q₁; omega
  obtain ⟨hz3, hzq_lt, hqa, hq_lt_c⟩ :=
    elementary_odd_prime_bounds (by omega) hq_odd hz hab hbc heq
  have h3c4b : 3 * c < 4 * b :=
    three_mul_lt_four_mul_of_large_prime hq32 (by dsimp [Q₁] at hq_gt_Q₁; omega)
      hz hz3 hab hbc hzq_lt hq_lt_c heq
  have h2a_le : 2 ^ a ≤ 1024 * q ^ 6 :=
    two_pow_le_of_three_mul_lt_four_mul (by omega) hq_odd hz ha hbc hqa h3c4b hzq_lt heq
  obtain ⟨_, hlog2_lt, hlog3_gt, _⟩ := log_two_and_three_bounds
  set m₀ : ℕ := 1 + 2 ^ a
  set u_odd : ℕ := 1 + 2 ^ (c - b)
  let α_vec : Fin 2 → ℚ := ![(z : ℚ), (m₀ : ℚ)]
  let b_vec : Fin 2 → ℤ := ![(q : ℤ), -1]
  have hα_ne : ∀ j : Fin 2, α_vec j ≠ 0 := by
    intro j; fin_cases j <;> dsimp [α_vec, m₀] <;> positivity
  have hb_ne : b_vec ≠ 0 := fun h0 ↦ by
    have := congrFun h0 1; norm_num [b_vec] at this
  have hprod_eq : (∏ j : Fin 2, α_vec j ^ b_vec j) - 1 =
      (2 : ℚ) ^ b * (u_odd : ℚ) / (m₀ : ℚ) := by
    rw [Fin.prod_univ_two]
    dsimp [α_vec, b_vec]
    rw [zpow_natCast, zpow_neg_one, ← div_eq_mul_inv, div_sub_one (by dsimp [m₀]; positivity)]
    congr 1
    have hc_eq : 2 ^ c = 2 ^ b * 2 ^ (c - b) := by rw [← pow_add]; congr 1; omega
    have heqQ : (z : ℚ) ^ q =
        (m₀ : ℚ) + (2 : ℚ) ^ b + (2 : ℚ) ^ b * (2 : ℚ) ^ (c - b) := by
      have hN : z ^ q = m₀ + 2 ^ b + 2 ^ b * 2 ^ (c - b) := by
        dsimp [m₀]; rw [heq, hc_eq]
      exact_mod_cast hN
    rw [heqQ]; dsimp [u_odd]; push_cast; ring
  have hΞ_ne : (∏ j : Fin 2, α_vec j ^ b_vec j) - 1 ≠ 0 := by
    rw [hprod_eq]; dsimp [m₀, u_odd]; positivity
  have hval_eq : padicValRat 2 ((∏ j : Fin 2, α_vec j ^ b_vec j) - 1) = (b : ℤ) := by
    have hm₀_ndvd : ¬ 2 ∣ m₀ := by
      have : m₀ % 2 = 1 := by
        dsimp [m₀]
        obtain ⟨k_a, hk_a⟩ : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
        omega
      omega
    have hu_ndvd : ¬ 2 ∣ u_odd := by
      have : u_odd % 2 = 1 := by
        dsimp [u_odd]
        obtain ⟨k_c, hk_c⟩ : 2 ∣ 2 ^ (c - b) := dvd_pow_self 2 (by omega)
        omega
      omega
    have hv_m : padicValRat 2 (m₀ : ℚ) = 0 := by
      rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hm₀_ndvd]; rfl
    have hv_u : padicValRat 2 (u_odd : ℚ) = 0 := by
      rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hu_ndvd]; rfl
    have hv_2 : padicValRat 2 ((2 : ℚ) ^ b) = (b : ℤ) := by
      have hv2 : padicValRat 2 2 = 1 := padicValRat.self (by norm_num)
      rw [← zpow_natCast (2 : ℚ) b, padicValRat.zpow, hv2, mul_one]
    rw [hprod_eq, padicValRat.div (by dsimp [u_odd]; positivity) (by dsimp [m₀]; positivity),
      padicValRat.mul (by positivity) (by dsimp [u_odd]; positivity), hv_2, hv_u, hv_m]
    omega
  have hyu := Rat.yu_padicValRat_prod_zpow_sub_one_le Nat.prime_two (by decide : 1 ≤ 2)
    α_vec hα_ne b_vec hb_ne hΞ_ne
  rw [hval_eq, Int.cast_natCast, Fin.prod_univ_two] at hyu
  have hB_le : NumberField.yuMaxExponent b_vec ≤ q := by
    rw [NumberField.yuMaxExponent_le_iff]
    refine ⟨fun j ↦ ?_, by omega⟩
    fin_cases j <;> simp [b_vec]; omega
  have hlogB_le : Real.log (NumberField.yuMaxExponent b_vec : ℝ) ≤ Real.log (q : ℝ) := by
    have hB_pos : (0 : ℝ) < (NumberField.yuMaxExponent b_vec : ℝ) := by
      exact_mod_cast (by omega : 0 < 3).trans_le (NumberField.three_le_yuMaxExponent b_vec)
    exact Real.log_le_log hB_pos (by exact_mod_cast hB_le)
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hlogq_gt1 : 1 < Real.log (q : ℝ) :=
    hlog3_gt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ q)))
  have h_ht0 : NumberField.yuModifiedLogHeight 1 1 2 (α_vec 0) ≤ 2 * (c : ℝ) / (q : ℝ) := by
    have hlogz_gt1 : 1 < Real.log (z : ℝ) :=
      hlog3_gt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hz3))
    have h1 : NumberField.yuModifiedLogHeight 1 1 2 (z : ℚ) ≤ Real.log (z : ℝ) := by
      rw [NumberField.yuModifiedLogHeight_le_iff, NumberField.absLogHeight₁_natCast]
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, div_one]
      exact ⟨le_rfl, by linarith, hlogz_gt1.le⟩
    have h2 : Real.log (z : ℝ) ≤ 2 * (c : ℝ) / (q : ℝ) := by
      have hzqR : (z : ℝ) ^ q ≤ (2 : ℝ) ^ (c + 2) := by exact_mod_cast hzq_lt.le
      have hlog := Real.log_le_log (by positivity) hzqR
      rw [Real.log_pow, Real.log_pow] at hlog
      rw [le_div_iff₀ hqR_pos, mul_comm (Real.log (z : ℝ))]
      have hc32 : (32 : ℝ) ≤ c := by exact_mod_cast hq32.trans hq_lt_c.le
      push_cast at hlog
      nlinarith
    exact h1.trans h2
  have h_ht1 : NumberField.yuModifiedLogHeight 1 1 2 (α_vec 1) ≤ 9 * Real.log (q : ℝ) := by
    have hm₀_le_q9 : m₀ ≤ q ^ 9 := by
      have h1025 : 1025 ≤ q ^ 3 := by
        calc 1025 ≤ 32 ^ 3 := by norm_num
          _ ≤ q ^ 3 := Nat.pow_le_pow_left hq32 3
      have hq6_pos : 1 ≤ q ^ 6 := Nat.one_le_pow 6 q (by omega)
      calc m₀ = 1 + 2 ^ a := rfl
        _ ≤ q ^ 6 + 1024 * q ^ 6 := Nat.add_le_add hq6_pos h2a_le
        _ = 1025 * q ^ 6 := by ring
        _ ≤ q ^ 3 * q ^ 6 := Nat.mul_le_mul_right _ h1025
        _ = q ^ 9 := by ring
    have hlog_m : Real.log (m₀ : ℝ) ≤ 9 * Real.log (q : ℝ) := by
      have hle := Real.log_le_log (by dsimp [m₀]; positivity)
        (show (m₀ : ℝ) ≤ (q : ℝ) ^ 9 by exact_mod_cast hm₀_le_q9)
      rwa [Real.log_pow, show ((9 : ℕ) : ℝ) = 9 by norm_num] at hle
    rw [show α_vec 1 = (m₀ : ℚ) from rfl, NumberField.yuModifiedLogHeight_le_iff,
      NumberField.absLogHeight₁_natCast]
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, div_one]
    exact ⟨hlog_m, by linarith, by linarith⟩
  have hCYu_pos : 0 < C_Yu := NumberField.yuPadicConst_pos le_rfl le_rfl (by decide)
  have hb_ub : (b : ℝ) ≤ 18 * C_Yu * (Real.log (q : ℝ)) ^ 2 * ((c : ℝ) / (q : ℝ)) := by
    have hp1 :
        C_Yu * Real.log (NumberField.yuMaxExponent b_vec : ℝ) ≤ C_Yu * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_left hlogB_le hCYu_pos.le
    have hp2 :
        NumberField.yuModifiedLogHeight 1 1 2 (α_vec 0) *
          NumberField.yuModifiedLogHeight 1 1 2 (α_vec 1) ≤
            (2 * (c : ℝ) / (q : ℝ)) * (9 * Real.log (q : ℝ)) :=
      mul_le_mul h_ht0 h_ht1 (NumberField.yuModifiedLogHeight_nonneg _ _ _ _) (by positivity)
    calc (b : ℝ)
      _ ≤ (C_Yu * Real.log (NumberField.yuMaxExponent b_vec : ℝ)) *
            (NumberField.yuModifiedLogHeight 1 1 2 (α_vec 0) *
              NumberField.yuModifiedLogHeight 1 1 2 (α_vec 1)) := by
          dsimp [C_Yu]; linarith
      _ ≤ (C_Yu * Real.log (q : ℝ)) * ((2 * (c : ℝ) / (q : ℝ)) * (9 * Real.log (q : ℝ))) :=
          mul_le_mul hp1 hp2
            (mul_nonneg (NumberField.yuModifiedLogHeight_nonneg _ _ _ _)
              (NumberField.yuModifiedLogHeight_nonneg _ _ _ _))
            (by positivity)
      _ = 18 * C_Yu * (Real.log (q : ℝ)) ^ 2 * ((c : ℝ) / (q : ℝ)) := by ring
  have h3c4bR : (3 : ℝ) * c < 4 * (b : ℝ) := by exact_mod_cast h3c4b
  have hq_le_log : (q : ℝ) ≤ (24 * C_Yu) * (Real.log (q : ℝ)) ^ 2 := by
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
    have hineq : (3 / 4 : ℝ) * c < 18 * C_Yu * (Real.log (q : ℝ)) ^ 2 * ((c : ℝ) / (q : ℝ)) :=
      lt_of_lt_of_le (by linarith) hb_ub
    have hmul := mul_lt_mul_of_pos_right hineq hqR_pos
    rw [mul_assoc (18 * C_Yu * (Real.log (q : ℝ)) ^ 2), div_mul_cancel₀ _ hqR_pos.ne'] at hmul
    have h1 : (c : ℝ) * ((3 / 4 : ℝ) * (q : ℝ)) <
        (c : ℝ) * (18 * C_Yu * (Real.log (q : ℝ)) ^ 2) := by linarith
    have h2 := lt_of_mul_lt_mul_left h1 hc_pos.le
    linarith
  have hq_bound := le_mul_sq_of_le_mul_log_sq (by exact_mod_cast (by omega : 1 ≤ q))
    (by positivity) hq_le_log
  have hq_gt_ceil : ⌈256 * (24 * C_Yu) ^ 2⌉₊ < q := lt_of_le_of_lt (le_max_right _ _) hgt_Q₀
  have hceil_le : 256 * (24 * C_Yu) ^ 2 < (q : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hq_gt_ceil)
  linarith

end UnboundedExponentHelpers

namespace Nat

/-! ### Corvaja–Zannier's Four-Binary-Digit Theorem -/

/-- **Corvaja–Zannier's four-binary-digit perfect power theorem**: there are only finitely many odd
perfect powers `y ^ d` (`2 ≤ d`) in `ℕ` having precisely four nonzero digits in their base-`2`
expansion.

Reference: Pietro Corvaja and Umberto Zannier (2013), *Finiteness of odd perfect powers with four
nonzero binary digits*, Ann. Inst. Fourier 63(2), 715–731. -/
theorem corvajaZannier_finite_odd_perfectPower_four_binary_digits :
    {n : ℕ | Odd n ∧ (∃ y d : ℕ, 2 ≤ d ∧ y ^ d = n) ∧
      (Nat.digits 2 n).countP (· ≠ 0) = 4}.Finite := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := exists_odd_prime_bound_four_binary_digits
  let P_set : Finset ℕ := (Finset.Icc 2 (max 2 Q₀)).filter Nat.Prime
  let T_set : Set (ℕ × ℕ × ℕ) :=
    ⋃ q ∈ P_set, {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      ∃ z : ℕ, Odd z ∧ z ^ q = 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2}
  have hT_fin : T_set.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet P_set) fun q hqP ↦
      finite_four_binary_digit_pow_of_prime (Finset.mem_filter.mp hqP).2
  refine (hT_fin.image fun t : ℕ × ℕ × ℕ ↦ 1 + 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2).subset ?_
  rintro n ⟨hodd, ⟨y, d, hd, hyd⟩, hcnt⟩
  obtain ⟨a, b, c, ha, hab, hbc, hn_eq⟩ := exists_ordered_exponents_of_odd_countP_eq_four hodd hcnt
  set q : ℕ := d.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, hd_eq⟩ := Nat.minFac_dvd d
  set z : ℕ := y ^ k
  have hz_odd : Odd z := by
    by_contra hnot_odd
    obtain ⟨m_y, hm_y⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot_odd)
    have hyd_even : Even n := by
      rw [← hyd, hd_eq, mul_comm q k, pow_mul]
      exact even_iff_two_dvd.mpr (dvd_trans ⟨m_y, hm_y⟩ (dvd_pow_self z hq_prime.ne_zero))
    exact (Nat.not_even_iff_odd.mpr hodd) hyd_even
  have hzq : z ^ q = 1 + 2 ^ a + 2 ^ b + 2 ^ c := by
    dsimp [z]
    rw [← pow_mul, mul_comm k q, ← hd_eq, hyd, hn_eq]
  have hq_le : q ≤ max 2 Q₀ := by
    rcases hq_prime.eq_two_or_odd' with hq2 | hq_odd
    · rw [hq2]; exact le_max_left 2 Q₀
    · exact (hQ₀ hq_prime hq_odd hz_odd ha hab hbc hzq).trans (le_max_right 2 Q₀)
  have hq_mem : q ∈ P_set :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_prime.two_le, hq_le⟩, hq_prime⟩
  exact ⟨(a, b, c), Set.mem_biUnion hq_mem ⟨ha, hab, hbc, z, hz_odd, hzq⟩, hn_eq.symm⟩

/-! ### Corollaries of Corvaja–Zannier's Theorem -/

/-- Finiteness of Diophantine tuples `(y, d, m₁, m₂, m₃)` satisfying `2 ≤ y`, `2 ≤ d`,
`0 < m₁ < m₂ < m₃`, and `y ^ d = 1 + 2 ^ m₁ + 2 ^ m₂ + 2 ^ m₃`. -/
theorem finite_four_binary_digit_diophantine_tuples :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ |
      2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 0 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2.1 ∧
        t.2.2.2.1 < t.2.2.2.2 ∧
        t.1 ^ t.2.1 = 1 + 2 ^ t.2.2.1 + 2 ^ t.2.2.2.1 + 2 ^ t.2.2.2.2}.Finite := by
  classical
  have hCZ := corvajaZannier_finite_odd_perfectPower_four_binary_digits
  let B : ℕ := hCZ.toFinset.sup id
  have hBox :
      (Set.Iic B ×ˢ (Set.Iic B ×ˢ (Set.Iic B ×ˢ (Set.Iic B ×ˢ Set.Iic B)))).Finite :=
    (Set.finite_Iic B).prod <| (Set.finite_Iic B).prod <|
      (Set.finite_Iic B).prod <| (Set.finite_Iic B).prod (Set.finite_Iic B)
  refine hBox.subset ?_
  rintro ⟨y, d, m₁, m₂, m₃⟩ hmem
  simp only [Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨hy, hd, hm₁, hm₁₂, hm₂₃, heq⟩
  have hn_odd : Odd (y ^ d) := by
    rw [heq]
    have hdiv₁ : 2 ∣ 2 ^ m₁ := dvd_pow_self 2 (by omega)
    have hdiv₂ : 2 ∣ 2 ^ m₂ := dvd_pow_self 2 (by omega)
    have hdiv₃ : 2 ∣ 2 ^ m₃ := dvd_pow_self 2 (by omega)
    obtain ⟨k, hk⟩ : 2 ∣ 2 ^ m₁ + 2 ^ m₂ + 2 ^ m₃ := (hdiv₁.add hdiv₂).add hdiv₃
    exact ⟨k, by omega⟩
  have hn_nest :
      1 + 2 ^ m₁ + 2 ^ m₂ + 2 ^ m₃ =
        1 + 2 ^ m₁ * (1 + 2 ^ (m₂ - m₁) * (1 + 2 ^ (m₃ - m₂) * 1)) := by
    have h12 : 2 ^ m₁ * 2 ^ (m₂ - m₁) = 2 ^ m₂ := by
      rw [← pow_add, Nat.add_sub_of_le hm₁₂.le]
    have h23 : 2 ^ m₂ * 2 ^ (m₃ - m₂) = 2 ^ m₃ := by
      rw [← pow_add, Nat.add_sub_of_le hm₂₃.le]
    calc 1 + 2 ^ m₁ + 2 ^ m₂ + 2 ^ m₃
      _ = 1 + 2 ^ m₁ + 2 ^ m₁ * 2 ^ (m₂ - m₁) +
          (2 ^ m₁ * 2 ^ (m₂ - m₁)) * 2 ^ (m₃ - m₂) := by rw [h12, h23]
      _ = 1 + 2 ^ m₁ * (1 + 2 ^ (m₂ - m₁) * (1 + 2 ^ (m₃ - m₂) * 1)) := by ring
  have hn_cnt : (Nat.digits 2 (y ^ d)).countP (· ≠ 0) = 4 := by
    rw [heq, hn_nest]
    exact countP_digits_nested_four (by decide) le_rfl (by decide) le_rfl (by decide)
      le_rfl (by decide) le_rfl (by decide) hm₁ (by omega) (by omega)
  have hn_mem : y ^ d ∈ hCZ.toFinset :=
    hCZ.mem_toFinset.mpr ⟨hn_odd, ⟨y, d, hd, rfl⟩, hn_cnt⟩
  have hn_le : y ^ d ≤ B := Finset.le_sup (f := id) hn_mem
  have hy_le : y ≤ B := (Nat.le_self_pow (by omega) y).trans hn_le
  have hd_le : d ≤ B :=
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hy d)).trans hn_le
  have hm₃_le : m₃ ≤ B :=
    (Nat.lt_two_pow_self.le.trans (heq.symm ▸ Nat.le_add_left _ _)).trans hn_le
  have hm₂_le : m₂ ≤ B := hm₂₃.le.trans hm₃_le
  have hm₁_le : m₁ ≤ B := hm₁₂.le.trans hm₂_le
  exact ⟨hy_le, hd_le, hm₁_le, hm₂_le, hm₃_le⟩

/-- Binary Hamming weight (`Nat.popcount`) formulation of Corvaja–Zannier's theorem: only finitely
many odd perfect powers have binary Hamming weight equal to `4`. -/
theorem finite_odd_perfectPower_popcount_eq_four :
    {n : ℕ | Odd n ∧ (∃ y d : ℕ, 2 ≤ d ∧ y ^ d = n) ∧ n.popcount = 4}.Finite := by
  refine corvajaZannier_finite_odd_perfectPower_four_binary_digits.subset ?_
  intro n ⟨hodd, hpow, hpop⟩
  exact ⟨hodd, hpow, (countP_digits_two_eq_popcount n).trans hpop⟩

/-- Only finitely many odd squares in `ℕ` have precisely four nonzero binary digits. -/
theorem finite_odd_sq_four_binary_digits :
    {n : ℕ | Odd n ∧ IsSquare n ∧ (Nat.digits 2 n).countP (· ≠ 0) = 4}.Finite := by
  refine corvajaZannier_finite_odd_perfectPower_four_binary_digits.subset ?_
  rintro n ⟨hodd, ⟨y, rfl⟩, hcnt⟩
  exact ⟨hodd, ⟨y, 2, le_rfl, sq y⟩, hcnt⟩

/-- For every fixed exponent `d ≥ 2`, the set of perfect `d`-th powers in `ℕ` with four nonzero
binary digits is a finite union of `2 ^ (m * d)`-scaling families `{q * 2 ^ (m * d) | m : ℕ}`. -/
theorem exists_finset_dthPower_eq_four_binary_digits {d : ℕ} (hd : 2 ≤ d) :
    ∃ Q : Finset ℕ,
      {n : ℕ | (∃ y : ℕ, y ^ d = n) ∧ (Nat.digits 2 n).countP (· ≠ 0) = 4} =
        ⋃ q ∈ Q, {n : ℕ | ∃ m : ℕ, n = q * 2 ^ (m * d)} := by
  classical
  have hQ₀ :
      {q : ℕ | Odd q ∧ (∃ y : ℕ, y ^ d = q) ∧ (Nat.digits 2 q).countP (· ≠ 0) = 4}.Finite := by
    refine corvajaZannier_finite_odd_perfectPower_four_binary_digits.subset ?_
    rintro q ⟨hodd, ⟨y, hy⟩, hcnt⟩
    exact ⟨hodd, ⟨y, d, hd, hy⟩, hcnt⟩
  refine ⟨hQ₀.toFinset, ?_⟩
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨y, rfl⟩, hcnt⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hcnt
      simp at hcnt
    obtain ⟨m, u, hu_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hy0
    refine ⟨u ^ d, ⟨hu_odd.pow, ⟨u, rfl⟩, ?_⟩, m, ?_⟩
    · rw [countP_digits_two_eq_popcount] at hcnt ⊢
      have hmul : (2 ^ m * u) ^ d = 2 ^ (m * d) * u ^ d := by rw [mul_pow, ← pow_mul]
      rw [hmul, popcount_two_pow_mul] at hcnt
      exact hcnt
    · rw [mul_pow, ← pow_mul, mul_comm]
  · rintro ⟨q, ⟨_, ⟨u, rfl⟩, hcnt⟩, m, rfl⟩
    refine ⟨⟨u * 2 ^ m, by rw [mul_pow, ← pow_mul]⟩, ?_⟩
    rw [countP_digits_two_eq_popcount] at hcnt ⊢
    rw [mul_comm, popcount_two_pow_mul]
    exact hcnt

/-! ### Base Cases (under standard Lean axioms), Non-Vacuity Witness, and Hypothesis-Sharpness
  Counterexamples -/

/-- Unconditional standard Lean axioms `k = 1` base case: `1` is the unique odd perfect power with a
  single
nonzero binary digit. -/
theorem odd_perfectPower_one_binary_digit_eq_singleton :
    {n : ℕ | Odd n ∧ (∃ y d : ℕ, 2 ≤ d ∧ y ^ d = n) ∧
      (Nat.digits 2 n).countP (· ≠ 0) = 1} = {1} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hodd, -, hcnt⟩
    rw [countP_digits_two_eq_popcount, popcount_eq_one_iff] at hcnt
    obtain ⟨j, rfl⟩ := hcnt
    rcases eq_or_ne j 0 with rfl | hj
    · rfl
    · exfalso
      have heven : Even (2 ^ j) := even_iff_two_dvd.mpr (dvd_pow_self 2 hj)
      exact (Nat.not_even_iff_odd.mpr hodd) heven
  · rintro rfl
    exact ⟨odd_one, ⟨1, 2, le_rfl, one_pow 2⟩, by decide⟩

/-- Unconditional standard Lean axioms `k = 2` base case: `9 = 3 ^ 2 = 1 + 2 ^ 3` is the unique odd
  perfect
power with precisely two nonzero binary digits. -/
theorem odd_perfectPower_two_binary_digits_eq_singleton :
    {n : ℕ | Odd n ∧ (∃ y d : ℕ, 2 ≤ d ∧ y ^ d = n) ∧
      (Nat.digits 2 n).countP (· ≠ 0) = 2} = {9} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨k, rfl⟩, ⟨y, d, hd, hyd⟩, hcnt⟩
    rw [countP_digits_two_eq_popcount, popcount_two_mul_add_one] at hcnt
    have hk_pop : k.popcount = 1 := by omega
    obtain ⟨j, rfl⟩ := popcount_eq_one_iff.mp hk_pop
    have hyd' : y ^ d = 2 ^ (j + 1) + 1 := by
      rw [hyd, pow_succ']
    have hy2 : 2 ≤ y := by
      by_contra! hy1
      interval_cases y
      · rw [zero_pow (by omega)] at hyd'
        omega
      · rw [one_pow] at hyd'
        have h2j : 2 ≤ 2 ^ (j + 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j + 1)
        omega
    obtain ⟨rfl, rfl, hj3⟩ := (pow_sub_one_eq_two_pow_iff (u := j + 1) hy2 hd).mp (by omega)
    omega
  · rintro rfl
    exact ⟨by decide, ⟨3, 2, le_rfl, by norm_num⟩, by decide⟩

/-- Standard Lean axioms non-vacuity witness: `225 = 15 ^ 2 = 1 + 32 + 64 + 128` is an odd perfect
  power with
precisely four nonzero binary digits. -/
theorem two_hundred_twenty_five_mem_odd_perfectPower_four_binary_digits :
    225 ∈ {n : ℕ | Odd n ∧ (∃ y d : ℕ, 2 ≤ d ∧ y ^ d = n) ∧
      (Nat.digits 2 n).countP (· ≠ 0) = 4} :=
  ⟨by decide, ⟨15, 2, le_rfl, by norm_num⟩, by decide⟩

/-- Sharpness (under standard Lean axioms) of the oddness hypothesis `Odd n`: there are infinitely
  many (even) perfect
powers `(15 * 2 ^ m) ^ 2 = 225 * 4 ^ m` having precisely four nonzero binary digits. -/
theorem infinite_even_perfectPower_four_binary_digits :
    {n : ℕ | (∃ y d : ℕ, 2 ≤ d ∧ y ^ d = n) ∧
      (Nat.digits 2 n).countP (· ≠ 0) = 4}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 ^ (2 * m) * 225) ?_ ?_
  · intro m₁ m₂ h
    have hpow : 2 ^ (2 * m₁) = 2 ^ (2 * m₂) := Nat.eq_of_mul_eq_mul_right (by decide) h
    have hm : 2 * m₁ = 2 * m₂ := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    omega
  · intro m
    refine ⟨⟨2 ^ m * 15, 2, le_rfl, by ring⟩, ?_⟩
    rw [countP_digits_two_eq_popcount, popcount_two_pow_mul, ← countP_digits_two_eq_popcount]
    decide

/-- Sharpness (under standard Lean axioms) of the exponent bound `2 ≤ d`: weakening `2 ≤ d` to `1 ≤
  d` admits the
infinite odd family `7 + 2 ^ (m + 3) = 1 + 2 + 4 + 2 ^ (m + 3)` with four nonzero binary digits. -/
theorem infinite_odd_first_power_four_binary_digits :
    {n : ℕ | Odd n ∧ (∃ y d : ℕ, 1 ≤ d ∧ y ^ d = n) ∧
      (Nat.digits 2 n).countP (· ≠ 0) = 4}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 7 + 2 ^ (m + 3)) ?_ ?_
  · intro m₁ m₂ h
    dsimp only at h
    have hpow : 2 ^ (m₁ + 3) = 2 ^ (m₂ + 3) := by omega
    have hm : m₁ + 3 = m₂ + 3 := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    omega
  · intro m
    refine ⟨⟨3 + 2 ^ (m + 2), by ring⟩, ⟨7 + 2 ^ (m + 3), 1, le_rfl, pow_one _⟩, ?_⟩
    have hnest : 7 + 2 ^ (m + 3) = 1 + 2 ^ 1 * (1 + 2 ^ 1 * (1 + 2 ^ (m + 1) * 1)) := by ring
    rw [hnest]
    exact countP_digits_nested_four (by decide) le_rfl (by decide) le_rfl (by decide)
      le_rfl (by decide) le_rfl (by decide) le_rfl le_rfl (by omega)

/-- Sharpness (under standard Lean axioms) of the digit count `4` versus `3`: there are infinitely
  many odd squares
`(2 ^ (m + 2) + 1) ^ 2 = 1 + 2 ^ (m + 3) + 2 ^ (2 * m + 4)` with precisely three nonzero binary
digits. -/
theorem infinite_odd_sq_three_binary_digits :
    {n : ℕ | Odd n ∧ IsSquare n ∧ (Nat.digits 2 n).countP (· ≠ 0) = 3}.Infinite := by
  let f : ℕ → ℕ := fun m ↦ (2 ^ (m + 2) + 1) ^ 2
  have hf_mono : StrictMono f := fun m₁ m₂ hm ↦ by
    have hpow : 2 ^ (m₁ + 2) < 2 ^ (m₂ + 2) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    exact Nat.pow_lt_pow_left (by omega) (by decide : 2 ≠ 0)
  refine Set.infinite_of_injective_forall_mem hf_mono.injective fun m ↦ ?_
  refine ⟨Odd.pow ⟨2 ^ (m + 1), by ring⟩, ⟨2 ^ (m + 2) + 1, sq _⟩, ?_⟩
  have hnest : f m = 1 + 2 ^ (m + 3) * (1 + 2 ^ (m + 1) * 1) := by
    dsimp [f]
    have h2 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
    have h3 : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [h2, h3, h1]
    ring
  rw [hnest]
  exact countP_digits_nested_three (by decide) le_rfl (by decide) le_rfl (by decide)
    le_rfl (by decide) (by omega) (by omega)

/-- Sharpness (under standard Lean axioms) of the binary radix `b = 2` versus every radix `b ≥ 3`:
  for every `b ≥ 3`,
the cubes `(b ^ (m + 2) + 1) ^ 3` form an infinite family of perfect cubes not divisible by `b`
with precisely four nonzero base-`b` digits. -/
theorem infinite_not_dvd_cube_four_digits_of_three_le {b : ℕ} (hb : 3 ≤ b) :
    {n : ℕ | ¬ b ∣ n ∧ (∃ y : ℕ, y ^ 3 = n) ∧ (Nat.digits b n).countP (· ≠ 0) = 4}.Infinite := by
  let f : ℕ → ℕ := fun m ↦ (b ^ (m + 2) + 1) ^ 3
  have hf_mono : StrictMono f := fun m₁ m₂ hm ↦ by
    have hpow : b ^ (m₁ + 2) < b ^ (m₂ + 2) :=
      Nat.pow_lt_pow_right (by omega : 1 < b) (by omega)
    exact Nat.pow_lt_pow_left (by omega) (by decide : 3 ≠ 0)
  refine Set.infinite_of_injective_forall_mem hf_mono.injective fun m ↦ ?_
  refine ⟨?_, ⟨b ^ (m + 2) + 1, rfl⟩, ?_⟩
  · intro hdvd
    have hmod : f m = b * (b ^ 2 * (b ^ (m + 1)) ^ 3 + 3 * b * (b ^ (m + 1)) ^ 2 +
        3 * b ^ (m + 1)) + 1 := by
      dsimp [f]
      have hpow : b ^ (m + 2) = b * b ^ (m + 1) := pow_succ'
      rw [hpow]
      ring
    rw [hmod] at hdvd
    have hb1 : b ∣ 1 := (Nat.dvd_add_right (dvd_mul_right b _)).mp hdvd
    have hle1 : b ≤ 1 := Nat.le_of_dvd zero_lt_one hb1
    omega
  · rcases eq_or_ne b 3 with rfl | hb_ne3
    · have hnest : f m = 1 + 3 ^ (m + 3) * (1 + 3 ^ (m + 2) * (1 + 3 ^ (m + 1) * 1)) := by
        dsimp [f]
        have h1 : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
        have h2 : 3 ^ (m + 2) = 9 * 3 ^ m := by ring
        have h3 : 3 ^ (m + 3) = 27 * 3 ^ m := by ring
        rw [h1, h2, h3]
        ring
      rw [hnest]
      exact countP_digits_nested_four (by decide) le_rfl (by decide) le_rfl (by decide)
        le_rfl (by decide) le_rfl (by decide) (by omega) (by omega) (by omega)
    · have hb4 : 4 ≤ b := by omega
      have hnest : f m = 1 + b ^ (m + 2) * (3 + b ^ (m + 2) * (3 + b ^ (m + 2) * 1)) := by
        dsimp [f]
        ring
      rw [hnest]
      exact countP_digits_nested_four (by omega) le_rfl (by omega) (by decide) (by omega)
        (by decide) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)

end Nat
