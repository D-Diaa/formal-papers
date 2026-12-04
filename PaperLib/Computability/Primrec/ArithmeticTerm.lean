module

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.PadicValNat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic Terms and Elementary Closed-Form Identities

This module defines multivariate *arithmetic terms* (`Computability.ArithmeticTerm r`) as the
inductive closure of natural-number constants and `r` variables under the four binary operations
addition, truncated subtraction (`a ∸ b = max ((a : ℤ) - b) 0`), floor division (with
`a / 0 = 0`), and exponentiation (with `0 ^ 0 = 1`), following Mazzanti (2002) and
Marchenkov (2007).

We develop derived arithmetic-term combinators for multiplication (Marchenkov's closed form),
remainder, maximum, substitution, finite sums and products, Mazzanti's closed forms for greatest
common divisor (`gcdTerm`), central binomial coefficients (`centralBinomTerm`), dyadic valuation
(`dyadicValTerm`), and binary Hamming weight (`popcountTerm`), together with Marchenkov's modular
exponentiation congruence `Nat.pow_eq_two_pow_mod` and Kummer's binary central-binomial valuation
identity `Nat.padicValNat_two_centralBinom_eq_popcount`.

## Main declarations

- `Computability.ArithmeticTerm`, `Computability.ArithmeticTerm.eval`,
  `Computability.ArithmeticTerm.comp`, `Computability.ArithmeticTerm.reindex`,
  `Computability.IsArithmeticTerm`, `Computability.IsArithmeticTermOn`.
- `Nat.mul_eq_div_div_sub`, `Computability.ArithmeticTerm.mul`,
  `Computability.ArithmeticTerm.mod`, `Computability.ArithmeticTerm.max`,
  `Computability.ArithmeticTerm.finSum`, `Computability.ArithmeticTerm.finProd`.
- `Nat.pow_eq_two_pow_mod`: Marchenkov's exponentiation identity
  `n ^ m = 2 ^ ((n * m + n + 1) * m) % (2 ^ (n * m + n + 1) - n)`.
- `Nat.gcd_eq_mazzanti`, `Computability.ArithmeticTerm.gcdTerm`,
  `Computability.ArithmeticTerm.eval_gcdTerm`.
- `Nat.centralBinom_eq_div_mod`, `Computability.ArithmeticTerm.centralBinomTerm`,
  `Computability.ArithmeticTerm.eval_centralBinomTerm`.
- `Nat.padicValNat_two_centralBinom_eq_popcount`, `Nat.padicValNat_two_eq_div_mod_pow`,
  `Computability.ArithmeticTerm.dyadicValTerm`, `Computability.ArithmeticTerm.popcountTerm`,
  `Computability.ArithmeticTerm.eval_popcountTerm`.
-/

public section

namespace Nat

/-! ### Elementary Arithmetic Identities for Term Representations -/

private lemma sq_succ_le_two_pow_add_two (x : ℕ) : (x + 1) ^ 2 ≤ 2 ^ (x + 2) := by
  induction x with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have hsq : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
        have h : (k + 4) ^ 2 + k ^ 2 + 4 * k + 2 = 2 * (k + 3) ^ 2 := by ring
        omega
      calc
        (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := hsq
        _ ≤ 2 * 2 ^ (k + 4) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 5) := by rw [← pow_succ']

/-- Marchenkov's closed-form product identity expressing `n * m` using addition, truncated
subtraction, floor division, and base-`2` exponentiation. -/
theorem mul_eq_div_div_sub (n m : ℕ) :
    n * m = 2 ^ (n + m + 4) / (2 ^ (n + m + 4) / (n + 1) / (m + 1)) - (n + m + 1) := by
  set P := (n + 1) * (m + 1)
  set A := 2 ^ (n + m + 4)
  have hPpos : 0 < P := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m)
  have hPsq : P ^ 2 ≤ A := by
    have h1 := sq_succ_le_two_pow_add_two n
    have h2 := sq_succ_le_two_pow_add_two m
    calc
      P ^ 2 = (n + 1) ^ 2 * (m + 1) ^ 2 := by ring
      _ ≤ 2 ^ (n + 2) * 2 ^ (m + 2) := Nat.mul_le_mul h1 h2
      _ = A := by rw [← pow_add]; congr 1; omega
  have hdiv : A / (n + 1) / (m + 1) = A / P := Nat.div_div_eq_div_mul A (n + 1) (m + 1)
  rw [hdiv]
  set q := A / P
  have hPq : P ≤ q := (Nat.le_div_iff_mul_le hPpos).2 (by simpa [sq] using hPsq)
  have hqpos : 0 < q := lt_of_lt_of_le hPpos hPq
  have hrem : A % P < P := Nat.mod_lt A hPpos
  have hAq_lo : q * P ≤ A := Nat.div_mul_le_self A P
  have hAq_hi : A < q * (P + 1) := by
    have hdivmod : q * P + A % P = A := by
      rw [mul_comm]
      exact Nat.div_add_mod A P
    nlinarith
  have hAq : A / q = P := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hqpos).2 (by simpa [mul_comm] using hAq_hi))
    · exact (Nat.le_div_iff_mul_le hqpos).2 (by simpa [mul_comm] using hAq_lo)
  rw [hAq]
  have hPexp : P = n * m + (n + m + 1) := by ring
  omega

/-- Marchenkov's modular exponentiation identity: for all `n m : ℕ`,
`n ^ m = 2 ^ ((n * m + n + 1) * m) % (2 ^ (n * m + n + 1) - n)`. -/
theorem pow_eq_two_pow_mod (n m : ℕ) :
    n ^ m = 2 ^ ((n * m + n + 1) * m) % (2 ^ (n * m + n + 1) - n) := by
  set e := n * m + n + 1
  have hn_lt_2e : n < 2 ^ e := lt_of_lt_of_le (Nat.lt_two_pow_self (n := n))
    (Nat.pow_le_pow_right (by omega) (by omega))
  set d := 2 ^ e - n
  have hd_add : d + n = 2 ^ e := Nat.sub_add_cancel hn_lt_2e.le
  have hcong : 2 ^ e ≡ n [MOD d] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    have : (d : ℤ) + (n : ℤ) = ((2 ^ e : ℕ) : ℤ) := by exact_mod_cast hd_add
    linarith
  have hpow_cong : (2 ^ e) ^ m ≡ n ^ m [MOD d] := hcong.pow m
  rw [← pow_mul] at hpow_cong
  have hnm_lt_d : n ^ m < d := by
    rcases n with _ | _ | k
    · rcases m with _ | m
      · simp [d, e]
      · simp [d, e]
    · change 1 ^ m < 2 ^ (1 * m + 1 + 1) - 1
      have h2 : 2 ^ 2 ≤ 2 ^ (1 * m + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [one_pow]
      omega
    · have hk : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
      have h1 : (k + 2) ^ m ≤ 2 ^ ((k + 2) * m) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left hk.le m
      have h2 : (k + 2) ^ m + (k + 2) < 2 ^ e := by
        have hle1 : (k + 2) * m ≤ e - 1 := by
          change (k + 2) * m ≤ (k + 2) * m + (k + 2) + 1 - 1
          omega
        have hle2 : k + 2 < 2 ^ (e - 1) := lt_of_lt_of_le hk
          (Nat.pow_le_pow_right (by omega) (by
            change k + 2 ≤ (k + 2) * m + (k + 2) + 1 - 1
            omega))
        have hpow1 : (k + 2) ^ m ≤ 2 ^ (e - 1) :=
          h1.trans (Nat.pow_le_pow_right (by omega) hle1)
        have hsplit : 2 ^ e = 2 ^ (e - 1) + 2 ^ (e - 1) := by
          have he1 : 1 ≤ e := by omega
          conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ]
          ring
        omega
      change (k + 2) ^ m < 2 ^ e - (k + 2)
      omega
  have hmod_eq : 2 ^ (e * m) % d = n ^ m % d := hpow_cong
  rw [hmod_eq, Nat.mod_eq_of_lt hnm_lt_d]

private lemma sum_two_pow_mul_eq_div (a k : ℕ) (ha : 1 ≤ a) :
    (∑ i ∈ Finset.range k, 2 ^ (i * a)) * (2 ^ a - 1) = 2 ^ (k * a) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ (k * a) := Nat.one_le_pow _ _ (by omega)
    have h3 : 2 ^ (k * a) * (2 ^ a - 1) = 2 ^ ((k + 1) * a) - 2 ^ (k * a) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show k * a + a = (k + 1) * a by ring]
    have h4 : 2 ^ (k * a) ≤ 2 ^ ((k + 1) * a) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega

private lemma card_grid_diag_eq_gcd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (((Finset.Icc 1 n) ×ˢ (Finset.range m)).filter fun p ↦ p.1 * m + p.2 * n = m * n).card =
      Nat.gcd m n := by
  set g := Nat.gcd m n
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n (by omega)
  set m' := m / g
  set n' := n / g
  have hm' : m = g * m' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have hn' : n = g * n' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have hcop : Nat.Coprime m' n' := Nat.coprime_div_gcd_div_gcd hgpos
  have hm'pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m n)) hgpos
  have hn'pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m n)) hgpos
  have hbij :
      (((Finset.Icc 1 n) ×ˢ (Finset.range m)).filter fun p ↦ p.1 * m + p.2 * n = m * n).card =
        (Finset.Icc 1 g).card := by
    refine Finset.card_nbij'
      (fun p ↦ p.1 / n')
      (fun k ↦ (k * n', (g - k) * m'))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range] at hp ⊢
      rcases hp with ⟨⟨⟨hp1_lo, hp1_hi⟩, hp2_hi⟩, heq⟩
      have heq' : p.1 * m' + p.2 * n' = g * m' * n' := by
        have hmul : g * (p.1 * m' + p.2 * n') = g * (g * m' * n') := by
          calc
            g * (p.1 * m' + p.2 * n') = p.1 * (g * m') + p.2 * (g * n') := by ring
            _ = p.1 * m + p.2 * n := by rw [← hm', ← hn']
            _ = m * n := heq
            _ = (g * m') * (g * n') := by rw [hm', hn']
            _ = g * (g * m' * n') := by ring
        exact Nat.eq_of_mul_eq_mul_left hgpos hmul
      have hdvd : n' ∣ p.1 := by
        have h1 : n' ∣ p.1 * m' := by
          refine ⟨g * m' - p.2, ?_⟩
          have hp2le : p.2 ≤ g * m' := by rw [← hm']; omega
          zify [hp2le] at heq' ⊢
          linarith
        exact hcop.symm.dvd_of_dvd_mul_right h1
      obtain ⟨k, hk⟩ := hdvd
      have hk_eq : p.1 / n' = k := by rw [hk, mul_comm, Nat.mul_div_cancel _ hn'pos]
      rw [hk_eq]
      constructor
      · rcases k with _ | k
        · simp at hk; omega
        · omega
      · have hkn : k * n' ≤ g * n' := by rw [← hn', mul_comm]; omega
        exact Nat.le_of_mul_le_mul_right hkn hn'pos
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hk ⊢
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Nat.mul_pos (by omega) hn'pos
      · rw [hn']; exact Nat.mul_le_mul_right n' hk.2
      · rw [hm']; exact Nat.mul_lt_mul_of_pos_right (by omega) hm'pos
      · rw [hm', hn']
        have hgk : k ≤ g := hk.2
        zify [hgk]
        ring
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range] at hp
      rcases hp with ⟨⟨⟨_, _⟩, hp2_hi⟩, heq⟩
      have heq' : p.1 * m' + p.2 * n' = g * m' * n' := by
        have hmul : g * (p.1 * m' + p.2 * n') = g * (g * m' * n') := by
          calc
            g * (p.1 * m' + p.2 * n') = p.1 * (g * m') + p.2 * (g * n') := by ring
            _ = p.1 * m + p.2 * n := by rw [← hm', ← hn']
            _ = m * n := heq
            _ = (g * m') * (g * n') := by rw [hm', hn']
            _ = g * (g * m' * n') := by ring
        exact Nat.eq_of_mul_eq_mul_left hgpos hmul
      have hdvd : n' ∣ p.1 := by
        have h1 : n' ∣ p.1 * m' := by
          refine ⟨g * m' - p.2, ?_⟩
          have hp2le : p.2 ≤ g * m' := by rw [← hm']; omega
          zify [hp2le] at heq' ⊢
          linarith
        exact hcop.symm.dvd_of_dvd_mul_right h1
      have h1 : p.1 / n' * n' = p.1 := Nat.div_mul_cancel hdvd
      have hk_le : p.1 / n' ≤ g := by
        have : p.1 / n' * n' ≤ g * n' := by rw [h1]; nlinarith
        exact Nat.le_of_mul_le_mul_right this hn'pos
      have h2 : (g - p.1 / n') * m' = p.2 := by
        apply Nat.eq_of_mul_eq_mul_right hn'pos
        zify [hk_le] at h1 heq' ⊢
        nlinarith
      exact Prod.ext h1 h2
    · intro k _
      exact Nat.mul_div_cancel k hn'pos
  simpa [Nat.card_Icc] using hbij

/-- Mazzanti's closed-form arithmetic-term identity for `Nat.gcd m n` (valid for `1 ≤ m`, `1 ≤ n`).
-/
theorem gcd_eq_mazzanti {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.gcd m n =
      ((2 ^ (m ^ 2 * n * (n + 1)) - 2 ^ (m ^ 2 * n)) * (2 ^ (m ^ 2 * n ^ 2) - 1) /
        ((2 ^ (m ^ 2 * n) - 1) * (2 ^ (m * n ^ 2) - 1) * 2 ^ (m ^ 2 * n ^ 2))) %
        2 ^ (m * n) := by
  set a := m ^ 2 * n
  set b := m * n ^ 2
  set L := m ^ 2 * n ^ 2
  have ha : 1 ≤ a := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hb : 1 ≤ b := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hda : 0 < 2 ^ a - 1 := by
    have : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) ha)
    omega
  have hdb : 0 < 2 ^ b - 1 := by
    have : 2 ≤ 2 ^ b := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hb)
    omega
  have hS1 : (∑ i ∈ Finset.Icc 1 n, 2 ^ (i * a)) * (2 ^ a - 1) =
      2 ^ (m ^ 2 * n * (n + 1)) - 2 ^ a := by
    have hshift : ∑ i ∈ Finset.Icc 1 n, 2 ^ (i * a) =
        2 ^ a * ∑ i ∈ Finset.range n, 2 ^ (i * a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun i ↦ i - 1) (fun i ↦ i + 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi; omega
      · intro i _; omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        rw [← pow_add]
        congr 1
        have hi1 : 1 ≤ i := hi.1
        zify [hi1]
        ring
    rw [hshift, mul_assoc, sum_two_pow_mul_eq_div a n ha, Nat.mul_sub_left_distrib, mul_one,
      ← pow_add]
    congr 1
    · congr 1; simp only [a]; ring
  have hS2 : (∑ j ∈ Finset.range m, 2 ^ (j * b)) * (2 ^ b - 1) = 2 ^ L - 1 := by
    have hmb : m * b = L := by simp only [b, L]; ring
    rw [← hmb]
    exact sum_two_pow_mul_eq_div b m hb
  set S := (∑ i ∈ Finset.Icc 1 n, 2 ^ (i * a)) * (∑ j ∈ Finset.range m, 2 ^ (j * b))
  have hprod :
      (2 ^ (m ^ 2 * n * (n + 1)) - 2 ^ a) * (2 ^ L - 1) =
        S * ((2 ^ a - 1) * (2 ^ b - 1)) := by
    rw [← hS1, ← hS2]; ring
  have hcancel :
      (2 ^ (m ^ 2 * n * (n + 1)) - 2 ^ a) * (2 ^ L - 1) /
        ((2 ^ a - 1) * (2 ^ b - 1) * 2 ^ L) = S / 2 ^ L := by
    rw [hprod, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.mul_pos hda hdb)]
  change Nat.gcd m n = ((2 ^ (m ^ 2 * n * (n + 1)) - 2 ^ a) * (2 ^ L - 1) /
    ((2 ^ a - 1) * (2 ^ b - 1) * 2 ^ L)) % 2 ^ (m * n)
  rw [hcancel]
  set G := (Finset.Icc 1 n) ×ˢ (Finset.range m)
  have hS_eq : S = ∑ p ∈ G, 2 ^ (p.1 * a + p.2 * b) := by
    simp only [S, G, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
  set Glt := G.filter fun p ↦ p.1 * m + p.2 * n < m * n
  set Geq := G.filter fun p ↦ p.1 * m + p.2 * n = m * n
  set Ggt := G.filter fun p ↦ m * n < p.1 * m + p.2 * n
  have hS_split :
      S = (∑ p ∈ Glt, 2 ^ (p.1 * a + p.2 * b)) +
          (∑ p ∈ Geq, 2 ^ (p.1 * a + p.2 * b)) +
          (∑ p ∈ Ggt, 2 ^ (p.1 * a + p.2 * b)) := by
    rw [hS_eq]
    have h1 := (Finset.sum_filter_add_sum_filter_not G
      (fun p : ℕ × ℕ ↦ p.1 * m + p.2 * n < m * n) (fun p ↦ 2 ^ (p.1 * a + p.2 * b))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (G.filter fun p : ℕ × ℕ ↦ ¬ p.1 * m + p.2 * n < m * n)
      (fun p : ℕ × ℕ ↦ p.1 * m + p.2 * n = m * n) (fun p ↦ 2 ^ (p.1 * a + p.2 * b))).symm
    have heq_f : (G.filter fun p : ℕ × ℕ ↦ ¬ p.1 * m + p.2 * n < m * n).filter
        (fun p ↦ p.1 * m + p.2 * n = m * n) = Geq := by
      ext p
      simp only [Finset.mem_filter, Geq]
      constructor
      · intro h; exact ⟨h.1.1, h.2⟩
      · intro h; exact ⟨⟨h.1, by omega⟩, h.2⟩
    have hgt_f : (G.filter fun p : ℕ × ℕ ↦ ¬ p.1 * m + p.2 * n < m * n).filter
        (fun p ↦ ¬ p.1 * m + p.2 * n = m * n) = Ggt := by
      ext p
      simp only [Finset.mem_filter, Ggt]
      constructor
      · intro h; exact ⟨h.1.1, by omega⟩
      · intro h; exact ⟨⟨h.1, by omega⟩, by omega⟩
    rw [heq_f, hgt_f] at h2
    rw [h1, h2, add_assoc]
  have hEq_val : ∑ p ∈ Geq, 2 ^ (p.1 * a + p.2 * b) = Nat.gcd m n * 2 ^ L := by
    have hterm : ∀ p ∈ Geq, 2 ^ (p.1 * a + p.2 * b) = 2 ^ L := by
      intro p hp
      have heq : p.1 * m + p.2 * n = m * n := (Finset.mem_filter.1 hp).2
      congr 1
      have : p.1 * a + p.2 * b = (p.1 * m + p.2 * n) * (m * n) := by simp only [a, b]; ring
      rw [this, heq]; simp only [L]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_grid_diag_eq_gcd hm hn]
  have hGt_val : ∃ q, ∑ p ∈ Ggt, 2 ^ (p.1 * a + p.2 * b) = q * 2 ^ (m * n) * 2 ^ L := by
    have hdvd : ∀ p ∈ Ggt, 2 ^ (m * n) * 2 ^ L ∣ 2 ^ (p.1 * a + p.2 * b) := by
      intro p hp
      have hgt : m * n < p.1 * m + p.2 * n := (Finset.mem_filter.1 hp).2
      rw [← pow_add]
      apply Nat.pow_dvd_pow 2
      have h1 : p.1 * a + p.2 * b = (p.1 * m + p.2 * n) * (m * n) := by simp only [a, b]; ring
      have h2 : m * n + L = (m * n + 1) * (m * n) := by simp only [L]; ring
      rw [h1, h2]
      exact Nat.mul_le_mul_right (m * n) hgt
    obtain ⟨q, hq⟩ := Finset.dvd_sum hdvd
    exact ⟨q, by rw [hq]; ring⟩
  obtain ⟨q, hq⟩ := hGt_val
  have hLt_bound : ∑ p ∈ Glt, 2 ^ (p.1 * a + p.2 * b) < 2 ^ L := by
    have hterm : ∀ p ∈ Glt, 2 ^ (p.1 * a + p.2 * b) ≤ 2 ^ (L - m * n) := by
      intro p hp
      have hlt : p.1 * m + p.2 * n < m * n := (Finset.mem_filter.1 hp).2
      apply Nat.pow_le_pow_right (by omega)
      have h1 : p.1 * a + p.2 * b = (p.1 * m + p.2 * n) * (m * n) := by simp only [a, b]; ring
      have h2 : L = (m * n) * (m * n) := by simp only [L]; ring
      have h3 : (p.1 * m + p.2 * n) * (m * n) + m * n ≤ (m * n) * (m * n) := by
        have hstep := Nat.mul_le_mul_right (m * n) hlt
        linarith
      omega
    have hcard : Glt.card ≤ m * n := by
      calc
        Glt.card ≤ G.card := Finset.card_filter_le _ _
        _ = n * m := by simp [G, Nat.card_Icc]
        _ = m * n := mul_comm n m
    have hmn_le_L : m * n ≤ L := by
      have : m * n ≤ (m * n) * (m * n) := Nat.le_mul_self (m * n)
      have hL : L = (m * n) * (m * n) := by simp only [L]; ring
      omega
    calc
      ∑ p ∈ Glt, 2 ^ (p.1 * a + p.2 * b) ≤ ∑ _p ∈ Glt, 2 ^ (L - m * n) :=
        Finset.sum_le_sum hterm
      _ = Glt.card * 2 ^ (L - m * n) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (m * n) * 2 ^ (L - m * n) := Nat.mul_le_mul_right _ hcard
      _ < 2 ^ (m * n) * 2 ^ (L - m * n) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (Nat.two_pow_pos _)
      _ = 2 ^ L := by rw [← pow_add, Nat.add_sub_cancel' hmn_le_L]
  have hS_form : S = (∑ p ∈ Glt, 2 ^ (p.1 * a + p.2 * b)) +
      (Nat.gcd m n + q * 2 ^ (m * n)) * 2 ^ L := by
    rw [hS_split, hEq_val, hq]; ring
  rw [hS_form, Nat.add_mul_div_right _ _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hLt_bound,
    zero_add, Nat.add_mul_mod_self_right]
  have hgcd_lt : Nat.gcd m n < 2 ^ (m * n) := by
    have hle : Nat.gcd m n ≤ m * n :=
      le_trans (Nat.gcd_le_left n (by omega)) (Nat.le_mul_of_pos_right m (by omega))
    exact lt_of_le_of_lt hle Nat.lt_two_pow_self
  exact (Nat.mod_eq_of_lt hgcd_lt).symm

/-- Closed-form arithmetic-term identity for the central binomial coefficient `Nat.centralBinom n`
(valid for `1 ≤ n`). -/
theorem centralBinom_eq_div_mod {n : ℕ} (hn : 1 ≤ n) :
    Nat.centralBinom n = ((1 + 2 ^ (2 * n)) ^ (2 * n) / 2 ^ (2 * n ^ 2)) % 2 ^ (2 * n) := by
  set B := 2 ^ (2 * n)
  have hBpos : 0 < B := Nat.two_pow_pos _
  have hBn : B ^ n = 2 ^ (2 * n ^ 2) := by
    rw [← pow_mul]; congr 1; ring
  have hexp : (1 + B) ^ (2 * n) = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k * B ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have hsplit :
      (1 + B) ^ (2 * n) =
        (∑ k ∈ Finset.range n, (2 * n).choose k * B ^ k) +
        Nat.centralBinom n * B ^ n +
        (∑ k ∈ Finset.Ico (n + 1) (2 * n + 1), (2 * n).choose k * B ^ k) := by
    rw [hexp]
    have h1 : Finset.range (2 * n + 1) =
        Finset.range (n + 1) ∪ Finset.Ico (n + 1) (2 * n + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) (2 * n + 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
    rfl
  have hlow : ∑ k ∈ Finset.range n, (2 * n).choose k * B ^ k < B ^ n := by
    have hle1 : ∀ k ∈ Finset.range n, (2 * n).choose k * B ^ k ≤ (2 * n).choose k * B ^ (n - 1) :=
      fun k hk ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
        (by simp only [Finset.mem_range] at hk; omega))
    have hsum_lt : ∑ k ∈ Finset.range n, (2 * n).choose k < B := by
      have hsub : Finset.range n ⊆ Finset.range (2 * n + 1) := Finset.range_mono (by omega)
      have hpos_term : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
      have hlt : ∑ k ∈ Finset.range n, (2 * n).choose k <
          ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k :=
        Finset.sum_lt_sum_of_subset hsub (Finset.mem_range.2 (by omega))
          (by simp) hpos_term (fun _ _ _ ↦ Nat.zero_le _)
      simpa [Nat.sum_range_choose, B] using hlt
    calc
      ∑ k ∈ Finset.range n, (2 * n).choose k * B ^ k
        ≤ ∑ k ∈ Finset.range n, (2 * n).choose k * B ^ (n - 1) := Finset.sum_le_sum hle1
      _ = (∑ k ∈ Finset.range n, (2 * n).choose k) * B ^ (n - 1) := (Finset.sum_mul ..).symm
      _ < B * B ^ (n - 1) := Nat.mul_lt_mul_of_pos_right hsum_lt (Nat.pow_pos hBpos)
      _ = B ^ n := by rw [← pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  have hhigh : ∃ q, ∑ k ∈ Finset.Ico (n + 1) (2 * n + 1), (2 * n).choose k * B ^ k =
      q * B * B ^ n := by
    have hdvd : ∀ k ∈ Finset.Ico (n + 1) (2 * n + 1), B * B ^ n ∣ (2 * n).choose k * B ^ k := by
      intro k hk
      have hk' : n + 1 ≤ k := (Finset.mem_Ico.1 hk).1
      rw [← pow_succ']
      exact dvd_mul_of_dvd_right (pow_dvd_pow B hk') _
    obtain ⟨q, hq⟩ := Finset.dvd_sum hdvd
    exact ⟨q, by rw [hq]; ring⟩
  obtain ⟨q, hq⟩ := hhigh
  have hcb_lt : Nat.centralBinom n < B := by
    have hlt : Nat.centralBinom n < ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := by
      have hmem : 0 ∈ Finset.range (2 * n + 1) := Finset.mem_range.2 (by omega)
      have hmemn : n ∈ Finset.range (2 * n + 1) := Finset.mem_range.2 (by omega)
      have hne : (0 : ℕ) ≠ n := by omega
      have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (2 * n + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h1 : (2 * n).choose 0 + (2 * n).choose n ≤
          ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := by
        have := Finset.sum_le_sum_of_subset (f := fun k ↦ (2 * n).choose k) hsub
        simpa [Finset.sum_pair hne] using this
      simp only [Nat.choose_zero_right] at h1
      change (2 * n).choose n < _
      omega
    simpa [Nat.sum_range_choose, B] using hlt
  rw [← hBn, hsplit, hq]
  have hrearr :
      (∑ k ∈ Finset.range n, (2 * n).choose k * B ^ k) + Nat.centralBinom n * B ^ n +
        q * B * B ^ n =
      (∑ k ∈ Finset.range n, (2 * n).choose k * B ^ k) +
        (Nat.centralBinom n + q * B) * B ^ n := by ring
  rw [hrearr, Nat.add_mul_div_right _ _ (Nat.pow_pos hBpos), Nat.div_eq_of_lt hlow,
    zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcb_lt]

/-- Kummer's binary central-binomial valuation identity: `padicValNat 2 (centralBinom n)` equals
the binary Hamming weight `n.popcount`. -/
theorem padicValNat_two_centralBinom_eq_popcount (n : ℕ) :
    padicValNat 2 (Nat.centralBinom n) = n.popcount := by
  have hfac : padicValNat 2 (Nat.centralBinom n) = (Nat.centralBinom n).factorization 2 :=
    Nat.padicValNat_def.trans (Nat.factorization_def (Nat.centralBinom n) Nat.prime_two).symm
  have hkum := Nat.popcount_add_add_factorization_choose_two n n
  have h2n : n + n = 2 * n := by omega
  rw [h2n, Nat.popcount_two_mul] at hkum
  rw [hfac, Nat.centralBinom_eq_two_mul_choose]
  omega

/-- Mazzanti's closed-form arithmetic-term identity for the `2`-adic valuation `padicValNat 2 n`
(valid for `1 ≤ n`). -/
theorem padicValNat_two_eq_div_mod_pow {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 2 n =
      (Nat.gcd n (2 ^ n) ^ (n + 1) % (2 ^ (n + 1) - 1) ^ 2) / (2 ^ (n + 1) - 1) := by
  set x := padicValNat 2 n
  have hx_fac : x = n.factorization 2 :=
    Nat.padicValNat_def.trans (Nat.factorization_def n Nat.prime_two).symm
  have hdvd_x : 2 ^ x ∣ n := by
    rw [hx_fac]
    exact Nat.ordProj_dvd n 2
  set D := 2 ^ (n + 1) - 1
  have hDpos : 0 < D := by
    have : 2 ≤ 2 ^ (n + 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega)
      (by omega))
    omega
  have hx_lt_n : x < n := by
    have hle : 2 ^ x ≤ n := Nat.le_of_dvd (by omega) hdvd_x
    exact lt_of_lt_of_le (Nat.lt_two_pow_self) hle
  have hx_lt_D : x < D := by
    have : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    omega
  have hgcd : Nat.gcd n (2 ^ n) = 2 ^ x := by
    obtain ⟨m, hm⟩ := hdvd_x
    have h2ndvd : ¬ 2 ∣ m := by
      intro h2m
      have hdvd_succ : 2 ^ (x + 1) ∣ n := by
        obtain ⟨k, rfl⟩ := h2m
        exact ⟨k, by rw [hm, pow_succ]; ring⟩
      have hle_x : x + 1 ≤ n.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 hdvd_succ
      omega
    have hcop : Nat.Coprime m (2 ^ (n - x)) :=
      Nat.Coprime.pow_right _ ((Nat.prime_two.coprime_iff_not_dvd.2 h2ndvd).symm)
    have hpow_split : 2 ^ n = 2 ^ x * 2 ^ (n - x) := by
      rw [← pow_add, Nat.add_sub_cancel' hx_lt_n.le]
    conv_lhs => arg 2; rw [hpow_split]
    conv_lhs => arg 1; rw [hm]
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  have hpow_eq : (2 ^ x) ^ (n + 1) = (D + 1) ^ x := by
    rw [← pow_mul, mul_comm, pow_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  have hbin : (D + 1) ^ x = 1 + x * D + D ^ 2 * ∑ k ∈ Finset.range (x - 1),
      x.choose (k + 2) * D ^ k := by
    rw [add_pow]
    rcases x with _ | _ | x'
    · simp
    · simp [Finset.sum_range_succ, add_comm]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.add_sub_cancel,
        Nat.cast_id]
      have hsum :
          ∑ k ∈ Finset.range (x' + 1),
              D ^ (k + 1 + 1) * (x' + 1 + 1).choose (k + 1 + 1) =
            D ^ 2 * ∑ k ∈ Finset.range (x' + 1), (x' + 2).choose (k + 2) * D ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show k + 1 + 1 = k + 2 by omega, pow_add]
        ring
      have hmid : (x' + 1 + 1).choose (0 + 1) = x' + 2 := Nat.choose_one_right (x' + 2)
      rw [hsum, hmid, pow_one]
      ring
  have hlt : 1 + x * D < D ^ 2 := by
    have hxle : x ≤ D - 1 := by omega
    have hD2 : 2 ≤ D := by
      have : 4 ≤ 2 ^ (n + 1) := le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have h1 : x * D ≤ (D - 1) * D := Nat.mul_le_mul_right D hxle
    have h2 : (D - 1) * D + D = D ^ 2 := by
      have : (D - 1 + 1) * D = D ^ 2 := by rw [Nat.sub_add_cancel (by omega), sq]
      linarith
    omega
  rw [hgcd, hpow_eq, hbin, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
    Nat.add_mul_div_right _ _ hDpos, Nat.div_eq_of_lt (by
      have : 4 ≤ 2 ^ (n + 1) := le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega), zero_add]

end Nat

namespace Computability

/-! ### Multivariate Arithmetic Terms -/

/-- An `r`-variate *arithmetic term* built inductively from natural-number constants and `r`
variables using addition, truncated subtraction, floor division (`x / 0 = 0`), and exponentiation
(`0 ^ 0 = 1`). -/
inductive ArithmeticTerm (r : ℕ) : Type
  /-- Constant natural-number term `c`. -/
  | const (c : ℕ)
  /-- Variable `x_i` (`i : Fin r`). -/
  | var (i : Fin r)
  /-- Sum `s + t`. -/
  | add (s t : ArithmeticTerm r)
  /-- Truncated difference `s ∸ t` (`max ((s : ℤ) - t) 0`). -/
  | sub (s t : ArithmeticTerm r)
  /-- Floor quotient `s / t` (with `s / 0 = 0`). -/
  | div (s t : ArithmeticTerm r)
  /-- Power `s ^ t` (with `0 ^ 0 = 1`). -/
  | pow (s t : ArithmeticTerm r)

namespace ArithmeticTerm

/-- Structural evaluation of an `r`-variate arithmetic term at an assignment `v : Fin r → ℕ`. -/
def eval {r : ℕ} : ArithmeticTerm r → (Fin r → ℕ) → ℕ
  | .const c, _ => c
  | .var i, v => v i
  | .add s t, v => s.eval v + t.eval v
  | .sub s t, v => s.eval v - t.eval v
  | .div s t, v => s.eval v / t.eval v
  | .pow s t, v => s.eval v ^ t.eval v

/-- Definitional unfolding of `ArithmeticTerm.eval`. -/
theorem eval_def {r : ℕ} (t : ArithmeticTerm r) (v : Fin r → ℕ) :
    t.eval v = match t with
      | .const c => c
      | .var i => v i
      | .add s t => s.eval v + t.eval v
      | .sub s t => s.eval v - t.eval v
      | .div s t => s.eval v / t.eval v
      | .pow s t => s.eval v ^ t.eval v := by
  cases t <;> rfl

/-- Evaluation of a constant arithmetic term. -/
@[simp, grind =]
theorem eval_const {r : ℕ} (c : ℕ) (v : Fin r → ℕ) :
    (ArithmeticTerm.const c).eval v = c := by rfl

/-- Evaluation of a variable arithmetic term. -/
@[simp, grind =]
theorem eval_var {r : ℕ} (i : Fin r) (v : Fin r → ℕ) :
    (ArithmeticTerm.var i).eval v = v i := by rfl

/-- Evaluation of a sum of arithmetic terms. -/
@[simp, grind =]
theorem eval_add {r : ℕ} (s t : ArithmeticTerm r) (v : Fin r → ℕ) :
    (s.add t).eval v = s.eval v + t.eval v := by rfl

/-- Evaluation of a truncated difference of arithmetic terms. -/
@[simp, grind =]
theorem eval_sub {r : ℕ} (s t : ArithmeticTerm r) (v : Fin r → ℕ) :
    (s.sub t).eval v = s.eval v - t.eval v := by rfl

/-- Evaluation of a floor quotient of arithmetic terms. -/
@[simp, grind =]
theorem eval_div {r : ℕ} (s t : ArithmeticTerm r) (v : Fin r → ℕ) :
    (s.div t).eval v = s.eval v / t.eval v := by rfl

/-- Evaluation of an exponential of arithmetic terms. -/
@[simp, grind =]
theorem eval_pow {r : ℕ} (s t : ArithmeticTerm r) (v : Fin r → ℕ) :
    (s.pow t).eval v = s.eval v ^ t.eval v := by rfl

/-- Simultaneous substitution of `m` arithmetic terms in `r` variables into an `m`-variate term. -/
def comp {m r : ℕ} : ArithmeticTerm m → (Fin m → ArithmeticTerm r) → ArithmeticTerm r
  | .const c, _ => .const c
  | .var i, f => f i
  | .add s t, f => (s.comp f).add (t.comp f)
  | .sub s t, f => (s.comp f).sub (t.comp f)
  | .div s t, f => (s.comp f).div (t.comp f)
  | .pow s t, f => (s.comp f).pow (t.comp f)

/-- Evaluation commutes with simultaneous substitution `ArithmeticTerm.comp`. -/
@[simp, grind =]
theorem eval_comp {m r : ℕ} (t : ArithmeticTerm m) (f : Fin m → ArithmeticTerm r)
    (v : Fin r → ℕ) : (t.comp f).eval v = t.eval (fun i ↦ (f i).eval v) := by
  induction t with
  | const c => rfl
  | var i => rfl
  | add s t ihs iht => simp [comp, ihs, iht]
  | sub s t ihs iht => simp [comp, ihs, iht]
  | div s t ihs iht => simp [comp, ihs, iht]
  | pow s t ihs iht => simp [comp, ihs, iht]

/-- Reindexing the variables of an arithmetic term along `σ : Fin m → Fin r`. -/
def reindex {m r : ℕ} (σ : Fin m → Fin r) (t : ArithmeticTerm m) : ArithmeticTerm r :=
  t.comp (fun i ↦ .var (σ i))

/-- Evaluation of a reindexed arithmetic term. -/
@[simp, grind =]
theorem eval_reindex {m r : ℕ} (σ : Fin m → Fin r) (t : ArithmeticTerm m) (v : Fin r → ℕ) :
    (t.reindex σ).eval v = t.eval (v ∘ σ) := by
  simp [reindex, Function.comp_def]

/-- Derived multiplication of arithmetic terms via Marchenkov's closed-form identity. -/
def mul {r : ℕ} (s t : ArithmeticTerm r) : ArithmeticTerm r :=
  let e := (s.add t).add (.const 4)
  let p := (ArithmeticTerm.const 2).pow e
  (p.div ((p.div (s.add (.const 1))).div (t.add (.const 1)))).sub ((s.add t).add (.const 1))

/-- Derived multiplication evaluates to `s.eval v * t.eval v`. -/
@[simp, grind =]
theorem eval_mul {r : ℕ} (s t : ArithmeticTerm r) (v : Fin r → ℕ) :
    (s.mul t).eval v = s.eval v * t.eval v := by
  simp only [mul, eval_sub, eval_div, eval_pow, eval_add, eval_const]
  exact (Nat.mul_eq_div_div_sub (s.eval v) (t.eval v)).symm

/-- Derived remainder of arithmetic terms: `s % t = s - t * (s / t)`. -/
def mod {r : ℕ} (s t : ArithmeticTerm r) : ArithmeticTerm r :=
  s.sub (t.mul (s.div t))

/-- Derived remainder evaluates to `s.eval v % t.eval v` (including `s % 0 = s`). -/
@[simp, grind =]
theorem eval_mod {r : ℕ} (s t : ArithmeticTerm r) (v : Fin r → ℕ) :
    (s.mod t).eval v = s.eval v % t.eval v := by
  simp only [mod, eval_sub, eval_mul, eval_div]
  have h := Nat.div_add_mod (s.eval v) (t.eval v)
  omega

/-- Derived binary maximum of arithmetic terms: `max s t = (s + t + (s - t) + (t - s)) / 2`. -/
def max {r : ℕ} (s t : ArithmeticTerm r) : ArithmeticTerm r :=
  ((s.add t).add ((s.sub t).add (t.sub s))).div (.const 2)

/-- Derived maximum evaluates to `Max.max (s.eval v) (t.eval v)`. -/
@[simp, grind =]
theorem eval_max {r : ℕ} (s t : ArithmeticTerm r) (v : Fin r → ℕ) :
    (s.max t).eval v = Max.max (s.eval v) (t.eval v) := by
  simp only [max, eval_div, eval_add, eval_sub, eval_const, max_def]
  split_ifs <;> omega

/-- Finite sum of an `n`-indexed family of arithmetic terms. -/
def finSum {r : ℕ} : (n : ℕ) → (Fin n → ArithmeticTerm r) → ArithmeticTerm r
  | 0, _ => .const 0
  | n + 1, f => (finSum n (fun i ↦ f i.castSucc)).add (f (Fin.last n))

/-- Evaluation of `ArithmeticTerm.finSum`. -/
@[simp, grind =]
theorem eval_finSum {r : ℕ} (n : ℕ) (f : Fin n → ArithmeticTerm r) (v : Fin r → ℕ) :
    (finSum n f).eval v = ∑ i : Fin n, (f i).eval v := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, eval_add, ih, Fin.sum_univ_castSucc]

/-- Finite product of an `n`-indexed family of arithmetic terms. -/
def finProd {r : ℕ} : (n : ℕ) → (Fin n → ArithmeticTerm r) → ArithmeticTerm r
  | 0, _ => .const 1
  | n + 1, f => (finProd n (fun i ↦ f i.castSucc)).mul (f (Fin.last n))

/-- Evaluation of `ArithmeticTerm.finProd`. -/
@[simp, grind =]
theorem eval_finProd {r : ℕ} (n : ℕ) (f : Fin n → ArithmeticTerm r) (v : Fin r → ℕ) :
    (finProd n f).eval v = ∏ i : Fin n, (f i).eval v := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    rw [finProd, eval_mul, ih, Fin.prod_univ_castSucc]

/-- Mazzanti's arithmetic term for the greatest common divisor of two positive arguments. -/
def gcdTerm {r : ℕ} (s t : ArithmeticTerm r) : ArithmeticTerm r :=
  let s2 := s.pow (.const 2)
  let t2 := t.pow (.const 2)
  let a := s2.mul t
  let b := s.mul t2
  let L := s2.mul t2
  let two : ArithmeticTerm r := .const 2
  let num := ((two.pow (a.mul (t.add (.const 1)))).sub (two.pow a)).mul
    ((two.pow L).sub (.const 1))
  let den := (((two.pow a).sub (.const 1)).mul ((two.pow b).sub (.const 1))).mul (two.pow L)
  (num.div den).mod (two.pow (s.mul t))

/-- Evaluation of `ArithmeticTerm.gcdTerm` on positive arguments equals `Nat.gcd`. -/
theorem eval_gcdTerm {r : ℕ} (s t : ArithmeticTerm r) (v : Fin r → ℕ)
    (hs : 1 ≤ s.eval v) (ht : 1 ≤ t.eval v) :
    (gcdTerm s t).eval v = Nat.gcd (s.eval v) (t.eval v) := by
  simp only [gcdTerm, eval_mod, eval_div, eval_mul, eval_sub, eval_pow, eval_add, eval_const]
  exact (Nat.gcd_eq_mazzanti hs ht).symm

/-- `ArithmeticTerm.gcdTerm` evaluates to `0` whenever its first argument evaluates to `0`. -/
theorem eval_gcdTerm_zero_left {r : ℕ} (s t : ArithmeticTerm r) (v : Fin r → ℕ)
    (hs : s.eval v = 0) : (gcdTerm s t).eval v = 0 := by
  simp [gcdTerm, hs]

/-- Arithmetic term representing the central binomial coefficient `Nat.centralBinom` for positive
arguments. -/
def centralBinomTerm {r : ℕ} (s : ArithmeticTerm r) : ArithmeticTerm r :=
  let twoS := (ArithmeticTerm.const 2).mul s
  let twoS2 := (ArithmeticTerm.const 2).mul (s.pow (.const 2))
  let B := (ArithmeticTerm.const 2).pow twoS
  ((((ArithmeticTerm.const 1).add B).pow twoS).div ((ArithmeticTerm.const 2).pow twoS2)).mod B

/-- Evaluation of `ArithmeticTerm.centralBinomTerm` on positive arguments equals
`Nat.centralBinom`. -/
theorem eval_centralBinomTerm {r : ℕ} (s : ArithmeticTerm r) (v : Fin r → ℕ)
    (hs : 1 ≤ s.eval v) :
    (centralBinomTerm s).eval v = Nat.centralBinom (s.eval v) := by
  simp only [centralBinomTerm, eval_mod, eval_div, eval_pow, eval_add, eval_mul, eval_const]
  exact (Nat.centralBinom_eq_div_mod hs).symm

/-- `ArithmeticTerm.centralBinomTerm` evaluates to `0` when its argument evaluates to `0`. -/
theorem eval_centralBinomTerm_zero {r : ℕ} (s : ArithmeticTerm r) (v : Fin r → ℕ)
    (hs : s.eval v = 0) : (centralBinomTerm s).eval v = 0 := by
  simp [centralBinomTerm, hs]

/-- Mazzanti's arithmetic term for the `2`-adic valuation `padicValNat 2`. -/
def dyadicValTerm {r : ℕ} (s : ArithmeticTerm r) : ArithmeticTerm r :=
  let s1 := s.add (.const 1)
  let g := gcdTerm s ((ArithmeticTerm.const 2).pow s)
  let d := ((ArithmeticTerm.const 2).pow s1).sub (.const 1)
  ((g.pow s1).mod (d.pow (.const 2))).div d

/-- Evaluation of `ArithmeticTerm.dyadicValTerm` on positive arguments equals `padicValNat 2`. -/
theorem eval_dyadicValTerm {r : ℕ} (s : ArithmeticTerm r) (v : Fin r → ℕ)
    (hs : 1 ≤ s.eval v) :
    (dyadicValTerm s).eval v = padicValNat 2 (s.eval v) := by
  have h2pos : 1 ≤ 2 ^ s.eval v := Nat.one_le_pow _ _ (by omega)
  simp only [dyadicValTerm, eval_div, eval_mod, eval_pow, eval_sub, eval_add, eval_const]
  rw [eval_gcdTerm s ((ArithmeticTerm.const 2).pow s) v hs (by simpa using h2pos),
    eval_pow, eval_const]
  exact (Nat.padicValNat_two_eq_div_mod_pow hs).symm

/-- `ArithmeticTerm.dyadicValTerm` evaluates to `0` when its argument evaluates to `0`. -/
theorem eval_dyadicValTerm_zero {r : ℕ} (s : ArithmeticTerm r) (v : Fin r → ℕ)
    (hs : s.eval v = 0) : (dyadicValTerm s).eval v = 0 := by
  simp only [dyadicValTerm, eval_div, eval_mod, eval_pow, eval_sub, eval_add, eval_const]
  rw [eval_gcdTerm_zero_left s ((ArithmeticTerm.const 2).pow s) v hs, hs]
  simp

/-- Mazzanti's arithmetic term for the binary Hamming weight `Nat.popcount`, valid for all
natural numbers (including `0`). -/
def popcountTerm {r : ℕ} (s : ArithmeticTerm r) : ArithmeticTerm r :=
  dyadicValTerm (centralBinomTerm s)

/-- `ArithmeticTerm.popcountTerm` evaluates to `(s.eval v).popcount` unconditionally for every
assignment `v`. -/
@[simp, grind =]
theorem eval_popcountTerm {r : ℕ} (s : ArithmeticTerm r) (v : Fin r → ℕ) :
    (popcountTerm s).eval v = (s.eval v).popcount := by
  rcases Nat.eq_zero_or_pos (s.eval v) with hs | hs
  · rw [popcountTerm, eval_dyadicValTerm_zero _ v (eval_centralBinomTerm_zero s v hs), hs,
      Nat.popcount_zero]
  · have hcb : (centralBinomTerm s).eval v = Nat.centralBinom (s.eval v) :=
      eval_centralBinomTerm s v hs
    have hcb_pos : 1 ≤ (centralBinomTerm s).eval v := by
      rw [hcb]; exact Nat.centralBinom_pos _
    rw [popcountTerm, eval_dyadicValTerm _ v hcb_pos, hcb,
      Nat.padicValNat_two_centralBinom_eq_popcount]

end ArithmeticTerm

/-! ### Arithmetic-Term Representability -/

/-- A function `f : (Fin r → ℕ) → ℕ` is *representable by an arithmetic term* if some
`t : ArithmeticTerm r` satisfies `t.eval v = f v` for every assignment `v`. -/
def IsArithmeticTerm {r : ℕ} (f : (Fin r → ℕ) → ℕ) : Prop :=
  ∃ t : ArithmeticTerm r, ∀ v, t.eval v = f v

/-- Definitional unfolding of `Computability.IsArithmeticTerm`. -/
theorem isArithmeticTerm_def {r : ℕ} (f : (Fin r → ℕ) → ℕ) :
    IsArithmeticTerm f = ∃ t : ArithmeticTerm r, ∀ v, t.eval v = f v := by rfl

/-- Characterization of `Computability.IsArithmeticTerm`. -/
theorem isArithmeticTerm_iff {r : ℕ} {f : (Fin r → ℕ) → ℕ} :
    IsArithmeticTerm f ↔ ∃ t : ArithmeticTerm r, ∀ v, t.eval v = f v := Iff.rfl

/-- A function `f : (Fin r → ℕ) → ℕ` is representable by an arithmetic term on a domain `S`. -/
def IsArithmeticTermOn {r : ℕ} (S : Set (Fin r → ℕ)) (f : (Fin r → ℕ) → ℕ) : Prop :=
  ∃ t : ArithmeticTerm r, ∀ v ∈ S, t.eval v = f v

/-- Definitional unfolding of `Computability.IsArithmeticTermOn`. -/
theorem isArithmeticTermOn_def {r : ℕ} (S : Set (Fin r → ℕ)) (f : (Fin r → ℕ) → ℕ) :
    IsArithmeticTermOn S f = ∃ t : ArithmeticTerm r, ∀ v ∈ S, t.eval v = f v := by rfl

/-- Characterization of `Computability.IsArithmeticTermOn`. -/
theorem isArithmeticTermOn_iff {r : ℕ} {S : Set (Fin r → ℕ)} {f : (Fin r → ℕ) → ℕ} :
    IsArithmeticTermOn S f ↔ ∃ t : ArithmeticTerm r, ∀ v ∈ S, t.eval v = f v := Iff.rfl

/-- Global arithmetic-term representability implies representability on any subset `S`. -/
theorem IsArithmeticTerm.on {r : ℕ} {f : (Fin r → ℕ) → ℕ} (hf : IsArithmeticTerm f)
    (S : Set (Fin r → ℕ)) : IsArithmeticTermOn S f := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨t, fun v _ ↦ ht v⟩

/-- The binary Hamming weight `Nat.popcount` is globally representable by a unary arithmetic term.
-/
theorem isArithmeticTerm_popcount :
    IsArithmeticTerm (fun v : Fin 1 → ℕ ↦ (v 0).popcount) :=
  ⟨ArithmeticTerm.popcountTerm (.var 0), fun v ↦ ArithmeticTerm.eval_popcountTerm _ v⟩

/-! ### Examples and Boundary Cases -/

/-- The product arithmetic term evaluates to `15` on `![3, 5]`. -/
theorem exists_arithmeticTerm_witness :
    ∃ t : ArithmeticTerm 2, t.eval ![3, 5] = 15 :=
  ⟨(ArithmeticTerm.var 0).mul (.var 1), by simp⟩

/-- At `n = 0`, `centralBinomTerm` evaluates to `0`, which differs from
`Nat.centralBinom 0 = 1`. -/
theorem eval_centralBinomTerm_zero_ne :
    (ArithmeticTerm.centralBinomTerm (.var 0)).eval ![0] ≠ Nat.centralBinom 0 := by
  rw [ArithmeticTerm.eval_centralBinomTerm_zero _ _ rfl]
  decide

/-- When one argument is `0` and the other is `3`, `gcdTerm` evaluates to
`0 ≠ 3 = Nat.gcd 0 3`. -/
theorem eval_gcdTerm_zero_ne :
    (ArithmeticTerm.gcdTerm (.var 0) (.var 1)).eval ![0, 3] ≠ Nat.gcd 0 3 := by
  rw [ArithmeticTerm.eval_gcdTerm_zero_left _ _ _ rfl]
  decide

end Computability
