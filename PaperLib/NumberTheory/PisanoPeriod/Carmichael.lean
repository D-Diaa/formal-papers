module

public import PaperLib.NumberTheory.LehmerSequence.LucasBridge
public import Mathlib.Data.Int.Fib.Basic

import PaperLib.NumberTheory.LehmerSequence.Archimedean
import PaperLib.NumberTheory.LehmerSequence.PrimitiveDivisor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.Prime

/-!
# Williams' Congruence and Carmichael's Theorem for Fibonacci Numbers

This module establishes the direct bridge between the Fibonacci numbers `Nat.fib` / `Int.fib` and
the integer Lucas and Lehmer sequences at parameters $(P, Q) = (1, -1)$ / $(c_1, c_2) = (1, -1)$,
proves Williams' prime-index Fibonacci congruence modulo every odd prime $p$, and proves
Carmichael's primitive prime divisor theorem for `Nat.fib` under standard Lean axioms:

1. **Sequence identifications**: $(F_n : \mathbb{Z}) = L_n(1, -1) = \widetilde{u}_n(1, -1)$ for
   every $n \in \mathbb{N}$.
2. **Williams' Theorem**: for every odd prime $p \ne 2$,
   $(p : \mathbb{Z}) \mid \mathrm{Int.fib}(p - (\tfrac{5}{p}))$ and
   $p \mid F_{(p - (5/p))_+}$.
3. **Carmichael's Theorem**: for every $n \notin \{0, 1, 2, 6, 12\}$, there exists a prime $p$
   dividing $F_n$ that does not divide $F_m$ for any $1 \le m < n$.
4. **Sharpness and concrete witnesses**: $n = 12$ has $F_{12} = 144$ with every prime factor
   dividing an earlier $F_m$, $233$ is a primitive prime divisor of $F_{13}$, and Williams'
   congruences at $p = 5, 7, 11$ realize the Legendre symbol values $0, -1, 1$.

## Main declarations

* `Nat.fib_eq_lucasSeqInt`: identification $(F_n : \mathbb{Z}) = L_n(1, -1)$.
* `Nat.fib_eq_lehmerSeqInt`: identification $(F_n : \mathbb{Z}) = \widetilde{u}_n(1, -1)$.
* `Nat.prime_dvd_fib_sub_legendreSym`: Williams' theorem for `Nat.fib` at odd primes.
* `Nat.prime_dvd_intFib_sub_legendreSym`: Williams' theorem for `Int.fib` at odd primes.
* `Nat.exists_prime_dvd_fib_and_not_dvd_lt`: Carmichael's primitive prime divisor theorem for
  `Nat.fib` ($n \notin \{0, 1, 2, 6, 12\}$).
* `Nat.fib_twelve_no_primitive_prime_divisor`: sharpness witness at $n = 12$.
* `Nat.fib_thirteen_primitive_prime_divisor`: primitive prime divisor witness $233 \mid F_{13}$.
* `Nat.williams_fib_witnesses`: concrete Williams divisibility witnesses at $p = 5, 7, 11$.
-/

@[expose] public section

namespace Nat

section FibonacciIdentifications

/-- Identification of `Nat.fib` with the integer Lucas sequence at $(P, Q) = (1, -1)$:
$(F_n : \mathbb{Z}) = L_n(1, -1)$ for every $n \in \mathbb{N}$. -/
theorem fib_eq_lucasSeqInt (n : ℕ) : (Nat.fib n : ℤ) = lucasSeqInt 1 (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [Nat.fib_add_two, lucasSeqInt_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-- Identification of `Nat.fib` with the integer Lehmer sequence at $(c_1, c_2) = (1, -1)$:
$(F_n : \mathbb{Z}) = \widetilde{u}_n(1, -1)$ for every $n \in \mathbb{N}$. -/
theorem fib_eq_lehmerSeqInt (n : ℕ) : (Nat.fib n : ℤ) = lehmerSeqInt 1 (-1) n := by
  rw [fib_eq_lucasSeqInt n]
  rcases Nat.even_or_odd n with he | ho
  · rw [lucasSeqInt_of_even 1 (-1) he, one_pow, one_mul]
  · rw [lucasSeqInt_of_odd 1 (-1) ho, one_pow]

end FibonacciIdentifications

section WilliamsTheorem

private lemma legendreSym_le_one (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSym p a ≤ 1 := by
  by_cases ha : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr ha]
    norm_num
  · rcases legendreSym.eq_one_or_neg_one p ha with h | h <;> omega

/-- Williams' Fibonacci congruence for `Nat.fib`: for every odd prime $p \ne 2$,
$p \mid F_{(p - (5/p))_+}$. -/
theorem prime_dvd_fib_sub_legendreSym {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) :
    p ∣ Nat.fib (p - legendreSym p 5).toNat := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hndvd_neg1 : ¬ (p : ℤ) ∣ (-1 : ℤ) := fun h ↦
    hp.not_dvd_one (Int.natCast_dvd_natCast.mp (dvd_neg.mp h))
  have hcop : Nat.Coprime p (-1 : ℤ).natAbs := by simp
  by_cases h5 : ((5 : ℤ) : ZMod p) = 0
  · have hleg : legendreSym p 5 = 0 := (legendreSym.eq_zero_iff p 5).mpr h5
    have htoNat : ((p : ℤ) - legendreSym p 5).toNat = p := by rw [hleg, sub_zero]; omega
    have h5_dvd : (p : ℤ) ∣ 1 ^ 2 - 4 * (-1 : ℤ) := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd 5 p).mp h5
    have hrank := IsLucasPair.lucasRank_eq_self_of_dvd_disc fibLehmerZeta fibLehmerEta
      hp hp_odd hndvd_neg1 h5_dvd
    have hdvd : (p : ℤ) ∣ lucasSeqInt 1 (-1) (lucasRank 1 (-1) p) :=
      dvd_lucasSeqInt_lucasRank 1 hp.one_lt.le hcop
    rw [hrank] at hdvd
    rw [htoNat]
    rw [← fib_eq_lucasSeqInt p] at hdvd
    exact Int.natCast_dvd_natCast.mp hdvd
  · rcases legendreSym.eq_one_or_neg_one p h5 with hleg | hleg
    · have htoNat : ((p : ℤ) - legendreSym p 5).toNat = p - 1 := by rw [hleg]; omega
      have hleg' : legendreSym p (1 ^ 2 - 4 * (-1 : ℤ)) = 1 := by simpa using hleg
      have hrank_dvd : lucasRank 1 (-1) p ∣ p - 1 :=
        IsLucasPair.lucasRank_dvd_sub_one_of_legendreSym_eq_one fibLehmerZeta fibLehmerEta
          hp_odd hndvd_neg1 hleg'
      have hdvd : (p : ℤ) ∣ lucasSeqInt 1 (-1) (p - 1) :=
        (IsLucasPair.dvd_lucasSeqInt_iff fibLehmerZeta fibLehmerEta hp hndvd_neg1 (p - 1)).mpr
          hrank_dvd
      rw [htoNat]
      rw [← fib_eq_lucasSeqInt (p - 1)] at hdvd
      exact Int.natCast_dvd_natCast.mp hdvd
    · have htoNat : ((p : ℤ) - legendreSym p 5).toNat = p + 1 := by rw [hleg]; omega
      have hleg' : legendreSym p (1 ^ 2 - 4 * (-1 : ℤ)) = -1 := by simpa using hleg
      have hrank_dvd : lucasRank 1 (-1) p ∣ p + 1 :=
        IsLucasPair.lucasRank_dvd_add_one_of_legendreSym_eq_neg_one fibLehmerZeta fibLehmerEta
          hp_odd hndvd_neg1 hleg'
      have hdvd : (p : ℤ) ∣ lucasSeqInt 1 (-1) (p + 1) :=
        (IsLucasPair.dvd_lucasSeqInt_iff fibLehmerZeta fibLehmerEta hp hndvd_neg1 (p + 1)).mpr
          hrank_dvd
      rw [htoNat]
      rw [← fib_eq_lucasSeqInt (p + 1)] at hdvd
      exact Int.natCast_dvd_natCast.mp hdvd

/-- Williams' Fibonacci congruence for `Int.fib`: for every odd prime $p \ne 2$,
$(p : \mathbb{Z}) \mid \mathrm{Int.fib}(p - (\tfrac{5}{p}))$. -/
theorem prime_dvd_intFib_sub_legendreSym {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) :
    (p : ℤ) ∣ Int.fib (p - legendreSym p 5) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hle : legendreSym p 5 ≤ 1 := legendreSym_le_one p 5
  have hnn : 0 ≤ (p : ℤ) - legendreSym p 5 := by omega
  rw [Int.fib_of_nonneg hnn]
  exact Int.natCast_dvd_natCast.mpr (prime_dvd_fib_sub_legendreSym hp_odd)

end WilliamsTheorem

section CarmichaelSmallAndTotientBounds

private lemma primitive_fib_of_prime_divisors {n p : ℕ} (hn : 1 ≤ n)
    (hpn : p ∣ Nat.fib n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → ¬ p ∣ Nat.fib (n / q)) :
    ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ Nat.fib m := by
  intro m hm1 hmn hpm
  set g := Nat.gcd m n
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m n
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right m n
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left n (by omega)
  have hg_lt : g < n := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hg_dvd_m) hmn
  have hpg : p ∣ Nat.fib g := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hpm hpn
  set k := n / g
  have hgk : g * k = n := Nat.mul_div_cancel' hg_dvd_n
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hgk; omega
    · simp at hgk; omega
    · exact Nat.le_add_left 2 k
  set q := k.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hqk : q ∣ k := Nat.minFac_dvd k
  obtain ⟨r, hr⟩ := hqk
  have hqn : q ∣ n := ⟨g * r, by rw [← hgk, hr]; ring⟩
  have hnq_eq : n / q = g * r := by
    refine Nat.div_eq_of_eq_mul_left hq_prime.pos ?_
    rw [← hgk, hr]
    ring
  have hgdvd : g ∣ n / q := ⟨r, hnq_eq⟩
  exact hmax q hq_prime hqn (dvd_trans hpg (Nat.fib_dvd g (n / q) hgdvd))

private lemma exists_primitive_fib_prime_pow {n p q₀ e : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hq₀ : q₀.Prime) (hneq : n = q₀ ^ e) (hpn : p ∣ Nat.fib n)
    (hndvd : ¬ p ∣ Nat.fib (n / q₀)) :
    ∃ p' : ℕ, p'.Prime ∧ p' ∣ Nat.fib n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p' ∣ Nat.fib m := by
  refine ⟨p, hp, hpn, primitive_fib_of_prime_divisors hn hpn fun q hq hqn ↦ ?_⟩
  rw [hneq] at hqn
  have hqq₀ : q = q₀ :=
    ((Nat.dvd_prime hq₀).mp (hq.dvd_of_dvd_pow hqn)).resolve_left hq.ne_one
  rwa [hqq₀]

private lemma exists_primitive_fib_two_primes {n p q₁ q₂ a b : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hneq : n = q₁ ^ a * q₂ ^ b) (hpn : p ∣ Nat.fib n)
    (hndvd₁ : ¬ p ∣ Nat.fib (n / q₁)) (hndvd₂ : ¬ p ∣ Nat.fib (n / q₂)) :
    ∃ p' : ℕ, p'.Prime ∧ p' ∣ Nat.fib n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p' ∣ Nat.fib m := by
  refine ⟨p, hp, hpn, primitive_fib_of_prime_divisors hn hpn fun q hq hqn ↦ ?_⟩
  rw [hneq] at hqn
  rcases hq.dvd_mul.mp hqn with h1 | h2
  · have hqq₁ : q = q₁ :=
      ((Nat.dvd_prime hq₁).mp (hq.dvd_of_dvd_pow h1)).resolve_left hq.ne_one
    rwa [hqq₁]
  · have hqq₂ : q = q₂ :=
      ((Nat.dvd_prime hq₂).mp (hq.dvd_of_dvd_pow h2)).resolve_left hq.ne_one
    rwa [hqq₂]

private lemma pow_two_le_totient_pow_three_of_five_le {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) : (p ^ e) ^ 2 ≤ (p ^ e).totient ^ 3 := by
  rw [Nat.totient_prime_pow hp he]
  have hsub : p ^ 2 ≤ (p - 1) ^ 3 := by
    have hp1 : 1 ≤ p := hp.one_le
    zify [hp1]
    nlinarith
  have hexp : 2 * e - 2 ≤ 3 * e - 3 := by omega
  calc
    (p ^ e) ^ 2 = p ^ (2 * e) := by ring
    _ = p ^ (2 * e - 2 + 2) := by congr 1; omega
    _ = p ^ (2 * e - 2) * p ^ 2 := by rw [pow_add]
    _ ≤ p ^ (3 * e - 3) * (p - 1) ^ 3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hexp) hsub
    _ = (p ^ (e - 1) * (p - 1)) ^ 3 := by
        rw [mul_pow, ← pow_mul]
        congr 2
        omega

private lemma sq_le_totient_cube_of_not_dvd_two_not_dvd_three :
    ∀ m : ℕ, 1 ≤ m → ¬ 2 ∣ m → ¬ 3 ∣ m → m ^ 2 ≤ m.totient ^ 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm h2 h3
    by_cases hm1 : m = 1
    · subst hm1; simp
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp5 : 5 ≤ p := by
        have hp2 : 2 ≤ p := hp.two_le
        rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with hp2 | hp3 | hp4 | h5
        · exact absurd (hp2 ▸ hpm) h2
        · exact absurd (hp3 ▸ hpm) h3
        · exact absurd (hp4 ▸ hp) (by decide)
        · exact h5
      obtain ⟨e, k, hpk, hm_eq⟩ :=
        @Nat.exists_eq_pow_mul_and_not_dvd m (by omega) p hp.ne_one
      have he1 : 1 ≤ e := by
        by_contra! he0
        have he_eq : e = 0 := by omega
        rw [he_eq, pow_zero, one_mul] at hm_eq
        exact hpk (hm_eq ▸ hpm)
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkp
        · rw [mul_zero] at hm_eq; omega
        · exact hkp
      have hk_lt : k < m := by
        have hpe1 : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
        nlinarith
      have hk2 : ¬ 2 ∣ k := fun h ↦ h2 (dvd_trans h ⟨p ^ e, by rw [hm_eq, mul_comm]⟩)
      have hk3 : ¬ 3 ∣ k := fun h ↦ h3 (dvd_trans h ⟨p ^ e, by rw [hm_eq, mul_comm]⟩)
      have hih := ih k hk_lt hk_pos hk2 hk3
      have hcop : Nat.Coprime (p ^ e) k := (hp.coprime_iff_not_dvd.mpr hpk).pow_left e
      rw [hm_eq, Nat.totient_mul hcop, mul_pow, mul_pow]
      exact Nat.mul_le_mul (pow_two_le_totient_pow_three_of_five_le hp hp5 he1) hih

private lemma two_pow_sq_le_eight_mul_totient_cube (a : ℕ) :
    (2 ^ a) ^ 2 ≤ 8 * (2 ^ a).totient ^ 3 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · norm_num
  · rw [Nat.totient_prime_pow Nat.prime_two ha]
    have hpow : 2 * a ≤ 3 * a := by omega
    calc
      (2 ^ a) ^ 2 = 2 ^ (2 * a) := by ring
      _ ≤ 2 ^ (3 * a) := Nat.pow_le_pow_right (by decide) hpow
      _ = 8 * (2 ^ (a - 1) * (2 - 1)) ^ 3 := by
          rw [show 2 - 1 = 1 by rfl, mul_one, ← pow_mul]
          rw [show 8 = 2 ^ 3 by decide, ← pow_add]
          congr 1
          omega

private lemma three_pow_sq_le_totient_cube {b : ℕ} (hb : 2 ≤ b) :
    (3 ^ b) ^ 2 ≤ (3 ^ b).totient ^ 3 := by
  rw [Nat.totient_prime_pow Nat.prime_three (by omega)]
  have hexp : 2 * b ≤ 3 * b - 2 := by omega
  calc
    (3 ^ b) ^ 2 = 3 ^ (2 * b) := by ring
    _ ≤ 3 ^ (3 * b - 2) := Nat.pow_le_pow_right (by decide) hexp
    _ = 3 ^ (3 * b - 3) * 3 := by
        rw [← pow_succ]
        congr 1
        omega
    _ ≤ 3 ^ (3 * b - 3) * 8 := Nat.mul_le_mul_left _ (by decide)
    _ = (3 ^ (b - 1) * (3 - 1)) ^ 3 := by
        rw [mul_pow, ← pow_mul, show (3 - 1) ^ 3 = 8 by decide,
          show (b - 1) * 3 = 3 * b - 3 by omega]

private lemma sq_le_eight_mul_totient_cube {n : ℕ} (hn : 1 ≤ n) :
    n ^ 2 ≤ 8 * n.totient ^ 3 := by
  obtain ⟨a, n₁, h2n₁, hn_eq1⟩ :=
    @Nat.exists_eq_pow_mul_and_not_dvd n (by omega) 2 Nat.prime_two.ne_one
  have hn₁_pos : 1 ≤ n₁ := by
    rcases Nat.eq_zero_or_pos n₁ with rfl | h
    · rw [mul_zero] at hn_eq1; omega
    · exact h
  obtain ⟨b, m, h3m, hn₁_eq⟩ :=
    @Nat.exists_eq_pow_mul_and_not_dvd n₁ (by omega) 3 Nat.prime_three.ne_one
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [mul_zero] at hn₁_eq; omega
    · exact h
  have hm2 : ¬ 2 ∣ m := fun h ↦ h2n₁ (dvd_trans h ⟨3 ^ b, by rw [hn₁_eq, mul_comm]⟩)
  have hih_m : m ^ 2 ≤ m.totient ^ 3 :=
    sq_le_totient_cube_of_not_dvd_two_not_dvd_three m hm_pos hm2 h3m
  have hcop_23 : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
  have hcop_m : Nat.Coprime (2 ^ a * 3 ^ b) m :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hm2).pow_left a).mul_left
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3m).pow_left b)
  have hn_eq : n = 2 ^ a * 3 ^ b * m := by rw [hn_eq1, hn₁_eq]; ring
  have h23 : (2 ^ a * 3 ^ b) ^ 2 ≤ 8 * (2 ^ a * 3 ^ b).totient ^ 3 := by
    rw [Nat.totient_mul hcop_23]
    rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with rfl | rfl | hb2
    · simp only [pow_zero, mul_one, Nat.totient_one]
      exact two_pow_sq_le_eight_mul_totient_cube a
    · simp only [pow_one, Nat.totient_prime Nat.prime_three]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · norm_num
      · rw [Nat.totient_prime_pow Nat.prime_two ha]
        have h2a_eq : 2 ^ (a - 1) * (2 - 1) * (3 - 1) = 2 ^ a := by
          rw [show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, mul_one, ← pow_succ]
          congr 1
          omega
        rw [h2a_eq]
        have hexp : 2 * a + 1 ≤ 3 * a := by omega
        calc
          (2 ^ a * 3) ^ 2 = 9 * 2 ^ (2 * a) := by ring
          _ ≤ 16 * 2 ^ (2 * a) := Nat.mul_le_mul_right _ (by decide)
          _ = 8 * 2 ^ (2 * a + 1) := by rw [pow_succ]; ring
          _ ≤ 8 * 2 ^ (3 * a) := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hexp)
          _ = 8 * (2 ^ a) ^ 3 := by ring
    · have hmul := Nat.mul_le_mul (two_pow_sq_le_eight_mul_totient_cube a)
        (three_pow_sq_le_totient_cube hb2)
      have h1 : (2 ^ a * 3 ^ b) ^ 2 ≤ (8 * (2 ^ a).totient ^ 3) * (3 ^ b).totient ^ 3 := by
        rw [mul_pow]
        exact hmul
      exact h1.trans (le_of_eq (by ring))
  rw [hn_eq, Nat.totient_mul hcop_m]
  have hmul := Nat.mul_le_mul h23 hih_m
  exact (le_trans (by rw [mul_pow]) hmul).trans (le_of_eq (by ring))

private lemma twelve_le_totient_of_thirty_one_le {n : ℕ} (hn : 31 ≤ n) : 12 ≤ n.totient := by
  have htot_dvd : ∀ {d : ℕ}, d ∣ n → d.totient ≤ n.totient := fun hd ↦
    Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hd)
  by_cases hex_p13 : ∃ p ∈ n.primeFactors, 13 ≤ p
  · obtain ⟨p, hp_mem, hp13⟩ := hex_p13
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have h1 := htot_dvd hpdvd
    rw [Nat.totient_prime hp] at h1
    omega
  · push Not at hex_p13
    by_cases h11 : 11 ∣ n
    · by_cases h121 : 121 ∣ n
      · exact le_trans (by decide : 12 ≤ (121 : ℕ).totient) (htot_dvd h121)
      · obtain ⟨k, rfl⟩ := h11
        have h11k : ¬ 11 ∣ k := fun h ↦ h121 (mul_dvd_mul_left 11 h)
        have hcop : Nat.Coprime 11 k :=
          (by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr h11k
        rw [Nat.totient_mul hcop, Nat.totient_prime (by decide : Nat.Prime 11)]
        have hk3 : 3 ≤ k := by omega
        have hk_ev : Even k.totient := Nat.totient_even (by omega)
        have hk_pos : 0 < k.totient := Nat.totient_pos.mpr (by omega)
        obtain ⟨t, ht⟩ := hk_ev
        omega
    · by_cases h7 : 7 ∣ n
      · by_cases h49 : 49 ∣ n
        · exact le_trans (by decide : 12 ≤ (49 : ℕ).totient) (htot_dvd h49)
        · obtain ⟨k, rfl⟩ := h7
          have h7k : ¬ 7 ∣ k := fun h ↦ h49 (mul_dvd_mul_left 7 h)
          have hcop : Nat.Coprime 7 k :=
            (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7k
          rw [Nat.totient_mul hcop, Nat.totient_prime (by decide : Nat.Prime 7)]
          have hk5 : 5 ≤ k := by omega
          have hk_ev : Even k.totient := Nat.totient_even (by omega)
          have hk_pos : 0 < k.totient := Nat.totient_pos.mpr (by omega)
          obtain ⟨t, ht⟩ := hk_ev
          omega
      · by_cases h25 : 25 ∣ n
        · exact le_trans (by decide : 12 ≤ (25 : ℕ).totient) (htot_dvd h25)
        · by_cases h5 : 5 ∣ n
          · obtain ⟨k, rfl⟩ := h5
            have h5k : ¬ 5 ∣ k := fun h ↦ h25 (mul_dvd_mul_left 5 h)
            have hcop : Nat.Coprime 5 k :=
              (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5k
            rw [Nat.totient_mul hcop, Nat.totient_prime (by decide : Nat.Prime 5)]
            have hk7 : 7 ≤ k := by omega
            have hkp : ∀ p ∈ k.primeFactors, p = 2 ∨ p = 3 := by
              intro p hp_mem
              have hp := Nat.prime_of_mem_primeFactors hp_mem
              have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp_mem
              have hpn : p ∣ 5 * k := dvd_mul_of_dvd_right hpk 5
              have hp_lt := hex_p13 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)
              have hp2 : 2 ≤ p := hp.two_le
              interval_cases p
              · left; rfl
              · right; rfl
              · exact absurd hp (by decide)
              · exact absurd hpk h5k
              · exact absurd hp (by decide)
              · exact absurd hpn h7
              · exact absurd hp (by decide)
              · exact absurd hp (by decide)
              · exact absurd hp (by decide)
              · exact absurd hpn h11
              · exact absurd hp (by decide)
            have h3_le_ktot : 3 ≤ k.totient := by
              by_cases h9 : 9 ∣ k
              · exact le_trans (by decide : 3 ≤ (9 : ℕ).totient)
                  (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd h9))
              · by_cases h3 : 3 ∣ k
                · obtain ⟨r, rfl⟩ := h3
                  have h3r : ¬ 3 ∣ r := fun h ↦ h9 (mul_dvd_mul_left 3 h)
                  have hr4 : 4 ∣ r := by
                    obtain ⟨a, s, h2s, hr_eq⟩ :=
                      @Nat.exists_eq_pow_mul_and_not_dvd r (by omega) 2 Nat.prime_two.ne_one
                    by_cases hs1 : s = 1
                    · subst hs1; rw [mul_one] at hr_eq
                      have ha2 : 2 ≤ a := by
                        by_contra! hlt
                        interval_cases a <;> (norm_num at hr_eq; omega)
                      exact ⟨2 ^ (a - 2), by
                        rw [hr_eq, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add,
                          show 2 + (a - 2) = a by omega]⟩
                    · exfalso
                      let q := s.minFac
                      have hq : q.Prime := Nat.minFac_prime hs1
                      have hqk : q ∣ 3 * r := dvd_mul_of_dvd_right (dvd_trans (Nat.minFac_dvd s)
                        ⟨2 ^ a, by rw [hr_eq, mul_comm]⟩) 3
                      rcases hkp q (Nat.mem_primeFactors.mpr ⟨hq, hqk, by omega⟩) with hq2 | hq3
                      · exact h2s (hq2 ▸ Nat.minFac_dvd s)
                      · exact h3r (dvd_trans (show 3 ∣ s by rw [← hq3]; exact Nat.minFac_dvd s)
                          ⟨2 ^ a, by rw [hr_eq, mul_comm]⟩)
                  have h12k : 12 ∣ 3 * r := mul_dvd_mul_left 3 hr4
                  exact le_trans (by decide : 3 ≤ (12 : ℕ).totient)
                    (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd h12k))
                · have hk8 : 8 ∣ k := by
                    obtain ⟨a, s, h2s, hk_eq⟩ :=
                      @Nat.exists_eq_pow_mul_and_not_dvd k (by omega) 2 Nat.prime_two.ne_one
                    by_cases hs1 : s = 1
                    · subst hs1; rw [mul_one] at hk_eq
                      have ha3 : 3 ≤ a := by
                        by_contra! hlt
                        interval_cases a <;> (norm_num at hk_eq; omega)
                      exact ⟨2 ^ (a - 3), by
                        rw [hk_eq, show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add,
                          show 3 + (a - 3) = a by omega]⟩
                    · exfalso
                      let q := s.minFac
                      have hq : q.Prime := Nat.minFac_prime hs1
                      have hqk : q ∣ k := dvd_trans (Nat.minFac_dvd s)
                        ⟨2 ^ a, by rw [hk_eq, mul_comm]⟩
                      rcases hkp q (Nat.mem_primeFactors.mpr ⟨hq, hqk, by omega⟩) with hq2 | hq3
                      · exact h2s (hq2 ▸ Nat.minFac_dvd s)
                      · exact h3 (hq3 ▸ hqk)
                  exact le_trans (by decide : 3 ≤ (8 : ℕ).totient)
                    (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hk8))
            omega
          · have hnp : ∀ p ∈ n.primeFactors, p = 2 ∨ p = 3 := by
              intro p hp_mem
              have hp := Nat.prime_of_mem_primeFactors hp_mem
              have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
              have hp_lt := hex_p13 p hp_mem
              have hp2 : 2 ≤ p := hp.two_le
              interval_cases p
              · left; rfl
              · right; rfl
              · exact absurd hp (by decide)
              · exact absurd hpn h5
              · exact absurd hp (by decide)
              · exact absurd hpn h7
              · exact absurd hp (by decide)
              · exact absurd hp (by decide)
              · exact absurd hp (by decide)
              · exact absurd hpn h11
              · exact absurd hp (by decide)
            by_cases h27 : 27 ∣ n
            · exact le_trans (by decide : 12 ≤ (27 : ℕ).totient) (htot_dvd h27)
            · by_cases h9 : 9 ∣ n
              · obtain ⟨k, rfl⟩ := h9
                have h3k : ¬ 3 ∣ k := fun h ↦ h27 (mul_dvd_mul_left 9 h)
                have hcop : Nat.Coprime 9 k :=
                  (Nat.prime_three.coprime_iff_not_dvd.mpr h3k).pow_left 2
                rw [Nat.totient_mul hcop, show (9 : ℕ).totient = 6 by decide]
                have hk4 : 4 ≤ k := by omega
                have hk_ev : Even k.totient := Nat.totient_even (by omega)
                have hk_pos : 0 < k.totient := Nat.totient_pos.mpr (by omega)
                obtain ⟨t, ht⟩ := hk_ev
                omega
              · by_cases h3 : 3 ∣ n
                · obtain ⟨k, rfl⟩ := h3
                  have h3k : ¬ 3 ∣ k := fun h ↦ h9 (mul_dvd_mul_left 3 h)
                  have hcop : Nat.Coprime 3 k :=
                    Nat.prime_three.coprime_iff_not_dvd.mpr h3k
                  rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three]
                  have hk11 : 11 ≤ k := by omega
                  have hk16 : 16 ∣ k := by
                    obtain ⟨a, s, h2s, hk_eq⟩ :=
                      @Nat.exists_eq_pow_mul_and_not_dvd k (by omega) 2 Nat.prime_two.ne_one
                    by_cases hs1 : s = 1
                    · subst hs1; rw [mul_one] at hk_eq
                      have ha4 : 4 ≤ a := by
                        by_contra! hlt
                        interval_cases a <;> (norm_num at hk_eq; omega)
                      exact ⟨2 ^ (a - 4), by
                        rw [hk_eq, show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_add,
                          show 4 + (a - 4) = a by omega]⟩
                    · exfalso
                      let q := s.minFac
                      have hq : q.Prime := Nat.minFac_prime hs1
                      have hqn : q ∣ 3 * k := dvd_mul_of_dvd_right (dvd_trans (Nat.minFac_dvd s)
                        ⟨2 ^ a, by rw [hk_eq, mul_comm]⟩) 3
                      rcases hnp q (Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩) with hq2 | hq3
                      · exact h2s (hq2 ▸ Nat.minFac_dvd s)
                      · exact h3k (dvd_trans (show 3 ∣ s by rw [← hq3]; exact Nat.minFac_dvd s)
                          ⟨2 ^ a, by rw [hk_eq, mul_comm]⟩)
                  have h8_le : 8 ≤ k.totient :=
                    le_trans (by decide : 8 ≤ (16 : ℕ).totient)
                      (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hk16))
                  omega
                · have hn32 : 32 ∣ n := by
                    obtain ⟨a, s, h2s, hn_eq⟩ :=
                      @Nat.exists_eq_pow_mul_and_not_dvd n (by omega) 2 Nat.prime_two.ne_one
                    by_cases hs1 : s = 1
                    · subst hs1; rw [mul_one] at hn_eq
                      have ha5 : 5 ≤ a := by
                        by_contra! hlt
                        interval_cases a <;> (norm_num at hn_eq; omega)
                      exact ⟨2 ^ (a - 5), by
                        rw [hn_eq, show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add,
                          show 5 + (a - 5) = a by omega]⟩
                    · exfalso
                      let q := s.minFac
                      have hq : q.Prime := Nat.minFac_prime hs1
                      have hqn : q ∣ n := dvd_trans (Nat.minFac_dvd s)
                        ⟨2 ^ a, by rw [hn_eq, mul_comm]⟩
                      rcases hnp q (Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩) with hq2 | hq3
                      · exact h2s (hq2 ▸ Nat.minFac_dvd s)
                      · exact h3 (hq3 ▸ hqn)
                  exact le_trans (by decide : 12 ≤ (32 : ℕ).totient) (htot_dvd hn32)

end CarmichaelSmallAndTotientBounds

section CarmichaelAnalyticBounds

private lemma norm_fibLehmerZeta_eq :
    ‖fibLehmerZeta‖ = (1 + Real.sqrt 5) / 2 := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [fibLehmerZeta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

private lemma norm_fibLehmerZeta_sq :
    ‖fibLehmerZeta‖ ^ 2 = ‖fibLehmerZeta‖ + 1 := by
  rw [norm_fibLehmerZeta_eq]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma fib_archimedean_error_le (n : ℕ) :
    ∑ d ∈ n.divisors, |Real.log ‖1 - (fibLehmerEta / fibLehmerZeta) ^ d‖| ≤ 1 := by
  set phi : ℝ := ‖fibLehmerZeta‖
  set z : ℂ := fibLehmerEta / fibLehmerZeta
  set r : ℝ := ‖z‖
  have hphi_gt : 1 < phi := IsLehmerPair.one_lt_norm_zeta fibLehmerEta 1 (-1)
  have hphi_pos : 0 < phi := by linarith
  have hphi_sq : phi ^ 2 = phi + 1 := norm_fibLehmerZeta_sq
  have hmul_norm : phi * ‖fibLehmerEta‖ = 1 := by
    have hmul : fibLehmerZeta * fibLehmerEta = (-1 : ℂ) := by
      simpa using IsLehmerPair.mul_eq (ζ := fibLehmerZeta) (η := fibLehmerEta) (c₁ := 1) (c₂ := -1)
    simpa [phi, norm_mul] using congrArg norm hmul
  have heta_norm : ‖fibLehmerEta‖ = phi⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linarith [hmul_norm])
  have hr_eq : r = (phi ^ 2)⁻¹ := by
    dsimp [r, z]
    rw [norm_div, heta_norm, div_eq_mul_inv, ← mul_inv, sq]
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_lt1 : r < 1 := by
    rw [hr_eq, inv_lt_one_iff₀]
    right
    nlinarith
  have h1_sub_r : 1 - r = phi⁻¹ := by
    rw [hr_eq]
    field_simp [hphi_pos.ne']
    linarith [hphi_sq]
  have hphi_mul_r : phi * r = phi⁻¹ := by
    rw [hr_eq]
    field_simp [hphi_pos.ne']
  have h1_sub_phir : 1 - phi * r = r := by
    rw [hphi_mul_r, ← h1_sub_r, hr_eq]
    field_simp [hphi_pos.ne']
    linarith [hphi_sq]
  have hterm_le : ∀ d ∈ n.divisors, |Real.log ‖1 - z ^ d‖| ≤ phi * r ^ d := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hrd_le_r : r ^ d ≤ r := pow_le_of_le_one hr_pos.le hr_lt1.le (by omega)
    have h1_sub_rd_pos : 0 < 1 - r ^ d := by
      have : 0 < phi⁻¹ := inv_pos.mpr hphi_pos
      linarith
    have hlb : 1 - r ^ d ≤ ‖(1 : ℂ) - z ^ d‖ := by
      have htri : (1 : ℝ) - ‖z ^ d‖ ≤ ‖(1 : ℂ) - z ^ d‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (z ^ d)
      rwa [norm_pow] at htri
    have hub_add : ‖(1 : ℂ) - z ^ d‖ ≤ 1 + r ^ d := by
      have htri : ‖(1 : ℂ) - z ^ d‖ ≤ 1 + ‖z ^ d‖ := by
        simpa using norm_sub_le (1 : ℂ) (z ^ d)
      rwa [norm_pow] at htri
    have hadd_le_inv : 1 + r ^ d ≤ (1 - r ^ d)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1_sub_rd_pos]
      have hsq_nn : 0 ≤ (r ^ d) ^ 2 := sq_nonneg _
      nlinarith
    have hub : ‖(1 : ℂ) - z ^ d‖ ≤ (1 - r ^ d)⁻¹ := hub_add.trans hadd_le_inv
    have hnorm_pos : 0 < ‖(1 : ℂ) - z ^ d‖ := lt_of_lt_of_le h1_sub_rd_pos hlb
    have hlog_lo : Real.log (1 - r ^ d) ≤ Real.log ‖(1 : ℂ) - z ^ d‖ :=
      Real.log_le_log h1_sub_rd_pos hlb
    have hlog_hi : Real.log ‖(1 : ℂ) - z ^ d‖ ≤ -Real.log (1 - r ^ d) := by
      simpa [Real.log_inv] using Real.log_le_log hnorm_pos hub
    have habs : |Real.log ‖(1 : ℂ) - z ^ d‖| ≤ Real.log ((1 - r ^ d)⁻¹) := by
      rw [Real.log_inv]
      exact abs_le.mpr ⟨by linarith, hlog_hi⟩
    have hlog_lin : Real.log ((1 - r ^ d)⁻¹) ≤ r ^ d / (1 - r ^ d) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1_sub_rd_pos)
      have hdiv : (1 - r ^ d)⁻¹ - 1 = r ^ d / (1 - r ^ d) := by
        field_simp [h1_sub_rd_pos.ne']
        ring
      linarith
    have hden_le : r ^ d / (1 - r ^ d) ≤ r ^ d / (1 - r) :=
      div_le_div_of_nonneg_left (pow_nonneg hr_pos.le d) (by linarith) (by linarith)
    have hdiv_eq : r ^ d / (1 - r) = phi * r ^ d := by
      rw [h1_sub_r, div_inv_eq_mul, mul_comm]
    linarith
  have hsum_div : ∑ d ∈ n.divisors, |Real.log ‖1 - z ^ d‖| ≤
      ∑ d ∈ Finset.Icc 1 n, phi * r ^ d := by
    refine (Finset.sum_le_sum hterm_le).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro d hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  have hgeom : ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, phi * r ^ d = 1 - r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      calc
        phi * r ^ (m + 1) + (1 - r ^ m) = 1 - r ^ m * (1 - phi * r) := by rw [pow_succ]; ring
        _ = 1 - r ^ (m + 1) := by rw [h1_sub_phir, pow_succ]
  have hrn_nn : 0 ≤ r ^ n := pow_nonneg hr_pos.le n
  linarith [hsum_div, hgeom n]

private lemma totient_mul_log_fibLehmerZeta_sub_one_gt_log {n : ℕ}
    (hn13 : 13 ≤ n) (hn14 : n ≠ 14) (hn15 : n ≠ 15) (hn16 : n ≠ 16)
    (hn18 : n ≠ 18) (hn20 : n ≠ 20) (hn24 : n ≠ 24) (hn30 : n ≠ 30) :
    Real.log (n : ℝ) < (n.totient : ℝ) * Real.log ‖fibLehmerZeta‖ - 1 := by
  have hφ_gt : 1 < ‖fibLehmerZeta‖ := IsLehmerPair.one_lt_norm_zeta fibLehmerEta 1 (-1)
  have hlogφ_pos : 0 < Real.log ‖fibLehmerZeta‖ := Real.log_pos hφ_gt
  have hs5_gt : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ_gt_1618 : (1.618 : ℝ) < ‖fibLehmerZeta‖ := by
    rw [norm_fibLehmerZeta_eq]
    linarith
  have hexp1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hφ_pow_log : ∀ (M k : ℕ), 1 ≤ M → n ≤ M → k ≤ n.totient →
      (M : ℝ) * 2.7182818286 ≤ (1.618 : ℝ) ^ k →
      Real.log (n : ℝ) < (n.totient : ℝ) * Real.log ‖fibLehmerZeta‖ - 1 := by
    intro M k hM hnM hktot hnum
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hn_pos : (0 : ℝ) < n := by positivity
    have hpow_lt : (n : ℝ) * Real.exp 1 < ‖fibLehmerZeta‖ ^ n.totient := by
      have hn_le_M : (n : ℝ) ≤ M := by exact_mod_cast hnM
      have h1618_pow : (1.618 : ℝ) ^ k ≤ ‖fibLehmerZeta‖ ^ k :=
        pow_le_pow_left₀ (by norm_num) hφ_gt_1618.le k
      have hpow_mono : ‖fibLehmerZeta‖ ^ k ≤ ‖fibLehmerZeta‖ ^ n.totient :=
        pow_le_pow_right₀ hφ_gt.le hktot
      calc
        (n : ℝ) * Real.exp 1 < (n : ℝ) * 2.7182818286 :=
            mul_lt_mul_of_pos_left hexp1_lt hn_pos
        _ ≤ (M : ℝ) * 2.7182818286 := mul_le_mul_of_nonneg_right hn_le_M (by norm_num)
        _ ≤ (1.618 : ℝ) ^ k := hnum
        _ ≤ ‖fibLehmerZeta‖ ^ k := h1618_pow
        _ ≤ ‖fibLehmerZeta‖ ^ n.totient := hpow_mono
    have hlog_lt := Real.log_lt_log (mul_pos hn_pos (Real.exp_pos 1)) hpow_lt
    rw [Real.log_mul hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_pow] at hlog_lt
    linarith
  by_cases hn30_le : n ≤ 30
  · have htot10 : 10 ≤ n.totient := by
      interval_cases n
      · rw [Nat.totient_prime (by norm_num)]; omega
      · exact absurd rfl hn14
      · exact absurd rfl hn15
      · exact absurd rfl hn16
      · rw [Nat.totient_prime (by norm_num)]; omega
      · exact absurd rfl hn18
      · rw [Nat.totient_prime (by norm_num)]; omega
      · exact absurd rfl hn20
      · rw [show 21 = 3 * 7 by rfl, Nat.totient_mul (by norm_num),
          Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
        norm_num
      · rw [show 22 = 2 * 11 by rfl, Nat.totient_mul (by norm_num),
          Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      · rw [Nat.totient_prime (by norm_num)]; omega
      · exact absurd rfl hn24
      · rw [show 25 = 5 ^ 2 by rfl, Nat.totient_prime_pow (by norm_num) (by decide)]
        norm_num
      · rw [show 26 = 2 * 13 by rfl, Nat.totient_mul (by norm_num),
          Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
        norm_num
      · rw [show 27 = 3 ^ 3 by rfl, Nat.totient_prime_pow (by norm_num) (by decide)]
        norm_num
      · rw [show 28 = 2 ^ 2 * 7 by rfl, Nat.totient_mul (by norm_num),
          Nat.totient_prime_pow (by norm_num) (by decide), Nat.totient_prime (by norm_num)]
        norm_num
      · rw [Nat.totient_prime (by norm_num)]; omega
      · exact absurd rfl hn30
    exact hφ_pow_log 30 10 (by decide) hn30_le htot10 (by norm_num)
  · by_cases hn118 : n ≤ 118
    · exact hφ_pow_log 118 12 (by decide) hn118
        (twelve_le_totient_of_thirty_one_le (by omega)) (by norm_num)
    · by_cases hn124 : n ≤ 124
      · have hsq := sq_le_eight_mul_totient_cube (by omega : 1 ≤ n)
        have htot13 : 13 ≤ n.totient := by
          by_contra! hlt
          have h1 : n.totient ≤ 12 := by omega
          have h2 : n ^ 2 ≤ 8 * 12 ^ 3 :=
            le_trans hsq (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h1 3))
          have h3 : 119 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
          omega
        exact hφ_pow_log 124 13 (by decide) hn124 htot13 (by norm_num)
      · have hn125 : 125 ≤ n := by omega
        set t : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
        have hn_pos : (0 : ℝ) < n := by positivity
        have ht_nn : 0 ≤ t := Real.rpow_nonneg hn_pos.le _
        have ht_cube : t ^ 3 = (n : ℝ) := by
          dsimp [t]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          norm_num
        have ht5 : 5 ≤ t := by
          by_contra! hlt
          have hlt3 : t ^ 3 < 5 ^ 3 := pow_lt_pow_left₀ hlt ht_nn (by decide)
          have h125r : (125 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn125
          linarith [ht_cube]
        have hsq := sq_le_eight_mul_totient_cube (by omega : 1 ≤ n)
        have hsq_r : (n : ℝ) ^ 2 ≤ 8 * (n.totient : ℝ) ^ 3 := by exact_mod_cast hsq
        have htot_ge : t ^ 2 / 2 ≤ (n.totient : ℝ) := by
          by_contra! hlt
          have hmul_lt : 2 * (n.totient : ℝ) < t ^ 2 := by linarith
          have hpow_lt : (2 * (n.totient : ℝ)) ^ 3 < (t ^ 2) ^ 3 :=
            pow_lt_pow_left₀ hmul_lt (by positivity) (by decide)
          have hleft : (2 * (n.totient : ℝ)) ^ 3 = 8 * (n.totient : ℝ) ^ 3 := by ring
          have hright : (t ^ 2) ^ 3 = (n : ℝ) ^ 2 := by rw [← ht_cube]; ring
          linarith
        have hlogφ_gt : (0.47 : ℝ) < Real.log ‖fibLehmerZeta‖ := by
          have h85_lt : (8 / 5 : ℝ) < ‖fibLehmerZeta‖ := by linarith
          have hlog_85 : Real.log (8 / 5 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
            rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
              Real.log_pow]
            norm_num
          have hlog_le := Real.log_le_log (by norm_num) h85_lt.le
          linarith [Real.log_two_gt_d9, Real.log_five_lt_d9, hlog_85]
        have hlogn_le : Real.log (n : ℝ) ≤ 3 * Real.log 5 + 3 / 5 * t - 3 := by
          have ht_pos : 0 < t := by linarith
          have hlog_n : Real.log (n : ℝ) = 3 * Real.log t := by
            rw [← ht_cube, Real.log_pow]
            norm_num
          have hdiv_pos : 0 < t / 5 := by positivity
          have hdiv_ne : t / 5 ≠ 0 := hdiv_pos.ne'
          have hlog_t : Real.log t = Real.log 5 + Real.log (t / 5) := by
            have h5t : (5 : ℝ) * (t / 5) = t := by ring
            conv_lhs => rw [← h5t, Real.log_mul (by norm_num) hdiv_ne]
          have hlog_lin : Real.log (t / 5) ≤ t / 5 - 1 :=
            Real.log_le_sub_one_of_pos hdiv_pos
          linarith
        have hlog5_lt := Real.log_five_lt_d9
        have hquad : (0.6 : ℝ) * t + 1.8283137378 < 0.235 * t ^ 2 - 1 := by
          nlinarith [sq_nonneg (t - 5)]
        have hrhs_ge : 0.235 * t ^ 2 - 1 ≤ (n.totient : ℝ) * Real.log ‖fibLehmerZeta‖ - 1 := by
          nlinarith [sq_nonneg t]
        linarith

end CarmichaelAnalyticBounds

section CarmichaelsTheorem

/-- Carmichael's primitive prime divisor theorem for Fibonacci numbers: for every
$n \notin \{0, 1, 2, 6, 12\}$, there exists a prime $p$ dividing $F_n$ such that $p \nmid F_m$ for
all $1 \le m < n$. -/
theorem exists_prime_dvd_fib_and_not_dvd_lt {n : ℕ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hn2 : n ≠ 2)
    (hn6 : n ≠ 6) (hn12 : n ≠ 12) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ Nat.fib m := by
  by_cases hbig : 13 ≤ n ∧ n ≠ 14 ∧ n ≠ 15 ∧ n ≠ 16 ∧ n ≠ 18 ∧ n ≠ 20 ∧ n ≠ 24 ∧ n ≠ 30
  · obtain ⟨hn13, hn14, hn15, hn16, hn18, hn20, hn24, hn30⟩ := hbig
    have hlog_main := totient_mul_log_fibLehmerZeta_sub_one_gt_log
      hn13 hn14 hn15 hn16 hn18 hn20 hn24 hn30
    have herr := fib_archimedean_error_le n
    have harch := IsLehmerPair.abs_log_norm_lehmerCyclotomicComplex_sub_le
      (ζ := fibLehmerZeta) (η := fibLehmerEta) 1 (-1) (by omega : 1 ≤ n)
    have hlog_lb : (n.totient : ℝ) * Real.log ‖fibLehmerZeta‖ - 1 ≤
        Real.log ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta n‖ := by
      have h1 := (abs_le.mp (harch.trans herr)).1
      linarith
    have hcast_eq : (lehmerCyclotomicInt 1 (-1) n : ℂ) =
        lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta n :=
      IsLehmerPair.cast_lehmerCyclotomicInt fibLehmerZeta fibLehmerEta 1 (-1) (by omega : 3 ≤ n)
    have hnorm_eq : ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta n‖ =
        ((lehmerCyclotomicInt 1 (-1) n).natAbs : ℝ) := by
      rw [← hcast_eq, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
        Int.cast_natCast]
    have hφn_ne : (lehmerCyclotomicInt 1 (-1) n).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (IsLehmerPair.lehmerCyclotomicInt_ne_zero fibLehmerZeta fibLehmerEta n)
    have hφn_pos : (0 : ℝ) < ((lehmerCyclotomicInt 1 (-1) n).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hφn_ne)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_lt : Real.log (n : ℝ) < Real.log ((lehmerCyclotomicInt 1 (-1) n).natAbs : ℝ) := by
      rw [← hnorm_eq]
      exact lt_of_lt_of_le hlog_main hlog_lb
    have hn_lt_φ_real : (n : ℝ) < ((lehmerCyclotomicInt 1 (-1) n).natAbs : ℝ) :=
      (Real.log_lt_log_iff hn_pos hφn_pos).mp hlog_lt
    have hn_lt_φ : n < (lehmerCyclotomicInt 1 (-1) n).natAbs := by exact_mod_cast hn_lt_φ_real
    have hdecomp := IsLehmerPair.natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart
      fibLehmerZeta fibLehmerEta (c₁ := 1) (c₂ := -1) n
    have hext_le : lehmerExtrinsicFactor 1 (-1) n ≤ n :=
      IsLehmerPair.lehmerExtrinsicFactor_le fibLehmerZeta fibLehmerEta hn13
    have hint_pos : 1 ≤ lehmerIntrinsicPart 1 (-1) n := lehmerIntrinsicPart_pos 1 (-1) n
    have hint_gt1 : 1 < lehmerIntrinsicPart 1 (-1) n := by
      by_contra! hle
      have hint1 : lehmerIntrinsicPart 1 (-1) n = 1 := by omega
      rw [hint1, mul_one] at hdecomp
      omega
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : lehmerIntrinsicPart 1 (-1) n ≠ 1)
    have hfac_pos : 0 < (lehmerIntrinsicPart 1 (-1) n).factorization p :=
      hp.factorization_pos_of_dvd (by omega) hp_dvd
    have hfac_eq := IsLehmerPair.factorization_lehmerIntrinsicPart fibLehmerZeta fibLehmerEta
      (c₁ := 1) (c₂ := -1) (by omega : 1 ≤ n) hp
    have hrank : lehmerRank 1 (-1) p = n := by
      by_contra hne
      rw [hfac_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hfac_pos
      omega
    have hpn_int : (p : ℤ) ∣ lehmerSeqInt 1 (-1) n :=
      hrank ▸ dvd_lehmerSeqInt_lehmerRank 1 hp.one_lt.le (by simp)
    have hpn : p ∣ Nat.fib n := by
      rw [← fib_eq_lehmerSeqInt n] at hpn_int
      exact Int.natCast_dvd_natCast.mp hpn_int
    refine ⟨p, hp, hpn, fun m hm1 hmn hpm ↦ ?_⟩
    have hpm_int : (p : ℤ) ∣ lehmerSeqInt 1 (-1) m := by
      rw [← fib_eq_lehmerSeqInt m]
      exact Int.natCast_dvd_natCast.mpr hpm
    have hr_dvd_m : lehmerRank 1 (-1) p ∣ m :=
      ((IsLehmerPair.dvd_lehmerSeqInt_iff fibLehmerZeta fibLehmerEta hp.one_lt.le hm1).mp hpm_int).2
    rw [hrank] at hr_dvd_m
    exact absurd (Nat.le_of_dvd hm1 hr_dvd_m) (by omega)
  · have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨
        n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 24 ∨ n = 30 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_primitive_fib_prime_pow (q₀ := 3) (e := 1) (p := 2) (by decide) (by norm_num)
        (by norm_num) rfl (by decide) (by decide)
    · exact exists_primitive_fib_prime_pow (q₀ := 2) (e := 2) (p := 3) (by decide) (by norm_num)
        (by norm_num) rfl (by decide) (by decide)
    · exact exists_primitive_fib_prime_pow (q₀ := 5) (e := 1) (p := 5) (by decide) (by norm_num)
        (by norm_num) rfl (by decide) (by decide)
    · exact exists_primitive_fib_prime_pow (q₀ := 7) (e := 1) (p := 13) (by decide) (by norm_num)
        (by norm_num) rfl (by decide) (by decide)
    · exact exists_primitive_fib_prime_pow (q₀ := 2) (e := 3) (p := 7) (by decide) (by norm_num)
        (by norm_num) rfl (by decide) (by decide)
    · exact exists_primitive_fib_prime_pow (q₀ := 3) (e := 2) (p := 17) (by decide) (by norm_num)
        (by norm_num) rfl (by decide) (by decide)
    · exact exists_primitive_fib_two_primes (q₁ := 2) (q₂ := 5) (a := 1) (b := 1) (p := 11)
        (by decide) (by norm_num) (by norm_num) (by norm_num) rfl (by decide)
        (by decide) (by decide)
    · exact exists_primitive_fib_prime_pow (q₀ := 11) (e := 1) (p := 89) (by decide) (by norm_num)
        (by norm_num) rfl (by decide) (by decide)
    · exact exists_primitive_fib_two_primes (q₁ := 2) (q₂ := 7) (a := 1) (b := 1) (p := 29)
        (by decide) (by norm_num) (by norm_num) (by norm_num) rfl (by decide)
        (by decide) (by decide)
    · exact exists_primitive_fib_two_primes (q₁ := 3) (q₂ := 5) (a := 1) (b := 1) (p := 61)
        (by decide) (by norm_num) (by norm_num) (by norm_num) rfl (by decide)
        (by decide) (by decide)
    · exact exists_primitive_fib_prime_pow (q₀ := 2) (e := 4) (p := 47) (by decide) (by norm_num)
        (by norm_num) rfl (by decide) (by decide)
    · exact exists_primitive_fib_two_primes (q₁ := 2) (q₂ := 3) (a := 1) (b := 2) (p := 19)
        (by decide) (by norm_num) (by norm_num) (by norm_num) rfl (by decide)
        (by decide) (by decide)
    · exact exists_primitive_fib_two_primes (q₁ := 2) (q₂ := 5) (a := 2) (b := 1) (p := 41)
        (by decide) (by norm_num) (by norm_num) (by norm_num) rfl (by decide)
        (by decide) (by decide)
    · exact exists_primitive_fib_two_primes (q₁ := 2) (q₂ := 3) (a := 3) (b := 1) (p := 23)
        (by decide) (by norm_num) (by norm_num) (by norm_num) rfl (by decide)
        (by decide) (by decide)
    · have hp31 : Nat.Prime 31 := by norm_num
      have hdvd30 : 31 ∣ Nat.fib 30 := by decide
      refine ⟨31, hp31, hdvd30, primitive_fib_of_prime_divisors (by decide) hdvd30 ?_⟩
      intro q hq hq30
      have h30_eq : (30 : ℕ) = 2 * (3 * 5) := by norm_num
      rw [h30_eq] at hq30
      rcases hq.dvd_mul.mp hq30 with hq2 | hq15
      · have hq_eq : q = 2 := ((Nat.dvd_prime Nat.prime_two).mp hq2).resolve_left hq.ne_one
        rw [hq_eq]
        decide
      · rcases hq.dvd_mul.mp hq15 with hq3 | hq5
        · have hq_eq : q = 3 := ((Nat.dvd_prime Nat.prime_three).mp hq3).resolve_left hq.ne_one
          rw [hq_eq]
          decide
        · have hq_eq : q = 5 := ((Nat.dvd_prime Nat.prime_five).mp hq5).resolve_left hq.ne_one
          rw [hq_eq]
          decide

end CarmichaelsTheorem

section Witnesses

/-- Sharpness witness for Carmichael's theorem at $n = 12$: $F_{12} = 144$, and every prime
divisor of $F_{12}$ divides $F_m$ for some $1 \le m < 12$ ($2 \mid F_3$ and $3 \mid F_4$). -/
theorem fib_twelve_no_primitive_prime_divisor :
    Nat.fib 12 = 144 ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.fib 12 → ∃ m : ℕ, 1 ≤ m ∧ m < 12 ∧ p ∣ Nat.fib m := by
  refine ⟨by decide, fun p hp hpdvd ↦ ?_⟩
  have h144 : Nat.fib 12 = 2 ^ 4 * 3 ^ 2 := by decide
  rw [h144] at hpdvd
  rcases hp.dvd_mul.mp hpdvd with hp2 | hp3
  · have hp_eq : p = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)).resolve_left hp.ne_one
    exact ⟨3, by decide, by decide, hp_eq ▸ (by decide : 2 ∣ Nat.fib 3)⟩
  · have hp_eq : p = 3 :=
      ((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow hp3)).resolve_left hp.ne_one
    exact ⟨4, by decide, by decide, hp_eq ▸ (by decide : 3 ∣ Nat.fib 4)⟩

/-- Primitive prime divisor witness at $n = 13$: $233$ is prime, divides $F_{13} = 233$, and
divides no $F_m$ for $1 \le m < 13$. -/
theorem fib_thirteen_primitive_prime_divisor :
    Nat.Prime 233 ∧ 233 ∣ Nat.fib 13 ∧ ∀ m : ℕ, 1 ≤ m → m < 13 → ¬ 233 ∣ Nat.fib m := by
  have hp233 : Nat.Prime 233 := by norm_num
  have hfib13 : Nat.fib 13 = 233 := by decide
  have hdvd13 : 233 ∣ Nat.fib 13 := by rw [hfib13]
  refine ⟨hp233, hdvd13, primitive_fib_of_prime_divisors (by decide) hdvd13 ?_⟩
  intro q hqp hqd
  have hq13 : q = 13 :=
    ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp hqd).resolve_left hqp.ne_one
  rw [hq13, Nat.div_self (by decide), Nat.fib_one]
  decide

/-- Concrete Williams congruence witnesses at $p = 5, 7, 11$, realizing the Legendre symbol values
$(5/5) = 0$, $(5/7) = -1$, and $(5/11) = 1$, together with $5 \mid F_5$, $7 \mid F_8$, and
$11 \mid F_{10}$. -/
theorem williams_fib_witnesses :
    @legendreSym 5 ⟨by decide⟩ 5 = 0 ∧
      @legendreSym 7 ⟨by decide⟩ 5 = -1 ∧
      @legendreSym 11 ⟨by decide⟩ 5 = 1 ∧
      5 ∣ Nat.fib (5 - @legendreSym 5 ⟨by decide⟩ 5).toNat ∧
      7 ∣ Nat.fib (7 - @legendreSym 7 ⟨by decide⟩ 5).toNat ∧
      11 ∣ Nat.fib (11 - @legendreSym 11 ⟨by decide⟩ 5).toNat ∧
      (5 : ℤ) ∣ Int.fib (5 - @legendreSym 5 ⟨by decide⟩ 5) ∧
      (7 : ℤ) ∣ Int.fib (7 - @legendreSym 7 ⟨by decide⟩ 5) ∧
      (11 : ℤ) ∣ Int.fib (11 - @legendreSym 11 ⟨by decide⟩ 5) := by
  have h5 : @legendreSym 5 ⟨by decide⟩ 5 = 0 :=
    (@legendreSym.eq_zero_iff 5 ⟨by decide⟩ 5).mpr (by decide)
  have h7 : @legendreSym 7 ⟨by decide⟩ 5 = -1 := by
    have hnsq : ¬ ∃ x : ZMod 7, (5 : ZMod 7) = x * x := by decide
    exact (@legendreSym.eq_neg_one_iff 7 ⟨by decide⟩ 5).mpr fun ⟨x, hx⟩ ↦
      hnsq ⟨x, by simpa [sq] using hx⟩
  have h11 : @legendreSym 11 ⟨by decide⟩ 5 = 1 :=
    (@legendreSym.eq_one_iff 11 ⟨by decide⟩ 5 (by decide)).mpr ⟨4, by decide⟩
  refine ⟨h5, h7, h11,
    @prime_dvd_fib_sub_legendreSym 5 ⟨by decide⟩ (by decide),
    @prime_dvd_fib_sub_legendreSym 7 ⟨by decide⟩ (by decide),
    @prime_dvd_fib_sub_legendreSym 11 ⟨by decide⟩ (by decide),
    @prime_dvd_intFib_sub_legendreSym 5 ⟨by decide⟩ (by decide),
    @prime_dvd_intFib_sub_legendreSym 7 ⟨by decide⟩ (by decide),
    @prime_dvd_intFib_sub_legendreSym 11 ⟨by decide⟩ (by decide)⟩

end Witnesses

end Nat
