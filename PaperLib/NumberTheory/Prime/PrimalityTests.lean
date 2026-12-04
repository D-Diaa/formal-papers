module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.LucasLehmer

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import PaperLib.NumberTheory.Pseudoprime.Pocklington

/-!
# Primality Tests and Succinct Certificate Foundations

This module provides a unified, reusable number-theoretic foundation for classical primality
tests and succinct primality certificates under standard Lean axioms, building on Mathlib's
`mersenne`, `LucasLehmer`, `Nat.fermatNumber`, `Nat.pepin_primality'`, `lucas_primality`,
`reverse_lucas_primality`, `legendreSym`, and `Nat.prime_of_pocklington`.

## Main definitions

* `PaperLib.NumberTheory.Prime.lucasLehmerSeq`: elementary Lucas–Lehmer integer sequence
  $s_0 = 4$, $s_{k+1} = s_k^2 - 2$, matching `LucasLehmer.s`.
* `PaperLib.NumberTheory.Prime.PrattCertificate`: recursive Pratt primality certificate tree
  with base leaf `primeTwo` and internal nodes `oddPrime p a factors`.
* `PaperLib.NumberTheory.Prime.PrattCertificate.target`: candidate integer certified by a
  `PrattCertificate`.
* `PaperLib.NumberTheory.Prime.PrattCertificate.nodeCount`,
  `PaperLib.NumberTheory.Prime.PrattCertificate.nodeCountList`: total node count of a certificate
  tree and sum over its factor list.
* `PaperLib.NumberTheory.Prime.PrattCertificate.verify`,
  `PaperLib.NumberTheory.Prime.PrattCertificate.verifyFactors`: executable boolean verifier for
  `PrattCertificate` trees and factor lists.

## Main results

1. **Lucas–Lehmer test for Mersenne primes**:
   - `PaperLib.NumberTheory.Prime.lucasLehmerSeq_zero`,
     `PaperLib.NumberTheory.Prime.lucasLehmerSeq_succ`,
     `PaperLib.NumberTheory.Prime.lucasLehmerSeq_eq_mathlib`: base value, recurrence step, and
     agreement with `LucasLehmer.s`.
   - `PaperLib.NumberTheory.Prime.lucasLehmer_mersennePrime_iff`,
     `PaperLib.NumberTheory.Prime.lucasLehmer_oddPrime_mersennePrime_iff`: for $p > 2$ (or any
     odd prime $p$), $2^p - 1$ is prime if and only if `LucasLehmer.LucasLehmerTest p`.
   - `PaperLib.NumberTheory.Prime.mersenne_three_prime`,
     `PaperLib.NumberTheory.Prime.mersenne_five_prime`,
     `PaperLib.NumberTheory.Prime.mersenne_seven_prime`,
     `PaperLib.NumberTheory.Prime.mersenne_eleven_not_prime`,
     `PaperLib.NumberTheory.Prime.mersenne_two_prime_not_lucasLehmerTest`: concrete Mersenne
     prime/composite witnesses and sharpness at $p = 2$.

2. **Pépin's test for Fermat primes**:
   - `PaperLib.NumberTheory.Prime.pepin_fermatPrime_iff`: for $n \ge 1$, the Fermat number
     $F_n = 2^{2^n} + 1$ is prime if and only if $3^{(F_n - 1)/2} \equiv -1 \pmod{F_n}$.
   - `PaperLib.NumberTheory.Prime.pepin_fermatNumber_zero_not_cong`,
     `PaperLib.NumberTheory.Prime.fermatNumber_one_prime`,
     `PaperLib.NumberTheory.Prime.fermatNumber_two_prime`,
     `PaperLib.NumberTheory.Prime.fermatNumber_three_prime`: sharpness at $n = 0$ and concrete
     Fermat prime witnesses.

3. **Pocklington's partial-factorization primality criterion**:
   - `PaperLib.NumberTheory.Prime.pocklington_partialFactor_prime_succ_sq`,
     `PaperLib.NumberTheory.Prime.pocklington_partialFactor_prime_sq`,
     `PaperLib.NumberTheory.Prime.pocklington_partialFactor_prime`: sharp $n < (F + 1)^2$,
     $n < F^2$, and real square-root formulations via `Nat.prime_of_pocklington`.
   - `PaperLib.NumberTheory.Prime.pocklington_sqrt_sharp_fifteen`: sharpness witness at
     $n = 15, F = 2$.

4. **Pratt primality certificate trees and $O(\log n)$ succinctness**:
   - `PaperLib.NumberTheory.Prime.PrattCertificate.target_primeTwo`,
     `PaperLib.NumberTheory.Prime.PrattCertificate.target_oddPrime`,
     `PaperLib.NumberTheory.Prime.PrattCertificate.nodeCount_primeTwo`,
     `PaperLib.NumberTheory.Prime.PrattCertificate.nodeCount_oddPrime`,
     `PaperLib.NumberTheory.Prime.PrattCertificate.nodeCount_pos`,
     `PaperLib.NumberTheory.Prime.PrattCertificate.verify_primeTwo`,
     `PaperLib.NumberTheory.Prime.PrattCertificate.verify_oddPrime`,
     `PaperLib.NumberTheory.Prime.PrattCertificate.verify_oddPrime_eq_true_iff`: structural API
     and acceptance characterization.
   - `PaperLib.NumberTheory.Prime.prattCertificate_sound`: soundness via `lucas_primality`.
   - `PaperLib.NumberTheory.Prime.prattCertificate_complete_succinct`: existence of a verified
     certificate with $2^{\mathrm{nodeCount}(c) + 1} \le p^2$ for every prime $p$.
   - `PaperLib.NumberTheory.Prime.prattCertificate_log_bound`,
     `PaperLib.NumberTheory.Prime.prattCertificate_natLog_bound`:
     $\mathrm{nodeCount}(c) \le \frac{2}{\log 2} \log p - 1$ and
     $\mathrm{nodeCount}(c) \le 2 \lfloor \log_2 p \rfloor$.
   - `PaperLib.NumberTheory.Prime.prattCertificate_127_valid`,
     `PaperLib.NumberTheory.Prime.prattCertificate_257_valid`,
     `PaperLib.NumberTheory.Prime.prattCertificate_composite_nine_invalid`,
     `PaperLib.NumberTheory.Prime.prattCertificate_duplicate_factor_invalid`: kernel-verified
     positive certificates and negative witnesses.

## References

* D. H. Lehmer, *On Lucas's Test for the Primality of Mersenne's Numbers*,
  J. London Math. Soc. (1935), `doi:10.1112/jlms/s1-10.2.162`.
* M. I. Rosen, *A Proof of the Lucas-Lehmer Test*,
  Amer. Math. Monthly (1988), `doi:10.1080/00029890.1988.11972101`.
* J. W. Bruce, *A Really Trivial Proof of the Lucas-Lehmer Test*,
  Amer. Math. Monthly (1993), `doi:10.1080/00029890.1993.11990414`.
* V. R. Pratt, *Every Prime Has a Succinct Certificate*,
  SIAM J. Comput. (1975), `doi:10.1137/0204018`.
* R. Crandall and C. Pomerance, *Prime Numbers*,
  Springer (2001), `doi:10.1007/978-1-4684-9316-0`.
* P. Ribenboim, *The New Book of Prime Number Records*,
  Springer (1996), `doi:10.1007/978-1-4612-0759-7`.

## Tags

primality test, Lucas-Lehmer, Pepin, Pocklington, Pratt certificate, prime certificate
-/

public section

namespace PaperLib.NumberTheory.Prime

/-! ### 1. Lucas–Lehmer Test for Mersenne Primes -/

section LucasLehmer

/-- The Lucas–Lehmer integer sequence defined by $s_0 = 4$ and $s_{k+1} = s_k^2 - 2$,
reusing Mathlib's canonical `LucasLehmer.s`. -/
abbrev lucasLehmerSeq : ℕ → ℤ := LucasLehmer.s

/-- Base value $s_0 = 4$ of the Lucas–Lehmer sequence. -/
theorem lucasLehmerSeq_zero : lucasLehmerSeq 0 = 4 := rfl

/-- Recurrence step $s_{k+1} = s_k^2 - 2$ of the Lucas–Lehmer sequence. -/
theorem lucasLehmerSeq_succ (k : ℕ) :
    lucasLehmerSeq (k + 1) = lucasLehmerSeq k ^ 2 - 2 := rfl

/-- The sequence `lucasLehmerSeq` agrees everywhere with Mathlib's `LucasLehmer.s`. -/
theorem lucasLehmerSeq_eq_mathlib (k : ℕ) : lucasLehmerSeq k = LucasLehmer.s k := rfl

/-- **Lucas–Lehmer primality criterion**: for $p > 2$, the Mersenne number $M_p = 2^p - 1$
is prime if and only if `LucasLehmer.LucasLehmerTest p` holds. -/
theorem lucasLehmer_mersennePrime_iff {p : ℕ} (hp : 2 < p) :
    (mersenne p).Prime ↔ LucasLehmer.LucasLehmerTest p :=
  ⟨lucas_lehmer_necessity p hp, lucas_lehmer_sufficiency p (Nat.lt_trans one_lt_two hp)⟩

/-- **Lucas–Lehmer criterion for odd primes**: for any odd prime $p$, $M_p = 2^p - 1$ is prime
if and only if `LucasLehmer.LucasLehmerTest p` holds. -/
theorem lucasLehmer_oddPrime_mersennePrime_iff {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    (mersenne p).Prime ↔ LucasLehmer.LucasLehmerTest p :=
  lucasLehmer_mersennePrime_iff (lt_of_le_of_ne hp.two_le hodd.symm)

/-- $M_3 = 7$ is prime, certified via the Lucas–Lehmer test. -/
theorem mersenne_three_prime : (mersenne 3).Prime :=
  (lucasLehmer_mersennePrime_iff (by decide : 2 < 3)).mpr (by norm_num)

/-- $M_5 = 31$ is prime, certified via the Lucas–Lehmer test. -/
theorem mersenne_five_prime : (mersenne 5).Prime :=
  (lucasLehmer_mersennePrime_iff (by decide : 2 < 5)).mpr (by norm_num)

/-- $M_7 = 127$ is prime, certified via the Lucas–Lehmer test. -/
theorem mersenne_seven_prime : (mersenne 7).Prime :=
  (lucasLehmer_mersennePrime_iff (by decide : 2 < 7)).mpr (by norm_num)

/-- $M_{11} = 2047 = 23 \cdot 89$ is composite, certified via failure of the Lucas–Lehmer test. -/
theorem mersenne_eleven_not_prime : ¬ (mersenne 11).Prime := by
  intro hprime
  have htest : LucasLehmer.LucasLehmerTest 11 :=
    (lucasLehmer_mersennePrime_iff (by decide : 2 < 11)).mp hprime
  have hfalse : ¬ LucasLehmer.LucasLehmerTest 11 := by norm_num
  exact hfalse htest

/-- Sharpness of $2 < p$ in `lucasLehmer_mersennePrime_iff`: $M_2 = 3$ is prime while
`LucasLehmer.LucasLehmerTest 2` fails because $s_0 = 4 \equiv 1 \pmod{3}$. -/
theorem mersenne_two_prime_not_lucasLehmerTest :
    (mersenne 2).Prime ∧ ¬ LucasLehmer.LucasLehmerTest 2 := by
  refine ⟨by norm_num [mersenne], by norm_num⟩

end LucasLehmer

/-! ### 2. Pépin's Primality Test for Fermat Numbers -/

section Pepin

private lemma fermatNumber_mod_four {n : ℕ} (hn : 1 ≤ n) :
    Nat.fermatNumber n % 4 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.fermatNumber, pow_succ', mul_comm 2, pow_mul]
  have hdvd : 2 ^ 2 ∣ 2 ^ (2 * 2 ^ k) := Nat.pow_dvd_pow 2 (by
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega)
  have heq : (2 ^ 2 ^ k) ^ 2 = 2 ^ (2 * 2 ^ k) := by
    rw [← pow_mul, mul_comm]
  rw [← heq] at hdvd
  obtain ⟨r, hr⟩ := hdvd
  rw [hr]
  omega

private lemma pow_two_two_mul_mod_three : ∀ m : ℕ, 2 ^ (2 * m) % 3 = 1
  | 0 => by decide
  | m + 1 => by
    rw [mul_add, mul_one, pow_add, Nat.mul_mod, pow_two_two_mul_mod_three m]
    decide

private lemma fermatNumber_mod_three {n : ℕ} (hn : 1 ≤ n) :
    Nat.fermatNumber n % 3 = 2 := by
  have heven : Even (2 ^ n) := even_two.pow_of_ne_zero (by omega)
  obtain ⟨m, hm⟩ := heven
  have hpow : 2 ^ (2 ^ n) % 3 = 1 := by
    rw [hm, ← two_mul]
    exact pow_two_two_mul_mod_three m
  rw [Nat.fermatNumber]
  omega

private lemma three_pow_sub_one_div_two_eq_neg_one_of_fermatPrime {n : ℕ} (hn : 1 ≤ n)
    (hp : (Nat.fermatNumber n).Prime) :
    (3 : ZMod (Nat.fermatNumber n)) ^ ((Nat.fermatNumber n - 1) / 2) = -1 := by
  have hF_fact : Fact (Nat.fermatNumber n).Prime := ⟨hp⟩
  have hF_mod4 : Nat.fermatNumber n % 4 = 1 := fermatNumber_mod_four hn
  have hF_mod3 : Nat.fermatNumber n % 3 = 2 := fermatNumber_mod_three hn
  have h3_prime : Nat.Prime 3 := by decide
  have h3_fact : Fact (Nat.Prime 3) := ⟨h3_prime⟩
  have hqr : legendreSym (Nat.fermatNumber n) 3 = legendreSym 3 (Nat.fermatNumber n) :=
    (legendreSym.quadratic_reciprocity_one_mod_four hF_mod4 (by decide : (3 : ℕ) ≠ 2)).symm
  have hleg3_two : legendreSym 3 2 = -1 := by
    rw [legendreSym.at_two (by decide : (3 : ℕ) ≠ 2)]
    decide
  have hleg3 : legendreSym 3 (Nat.fermatNumber n) = -1 := by
    rw [legendreSym.mod]
    have hcast : ((Nat.fermatNumber n : ℤ) % (3 : ℕ)) = 2 := by
      rw [← Int.natCast_mod, hF_mod3]
      rfl
    rw [hcast]
    exact hleg3_two
  have hlegF : legendreSym (Nat.fermatNumber n) 3 = -1 := hqr.trans hleg3
  have heuler : (legendreSym (Nat.fermatNumber n) 3 : ZMod (Nat.fermatNumber n)) =
      (3 : ZMod (Nat.fermatNumber n)) ^ (Nat.fermatNumber n / 2) := by
    simpa using legendreSym.eq_pow (Nat.fermatNumber n) 3
  have hdiv : Nat.fermatNumber n / 2 = (Nat.fermatNumber n - 1) / 2 := by
    have hodd : Nat.fermatNumber n % 2 = 1 := Nat.odd_iff.mp (Nat.odd_fermatNumber n)
    omega
  rw [← hdiv, ← heuler, hlegF]
  push_cast
  rfl

/-- **Pépin's primality test**: for $n \ge 1$, the Fermat number $F_n = 2^{2^n} + 1$ is prime
if and only if $3^{(F_n - 1)/2} \equiv -1 \pmod{F_n}$. -/
theorem pepin_fermatPrime_iff {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fermatNumber n).Prime ↔
      (3 : ZMod (Nat.fermatNumber n)) ^ ((Nat.fermatNumber n - 1) / 2) = -1 :=
  ⟨three_pow_sub_one_div_two_eq_neg_one_of_fermatPrime hn, Nat.pepin_primality' n⟩

/-- Sharpness of $1 \le n$ in `pepin_fermatPrime_iff`: $F_0 = 3$ is prime while
$3^{(F_0 - 1)/2} = 3^1 \equiv 0 \ne -1 \pmod{3}$. -/
theorem pepin_fermatNumber_zero_not_cong :
    (3 : ZMod (Nat.fermatNumber 0)) ^ ((Nat.fermatNumber 0 - 1) / 2) ≠ -1 := by
  decide

/-- $F_1 = 5$ is prime, certified via Pépin's test. -/
theorem fermatNumber_one_prime : (Nat.fermatNumber 1).Prime :=
  (pepin_fermatPrime_iff (by decide : 1 ≤ 1)).mpr (by decide)

/-- $F_2 = 17$ is prime, certified via Pépin's test. -/
theorem fermatNumber_two_prime : (Nat.fermatNumber 2).Prime :=
  (pepin_fermatPrime_iff (by decide : 1 ≤ 2)).mpr (by decide)

/-- $F_3 = 257$ is prime, certified via Pépin's test. -/
theorem fermatNumber_three_prime : (Nat.fermatNumber 3).Prime :=
  (pepin_fermatPrime_iff (by decide : 1 ≤ 3)).mpr (by decide)

end Pepin

/-! ### 3. Pocklington's Partial-Factorization Criterion -/

section Pocklington

/-- **Pocklington's partial-factorization theorem** (sharp $(F + 1)^2$ form):
re-export of `Nat.prime_of_pocklington`. -/
theorem pocklington_partialFactor_prime_succ_sq {n F : ℕ} (hn : 1 < n) (hdvd : F ∣ n - 1)
    (hlt : n < (F + 1) ^ 2)
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ZMod n, a ^ (n - 1) = 1 ∧ IsUnit (a ^ ((n - 1) / q) - 1)) :
    n.Prime :=
  Nat.prime_of_pocklington hn hdvd hlt hwit

/-- **Pocklington's partial-factorization theorem** ($n < F^2$ form): if $1 < n$,
$F \mid n - 1$, $n < F^2$, and each prime $q \mid F$ admits a Pocklington witness mod $n$, then
$n$ is prime. -/
theorem pocklington_partialFactor_prime_sq {n F : ℕ} (hn : 1 < n) (hdvd : F ∣ n - 1)
    (hsq : n < F ^ 2)
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ZMod n, a ^ (n - 1) = 1 ∧ IsUnit (a ^ ((n - 1) / q) - 1)) :
    n.Prime :=
  Nat.prime_of_pocklington hn hdvd (lt_of_lt_of_le hsq (Nat.pow_le_pow_left (Nat.le_succ F) 2))
    hwit

/-- **Pocklington's partial-factorization theorem** (real square-root form): if $1 < n$,
$F \mid n - 1$, $\sqrt{n} < F$, and each prime $q \mid F$ admits a Pocklington witness mod $n$,
then $n$ is prime. -/
theorem pocklington_partialFactor_prime {n F : ℕ} (hn : 1 < n) (hdvd : F ∣ n - 1)
    (hsqrt : Real.sqrt (n : ℝ) < (F : ℝ))
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ZMod n, a ^ (n - 1) = 1 ∧ IsUnit (a ^ ((n - 1) / q) - 1)) :
    n.Prime := by
  have hF_pos_real : (0 : ℝ) < (F : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt
  have hlt_real : (n : ℝ) < ((F : ℝ)) ^ 2 := (Real.sqrt_lt' hF_pos_real).mp hsqrt
  have hsq : n < F ^ 2 := by exact_mod_cast hlt_real
  exact pocklington_partialFactor_prime_sq hn hdvd hsq hwit

/-- Sharpness witness for Pocklington's criterion: at $n = 15$ and $F = 2$, every Pocklington
condition holds except $\sqrt{15} < 2$ (and $15 < (2 + 1)^2$), and $15$ is composite. -/
theorem pocklington_sqrt_sharp_fifteen :
    1 < (15 : ℕ) ∧ 2 ∣ 15 - 1 ∧
      (∀ q : ℕ, q.Prime → q ∣ 2 →
        ∃ a : ZMod 15, a ^ (15 - 1) = 1 ∧ IsUnit (a ^ ((15 - 1) / q) - 1)) ∧
      ¬ (Real.sqrt (15 : ℝ) < (2 : ℝ)) ∧ ¬ (15 : ℕ).Prime := by
  obtain ⟨h1, h2, h3, _, hnp⟩ := Nat.not_prime_15_pocklington_sharp
  refine ⟨h1, h2, h3, ?_, hnp⟩
  intro hsqrt
  have hlt_real : (15 : ℝ) < (2 : ℝ) ^ 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mp hsqrt
  norm_num at hlt_real

end Pocklington

/-! ### 4. Pratt Primality Certificate Trees and Succinctness -/

section Pratt

/-- Recursive **Pratt primality certificate** tree with base case `p = 2` (`primeTwo`) and
recursive Lucas certificates `oddPrime p a factors` whose factor entries `(q, e, sub)`
certify each prime divisor `q` of `p - 1` appearing with multiplicity `e ≥ 1`. -/
inductive PrattCertificate : Type where
  | primeTwo : PrattCertificate
  | oddPrime (p a : ℕ) (factors : List (ℕ × ℕ × PrattCertificate)) : PrattCertificate
  deriving Repr

/-- The candidate integer certified by a `PrattCertificate`. -/
@[expose] def PrattCertificate.target : PrattCertificate → ℕ
  | .primeTwo => 2
  | .oddPrime p _ _ => p

@[simp, grind =]
theorem PrattCertificate.target_primeTwo : PrattCertificate.primeTwo.target = 2 := rfl

@[simp, grind =]
theorem PrattCertificate.target_oddPrime (p a : ℕ)
    (factors : List (ℕ × ℕ × PrattCertificate)) :
    (PrattCertificate.oddPrime p a factors).target = p := rfl

mutual
  /-- Total number of tree nodes in a `PrattCertificate`. -/
  @[expose] def PrattCertificate.nodeCount : PrattCertificate → ℕ
    | .primeTwo => 1
    | .oddPrime _ _ factors => 1 + PrattCertificate.nodeCountList factors

  /-- Sum of node counts over a factor list of a `PrattCertificate`. -/
  @[expose] def PrattCertificate.nodeCountList : List (ℕ × ℕ × PrattCertificate) → ℕ
    | [] => 0
    | (_, _, sub) :: rest => sub.nodeCount + PrattCertificate.nodeCountList rest
end

private lemma nodeCountList_eq_map_sum :
    ∀ factors : List (ℕ × ℕ × PrattCertificate),
      PrattCertificate.nodeCountList factors =
        (factors.map fun (_, _, sub) ↦ sub.nodeCount).sum
  | [] => rfl
  | (_, _, sub) :: rest => by
    simp only [PrattCertificate.nodeCountList, List.map_cons, List.sum_cons,
      nodeCountList_eq_map_sum rest]

@[simp, grind =]
theorem PrattCertificate.nodeCount_primeTwo : PrattCertificate.primeTwo.nodeCount = 1 := rfl

@[simp, grind =]
theorem PrattCertificate.nodeCount_oddPrime (p a : ℕ)
    (factors : List (ℕ × ℕ × PrattCertificate)) :
    (PrattCertificate.oddPrime p a factors).nodeCount =
      1 + (factors.map fun (_, _, sub) ↦ sub.nodeCount).sum := by
  simp only [PrattCertificate.nodeCount, nodeCountList_eq_map_sum]

/-- Every `PrattCertificate` has strictly positive node count (`1 ≤ c.nodeCount`). -/
theorem PrattCertificate.nodeCount_pos (c : PrattCertificate) : 0 < c.nodeCount := by
  cases c with
  | primeTwo => simp
  | oddPrime p a factors => simp

mutual
  /-- Executable boolean verifier for a `PrattCertificate`. -/
  @[expose] def PrattCertificate.verify : PrattCertificate → Bool
    | .primeTwo => true
    | .oddPrime p a factors =>
      decide (2 < p) &&
        decide (Nat.powMod a (p - 1) p = 1) &&
        decide (p - 1 = (factors.map fun (q, e, _) ↦ q ^ e).prod) &&
        decide ((factors.map (·.1)).Nodup) &&
        PrattCertificate.verifyFactors p a factors

  /-- Recursive boolean verification of factor entries `(q, e, sub)` for `(p, a)`. -/
  @[expose] def PrattCertificate.verifyFactors (p a : ℕ) :
      List (ℕ × ℕ × PrattCertificate) → Bool
    | [] => true
    | (q, e, sub) :: rest =>
      decide (1 ≤ e) && decide (sub.target = q) && sub.verify &&
        decide (Nat.powMod a ((p - 1) / q) p ≠ 1) &&
        PrattCertificate.verifyFactors p a rest
end

private lemma verifyFactors_eq_and (p a : ℕ) :
    ∀ factors : List (ℕ × ℕ × PrattCertificate),
      PrattCertificate.verifyFactors p a factors =
        (factors.map fun (q, e, sub) ↦
          decide (1 ≤ e) && decide (sub.target = q) && sub.verify &&
            decide (Nat.powMod a ((p - 1) / q) p ≠ 1)).and
  | [] => rfl
  | (q, e, sub) :: rest => by
    simp only [PrattCertificate.verifyFactors, List.map_cons, List.and_cons,
      verifyFactors_eq_and p a rest]

@[simp, grind =]
theorem PrattCertificate.verify_primeTwo : PrattCertificate.primeTwo.verify = true := rfl

@[simp, grind =]
theorem PrattCertificate.verify_oddPrime (p a : ℕ)
    (factors : List (ℕ × ℕ × PrattCertificate)) :
    (PrattCertificate.oddPrime p a factors).verify =
      (decide (2 < p) &&
        decide (Nat.powMod a (p - 1) p = 1) &&
        decide (p - 1 = (factors.map fun (q, e, _) ↦ q ^ e).prod) &&
        decide ((factors.map (·.1)).Nodup) &&
        (factors.map fun (q, e, sub) ↦
          decide (1 ≤ e) && decide (sub.target = q) && sub.verify &&
            decide (Nat.powMod a ((p - 1) / q) p ≠ 1)).and) := by
  simp only [PrattCertificate.verify, verifyFactors_eq_and]

private lemma list_and_eq_true_iff (bs : List Bool) : bs.and = true ↔ ∀ b ∈ bs, b = true := by
  induction bs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.and_cons, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

/-- Characterization of acceptance for an odd-prime Pratt certificate. -/
theorem PrattCertificate.verify_oddPrime_eq_true_iff (p a : ℕ)
    (factors : List (ℕ × ℕ × PrattCertificate)) :
    (PrattCertificate.oddPrime p a factors).verify = true ↔
      2 < p ∧
        Nat.powMod a (p - 1) p = 1 ∧
        p - 1 = (factors.map fun (q, e, _) ↦ q ^ e).prod ∧
        (factors.map (·.1)).Nodup ∧
        ∀ entry ∈ factors,
          1 ≤ entry.2.1 ∧ entry.2.2.target = entry.1 ∧ entry.2.2.verify = true ∧
            Nat.powMod a ((p - 1) / entry.1) p ≠ 1 := by
  rw [PrattCertificate.verify_oddPrime]
  simp only [Bool.and_eq_true, decide_eq_true_eq, list_and_eq_true_iff, and_assoc]
  constructor
  · rintro ⟨hp, hpow, hprod, hnodup, hall⟩
    refine ⟨hp, hpow, hprod, hnodup, fun ⟨q, e, sub⟩ hmem ↦ ?_⟩
    have h := hall (decide (1 ≤ e) && decide (sub.target = q) && sub.verify &&
      decide (Nat.powMod a ((p - 1) / q) p ≠ 1))
      (List.mem_map.mpr ⟨(q, e, sub), hmem, rfl⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · rintro ⟨hp, hpow, hprod, hnodup, hall⟩
    refine ⟨hp, hpow, hprod, hnodup, ?_⟩
    rintro b hb
    obtain ⟨⟨q, e, sub⟩, hmem, rfl⟩ := List.mem_map.mp hb
    have h := hall (q, e, sub) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩

private lemma powMod_eq_one_iff_zmod {p a e : ℕ} (hp : 1 < p) :
    Nat.powMod a e p = 1 ↔ (a : ZMod p) ^ e = 1 := by
  have : NeZero p := ⟨by omega⟩
  rw [Nat.powMod_def, ← Nat.cast_pow (α := ZMod p)]
  have h1 : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := Nat.cast_one.symm
  rw [h1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

private lemma prime_dvd_factors_pow_prod {q : ℕ} (hq : q.Prime) :
    ∀ factors : List (ℕ × ℕ × PrattCertificate),
      (∀ entry ∈ factors, entry.1.Prime) →
      q ∣ (factors.map fun (r, e, _) ↦ r ^ e).prod →
      ∃ entry ∈ factors, q = entry.1
  | [], _, hdvd => by
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | (r, e, sub) :: rest, hprimes, hdvd => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hr | hrest
    · have hr_prime : r.Prime := hprimes (r, e, sub) List.mem_cons_self
      have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hr_prime).mp (hq.dvd_of_dvd_pow hr)
      exact ⟨(r, e, sub), List.mem_cons_self, hqr⟩
    · obtain ⟨entry, hmem, heq⟩ := prime_dvd_factors_pow_prod hq rest
        (fun x hx ↦ hprimes x (List.mem_cons_of_mem _ hx)) hrest
      exact ⟨entry, List.mem_cons_of_mem _ hmem, heq⟩

private theorem prattCertificate_sound_by_nodeCount :
    ∀ n : ℕ, ∀ c : PrattCertificate, c.nodeCount ≤ n → c.verify = true → c.target.Prime
  | 0, c, hle, _ => absurd (PrattCertificate.nodeCount_pos c) (by omega)
  | _ + 1, .primeTwo, _, _ => Nat.prime_two
  | n + 1, .oddPrime p a factors, hle, h => by
    rw [PrattCertificate.verify_oddPrime_eq_true_iff] at h
    rcases h with ⟨hp, hpow, hprod, _, hall⟩
    have hp1 : 1 < p := Nat.lt_trans one_lt_two hp
    have hpow_zmod : (a : ZMod p) ^ (p - 1) = 1 := (powMod_eq_one_iff_zmod hp1).mp hpow
    have hsum_le : (factors.map fun (_, _, sub) ↦ sub.nodeCount).sum ≤ n := by
      rw [PrattCertificate.nodeCount_oddPrime] at hle
      simpa only [Nat.add_comm 1, Nat.add_le_add_iff_right] using hle
    have hmem_le : ∀ entry ∈ factors, entry.2.2.nodeCount ≤ n := fun entry hmem ↦ by
      have hsub_le_sum : entry.2.2.nodeCount ≤
          (factors.map fun (_, _, sub) ↦ sub.nodeCount).sum := by
        rcases entry with ⟨q, e, sub⟩
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨(q, e, sub), hmem, rfl⟩)
      exact hsub_le_sum.trans hsum_le
    refine lucas_primality p (a : ZMod p) hpow_zmod fun q hq hqd ↦ ?_
    have hprimes : ∀ entry ∈ factors, entry.1.Prime := fun entry hmem ↦ by
      have hsub := hall entry hmem
      have hsub_prime : entry.2.2.target.Prime :=
        prattCertificate_sound_by_nodeCount n entry.2.2 (hmem_le entry hmem) hsub.2.2.1
      rwa [hsub.2.1] at hsub_prime
    have hqd_prod : q ∣ (factors.map fun (r, e, _) ↦ r ^ e).prod := hprod ▸ hqd
    obtain ⟨entry, hmem, rfl⟩ := prime_dvd_factors_pow_prod hq factors hprimes hqd_prod
    have hentry := hall entry hmem
    exact mt (powMod_eq_one_iff_zmod hp1).mpr hentry.2.2.2

/-- **Soundness of Pratt certificates**: every `PrattCertificate` accepted by `verify` certifies
a prime integer `c.target`. -/
theorem prattCertificate_sound {c : PrattCertificate} (h : c.verify = true) : c.target.Prime :=
  prattCertificate_sound_by_nodeCount c.nodeCount c le_rfl h

private lemma prod_list_prime_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ((n.primeFactorsList.dedup.map fun q ↦ q ^ n.factorization q).prod) = n := by
  have hnodup : n.primeFactorsList.dedup.Nodup := List.nodup_dedup _
  have htoFinset : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
    ext q
    simp [Nat.mem_primeFactors, hn]
  calc
    (n.primeFactorsList.dedup.map fun q ↦ q ^ n.factorization q).prod
      = ∏ q ∈ n.primeFactorsList.dedup.toFinset, q ^ n.factorization q :=
        (List.prod_toFinset (fun q ↦ q ^ n.factorization q) hnodup).symm
    _ = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by rw [htoFinset]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma prod_pow_factor_ge_base_prod {factors : List (ℕ × ℕ × PrattCertificate)}
    (hge : ∀ entry ∈ factors, 1 ≤ entry.2.1)
    (hpos : ∀ entry ∈ factors, 0 < entry.1) :
    (factors.map (·.1)).prod ≤ (factors.map fun (q, e, _) ↦ q ^ e).prod := by
  induction factors with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨q, e, sub⟩
    simp only [List.map_cons, List.prod_cons]
    have he1 : 1 ≤ e := hge (q, e, sub) List.mem_cons_self
    have hq_pos : 0 < q := hpos (q, e, sub) List.mem_cons_self
    have hpow : q ≤ q ^ e := by
      simpa using Nat.pow_le_pow_right hq_pos he1
    have htl := ih (fun x hx ↦ hge x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
    exact Nat.mul_le_mul hpow htl

private lemma two_pow_sum_nodeCount_le_prod_sq
    {factors : List (ℕ × ℕ × PrattCertificate)}
    (hbound : ∀ entry ∈ factors, 2 ^ (entry.2.2.nodeCount + 1) ≤ entry.2.2.target ^ 2)
    (htarget : ∀ entry ∈ factors, entry.2.2.target = entry.1) :
    2 ^ ((factors.map fun (_, _, sub) ↦ sub.nodeCount).sum + factors.length) ≤
      (factors.map (·.1)).prod ^ 2 := by
  induction factors with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨q, e, sub⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons]
    have hhd : 2 ^ (sub.nodeCount + 1) ≤ q ^ 2 := by
      have h1 := hbound (q, e, sub) List.mem_cons_self
      have h2 := htarget (q, e, sub) List.mem_cons_self
      simpa [h2] using h1
    have htl := ih (fun x hx ↦ hbound x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ htarget x (List.mem_cons_of_mem _ hx))
    have hexp : (sub.nodeCount + (tl.map fun (_, _, s) ↦ s.nodeCount).sum) + (tl.length + 1) =
        (sub.nodeCount + 1) +
          ((tl.map fun (_, _, s) ↦ s.nodeCount).sum + tl.length) := by omega
    rw [hexp, pow_add, mul_pow]
    exact Nat.mul_le_mul hhd htl

private lemma pratt_oddPrime_size_bound {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {factors : List (ℕ × ℕ × PrattCertificate)}
    (hprod : p - 1 = (factors.map fun (q, e, _) ↦ q ^ e).prod)
    (hge : ∀ entry ∈ factors, 1 ≤ entry.2.1)
    (htarget : ∀ entry ∈ factors, entry.2.2.target = entry.1)
    (hprime : ∀ entry ∈ factors, entry.1.Prime)
    (hbound : ∀ entry ∈ factors, 2 ^ (entry.2.2.nodeCount + 1) ≤ entry.2.2.target ^ 2) :
    2 ^ (1 + (factors.map fun (_, _, sub) ↦ sub.nodeCount).sum + 1) ≤ p ^ 2 := by
  have hsum := two_pow_sum_nodeCount_le_prod_sq hbound htarget
  have hpos : ∀ entry ∈ factors, 0 < entry.1 := fun entry hmem ↦ (hprime entry hmem).pos
  have hle_prod : (factors.map (·.1)).prod ≤ p - 1 := by
    rw [hprod]
    exact prod_pow_factor_ge_base_prod hge hpos
  have hp_sub : (p - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
  rcases Nat.lt_trichotomy factors.length 1 with hlt1 | heq1 | hgt1
  · have hnil : factors = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hnil] at hprod
    simp only [List.map_nil, List.prod_nil] at hprod
    omega
  · obtain ⟨entry, rfl⟩ := List.length_eq_one_iff.mp heq1
    rcases entry with ⟨q, e, sub⟩
    have hq_mem : (q, e, sub) ∈ [(q, e, sub)] := List.mem_cons_self
    have hq_prime : q.Prime := hprime _ hq_mem
    have h_sub_le : 2 ^ (sub.nodeCount + 1) ≤ q ^ 2 := by
      simpa [htarget _ hq_mem] using hbound _ hq_mem
    have heven : Even (p - 1) := by
      have hpodd : Odd p := hp.odd_of_ne_two (by omega)
      exact Nat.Odd.sub_odd hpodd odd_one
    have h2_dvd : 2 ∣ p - 1 := even_iff_two_dvd.mp heven
    rw [hprod] at h2_dvd
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h2_dvd
    have h2_dvd_q : 2 ∣ q := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp h2_dvd_q |>.symm
    subst hq2
    have hsub_le_4 : 2 ^ (sub.nodeCount + 1) ≤ 2 ^ 2 := h_sub_le
    have hsub_node_le : sub.nodeCount + 1 ≤ 2 :=
      (Nat.pow_le_pow_iff_right one_lt_two).mp hsub_le_4
    have _hsub_node : sub.nodeCount ≤ 1 := by omega
    have hpow_le : 2 ^ (1 + ([(2, e, sub)].map fun (_, _, s) ↦ s.nodeCount).sum + 1) ≤ 2 ^ 3 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hp_sq : 2 ^ 3 ≤ p ^ 2 := by
      have _h3 : 3 ≤ p := hp2
      nlinarith
    exact hpow_le.trans hp_sq
  · have _hk2 : 2 ≤ factors.length := hgt1
    have hexp_le : 1 + (factors.map fun (_, _, sub) ↦ sub.nodeCount).sum + 1 ≤
        (factors.map fun (_, _, sub) ↦ sub.nodeCount).sum + factors.length := by omega
    have hpow1 : 2 ^ (1 + (factors.map fun (_, _, sub) ↦ sub.nodeCount).sum + 1) ≤
        2 ^ ((factors.map fun (_, _, sub) ↦ sub.nodeCount).sum + factors.length) :=
      Nat.pow_le_pow_right two_pos hexp_le
    have hpow2 : (factors.map (·.1)).prod ^ 2 ≤ (p - 1) ^ 2 :=
      Nat.pow_le_pow_left hle_prod 2
    exact hpow1.trans (hsum.trans (hpow2.trans hp_sub))

private theorem prattCertificate_complete_succinct_aux :
    ∀ p : ℕ, p.Prime →
      ∃ c : PrattCertificate, c.target = p ∧ c.verify = true ∧ 2 ^ (c.nodeCount + 1) ≤ p ^ 2 := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp
    by_cases hp2 : p = 2
    · subst hp2
      refine ⟨.primeTwo, rfl, PrattCertificate.verify_primeTwo, ?_⟩
      decide
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      obtain ⟨a_zmod, ha_pow, ha_sub⟩ := reverse_lucas_primality p hp
      let a : ℕ := a_zmod.val
      have : NeZero p := ⟨hp.ne_zero⟩
      have ha_cast : (a : ZMod p) = a_zmod := ZMod.natCast_zmod_val a_zmod
      have hp1_gt1 : 1 < p := Nat.lt_trans one_lt_two hp_gt2
      have ha_powMod : Nat.powMod a (p - 1) p = 1 :=
        (powMod_eq_one_iff_zmod hp1_gt1).mpr (by simpa [ha_cast] using ha_pow)
      have hp1_ne : p - 1 ≠ 0 := by omega
      let qs : List ℕ := (p - 1).primeFactorsList.dedup
      have hqs_mem : ∀ q ∈ qs, q.Prime ∧ q ∣ p - 1 ∧ q < p := by
        intro q hq
        have hq' : q ∈ (p - 1).primeFactorsList := List.mem_dedup.mp hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq'
        have hqd : q ∣ p - 1 := Nat.dvd_of_mem_primeFactorsList hq'
        have hqlt : q < p := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hp1_ne) hqd)
          (Nat.sub_lt hp.pos one_pos)
        exact ⟨hqp, hqd, hqlt⟩
      let buildSub : (q : ℕ) → q ∈ qs → PrattCertificate := fun q hq ↦
        Classical.choose (ih q (hqs_mem q hq).2.2 (hqs_mem q hq).1)
      let buildEntry : (q : ℕ) → q ∈ qs → (ℕ × ℕ × PrattCertificate) := fun q hq ↦
        (q, (p - 1).factorization q, buildSub q hq)
      let factors : List (ℕ × ℕ × PrattCertificate) := qs.attach.map fun ⟨q, hq⟩ ↦
        buildEntry q hq
      let c : PrattCertificate := .oddPrime p a factors
      have hmap_fst : factors.map (·.1) = qs := by
        simp only [factors, buildEntry, List.map_map, Function.comp_def]
        exact List.attach_map_val (l := qs) (f := fun x ↦ x) |>.trans (List.map_id qs)
      have hmap_pow : (factors.map fun (q, e, _) ↦ q ^ e).prod =
          (qs.map fun q ↦ q ^ (p - 1).factorization q).prod := by
        simp only [factors, buildEntry, List.map_map, Function.comp_def]
        congr 1
        exact List.attach_map_val (l := qs) (f := fun q ↦ q ^ (p - 1).factorization q)
      have hprod : p - 1 = (factors.map fun (q, e, _) ↦ q ^ e).prod := by
        rw [hmap_pow]
        exact (prod_list_prime_pow_factorization hp1_ne).symm
      have hnodup : (factors.map (·.1)).Nodup := by
        rw [hmap_fst]
        exact List.nodup_dedup _
      have hall_spec : ∀ entry ∈ factors,
          entry.1.Prime ∧
          entry.1 ∣ p - 1 ∧
          1 ≤ entry.2.1 ∧
          entry.2.2.target = entry.1 ∧
          entry.2.2.verify = true ∧
          2 ^ (entry.2.2.nodeCount + 1) ≤ entry.2.2.target ^ 2 ∧
          Nat.powMod a ((p - 1) / entry.1) p ≠ 1 := by
        intro entry hmem
        simp only [factors, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
        rcases hmem with ⟨q, hq, rfl⟩
        have hq_spec := hqs_mem q hq
        have hih := Classical.choose_spec (ih q hq_spec.2.2 hq_spec.1)
        have he_pos : 1 ≤ (p - 1).factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq_spec.1 hp1_ne hq_spec.2.1
        have hpow_ne : Nat.powMod a ((p - 1) / q) p ≠ 1 := by
          intro hpow1
          have hz1 : a_zmod ^ ((p - 1) / q) = 1 := by
            have := (powMod_eq_one_iff_zmod hp1_gt1).mp hpow1
            simpa [ha_cast] using this
          exact ha_sub q hq_spec.1 hq_spec.2.1 hz1
        refine ⟨hq_spec.1, hq_spec.2.1, he_pos, hih.1, hih.2.1, ?_, hpow_ne⟩
        simpa [buildEntry, buildSub, hih.1] using hih.2.2
      refine ⟨c, rfl, ?_, ?_⟩
      · rw [PrattCertificate.verify_oddPrime_eq_true_iff]
        refine ⟨hp_gt2, ha_powMod, hprod, hnodup, fun entry hmem ↦ ?_⟩
        have hs := hall_spec entry hmem
        exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.2⟩
      · change 2 ^ ((PrattCertificate.oddPrime p a factors).nodeCount + 1) ≤ p ^ 2
        rw [PrattCertificate.nodeCount_oddPrime]
        exact pratt_oddPrime_size_bound hp hp_gt2 hprod
          (fun e hm ↦ (hall_spec e hm).2.2.1)
          (fun e hm ↦ (hall_spec e hm).2.2.2.1)
          (fun e hm ↦ (hall_spec e hm).1)
          (fun e hm ↦ (hall_spec e hm).2.2.2.2.2.1)

/-- **Completeness and succinctness of Pratt certificates**: every prime $p$ admits a valid
`PrattCertificate` with $c.\mathrm{target} = p$, $c.\mathrm{verify} = \mathrm{true}$, and
$2^{c.\mathrm{nodeCount} + 1} \le p^2$. -/
theorem prattCertificate_complete_succinct {p : ℕ} (hp : p.Prime) :
    ∃ c : PrattCertificate, c.target = p ∧ c.verify = true ∧ 2 ^ (c.nodeCount + 1) ≤ p ^ 2 :=
  prattCertificate_complete_succinct_aux p hp

/-- **Real logarithmic node-count bound**: every prime $p$ has a verified `PrattCertificate`
with `c.nodeCount ≤ (2 / Real.log 2) * Real.log p - 1`. -/
theorem prattCertificate_log_bound {p : ℕ} (hp : p.Prime) :
    ∃ c : PrattCertificate, c.target = p ∧ c.verify = true ∧
      (c.nodeCount : ℝ) ≤ (2 / Real.log 2) * Real.log p - 1 := by
  obtain ⟨c, htarget, hverify, hpow⟩ := prattCertificate_complete_succinct hp
  refine ⟨c, htarget, hverify, ?_⟩
  have _hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow_real : ((2 : ℝ) ^ (c.nodeCount + 1)) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hpow
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog_le : Real.log ((2 : ℝ) ^ (c.nodeCount + 1)) ≤ Real.log ((p : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) hpow_real
  rw [Real.log_pow, Real.log_pow] at hlog_le
  push_cast at hlog_le
  have hdiv : ((c.nodeCount : ℝ) + 1) ≤ (2 * Real.log (p : ℝ)) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (by linarith)
  linarith [show (2 * Real.log (p : ℝ)) / Real.log 2 = (2 / Real.log 2) * Real.log (p : ℝ) by
    ring]

/-- **Natural logarithmic node-count bound**: every prime $p$ has a verified `PrattCertificate`
with `c.nodeCount ≤ 2 * Nat.log 2 p`. -/
theorem prattCertificate_natLog_bound {p : ℕ} (hp : p.Prime) :
    ∃ c : PrattCertificate, c.target = p ∧ c.verify = true ∧ c.nodeCount ≤ 2 * Nat.log 2 p := by
  obtain ⟨c, htarget, hverify, hpow⟩ := prattCertificate_complete_succinct hp
  refine ⟨c, htarget, hverify, ?_⟩
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  have hle_log : c.nodeCount + 1 ≤ Nat.log 2 (p ^ 2) :=
    Nat.le_log_of_pow_le one_lt_two hpow
  have hlog_lt : Nat.log 2 (p ^ 2) < 2 * Nat.log 2 p + 2 := by
    refine Nat.log_lt_of_lt_pow hp2_ne ?_
    have hlt_p : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self one_lt_two p
    calc
      p ^ 2 < (2 ^ (Nat.log 2 p + 1)) ^ 2 := Nat.pow_lt_pow_left hlt_p (by decide)
      _ = 2 ^ (2 * Nat.log 2 p + 2) := by rw [← pow_mul]; ring_nf
  omega

/-- Positive kernel-verified Pratt certificate for the Mersenne prime $127 = 2^7 - 1$:
$126 = 2 \cdot 3^2 \cdot 7$ with base $a = 3$, using recursive certificates for $3$ and $7$. -/
theorem prattCertificate_127_valid :
    let cert2 : PrattCertificate := .primeTwo
    let cert3 : PrattCertificate := .oddPrime 3 2 [(2, 1, cert2)]
    let cert7 : PrattCertificate := .oddPrime 7 3 [(2, 1, cert2), (3, 1, cert3)]
    let cert127 : PrattCertificate := .oddPrime 127 3 [(2, 1, cert2), (3, 2, cert3), (7, 1, cert7)]
    cert127.target = 127 ∧ cert127.verify = true ∧ (127 : ℕ).Prime := by
  intro cert2 cert3 cert7 cert127
  have hver : cert127.verify = true := by
    rw [PrattCertificate.verify_oddPrime]
    decide
  exact ⟨rfl, hver, prattCertificate_sound hver⟩

/-- Positive kernel-verified Pratt certificate for the Fermat prime $257 = 2^8 + 1$:
$256 = 2^8$ with base $a = 3$. -/
theorem prattCertificate_257_valid :
    let cert257 : PrattCertificate := .oddPrime 257 3 [(2, 8, .primeTwo)]
    cert257.target = 257 ∧ cert257.verify = true ∧ (257 : ℕ).Prime := by
  intro cert257
  have hver : cert257.verify = true := by
    rw [PrattCertificate.verify_oddPrime]
    decide
  exact ⟨rfl, hver, prattCertificate_sound hver⟩

/-- Negative witness: the composite number $9$ cannot be certified even with valid prime-power
factorization $8 = 2^3$ and base $a = 2$, since $2^8 \equiv 4 \ne 1 \pmod{9}$. -/
theorem prattCertificate_composite_nine_invalid :
    (PrattCertificate.oddPrime 9 2 [(2, 3, .primeTwo)]).verify = false := by
  rw [PrattCertificate.verify_oddPrime]
  decide

/-- Negative witness: duplicate prime factor entries in `factors` (e.g. `[(2, 1, .primeTwo),
(2, 1, .primeTwo)]` for $5$) are rejected by the `Nodup` check of `PrattCertificate.verify`. -/
theorem prattCertificate_duplicate_factor_invalid :
    (PrattCertificate.oddPrime 5 2 [(2, 1, .primeTwo), (2, 1, .primeTwo)]).verify = false := by
  rw [PrattCertificate.verify_oddPrime]
  decide

end Pratt

end PaperLib.NumberTheory.Prime
