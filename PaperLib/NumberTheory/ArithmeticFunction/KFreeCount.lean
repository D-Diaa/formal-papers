/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# $k$-Free Integers and the Linfoot–Evelyn / Montgomery–Vaughan Asymptotic

This module develops, unconditionally under standard Lean axioms, the arithmetic, combinatorial,
and analytic theory of $k$-free natural numbers (`PaperLib.Nat.KFree`), $k$-free integers
(`PaperLib.Int.KFree`), their counting function `PaperLib.Nat.countKFree`, and the classical
asymptotic distribution
\[
  Q_k(x) = \sum_{\substack{1 \le n \le x \\ n\ k\text{-free}}} 1
  = \frac{x}{\zeta(k)} + O\!\left(x^{1/k}\right)
  \qquad (k \ge 2).
\]

## Main definitions

- `PaperLib.Nat.KFree`: predicate asserting that `n : ℕ` is nonzero and not divisible by `p ^ k`
  for any prime `p`, equipped with a computable `DecidablePred` instance
  `PaperLib.Nat.instDecidablePredKFree`.
- `PaperLib.Int.KFree`: signed-integer $k$-free predicate defined by `PaperLib.Nat.KFree k
  n.natAbs`, with computable `DecidablePred` instance `PaperLib.Int.instDecidablePredKFree`.
- `PaperLib.Nat.countKFree`: the $k$-free counting function $Q_k(x)$ over `1..⌊x⌋₊`.

## Main results

- `PaperLib.Nat.kFree_two_iff_squarefree`, `PaperLib.Int.kFree_two_iff_squarefree`: equivalence
  between `2`-freeness and Mathlib's `Squarefree`.
- `PaperLib.Nat.exists_pow_mul_kFree`, `PaperLib.Nat.sum_divisors_filter_pow_dvd_moebius`:
  canonical $m^k r$ factorization ($r$ $k$-free) and the Möbius indicator identity for $k \ge 1$.
- `PaperLib.Nat.intCast_countKFree_eq_sum_moebius`, `PaperLib.Nat.cast_countKFree_eq_sum_moebius`:
  exact hyperbolic Möbius inversion $Q_k(x) = \sum_{1 \le d \le \lfloor x^{1/k} \rfloor}
  \mu(d)\,\lfloor x / d^k \rfloor$ for $k \ge 1$ and $x \ge 0$.
- `PaperLib.ArithmeticFunction.hasSum_moebius_div_natCast_pow`,
  `PaperLib.ArithmeticFunction.tsum_moebius_div_natCast_pow`: absolute convergence of
  $\sum_{d=1}^\infty \mu(d) / d^k = 1 / \mathrm{Re}(\zeta(k))$ for $k \ge 2$.
- `PaperLib.Nat.abs_countKFree_sub_div_riemannZeta_le_three_mul`,
  `PaperLib.Nat.isBigO_countKFree_sub_div_riemannZeta`, `PaperLib.Nat.abs_countKFree_two_sub_le`,
  `PaperLib.Nat.isBigO_countKFree_two_sub`: explicit uniform error bound
  $|Q_k(x) - x / \mathrm{Re}(\zeta(k))| \le 3 x^{1/k}$ ($x \ge 1$, $k \ge 2$), big-$O$ form, and
  squarefree specialization $Q_2(x) = \frac{6}{\pi^2} x + O(\sqrt{x})$.
- `PaperLib.Int.card_filter_kFree_Icc_eq_two_mul_countKFree`,
  `PaperLib.Int.ncard_kFree_abs_le_eq_two_mul_countKFree`,
  `PaperLib.Int.abs_ncard_kFree_sub_div_riemannZeta_le`,
  `PaperLib.Int.isBigO_ncard_kFree_sub_div_riemannZeta`: signed-integer doubling identities and
  asymptotic counts.

## References

* L. Mirsky, *Note on an asymptotic formula connected with $r$-free integers*,
  Quart. J. Math. **os-18** (1947), no. 1, 178–182, DOI `10.1093/qmath/os-18.1.178`.
* E. Cohen and R. L. Robinson, *On the distribution of the $k$-free integers in residue classes*,
  Acta Arith. **8** (1963), no. 3, 283–293, DOI `10.4064/aa-8-3-283-293`.
* T. M. Apostol, *Introduction to Analytic Number Theory* (1976), Springer, Berlin–Heidelberg,
  DOI `10.1007/978-3-662-28579-4`.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (2006),
  Cambridge University Press, DOI `10.1017/cbo9780511618314`.
* M. J. Mossinghoff, T. Oliveira e Silva, and T. S. Trudgian,
  *The distribution of $k$-free numbers*, Math. Comp. **90** (2020), no. 328, 907–929,
  DOI `10.1090/mcom/3581`.

## Tags

k-free, squarefree, Möbius function, Dirichlet series, Riemann zeta function
-/

public section

namespace PaperLib

/-! ### Natural-Number $k$-Free Predicate and Möbius Indicator Identity -/

namespace Nat

section KFree

/-- A natural number `n` is `k`-free if `n ≠ 0` and no prime `k`-th power `p ^ k` divides `n`. -/
@[expose] def KFree (k n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n

/-- Definitional unfolding of `PaperLib.Nat.KFree`. -/
theorem kFree_def (k n : ℕ) :
    KFree k n = (n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) :=
  rfl

/-- Characterization of `PaperLib.Nat.KFree`. -/
@[grind =]
theorem kFree_iff {k n : ℕ} :
    KFree k n ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n :=
  Iff.rfl

/-- A `k`-free natural number is nonzero. -/
theorem KFree.ne_zero {k n : ℕ} (h : KFree k n) : n ≠ 0 := h.1

/-- A `k`-free natural number is positive. -/
theorem KFree.pos {k n : ℕ} (h : KFree k n) : 0 < n := Nat.pos_of_ne_zero h.1

/-- No prime `k`-th power divides a `k`-free natural number. -/
theorem KFree.not_prime_pow_dvd {k n p : ℕ} (h : KFree k n) (hp : p.Prime) :
    ¬ p ^ k ∣ n :=
  h.2 p hp

/-- `0` is not `k`-free for any `k : ℕ`. -/
theorem not_kFree_zero (k : ℕ) : ¬ KFree k 0 := fun h ↦ h.ne_zero rfl

/-- No natural number is `0`-free, because `2 ^ 0 = 1` divides every natural number. -/
theorem not_kFree_zero_left (n : ℕ) : ¬ KFree 0 n := fun h ↦
  h.not_prime_pow_dvd Nat.prime_two (by simp)

/-- Every `k`-free witness forces `1 ≤ k`. -/
theorem KFree.one_le_left {k n : ℕ} (h : KFree k n) : 1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact not_kFree_zero_left n h

/-- For `1 ≤ k`, `1` is `k`-free. -/
theorem kFree_one {k : ℕ} (hk : 1 ≤ k) : KFree k 1 := by
  refine ⟨one_ne_zero, fun p hp hdvd ↦ ?_⟩
  have h1 : p ^ k = 1 := Nat.eq_one_of_dvd_one hdvd
  have h2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  omega

/-- `1` is `k`-free if and only if `1 ≤ k`. -/
theorem kFree_one_iff {k : ℕ} : KFree k 1 ↔ 1 ≤ k :=
  ⟨KFree.one_le_left, kFree_one⟩

/-- A natural number is `1`-free if and only if it equals `1`. -/
theorem kFree_one_left_iff {n : ℕ} : KFree 1 n ↔ n = 1 := by
  refine ⟨fun ⟨_, hnp⟩ ↦ ?_, ?_⟩
  · by_contra hn1
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn1
    exact hnp p hp (by simpa using hdvd)
  · rintro rfl
    exact kFree_one le_rfl

/-- Reduction of `PaperLib.Nat.KFree k n` to checking only the prime factors
`p ∈ n.primeFactors`. -/
theorem kFree_iff_forall_primeFactors {k n : ℕ} :
    KFree k n ↔ n ≠ 0 ∧ 1 ≤ k ∧ ∀ p ∈ n.primeFactors, ¬ p ^ k ∣ n := by
  refine ⟨fun h ↦ ⟨h.ne_zero, h.one_le_left, fun p hp ↦
    h.not_prime_pow_dvd (Nat.prime_of_mem_primeFactors hp)⟩, ?_⟩
  rintro ⟨hn0, hk, hpf⟩
  refine ⟨hn0, fun p hp hdvd ↦ ?_⟩
  have hpdvd : p ∣ n := dvd_trans (by simpa using Nat.pow_dvd_pow p hk) hdvd
  exact hpf p (hp.mem_primeFactors hpdvd hn0) hdvd

/-- Reduction of `PaperLib.Nat.KFree k n` to prime divisors in `n.divisors`. -/
theorem kFree_iff_forall_divisors_prime {k n : ℕ} :
    KFree k n ↔ n ≠ 0 ∧ 1 ≤ k ∧ ∀ p ∈ n.divisors, p.Prime → ¬ p ^ k ∣ n := by
  rw [kFree_iff_forall_primeFactors]
  refine and_congr_right fun hn0 ↦ and_congr_right fun _ ↦ ⟨fun h p hp hpp ↦ ?_, fun h p hp ↦ ?_⟩
  · exact h p (hpp.mem_primeFactors (Nat.dvd_of_mem_divisors hp) hn0)
  · exact h p (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hn0⟩)
      (Nat.prime_of_mem_primeFactors hp)

/-- Computable decidability of `PaperLib.Nat.KFree k` via prime divisors in `n.divisors`. -/
instance instDecidablePredKFree (k : ℕ) : DecidablePred (KFree k) := fun n ↦
  decidable_of_iff
    (n ≠ 0 ∧ 1 ≤ k ∧ ∀ p ∈ n.divisors, p.Prime → ¬ p ^ k ∣ n)
    kFree_iff_forall_divisors_prime.symm

/-- A natural number is `2`-free if and only if it is `Squarefree`. -/
theorem kFree_two_iff_squarefree {n : ℕ} : KFree 2 n ↔ Squarefree n := by
  rw [kFree_iff, Nat.squarefree_iff_prime_squarefree]
  constructor
  · rintro ⟨_, h⟩ p hp hmul
    exact h p hp (by simpa [sq] using hmul)
  · intro h
    refine ⟨?_, fun p hp hsq ↦ h p hp (by simpa [sq] using hsq)⟩
    rintro rfl
    exact h 2 Nat.prime_two (dvd_zero _)

/-- Monotonicity in `k`: if `k₁ ≤ k₂` and `n` is `k₁`-free, then `n` is `k₂`-free. -/
theorem KFree.mono {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (h : KFree k₁ n) : KFree k₂ n :=
  ⟨h.ne_zero, fun p hp hdvd ↦ h.not_prime_pow_dvd hp ((Nat.pow_dvd_pow p hk).trans hdvd)⟩

/-- Monotonicity of `PaperLib.Nat.KFree` in the exponent `k`. -/
theorem kFree_mono {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (h : KFree k₁ n) : KFree k₂ n :=
  h.mono hk

/-- Factorization characterization of `k`-freeness for `1 ≤ k`: `n ≠ 0` and every prime
multiplicity `n.factorization p` is strictly less than `k`. -/
theorem kFree_iff_factorization_lt {k n : ℕ} (hk : 1 ≤ k) :
    KFree k n ↔ n ≠ 0 ∧ ∀ p : ℕ, n.factorization p < k := by
  rw [kFree_iff]
  refine and_congr_right fun hn0 ↦ ⟨fun h p ↦ ?_, fun h p hp hdvd ↦ ?_⟩
  · by_cases hp : p.Prime
    · exact not_le.mp fun hle ↦ h p hp ((hp.pow_dvd_iff_le_factorization hn0).mpr hle)
    · simpa [Nat.factorization_eq_zero_of_not_prime n hp] using lt_of_lt_of_le Nat.zero_lt_one hk
  · have hle : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hdvd
    exact (not_le_of_gt (h p)) hle

/-- Universal `k`-th-power divisor characterization: `KFree k n` holds if and only if `1` is the
only natural number `d` with `d ^ k ∣ n`. -/
theorem kFree_iff_forall_pow_dvd_eq_one {k n : ℕ} :
    KFree k n ↔ ∀ d : ℕ, d ^ k ∣ n → d = 1 := by
  constructor
  · intro h d hd
    by_contra hd1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    exact h.not_prime_pow_dvd hp ((_root_.pow_dvd_pow_of_dvd hpd k).trans hd)
  · intro h
    have hn0 : n ≠ 0 := by
      rintro rfl
      have h2 := h 2 (dvd_zero _)
      omega
    refine ⟨hn0, fun p hp hdvd ↦ ?_⟩
    exact hp.ne_one (h p hdvd)

/-- A nonzero divisor of a `k`-free number is `k`-free. -/
theorem KFree.of_dvd {k m n : ℕ} (hmn : m ∣ n) (hm : m ≠ 0) (hn : KFree k n) :
    KFree k m :=
  ⟨hm, fun _ hp hdvd ↦ hn.not_prime_pow_dvd hp (hdvd.trans hmn)⟩

end KFree

section MoebiusIndicator

/-- Every positive integer `n` with `1 ≤ k` factors as `m ^ k * r` with `0 < m`, `0 < r`, and
`r` `k`-free. -/
theorem exists_pow_mul_kFree {k n : ℕ} (hk : 1 ≤ k) (hn : n ≠ 0) :
    ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ m ^ k * r = n ∧ KFree k r := by
  let m : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / k)
  let r : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % k)
  have hm_pos : 0 < m := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hr_pos : 0 < r := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hmul : m ^ k * r = n := by
    calc m ^ k * r
        = (∏ p ∈ n.primeFactors, (p ^ (n.factorization p / k)) ^ k) *
            ∏ p ∈ n.primeFactors, p ^ (n.factorization p % k) := by
          rw [Finset.prod_pow]
      _ = ∏ p ∈ n.primeFactors,
            ((p ^ (n.factorization p / k)) ^ k * p ^ (n.factorization p % k)) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [← pow_mul, ← pow_add, mul_comm (n.factorization p / k) k,
            Nat.div_add_mod (n.factorization p) k]
      _ = n := by
          simpa only [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hn
  have hr_kfree : KFree k r := by
    rw [kFree_iff_factorization_lt hk]
    refine ⟨hr_pos.ne', fun q ↦ ?_⟩
    by_cases hq_prime : q.Prime
    · by_cases hq_mem : q ∈ n.primeFactors
      · have hne : ∀ p ∈ n.primeFactors, p ^ (n.factorization p % k) ≠ 0 := fun p hp ↦
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
        dsimp only [r]
        rw [Nat.factorization_prod_apply hne]
        have hsingle : ∀ p ∈ n.primeFactors,
            (p ^ (n.factorization p % k)).factorization q =
              if p = q then n.factorization p % k else 0 := by
          intro p hp
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            hp_prime.factorization, Finsupp.single_apply]
          split_ifs with hpq
          · simp [hpq]
          · simp
        rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' n.primeFactors q, ite_eq_left hq_mem]
        exact Nat.mod_lt _ hk
      · have hqdvd_n : ¬ q ∣ n := fun hqd ↦ hq_mem (hq_prime.mem_primeFactors hqd hn)
        have hqdvd_r : ¬ q ∣ r := fun hqr ↦
          hqdvd_n (hqr.trans ⟨m ^ k, by rw [← hmul, mul_comm]⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hqdvd_r]
        exact hk
    · rw [Nat.factorization_eq_zero_of_not_prime r hq_prime]
      exact hk
  exact ⟨m, r, hm_pos, hr_pos, hmul, hr_kfree⟩

/-- For `1 ≤ k` and a factorization `m ^ k * r = n` with `r` `k`-free, `d ^ k ∣ n ↔ d ∣ m`. -/
theorem pow_dvd_iff_dvd_of_mul_kFree {k m r n d : ℕ} (hk : 1 ≤ k) (hmk : m ^ k * r = n)
    (hr : KFree k r) : d ^ k ∣ n ↔ d ∣ m := by
  refine ⟨fun hdn ↦ ?_, fun hdm ↦ (_root_.pow_dvd_pow_of_dvd hdm k).trans ⟨r, hmk.symm⟩⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [zero_pow (by omega), zero_mul] at hmk
    subst hmk
    exact dvd_zero d
  have hn0 : n ≠ 0 := by
    rw [← hmk]
    exact mul_ne_zero (pow_ne_zero k hm0) hr.ne_zero
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_dvd_iff] at hdn
    exact hn0 hdn
  rw [← Nat.factorization_le_iff_dvd hd0 hm0]
  intro p
  have hle : (d ^ k).factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero k hd0) hn0).mpr hdn p
  have hdk : (d ^ k).factorization p = k * d.factorization p := by
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hnfac : n.factorization p = k * m.factorization p + r.factorization p := by
    rw [← hmk, Nat.factorization_mul (pow_ne_zero k hm0) hr.ne_zero, Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hrfac : r.factorization p < k := ((kFree_iff_factorization_lt hk).mp hr).2 p
  rw [hdk, hnfac] at hle
  by_contra hlt
  have hlt' : m.factorization p + 1 ≤ d.factorization p := Nat.lt_of_not_ge hlt
  have hmul_le : k * (m.factorization p + 1) ≤ k * d.factorization p :=
    Nat.mul_le_mul_left k hlt'
  nlinarith

/-- Möbius indicator identity for `k`-free numbers (`k ≥ 1`):
`∑ d ∈ n.divisors.filter (fun d ↦ d ^ k ∣ n), μ d = if PaperLib.Nat.KFree k n then 1 else 0`. -/
theorem sum_divisors_filter_pow_dvd_moebius {k n : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ n.divisors.filter (fun d ↦ d ^ k ∣ n), ArithmeticFunction.moebius d =
      if KFree k n then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [not_kFree_zero]
  obtain ⟨m, r, hm_pos, _, hmk, hr⟩ := exists_pow_mul_kFree hk hn
  have hfilt : n.divisors.filter (fun d ↦ d ^ k ∣ n) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hdk⟩
      exact ⟨(pow_dvd_iff_dvd_of_mul_kFree hk hmk hr).mp hdk, hm_pos.ne'⟩
    · rintro ⟨hdm, _⟩
      have hdk : d ^ k ∣ n := (pow_dvd_iff_dvd_of_mul_kFree hk hmk hr).mpr hdm
      exact ⟨⟨dvd_trans (by simpa using Nat.pow_dvd_pow d hk) hdk, hn⟩, hdk⟩
  rw [hfilt]
  have hmz : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = if m = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f m)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  rw [hmz]
  have hm1_iff : m = 1 ↔ KFree k n := by
    constructor
    · rintro rfl
      simpa [one_pow, one_mul, ← hmk] using hr
    · intro hnk
      exact kFree_iff_forall_pow_dvd_eq_one.mp hnk m ⟨r, hmk.symm⟩
  by_cases hnk : KFree k n
  · rw [ite_eq_left (hm1_iff.mpr hnk), ite_eq_left hnk]
  · have hm1 : m ≠ 1 := fun h ↦ hnk (hm1_iff.mp h)
    rw [ite_eq_right hm1, ite_eq_right hnk]

end MoebiusIndicator

end Nat

/-! ### Signed-Integer $k$-Free Predicate -/

namespace Int

/-- An integer `n : ℤ` is `k`-free if `n.natAbs` is `k`-free. -/
@[expose] def KFree (k : ℕ) (n : ℤ) : Prop :=
  Nat.KFree k n.natAbs

/-- Definitional unfolding of `PaperLib.Int.KFree`. -/
theorem kFree_def (k : ℕ) (n : ℤ) :
    KFree k n = Nat.KFree k n.natAbs :=
  rfl

/-- Characterization of `PaperLib.Int.KFree`. -/
@[simp, grind =]
theorem kFree_iff {k : ℕ} {n : ℤ} :
    KFree k n ↔ Nat.KFree k n.natAbs :=
  Iff.rfl

/-- Computable decidability of `PaperLib.Int.KFree k`. -/
instance instDecidablePredKFree (k : ℕ) : DecidablePred (KFree k) := fun n ↦
  decidable_of_iff (Nat.KFree k n.natAbs) kFree_iff.symm

/-- `PaperLib.Int.KFree k` is invariant under negation. -/
theorem kFree_neg_iff {k : ℕ} {n : ℤ} : KFree k (-n) ↔ KFree k n := by
  simp [kFree_iff, Int.natAbs_neg]

/-- `PaperLib.Int.KFree k` on a coerced natural number coincides with `PaperLib.Nat.KFree k`. -/
theorem kFree_natCast_iff {k n : ℕ} : KFree k (n : ℤ) ↔ Nat.KFree k n := by
  simp [kFree_iff]

/-- `0 : ℤ` is not `k`-free for any `k : ℕ`. -/
theorem not_kFree_zero (k : ℕ) : ¬ KFree k 0 :=
  Nat.not_kFree_zero k

/-- No integer is `0`-free. -/
theorem not_kFree_zero_left (n : ℤ) : ¬ KFree 0 n := fun h ↦
  Nat.not_kFree_zero_left n.natAbs h

/-- For `1 ≤ k`, `1 : ℤ` is `k`-free. -/
theorem kFree_one {k : ℕ} (hk : 1 ≤ k) : KFree k 1 :=
  Nat.kFree_one hk

/-- For `1 ≤ k`, `-1 : ℤ` is `k`-free. -/
theorem kFree_neg_one {k : ℕ} (hk : 1 ≤ k) : KFree k (-1) :=
  kFree_neg_iff.mpr (kFree_one hk)

/-- An integer is `2`-free if and only if it is `Squarefree`. -/
theorem kFree_two_iff_squarefree {n : ℤ} : KFree 2 n ↔ Squarefree n :=
  kFree_iff.trans (Nat.kFree_two_iff_squarefree.trans Int.squarefree_natAbs)

/-- Characterization of `PaperLib.Int.KFree k n` directly in `ℤ`: `n ≠ 0` and no prime power
`(p : ℤ) ^ k` divides `n`. -/
theorem kFree_iff_ne_zero_and_not_prime_pow_dvd {k : ℕ} {n : ℤ} :
    KFree k n ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ n := by
  rw [kFree_iff, Nat.kFree_iff, Int.natAbs_ne_zero]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ ?_
  rw [← Int.natCast_pow, Int.natCast_dvd]

/-- Monotonicity in `k`: if `k₁ ≤ k₂` and `n : ℤ` is `k₁`-free, then `n` is `k₂`-free. -/
theorem KFree.mono {k₁ k₂ : ℕ} {n : ℤ} (hk : k₁ ≤ k₂) (h : KFree k₁ n) :
    KFree k₂ n :=
  Nat.kFree_mono hk h

/-- Monotonicity of `PaperLib.Int.KFree` in the exponent `k`. -/
theorem kFree_mono {k₁ k₂ : ℕ} {n : ℤ} (hk : k₁ ≤ k₂) (h : KFree k₁ n) :
    KFree k₂ n :=
  h.mono hk

end Int

/-! ### Counting Function `PaperLib.Nat.countKFree` and Exact Möbius Inversion -/

namespace Nat

section KFreeCount

/-- Number of `k`-free positive integers in `1..⌊x⌋₊`. -/
@[expose] noncomputable def countKFree (k : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (Nat.KFree k)).card

/-- Definitional unfolding of `PaperLib.Nat.countKFree`. -/
theorem countKFree_def (k : ℕ) (x : ℝ) :
    countKFree k x = ((Finset.Icc 1 ⌊x⌋₊).filter (Nat.KFree k)).card :=
  rfl

/-- `countKFree k x` depends only on the natural floor `⌊x⌋₊`. -/
theorem countKFree_eq_countKFree_natFloor (k : ℕ) (x : ℝ) :
    countKFree k x = countKFree k (⌊x⌋₊ : ℝ) := by
  rw [countKFree_def, countKFree_def, Nat.floor_natCast]

/-- Evaluation of `countKFree` at a natural cutoff `N : ℕ`. -/
theorem countKFree_natCast (k N : ℕ) :
    countKFree k (N : ℝ) = ((Finset.Icc 1 N).filter (Nat.KFree k)).card := by
  rw [countKFree_def, Nat.floor_natCast]

/-- For `x < 1`, `countKFree k x = 0`. -/
theorem countKFree_of_lt_one (k : ℕ) {x : ℝ} (hx : x < 1) : countKFree k x = 0 := by
  rw [countKFree_def, Nat.floor_eq_zero.mpr hx]
  simp

/-- At `x = 0`, `countKFree k 0 = 0`. -/
@[simp, grind =]
theorem countKFree_zero (k : ℕ) : countKFree k 0 = 0 :=
  countKFree_of_lt_one k zero_lt_one

/-- When `k = 0`, no integer is `0`-free so `countKFree 0 x = 0`. -/
theorem countKFree_zero_left (x : ℝ) : countKFree 0 x = 0 := by
  rw [countKFree_def, Finset.filter_eq_empty_iff.mpr (fun n _ ↦ not_kFree_zero_left n),
    Finset.card_empty]

/-- For `1 ≤ k`, `countKFree k 1 = 1`. -/
@[simp, grind =]
theorem countKFree_one {k : ℕ} (hk : 1 ≤ k) : countKFree k 1 = 1 := by
  rw [countKFree_def, Nat.floor_one, Finset.Icc_self, Finset.filter_singleton,
    ite_eq_left (kFree_one hk), Finset.card_singleton]

/-- Unconditional evaluation at `x = 1`: `countKFree k 1 = if 1 ≤ k then 1 else 0`. -/
theorem countKFree_one_eq_ite (k : ℕ) :
    countKFree k 1 = if 1 ≤ k then 1 else 0 := by
  split_ifs with hk
  · exact countKFree_one hk
  · have hk0 : k = 0 := by omega
    subst hk0
    exact countKFree_zero_left 1

/-- For `1 ≤ x`, `countKFree 1 x = 1` (since `1` is the unique `1`-free positive integer). -/
theorem countKFree_one_left {x : ℝ} (hx : 1 ≤ x) : countKFree 1 x = 1 := by
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  rw [countKFree_def]
  have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (Nat.KFree 1) = {1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, kFree_one_left_iff]
    exact ⟨fun ⟨_, hn1⟩ ↦ hn1, fun hn1 ↦ ⟨⟨hn1 ▸ le_rfl, hn1 ▸ hfloor⟩, hn1⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- `PaperLib.Nat.countKFree k` is monotone in the cutoff `x : ℝ`. -/
theorem countKFree_mono {k : ℕ} : Monotone (countKFree k) := fun _ _ hxy ↦
  Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))

/-- `PaperLib.Nat.countKFree k x` is monotone in the exponent `k : ℕ`. -/
@[gcongr]
theorem countKFree_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : ℝ) :
    countKFree k₁ x ≤ countKFree k₂ x := by
  rw [countKFree_def, countKFree_def]
  exact Finset.card_le_card fun n hn ↦ by
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.mono hk⟩

/-- `PaperLib.Nat.countKFree k x` is at most `⌊x⌋₊`. -/
theorem countKFree_le_natFloor (k : ℕ) (x : ℝ) : countKFree k x ≤ ⌊x⌋₊ := by
  rw [countKFree_def]
  calc ((Finset.Icc 1 ⌊x⌋₊).filter (Nat.KFree k)).card
      ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_filter_le _ _
    _ = ⌊x⌋₊ := by simp

/-- For `0 ≤ x`, `(PaperLib.Nat.countKFree k x : ℝ) ≤ x`. -/
theorem countKFree_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : (countKFree k x : ℝ) ≤ x :=
  (Nat.cast_le.mpr (countKFree_le_natFloor k x)).trans (Nat.floor_le hx)

private lemma mem_Icc_one_rpow_of_pow_dvd {k d n : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x)
    (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) (hdk : d ^ k ∣ n) :
    d ∈ Finset.Icc 1 ⌊x ^ (1 / (k : ℝ))⌋₊ := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_le : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
  have hn0 : n ≠ 0 := by omega
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_dvd_iff] at hdk
    exact hn0 hdk
  have hdk_le : d ^ k ≤ ⌊x⌋₊ := (Nat.le_of_dvd (by omega) hdk).trans hn_le
  have hdk_real : ((d : ℝ) ^ (k : ℝ)) ≤ x := by
    rw [Real.rpow_natCast, ← Nat.cast_pow]
    exact (Nat.cast_le.mpr hdk_le).trans (Nat.floor_le hx)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd_le_rpow : (d : ℝ) ≤ x ^ (1 / (k : ℝ)) := by
    have hpow := Real.rpow_le_rpow (by positivity) hdk_real (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [one_div, Real.rpow_rpow_inv (Nat.cast_nonneg d) hk_pos.ne'] at hpow
    simpa only [← one_div] using hpow
  exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, Nat.le_floor hd_le_rpow⟩

private lemma card_filter_Icc_pow_dvd {k d : ℕ} {x : ℝ} (hd : 1 ≤ d) (hx : 0 ≤ x) :
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ d ^ k ∣ n)).card = ⌊x / (d : ℝ) ^ k⌋₊ := by
  have hdk_pos : 0 < d ^ k := pow_pos hd _
  have hdk_real_pos : (0 : ℝ) < (d : ℝ) ^ k := by exact_mod_cast hdk_pos
  have hcard : (Finset.Icc 1 ⌊x / (d : ℝ) ^ k⌋₊).card = ⌊x / (d : ℝ) ^ k⌋₊ := by simp
  rw [← hcard]
  symm
  refine Finset.card_bij (fun m _ ↦ d ^ k * m) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_le : (m : ℝ) ≤ x / (d : ℝ) ^ k :=
      (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (div_nonneg hx hdk_real_pos.le))
    have hprod_le : ((d ^ k * m : ℕ) : ℝ) ≤ x := by
      push_cast
      exact (le_div_iff₀' hdk_real_pos).mp hm_le
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdk_pos hm.1, Nat.le_floor hprod_le⟩,
       dvd_mul_right _ _⟩
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hdk_pos h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hn_le⟩, m, rfl⟩
    refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hm0
      have : m = 0 := by omega
      subst this
      simp at hn1
    · have hprod_le : ((d ^ k * m : ℕ) : ℝ) ≤ x :=
        (Nat.cast_le.mpr hn_le).trans (Nat.floor_le hx)
      push_cast at hprod_le
      exact Nat.le_floor ((le_div_iff₀' hdk_real_pos).mpr hprod_le)

/-- Exact Möbius-inversion identity for `PaperLib.Nat.countKFree` over `ℤ`: for `1 ≤ k` and
`0 ≤ x`,
`(countKFree k x : ℤ) =
  ∑ d ∈ Finset.Icc 1 ⌊x ^ (1 / (k : ℝ))⌋₊, μ d * (⌊x / (d : ℝ) ^ k⌋₊ : ℤ)`. -/
theorem intCast_countKFree_eq_sum_moebius {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) :
    (countKFree k x : ℤ) =
      ∑ d ∈ Finset.Icc 1 ⌊x ^ (1 / (k : ℝ))⌋₊,
        ArithmeticFunction.moebius d * (⌊x / (d : ℝ) ^ k⌋₊ : ℤ) := by
  let D := ⌊x ^ (1 / (k : ℝ))⌋₊
  have h1 : (countKFree k x : ℤ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if KFree k n then (1 : ℤ) else 0 := by
    rw [countKFree_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp
  have h2 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if KFree k n then (1 : ℤ) else 0) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ Finset.Icc 1 D,
        if d ^ k ∣ n then ArithmeticFunction.moebius d else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← sum_divisors_filter_pow_dvd_moebius hk, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ ↦ d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro d hd
      rw [Finset.mem_filter] at hd
      exact Finset.mem_filter.mpr
        ⟨mem_Icc_one_rpow_of_pow_dvd hk hx hn hd.2, hd.2⟩
    · exact fun _ _ _ _ h ↦ h
    · intro d hd
      rw [Finset.mem_filter] at hd
      have hn0 : n ≠ 0 := by
        have := (Finset.mem_Icc.mp hn).1
        omega
      have hd_dvd_n : d ∣ n := dvd_trans (by simpa using Nat.pow_dvd_pow d hk) hd.2
      exact ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_n, hn0⟩, hd.2⟩, rfl⟩
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_filter_Icc_pow_dvd hd1 hx]

/-- Exact Möbius-inversion identity for `PaperLib.Nat.countKFree` over any ring `R`: for `1 ≤ k`
and `0 ≤ x`,
`(countKFree k x : R) =
  ∑ d ∈ Finset.Icc 1 ⌊x ^ (1 / (k : ℝ))⌋₊, (μ d : R) * (⌊x / (d : ℝ) ^ k⌋₊ : R)`. -/
theorem cast_countKFree_eq_sum_moebius {R : Type*} [NonAssocRing R] {k : ℕ} {x : ℝ}
    (hk : 1 ≤ k) (hx : 0 ≤ x) :
    (countKFree k x : R) =
      ∑ d ∈ Finset.Icc 1 ⌊x ^ (1 / (k : ℝ))⌋₊,
        (ArithmeticFunction.moebius d : R) * (⌊x / (d : ℝ) ^ k⌋₊ : R) := by
  have h := congrArg (Int.cast : ℤ → R) (intCast_countKFree_eq_sum_moebius hk hx)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using h

end KFreeCount

end Nat

/-! ### Möbius Dirichlet Series at Integer Exponents $k \ge 2$ -/

namespace ArithmeticFunction

section MoebiusSeries

open _root_.ArithmeticFunction (LSeriesSummable_moebius_iff LSeries_zeta_eq_riemannZeta
  LSeries_zeta_mul_Lseries_moebius)
open scoped _root_.ArithmeticFunction.Moebius LSeries.notation ComplexOrder

/-- For every integer `k ≥ 2`, `HasSum (fun d : ℕ ↦ (μ d : ℝ) / d ^ k) (1 / (riemannZeta k).re)`. -/
theorem hasSum_moebius_div_natCast_pow {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun d : ℕ ↦ (μ d : ℝ) / (d : ℝ) ^ k) (1 / (riemannZeta (k : ℂ)).re) := by
  have hk_real : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hs : 1 < ((k : ℕ) : ℂ).re := by
    rw [Complex.natCast_re]
    exact hk_real
  have hL_eq : LSeries ↗μ (k : ℂ) = (riemannZeta (k : ℂ))⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← LSeries_zeta_eq_riemannZeta hs]
    exact LSeries_zeta_mul_Lseries_moebius hs
  have hL_sum : LSeriesHasSum ↗μ (k : ℂ) (LSeries ↗μ (k : ℂ)) :=
    (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have him : (riemannZeta (k : ℂ)).im = 0 := by
    have hpos := riemannZeta_pos_of_one_lt hk_real
    simpa only [Complex.ofReal_natCast] using (Complex.pos_iff.mp hpos).2.symm
  have hzeta_real : riemannZeta (k : ℂ) = ((riemannZeta (k : ℂ)).re : ℂ) :=
    Complex.ext rfl him
  have hinv : (riemannZeta (k : ℂ))⁻¹ = ((1 / (riemannZeta (k : ℂ)).re : ℝ) : ℂ) := by
    conv_lhs => rw [hzeta_real]
    rw [← Complex.ofReal_inv, one_div]
  rw [hL_eq, hinv] at hL_sum
  refine Complex.hasSum_ofReal.mp (hL_sum.congr_fun fun d ↦ ?_)
  rcases eq_or_ne d 0 with rfl | hd
  · simp [show k ≠ 0 by omega]
  · simp [LSeries.term, hd, Complex.cpow_natCast]

/-- For every integer `k ≥ 2`, the real series `∑' d, μ d / d ^ k` converges (and even
converges absolutely). -/
theorem summable_moebius_div_natCast_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun d : ℕ ↦ (μ d : ℝ) / (d : ℝ) ^ k) :=
  (hasSum_moebius_div_natCast_pow hk).summable

/-- For every integer `k ≥ 2`,
`∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k = 1 / (riemannZeta (k : ℂ)).re`. -/
theorem tsum_moebius_div_natCast_pow {k : ℕ} (hk : 2 ≤ k) :
    (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k) = 1 / (riemannZeta (k : ℂ)).re :=
  (hasSum_moebius_div_natCast_pow hk).tsum_eq

end MoebiusSeries

end ArithmeticFunction

/-! ### Linfoot–Evelyn / Montgomery–Vaughan Asymptotic Formula -/

namespace Nat

section Asymptotic

private lemma hasSum_inv_sub_inv_succ {D : ℕ} (_ : 1 ≤ D) :
    HasSum (fun j : ℕ ↦ ((D + j : ℕ) : ℝ)⁻¹ - ((D + j + 1 : ℕ) : ℝ)⁻¹) (D : ℝ)⁻¹ := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ ?_) _).mpr ?_
  · have hj1 : (0 : ℝ) < ((D + j : ℕ) : ℝ) := by positivity
    have hj2 : ((D + j : ℕ) : ℝ) ≤ ((D + j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    exact sub_nonneg.mpr (inv_anti₀ hj1 hj2)
  · have hpart : ∀ M : ℕ,
        (∑ j ∈ Finset.range M, (((D + j : ℕ) : ℝ)⁻¹ - ((D + j + 1 : ℕ) : ℝ)⁻¹)) =
          (D : ℝ)⁻¹ - ((D + M : ℕ) : ℝ)⁻¹ := by
      intro M
      simpa only [add_zero, add_assoc] using
        Finset.sum_range_sub' (fun j : ℕ ↦ ((D + j : ℕ) : ℝ)⁻¹) M
    simp_rw [hpart]
    have ht : Filter.Tendsto (fun M : ℕ ↦ ((D + M : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      simpa only [Nat.cast_add] using
        Filter.tendsto_atTop_add_const_left Filter.atTop (D : ℝ) tendsto_natCast_atTop_atTop
    have htend : Filter.Tendsto (fun M : ℕ ↦ ((D + M : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ht
    simpa using tendsto_const_nhds.sub htend

private lemma abs_tsum_moebius_div_natCast_pow_tail_le {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D) :
    |∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ k -
        1 / (riemannZeta (k : ℂ)).re| ≤
      2 / ((D + 1 : ℕ) : ℝ) ^ (k - 1) := by
  -- Step 1: Rewrite the difference as the negative tail of the Möbius Dirichlet series.
  have hs := ArithmeticFunction.summable_moebius_div_natCast_pow hk
  have hsplit := hs.sum_add_tsum_nat_add (D + 1)
  rw [ArithmeticFunction.tsum_moebius_div_natCast_pow hk] at hsplit
  have hrange : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
    ext d
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum_range : ∑ d ∈ Finset.range (D + 1),
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ k =
      ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ k := by
    rw [hrange, Finset.sum_insert (by simp)]
    simp [show k ≠ 0 by omega]
  rw [hsum_range] at hsplit
  have hdiff : ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ k -
        1 / (riemannZeta (k : ℂ)).re =
      -∑' j : ℕ, (ArithmeticFunction.moebius (j + (D + 1)) : ℝ) /
        ((j + (D + 1) : ℕ) : ℝ) ^ k := by
    linarith
  rw [hdiff, abs_neg]
  -- Step 2: Majorize the tail by a scaled telescoping series.
  have hnorm_sum : Summable fun j : ℕ ↦
      ‖(ArithmeticFunction.moebius (j + (D + 1)) : ℝ) / ((j + (D + 1) : ℕ) : ℝ) ^ k‖ :=
    ((summable_nat_add_iff (D + 1)).mpr hs).norm
  have hbound : ‖∑' j : ℕ, (ArithmeticFunction.moebius (j + (D + 1)) : ℝ) /
        ((j + (D + 1) : ℕ) : ℝ) ^ k‖ ≤
      ∑' j : ℕ, ‖(ArithmeticFunction.moebius (j + (D + 1)) : ℝ) /
        ((j + (D + 1) : ℕ) : ℝ) ^ k‖ :=
    norm_tsum_le_tsum_norm hnorm_sum
  rw [Real.norm_eq_abs] at hbound
  let c : ℝ := ((D + 1 : ℕ) : ℝ) ^ (k - 2)
  have hc_pos : 0 < c := by positivity
  have htel : HasSum (fun j : ℕ ↦ c⁻¹ * (((D + j : ℕ) : ℝ)⁻¹ - ((D + j + 1 : ℕ) : ℝ)⁻¹))
      (c⁻¹ * (D : ℝ)⁻¹) :=
    (hasSum_inv_sub_inv_succ hD).mul_left c⁻¹
  have htsum_le : ∑' j : ℕ, ‖(ArithmeticFunction.moebius (j + (D + 1)) : ℝ) /
        ((j + (D + 1) : ℕ) : ℝ) ^ k‖ ≤ c⁻¹ * (D : ℝ)⁻¹ := by
    rw [← htel.tsum_eq]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) hnorm_sum htel.summable
    have hj_nonneg : (0 : ℝ) ≤ ((j + (D + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hj_nonneg]
    have hmu : |(ArithmeticFunction.moebius (j + (D + 1)) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j + (D + 1))
    have hpos1 : (0 : ℝ) < ((D + j : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((D + j + 1 : ℕ) : ℝ) := by positivity
    have hden_nat : (D + 1) ^ (k - 2) * ((D + j) * (D + j + 1)) ≤ (j + (D + 1)) ^ k := by
      have hk_split : k = (k - 2) + 2 := by omega
      have h1 : (D + 1) ^ (k - 2) ≤ (j + (D + 1)) ^ (k - 2) :=
        Nat.pow_le_pow_left (by omega) _
      have h2 : (D + j) * (D + j + 1) ≤ (j + (D + 1)) ^ 2 := by
        have ha : D + j ≤ j + (D + 1) := by omega
        have hb : D + j + 1 ≤ j + (D + 1) := by omega
        calc (D + j) * (D + j + 1) ≤ (j + (D + 1)) * (j + (D + 1)) := Nat.mul_le_mul ha hb
          _ = (j + (D + 1)) ^ 2 := (sq _).symm
      calc (D + 1) ^ (k - 2) * ((D + j) * (D + j + 1))
          ≤ (j + (D + 1)) ^ (k - 2) * (j + (D + 1)) ^ 2 := Nat.mul_le_mul h1 h2
        _ = (j + (D + 1)) ^ ((k - 2) + 2) := (pow_add _ _ _).symm
        _ = (j + (D + 1)) ^ k := by rw [← hk_split]
    have hden : c * (((D + j : ℕ) : ℝ) * ((D + j + 1 : ℕ) : ℝ)) ≤
        ((j + (D + 1) : ℕ) : ℝ) ^ k := by
      dsimp only [c]
      exact_mod_cast hden_nat
    calc |(ArithmeticFunction.moebius (j + (D + 1)) : ℝ)| / ((j + (D + 1) : ℕ) : ℝ) ^ k
        ≤ 1 / ((j + (D + 1) : ℕ) : ℝ) ^ k := div_le_div_of_nonneg_right hmu (by positivity)
      _ ≤ 1 / (c * (((D + j : ℕ) : ℝ) * ((D + j + 1 : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos hc_pos (mul_pos hpos1 hpos2)) hden
      _ = c⁻¹ * (((D + j : ℕ) : ℝ)⁻¹ - ((D + j + 1 : ℕ) : ℝ)⁻¹) := by
          have ha : ((D + j : ℕ) : ℝ) ≠ 0 := hpos1.ne'
          have hb : ((D + j + 1 : ℕ) : ℝ) ≠ 0 := hpos2.ne'
          field_simp [hc_pos.ne', ha, hb]
          push_cast
          ring
  -- Step 3: Replace D⁻¹ by 2 / (D + 1) and combine powers of (D + 1).
  have hD_inv : (D : ℝ)⁻¹ ≤ 2 / ((D + 1 : ℕ) : ℝ) := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hD_le : ((D + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
      exact_mod_cast (by omega : D + 1 ≤ 2 * D)
    rw [inv_eq_one_div, div_le_div_iff₀ hD_pos (by positivity)]
    linarith
  have hpow_succ : ((D + 1 : ℕ) : ℝ) ^ (k - 1) = c * ((D + 1 : ℕ) : ℝ) := by
    dsimp only [c]
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
  calc |∑' j : ℕ, (ArithmeticFunction.moebius (j + (D + 1)) : ℝ) /
          ((j + (D + 1) : ℕ) : ℝ) ^ k|
      ≤ c⁻¹ * (D : ℝ)⁻¹ := hbound.trans htsum_le
    _ ≤ c⁻¹ * (2 / ((D + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hD_inv (by positivity)
    _ = 2 / (c * ((D + 1 : ℕ) : ℝ)) := by
        rw [inv_eq_one_div, one_div_mul_eq_div, div_div]
        ring
    _ = 2 / ((D + 1 : ℕ) : ℝ) ^ (k - 1) := by rw [← hpow_succ]

/-- Explicit uniform error bound for the Linfoot–Evelyn / Montgomery–Vaughan asymptotic:
for every `k ≥ 2` and `x ≥ 1`,
`|(PaperLib.Nat.countKFree k x : ℝ) - x / (riemannZeta (k : ℂ)).re| ≤ 3 * x ^ (1 / (k : ℝ))`. -/
theorem abs_countKFree_sub_div_riemannZeta_le_three_mul {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : 1 ≤ x) :
    |(countKFree k x : ℝ) - x / (riemannZeta (k : ℂ)).re| ≤ 3 * x ^ (1 / (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  let D : ℕ := ⌊x ^ (1 / (k : ℝ))⌋₊
  have hxk_ge_one : 1 ≤ x ^ (1 / (k : ℝ)) := Real.one_le_rpow hx (by positivity)
  have hxk_pos : 0 < x ^ (1 / (k : ℝ)) := zero_lt_one.trans_le hxk_ge_one
  have hD1 : 1 ≤ D := Nat.floor_pos.mpr hxk_ge_one
  have hD_le : (D : ℝ) ≤ x ^ (1 / (k : ℝ)) := Nat.floor_le hxk_pos.le
  have hxk_lt : x ^ (1 / (k : ℝ)) ≤ ((D + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  let S : ℝ := ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ k
  have hcount : (countKFree k x : ℝ) =
      ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * (⌊x / (d : ℝ) ^ k⌋₊ : ℝ) :=
    cast_countKFree_eq_sum_moebius hk1 hx0
  have hsplit : (countKFree k x : ℝ) - x / (riemannZeta (k : ℂ)).re =
      ((countKFree k x : ℝ) - x * S) + x * (S - 1 / (riemannZeta (k : ℂ)).re) := by
    ring
  -- Step 1: Bound the floor-truncation error by D ≤ x ^ (1 / k).
  have herr1 : |(countKFree k x : ℝ) - x * S| ≤ x ^ (1 / (k : ℝ)) := by
    have hdiff : (countKFree k x : ℝ) - x * S =
        ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) *
          ((⌊x / (d : ℝ) ^ k⌋₊ : ℝ) - x / (d : ℝ) ^ k) := by
      dsimp only [S]
      rw [hcount, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    rw [hdiff]
    calc |∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) *
            ((⌊x / (d : ℝ) ^ k⌋₊ : ℝ) - x / (d : ℝ) ^ k)|
        ≤ ∑ d ∈ Finset.Icc 1 D, |(ArithmeticFunction.moebius d : ℝ) *
            ((⌊x / (d : ℝ) ^ k⌋₊ : ℝ) - x / (d : ℝ) ^ k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          have hy0 : 0 ≤ x / (d : ℝ) ^ k := div_nonneg hx0 (by positivity)
          have hfl1 : (⌊x / (d : ℝ) ^ k⌋₊ : ℝ) ≤ x / (d : ℝ) ^ k := Nat.floor_le hy0
          have hfl2 : x / (d : ℝ) ^ k < (⌊x / (d : ℝ) ^ k⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hfrac : |(⌊x / (d : ℝ) ^ k⌋₊ : ℝ) - x / (d : ℝ) ^ k| ≤ 1 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius d : ℝ)| *
                |(⌊x / (d : ℝ) ^ k⌋₊ : ℝ) - x / (d : ℝ) ^ k|
              ≤ 1 * 1 := mul_le_mul hmu hfrac (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (D : ℝ) := by simp
      _ ≤ x ^ (1 / (k : ℝ)) := hD_le
  -- Step 2: Bound the Dirichlet-series tail error by 2 * x ^ (1 / k).
  have herr2 : |x * (S - 1 / (riemannZeta (k : ℂ)).re)| ≤ 2 * x ^ (1 / (k : ℝ)) := by
    rw [abs_mul, abs_of_nonneg hx0]
    have htail := abs_tsum_moebius_div_natCast_pow_tail_le hk hD1
    have hpow_le : (x ^ (1 / (k : ℝ))) ^ (k - 1) ≤ ((D + 1 : ℕ) : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ hxk_pos.le hxk_lt (k - 1)
    have hpow_pos : 0 < (x ^ (1 / (k : ℝ))) ^ (k - 1) := pow_pos hxk_pos (k - 1)
    have htail2 : |S - 1 / (riemannZeta (k : ℂ)).re| ≤
        2 / (x ^ (1 / (k : ℝ))) ^ (k - 1) :=
      htail.trans (div_le_div_of_nonneg_left (by norm_num) hpow_pos hpow_le)
    have hprod_eq : x * (2 / (x ^ (1 / (k : ℝ))) ^ (k - 1)) = 2 * x ^ (1 / (k : ℝ)) := by
      have hk_split : k = (k - 1) + 1 := by omega
      have hxk_k : (x ^ (1 / (k : ℝ))) ^ (k - 1) * x ^ (1 / (k : ℝ)) = x := by
        rw [← pow_succ, ← hk_split, ← Real.rpow_natCast, one_div,
          Real.rpow_inv_rpow hx0 (by positivity : (k : ℝ) ≠ 0)]
      calc x * (2 / (x ^ (1 / (k : ℝ))) ^ (k - 1))
          = (2 * ((x ^ (1 / (k : ℝ))) ^ (k - 1) * x ^ (1 / (k : ℝ)))) /
              (x ^ (1 / (k : ℝ))) ^ (k - 1) := by rw [hxk_k]; ring
        _ = 2 * x ^ (1 / (k : ℝ)) := by field_simp [hpow_pos.ne']
    calc x * |S - 1 / (riemannZeta (k : ℂ)).re|
        ≤ x * (2 / (x ^ (1 / (k : ℝ))) ^ (k - 1)) := mul_le_mul_of_nonneg_left htail2 hx0
      _ = 2 * x ^ (1 / (k : ℝ)) := hprod_eq
  -- Step 3: Combine both bounds by the triangle inequality.
  rw [hsplit]
  have habs := abs_add_le ((countKFree k x : ℝ) - x * S)
    (x * (S - 1 / (riemannZeta (k : ℂ)).re))
  linarith

/-- **Linfoot–Evelyn / Montgomery–Vaughan Asymptotic for `k`-Free Integers**:
for every `k ≥ 2`, there exists `C > 0` such that for all `x ≥ 1`,
`|(PaperLib.Nat.countKFree k x : ℝ) - x / (riemannZeta (k : ℂ)).re| ≤ C * x ^ (1 / (k : ℝ))`. -/
theorem abs_countKFree_sub_div_riemannZeta_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |(countKFree k x : ℝ) - x / (riemannZeta (k : ℂ)).re| ≤ C * x ^ (1 / (k : ℝ)) :=
  ⟨3, by norm_num, fun _ hx ↦ abs_countKFree_sub_div_riemannZeta_le_three_mul hk hx⟩

/-- Big-O form of the `k`-free counting asymptotic along `Filter.atTop`:
for every `k ≥ 2`, `Q_k(x) - x / Re(ζ(k)) = O(x ^ (1 / k))`. -/
theorem isBigO_countKFree_sub_div_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    (fun x : ℝ ↦ (countKFree k x : ℝ) - x / (riemannZeta (k : ℂ)).re) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ (1 / (k : ℝ))) := by
  obtain ⟨C, _, hC⟩ := abs_countKFree_sub_div_riemannZeta_le hk
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
  exact hC x hx

/-- Specialization to squarefree integers (`k = 2`): for every `x ≥ 1`,
`|(PaperLib.Nat.countKFree 2 x : ℝ) - 6 / Real.pi ^ 2 * x| ≤ 3 * Real.sqrt x`. -/
theorem abs_countKFree_two_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |(countKFree 2 x : ℝ) - 6 / Real.pi ^ 2 * x| ≤ 3 * Real.sqrt x := by
  have hzeta2 : (riemannZeta ((2 : ℕ) : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [Nat.cast_ofNat, riemannZeta_two, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hdiv : x / (riemannZeta ((2 : ℕ) : ℂ)).re = 6 / Real.pi ^ 2 * x := by
    rw [hzeta2]
    ring
  have hsqrt : x ^ (1 / ((2 : ℕ) : ℝ)) = Real.sqrt x := by
    rw [Nat.cast_ofNat, Real.sqrt_eq_rpow]
  simpa only [hdiv, hsqrt] using abs_countKFree_sub_div_riemannZeta_le_three_mul le_rfl hx

/-- Big-O asymptotic for squarefree integers (`k = 2`):
`Q_2(x) - (6 / π ^ 2) x = O(√x)` along `Filter.atTop`. -/
theorem isBigO_countKFree_two_sub :
    (fun x : ℝ ↦ (countKFree 2 x : ℝ) - 6 / Real.pi ^ 2 * x) =O[Filter.atTop] Real.sqrt := by
  refine Asymptotics.isBigO_iff.mpr ⟨3, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
  exact abs_countKFree_two_sub_le hx

end Asymptotic

end Nat

/-! ### Signed-Integer Counting Formulas and Asymptotic -/

namespace Int

section SignedCount

private lemma mem_Icc_neg_floor_iff_abs_le {x : ℝ} {m : ℤ} :
    m ∈ Finset.Icc (-⌊x⌋) ⌊x⌋ ↔ |(m : ℝ)| ≤ x := by
  rw [Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hhiR : (m : ℝ) ≤ x := ((Int.cast_le (R := ℝ)).mpr hhi).trans (Int.floor_le x)
    have hnegR : -(m : ℝ) ≤ x := by
      have : (-m : ℤ) ≤ ⌊x⌋ := by omega
      exact_mod_cast ((Int.cast_le (R := ℝ)).mpr this).trans (Int.floor_le x)
    exact ⟨by linarith, hhiR⟩
  · rintro ⟨hlo, hhi⟩
    have h1 : m ≤ ⌊x⌋ := Int.le_floor.mpr hhi
    have h2 : -m ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, h1⟩

/-- Signed-integer `k`-free counting formula on `Finset.Icc (-⌊x⌋) ⌊x⌋`:
for `0 ≤ x`,
`((Finset.Icc (-⌊x⌋) ⌊x⌋).filter (PaperLib.Int.KFree k)).card = 2 * PaperLib.Nat.countKFree k x`.
-/
theorem card_filter_kFree_Icc_eq_two_mul_countKFree (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((Finset.Icc (-⌊x⌋) ⌊x⌋).filter (Int.KFree k)).card = 2 * Nat.countKFree k x := by
  let Spos : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (Nat.KFree k)
  let A : Finset ℤ := Spos.image (fun n : ℕ ↦ (n : ℤ))
  let B : Finset ℤ := Spos.image (fun n : ℕ ↦ -(n : ℤ))
  have hfloor : (⌊x⌋₊ : ℤ) = ⌊x⌋ := Int.natCast_floor_eq_floor hx
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun z hzA hzB ↦ ?_
    rcases Finset.mem_image.mp hzA with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hzB with ⟨b, _, hab⟩
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    omega
  have hunion : (Finset.Icc (-⌊x⌋) ⌊x⌋).filter (Int.KFree k) = A ∪ B := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image, A, B, Spos]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hkz⟩
      rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
      · right
        refine ⟨(-z).natAbs, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        simpa only [kFree_iff, Int.natAbs_neg] using hkz
      · exact absurd hkz (not_kFree_zero k)
      · left
        refine ⟨z.natAbs, ⟨⟨by omega, by omega⟩, hkz⟩, by omega⟩
    · rintro (⟨n, ⟨⟨hn1, hn_le⟩, hkn⟩, rfl⟩ | ⟨n, ⟨⟨hn1, hn_le⟩, hkn⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, kFree_natCast_iff.mpr hkn⟩
      · exact ⟨⟨by omega, by omega⟩, kFree_neg_iff.mpr (kFree_natCast_iff.mpr hkn)⟩
  have hcardA : A.card = Spos.card :=
    Finset.card_image_of_injective _ Nat.cast_injective
  have hcardB : B.card = Spos.card :=
    Finset.card_image_of_injective _ fun a b hab ↦ by omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardA, hcardB, ← two_mul]
  rfl

/-- `Set.ncard` form of the signed-integer `k`-free counting formula:
for `0 ≤ x`,
`{m : ℤ | |(m : ℝ)| ≤ x ∧ PaperLib.Int.KFree k m}.ncard = 2 * PaperLib.Nat.countKFree k x`. -/
theorem ncard_kFree_abs_le_eq_two_mul_countKFree (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    {m : ℤ | |(m : ℝ)| ≤ x ∧ Int.KFree k m}.ncard = 2 * Nat.countKFree k x := by
  have hset : {m : ℤ | |(m : ℝ)| ≤ x ∧ Int.KFree k m} =
      (((Finset.Icc (-⌊x⌋) ⌊x⌋).filter (Int.KFree k) : Finset ℤ) : Set ℤ) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      mem_Icc_neg_floor_iff_abs_le]
  rw [hset, Set.ncard_coe_finset, card_filter_kFree_Icc_eq_two_mul_countKFree k hx]

/-- Uniform error bound for signed `k`-free integers: for `k ≥ 2`, there exists `C > 0` such that
for all `x ≥ 1`,
`|({m : ℤ | |(m : ℝ)| ≤ x ∧ PaperLib.Int.KFree k m}.ncard : ℝ) - 2 * x / (riemannZeta (k : ℂ)).re|
  ≤ C * x ^ (1 / (k : ℝ))`. -/
theorem abs_ncard_kFree_sub_div_riemannZeta_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |({m : ℤ | |(m : ℝ)| ≤ x ∧ Int.KFree k m}.ncard : ℝ) -
          2 * x / (riemannZeta (k : ℂ)).re| ≤
        C * x ^ (1 / (k : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := Nat.abs_countKFree_sub_div_riemannZeta_le hk
  refine ⟨2 * C, by linarith, fun x hx ↦ ?_⟩
  rw [ncard_kFree_abs_le_eq_two_mul_countKFree k (zero_le_one.trans hx), Nat.cast_mul,
    Nat.cast_ofNat]
  have hmul : (2 : ℝ) * (Nat.countKFree k x : ℝ) - 2 * x / (riemannZeta (k : ℂ)).re =
      2 * ((Nat.countKFree k x : ℝ) - x / (riemannZeta (k : ℂ)).re) := by ring
  rw [hmul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * |(Nat.countKFree k x : ℝ) - x / (riemannZeta (k : ℂ)).re|
      ≤ 2 * (C * x ^ (1 / (k : ℝ))) := mul_le_mul_of_nonneg_left (hbd x hx) (by norm_num)
    _ = (2 * C) * x ^ (1 / (k : ℝ)) := by ring

/-- Big-O asymptotic for signed `k`-free integers along `Filter.atTop`: for `k ≥ 2`,
`#{m ∈ ℤ : |m| ≤ x, PaperLib.Int.KFree k m} - 2 x / Re(ζ(k)) = O(x ^ (1 / k))`. -/
theorem isBigO_ncard_kFree_sub_div_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    (fun x : ℝ ↦ ({m : ℤ | |(m : ℝ)| ≤ x ∧ Int.KFree k m}.ncard : ℝ) -
        2 * x / (riemannZeta (k : ℂ)).re) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ (1 / (k : ℝ))) := by
  obtain ⟨C, _, hC⟩ := abs_ncard_kFree_sub_div_riemannZeta_le hk
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
  exact hC x hx

end SignedCount

end Int

/-! ### Concrete Witnesses and Sharpness Checks -/

section Witnesses

namespace Nat

/-- Positive witness: `6 = 2 * 3` is `2`-free (squarefree). -/
theorem kFree_two_six : KFree 2 6 := by decide

/-- Negative witness: `4 = 2 ^ 2` is not `2`-free. -/
theorem not_kFree_two_four : ¬ KFree 2 4 := by decide

/-- Concrete evaluation: `PaperLib.Nat.countKFree 2 10 = 7` (`{1, 2, 3, 5, 6, 7, 10}`). -/
theorem countKFree_two_ten : countKFree 2 10 = 7 := by
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, countKFree_natCast]
  decide

/-- Concrete evaluation: `PaperLib.Nat.countKFree 3 10 = 9` (`{1, 2, 3, 4, 5, 6, 7, 9, 10}`). -/
theorem countKFree_three_ten : countKFree 3 10 = 9 := by
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, countKFree_natCast]
  decide

/-- Sharpness witness for `1 ≤ k` in `PaperLib.Nat.sum_divisors_filter_pow_dvd_moebius`:
at `k = 0` and `n = 1`, the Möbius sum equals `1` whereas `KFree 0 1` is `False`. -/
theorem not_sum_divisors_filter_pow_dvd_moebius_zero_one :
    (∑ d ∈ (1 : ℕ).divisors.filter (fun d ↦ d ^ 0 ∣ 1), ArithmeticFunction.moebius d) ≠
      if KFree 0 1 then 1 else 0 := by
  rw [ite_eq_right (fun h ↦ not_kFree_zero_left 1 h)]
  simp

end Nat

namespace Int

/-- Positive signed witness: `-6` is `2`-free. -/
theorem kFree_two_neg_six : KFree 2 (-6) := by decide

/-- Negative signed witness: `-4` is not `2`-free. -/
theorem not_kFree_two_neg_four : ¬ KFree 2 (-4) := by decide

/-- Concrete signed counting evaluation: `[-10, 10]` contains `14 = 2 * 7` squarefree integers. -/
theorem card_filter_kFree_Icc_two_ten :
    ((Finset.Icc (-10 : ℤ) 10).filter (Int.KFree 2)).card = 14 := by
  decide

end Int

end Witnesses

end PaperLib
