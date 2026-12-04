module

import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.NumberTheory.Bernoulli.EulerMaclaurinStaudt
import PaperLib.NumberTheory.MultipleZeta.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# von Staudt–Clausen, Voronoi, Kummer, and Carlitz–Adams Congruences for Bernoulli Numbers

This module develops classical and $p$-adic arithmetic properties of the Bernoulli numbers $B_n$
under standard Lean axioms:

1. **Complete von Staudt–Clausen theorem**: defines the finite set `vonStaudtPrimes k` of primes
   $p$ with $(p - 1) \mid 2k$, proves the exact denominator product formula, squarefreeness,
   prime divisibility criterion, the universal lower bound $\mathrm{ord}_p(B_n) \ge -1$, and the
   factorial denominator bound `bernoulli_den_dvd_factorial_succ`.
2. **Voronoi's congruence via Faulhaber's power-sum formula**: proves the modulo-$N^2$ and
   modulo-$p^3$ power-sum congruences (`faulhaber_powerSum_mod_sq`, `faulhaber_powerSum_mod_cube`),
   deduces the power-sum criteria `pow_dvd_num_bernoulli_iff_pow_dvd_powerSum` and
   `multiplicity_bernoulli_num_eq_one_of_powerSum`, and proves Voronoi's congruence
   `voronoiCongruence_almansiFaulhaber_bernoulli` for every $k \ge 1$, $N \ge 1$, and
   $\gcd(a, N) = 1$.
3. **Kummer's $p$-adic congruence**: deduces from Voronoi's congruence both the prime-power
   Euler-modified congruence `kummerCongruence_bernoulliOverN_modPrimePow` (in both $\mathbb{Q}_p$
   and $\mathbb{Q}$) and the classical modulo-$p$ congruence
   `kummerCongruence_bernoulliOverN_modPrime`.
4. **Carlitz–Adams numerator theorems and irregular primes**: proves Adams's prime-power
   numerator divisibility theorem, its coprime-divisor generalization, the von Staudt–Clausen
   numerator residue modulo $p$, the exact evaluation $B_{12} = -691 / 2730$, and the
   irregularity valuation `bernoulli_thirtyTwo_irregular_thirtySeven` at $(37, 32)$, accompanied
   by private numerical and $\zeta(2, 1) = \zeta(3)$ witnesses.
-/

public section

namespace PaperLib.NumberTheory.OhnoKummerPocklington

open scoped BigOperators

/-! ### Part 1: Complete von Staudt–Clausen Theorem -/

/-- The finite set of primes $p$ such that $(p - 1) \mid 2k$, realized as a filter on
`Finset.range (2 * k + 2)`. For $k = 0$ this set is empty, since every prime satisfies $p \ge 2$
and hence lies outside `Finset.range 2`. -/
@[expose]
def vonStaudtPrimes (k : ℕ) : Finset ℕ :=
  (Finset.range (2 * k + 2)).filter (fun p ↦ p.Prime ∧ p - 1 ∣ 2 * k)

/-- Unfolding identity for `vonStaudtPrimes`. -/
theorem vonStaudtPrimes_def (k : ℕ) :
    vonStaudtPrimes k = (Finset.range (2 * k + 2)).filter (fun p ↦ p.Prime ∧ p - 1 ∣ 2 * k) :=
  rfl

/-- Membership characterization for `vonStaudtPrimes k` when $k \ge 1$. -/
@[simp]
theorem mem_vonStaudtPrimes_iff {k p : ℕ} (hk : 1 ≤ k) :
    p ∈ vonStaudtPrimes k ↔ p.Prime ∧ p - 1 ∣ 2 * k := by
  rw [vonStaudtPrimes_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun ⟨hp, hdvd⟩ ↦ ⟨?_, hp, hdvd⟩⟩
  have hle : p - 1 ≤ 2 * k := Nat.le_of_dvd (by omega) hdvd
  omega

/-- For $k = 0$, the von Staudt prime set is empty. -/
@[simp]
theorem vonStaudtPrimes_zero : vonStaudtPrimes 0 = ∅ := by
  ext p
  rw [vonStaudtPrimes_def, Finset.mem_filter, Finset.mem_range]
  simp only [Nat.mul_zero, zero_add, Finset.notMem_empty, iff_false, not_and]
  intro hlt hp _
  have := hp.two_le; omega

/-- Every prime in `vonStaudtPrimes k` is indeed prime. -/
theorem prime_of_mem_vonStaudtPrimes {k p : ℕ} (hp : p ∈ vonStaudtPrimes k) : p.Prime := by
  rw [vonStaudtPrimes_def, Finset.mem_filter] at hp; exact hp.2.1

/-- For $k \ge 1$, the prime $2$ always lies in `vonStaudtPrimes k`. -/
theorem two_mem_vonStaudtPrimes {k : ℕ} (hk : 1 ≤ k) : 2 ∈ vonStaudtPrimes k :=
  (mem_vonStaudtPrimes_iff hk).2 ⟨Nat.prime_two, one_dvd _⟩

/-- For $k \ge 1$, the prime $3$ always lies in `vonStaudtPrimes k`. -/
theorem three_mem_vonStaudtPrimes {k : ℕ} (hk : 1 ≤ k) : 3 ∈ vonStaudtPrimes k :=
  (mem_vonStaudtPrimes_iff hk).2 ⟨Nat.prime_three, dvd_mul_right 2 k⟩

/-- Divisibility monotonicity of `vonStaudtPrimes`: if $1 \le k_1$ and $k_1 \mid k_2$, then
`vonStaudtPrimes k₁ ⊆ vonStaudtPrimes k₂`. -/
theorem vonStaudtPrimes_mono_dvd {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (h : k₁ ∣ k₂) :
    vonStaudtPrimes k₁ ⊆ vonStaudtPrimes k₂ := fun _ hp ↦ by
  rw [mem_vonStaudtPrimes_iff hk₁] at hp
  rw [mem_vonStaudtPrimes_iff hk₂]
  exact ⟨hp.1, dvd_trans hp.2 (mul_dvd_mul_left 2 h)⟩

/-- Concrete evaluation: `vonStaudtPrimes 1 = {2, 3}`. -/
theorem vonStaudtPrimes_one : vonStaudtPrimes 1 = {2, 3} := by
  rw [vonStaudtPrimes_def]; decide

/-- Concrete evaluation: `vonStaudtPrimes 6 = {2, 3, 5, 7, 13}`. -/
theorem vonStaudtPrimes_six : vonStaudtPrimes 6 = {2, 3, 5, 7, 13} := by
  rw [vonStaudtPrimes_def]; decide

/-- Negative membership witness: $5 \notin \mathrm{vonStaudtPrimes}(1)$. -/
theorem five_notMem_vonStaudtPrimes_one : 5 ∉ vonStaudtPrimes 1 := by
  rw [vonStaudtPrimes_one]; decide

/-- Negative membership witness: $11 \notin \mathrm{vonStaudtPrimes}(6)$. -/
theorem eleven_notMem_vonStaudtPrimes_six : 11 ∉ vonStaudtPrimes 6 := by
  rw [vonStaudtPrimes_six]; decide

private theorem prime_dvd_finset_prod_exists {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hdvd : p ∣ ∏ q ∈ s, q) : ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa only [Finset.prod_empty] using hdvd)).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨q, hq, hpq⟩ := ih hps; exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

/-- Complete von Staudt–Clausen theorem for every $k \in \mathbb{N}$:
1. $B_{2k} + \sum_{p \in S_k} 1 / p \in \mathbb{Z}$;
2. the reduced denominator of $B_{2k}$ equals $\prod_{p \in S_k} p$;
3. the reduced denominator of $B_{2k}$ is squarefree;
4. for $k \ge 1$ and any prime $p$, $p \mid \mathrm{den}(B_{2k}) \iff (p - 1) \mid 2k$. -/
theorem vonStaudtClausen_bernoulliDenominator_exact (k : ℕ) :
    (∃ m : ℤ, bernoulli (2 * k) + ∑ p ∈ vonStaudtPrimes k, (1 : ℚ) / p = m) ∧
      (bernoulli (2 * k)).den = ∏ p ∈ vonStaudtPrimes k, p ∧
      Squarefree (bernoulli (2 * k)).den ∧
      (1 ≤ k → ∀ p : ℕ, p.Prime → (p ∣ (bernoulli (2 * k)).den ↔ p - 1 ∣ 2 * k)) := by
  have hmain :=
    PaperLib.NumberTheory.BernoulliEulerMaclaurin.vonStaudtClausen_denominator_congruence k
  have hsq := PaperLib.NumberTheory.BernoulliEulerMaclaurin.squarefree_bernoulli_even_den k
  refine ⟨hmain.1, hmain.2, hsq, fun hk p hp ↦ ⟨fun hdvd ↦ ?_, fun hpk ↦ ?_⟩⟩
  · rw [hmain.2] at hdvd
    obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod_exists hp hdvd
    have hq_spec := (mem_vonStaudtPrimes_iff hk).mp hq_mem
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_spec.1).mp hpq
    simpa only [heq] using hq_spec.2
  · have : Fact p.Prime := ⟨hp⟩
    exact Bernoulli.dvd_den_bernoulli (by omega) hpk

/-- von Staudt–Clausen integrality: $B_{2k} + \sum_{p \in S_k} 1/p \in \mathbb{Z}$. -/
theorem bernoulli_even_add_sum_vonStaudtPrimes_int (k : ℕ) :
    ∃ m : ℤ, bernoulli (2 * k) + ∑ p ∈ vonStaudtPrimes k, (1 : ℚ) / p = m :=
  (vonStaudtClausen_bernoulliDenominator_exact k).1

/-- Exact von Staudt–Clausen denominator formula:
$\mathrm{den}(B_{2k}) = \prod_{p \in S_k} p$. -/
theorem bernoulli_even_den_eq_prod_vonStaudtPrimes (k : ℕ) :
    (bernoulli (2 * k)).den = ∏ p ∈ vonStaudtPrimes k, p :=
  (vonStaudtClausen_bernoulliDenominator_exact k).2.1

/-- The reduced denominator of $B_{2k}$ is squarefree. -/
theorem bernoulli_even_den_squarefree (k : ℕ) :
    Squarefree (bernoulli (2 * k)).den :=
  (vonStaudtClausen_bernoulliDenominator_exact k).2.2.1

/-- Prime divisibility criterion for the denominator of $B_{2k}$ ($k \ge 1$):
$p \mid \mathrm{den}(B_{2k}) \iff (p - 1) \mid 2k$. -/
theorem prime_dvd_bernoulli_even_den_iff {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    p ∣ (bernoulli (2 * k)).den ↔ p - 1 ∣ 2 * k :=
  (vonStaudtClausen_bernoulliDenominator_exact k).2.2.2 hk p hp

private theorem multiplicity_le_one_of_squarefree {p n : ℕ} (hp : p.Prime) (hsq : Squarefree n) :
    multiplicity p n ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hsq_dvd : p * p ∣ n := by
    simpa only [sq] using dvd_trans (Nat.pow_dvd_pow p hlt) (pow_multiplicity_dvd p n)
  exact hp.not_isUnit (hsq p hsq_dvd)

private theorem neg_one_le_padicValRat_of_squarefree_den {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hsq : Squarefree q.den) : -1 ≤ padicValRat p q := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [padicValRat_def]
    have hden_le : (multiplicity p q.den : ℤ) ≤ 1 := by
      exact_mod_cast multiplicity_le_one_of_squarefree Fact.out hsq
    have : (0 : ℤ) ≤ padicValInt p q.num := Nat.cast_nonneg _
    linarith

/-- Universal von Staudt–Clausen $p$-adic valuation lower bound: for every prime $p$ and every
$n \in \mathbb{N}$, $\mathrm{ord}_p(B_n) \ge -1$. -/
theorem bernoulli_padicValRat_ge_neg_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    -1 ≤ padicValRat p (bernoulli n) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact neg_one_le_padicValRat_of_squarefree_den (bernoulli_even_den_squarefree k)
  · rcases eq_or_ne k 0 with rfl | hk
    · refine neg_one_le_padicValRat_of_squarefree_den ?_
      rw [bernoulli_one]; norm_num [Nat.prime_two.squarefree]
    · simp [bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)]

/-- Universal factorial bound on Bernoulli denominators: for every $m \in \mathbb{N}$,
$\mathrm{den}(B_m) \mid (m + 1)!$. -/
theorem bernoulli_den_dvd_factorial_succ (m : ℕ) : (bernoulli m).den ∣ Nat.factorial (m + 1) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [(vonStaudtClausen_bernoulliDenominator_exact k).2.1]
    have hpair : ((vonStaudtPrimes k : Finset ℕ) : Set ℕ).Pairwise
        (fun p q ↦ IsCoprime (p : ℤ) (q : ℤ)) := fun p hp q hq hpq ↦
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (prime_of_mem_vonStaudtPrimes hp)
        (prime_of_mem_vonStaudtPrimes hq)).mpr hpq)
    have hprod : (∏ p ∈ vonStaudtPrimes k, (p : ℤ)) ∣ ((2 * k + 1).factorial : ℤ) :=
      Finset.prod_dvd_of_coprime hpair fun p hp ↦ Int.natCast_dvd_natCast.mpr
        (Nat.dvd_factorial (prime_of_mem_vonStaudtPrimes hp).pos
          (by rw [vonStaudtPrimes_def, Finset.mem_filter, Finset.mem_range] at hp; omega))
    exact Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_prod] using hprod)
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [bernoulli_one]; norm_num
    · rw [bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)]; simp

/-! ### Part 2: Voronoi's Congruence via Faulhaber's Power-Sum Formula -/

private theorem den_mul_rat_eq_num (q : ℚ) : (q.den : ℚ) * q = (q.num : ℚ) := by
  have h0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  calc
    (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den]
    _ = (q.num : ℚ) := mul_div_cancel₀ _ h0

private theorem padic_norm_ratCast_eq_zpow {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    ‖(q : ℚ_[p])‖ = (p : ℝ) ^ (-padicValRat p q) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hq), Padic.valuation_ratCast]

private theorem padic_norm_ratCast_le_zpow_iff {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0)
    (a : ℤ) : ‖(q : ℚ_[p])‖ ≤ (p : ℝ) ^ (-a) ↔ a ≤ padicValRat p q := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [padic_norm_ratCast_eq_zpow hq, zpow_le_zpow_iff_right₀ hp1]; omega

private theorem rat_coprime_den_and_pow_dvd_num_of_padic_norm_le {p a : ℕ} [Fact p.Prime] {q : ℚ}
    (hnorm : ‖(q : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(a : ℤ))) :
    Nat.Coprime q.den p ∧ ((p ^ a : ℕ) : ℤ) ∣ q.num := by
  have hp : p.Prime := Fact.out
  by_cases hq : q = 0
  · subst hq; simp
  · have hval : (a : ℤ) ≤ padicValRat p q :=
      (padic_norm_ratCast_le_zpow_iff hq (a : ℤ)).mp hnorm
    rw [padicValRat_def] at hval
    have hndvd_den : ¬ p ∣ q.den := by
      intro hdvd_den
      have hndvd_num : ¬ p ∣ q.num.natAbs := fun hdvd_num ↦
        hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hdvd_num hdvd_den)
      have hnum0 : padicValInt p q.num = 0 := by
        rw [padicValInt, multiplicity_eq_zero_of_not_dvd hndvd_num]
      have hden_pos : 1 ≤ multiplicity p q.den := one_le_multiplicity_of_dvd q.den_nz hdvd_den
      omega
    have hden0 : multiplicity p q.den = 0 := multiplicity_eq_zero_of_not_dvd hndvd_den
    rw [hden0] at hval
    have hle_nat : a ≤ multiplicity p q.num.natAbs := by
      exact_mod_cast (by simpa only [padicValInt, Nat.cast_zero, sub_zero] using hval :
        (a : ℤ) ≤ (multiplicity p q.num.natAbs : ℤ))
    exact ⟨(hp.coprime_iff_not_dvd.mpr hndvd_den).symm,
      Int.natCast_dvd.mpr (dvd_trans (Nat.pow_dvd_pow p hle_nat) (pow_multiplicity_dvd _ _))⟩

private theorem padic_norm_natCast_le_one {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖(n : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (n : ℤ)

private theorem padic_norm_intCast_le_zpow_of_dvd {p a : ℕ} [Fact p.Prime] {z : ℤ}
    (hdvd : ((p ^ a : ℕ) : ℤ) ∣ z) : ‖(z : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by
  rcases hdvd with ⟨t, rfl⟩
  push_cast
  rw [norm_mul, norm_pow, Padic.norm_p]
  have ht : ‖(t : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one t
  calc
    ((p : ℝ)⁻¹) ^ a * ‖(t : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ a * 1 := by gcongr
    _ = (p : ℝ) ^ (-(a : ℤ)) := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]

private theorem padic_norm_intCast_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] {z : ℤ}
    (hndvd : ¬ (p : ℤ) ∣ z) : ‖(z : ℚ_[p])‖ = 1 := by
  have hz0 : z ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero _)
  have hval : padicValRat p (z : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt,
      multiplicity_eq_zero_of_not_dvd (fun h ↦ hndvd (Int.natCast_dvd.mpr h))]
    rfl
  rw [← Rat.cast_intCast (α := ℚ_[p]), padic_norm_ratCast_eq_zpow (Int.cast_ne_zero.mpr hz0),
    hval, neg_zero, zpow_zero]

private theorem padic_norm_natCast_eq_zpow {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-(multiplicity p n : ℤ)) := by
  rw [← Rat.cast_natCast (α := ℚ_[p]), padic_norm_ratCast_eq_zpow (Nat.cast_ne_zero.mpr hn),
    padicValRat.of_nat]

private theorem padic_norm_natCast_le_zpow_of_dvd {p a n : ℕ} [Fact p.Prime] (hdvd : p ^ a ∣ n) :
    ‖(n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by
  simpa using padic_norm_intCast_le_zpow_of_dvd (p := p) (a := a) (z := (n : ℤ))
    (Int.natCast_dvd_natCast.mpr hdvd)

private theorem padic_norm_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ_[p]) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) :
    ‖∑ i ∈ s, f i‖ ≤ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, norm_zero] using hR
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (Padic.nonarchimedean _ _) (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private theorem padic_norm_bernoulli_le {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖(bernoulli n : ℚ_[p])‖ ≤ (p : ℝ) ^ (1 : ℤ) := by
  by_cases h0 : bernoulli n = 0
  · simp only [h0, Rat.cast_zero, norm_zero]; positivity
  · simpa only [neg_neg] using
      (padic_norm_ratCast_le_zpow_iff h0 (-1)).mpr (bernoulli_padicValRat_ge_neg_one p n)

private theorem add_three_le_two_pow {r : ℕ} (hr : 3 ≤ r) : r + 3 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

private theorem multiplicity_add_three_le {p m : ℕ} (hp : p.Prime) (hm : 5 ≤ m) :
    multiplicity p m + 3 ≤ m := by
  set r := multiplicity p m
  by_cases hr : r ≤ 2
  · omega
  · have h2r : r + 3 ≤ 2 ^ r := add_three_le_two_pow (by omega)
    have h2p : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
    have hpm : p ^ r ≤ m := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p m)
    omega

private theorem faulhaber_term_bound_step {p : ℕ} [Fact p.Prime]
    {Q c m N i : ℕ} {eQ eT : ℤ} (hQ : ‖(Q : ℚ_[p])‖ ≤ (p : ℝ) ^ (-eQ))
    (hm0 : m ≠ 0) (hN0 : N ≠ 0)
    (hexp : (1 : ℤ) - eQ + (multiplicity p m : ℤ) - (m : ℤ) * (multiplicity p N : ℤ) ≤ -eT) :
    ‖(((Q : ℚ) * (c : ℚ) * bernoulli i * (N : ℚ) ^ m / (m : ℚ) : ℚ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-eT) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hN_norm : ‖(N : ℚ_[p]) ^ m‖ = (p : ℝ) ^ (-((m : ℤ) * (multiplicity p N : ℤ))) := by
    rw [norm_pow, padic_norm_natCast_eq_zpow hN0, ← zpow_natCast, ← zpow_mul]; congr 1; ring
  have hm_norm : ‖(m : ℚ_[p])‖ = (p : ℝ) ^ (-(multiplicity p m : ℤ)) :=
    padic_norm_natCast_eq_zpow hm0
  have hc : ‖(c : ℚ_[p])‖ ≤ 1 := padic_norm_natCast_le_one c
  have hB : ‖(bernoulli i : ℚ_[p])‖ ≤ (p : ℝ) ^ (1 : ℤ) := padic_norm_bernoulli_le i
  have hnorm_eq :
      ‖(((Q : ℚ) * (c : ℚ) * bernoulli i * (N : ℚ) ^ m / (m : ℚ) : ℚ) : ℚ_[p])‖ =
        ‖(Q : ℚ_[p])‖ * ‖(c : ℚ_[p])‖ * ‖(bernoulli i : ℚ_[p])‖ * ‖(N : ℚ_[p]) ^ m‖ /
          ‖(m : ℚ_[p])‖ := by push_cast; simp only [norm_div, norm_mul]
  rw [hnorm_eq, hN_norm, hm_norm]
  refine le_trans (div_le_div_of_nonneg_right (by gcongr : ‖(Q : ℚ_[p])‖ * ‖(c : ℚ_[p])‖ *
      ‖(bernoulli i : ℚ_[p])‖ * (p : ℝ) ^ (-((m : ℤ) * (multiplicity p N : ℤ))) ≤
      (p : ℝ) ^ (-eQ) * 1 * (p : ℝ) ^ (1 : ℤ) *
        (p : ℝ) ^ (-((m : ℤ) * (multiplicity p N : ℤ)))) (by positivity)) ?_
  have hsimp : (p : ℝ) ^ (-eQ) * 1 * (p : ℝ) ^ (1 : ℤ) *
        (p : ℝ) ^ (-((m : ℤ) * (multiplicity p N : ℤ))) / (p : ℝ) ^ (-(multiplicity p m : ℤ)) =
      (p : ℝ) ^ ((1 : ℤ) - eQ + (multiplicity p m : ℤ) - (m : ℤ) * (multiplicity p N : ℤ)) := by
    rw [mul_one, ← zpow_add₀ hp_pos.ne', ← zpow_add₀ hp_pos.ne', ← zpow_sub₀ hp_pos.ne']
    congr 1; ring
  rw [hsimp, zpow_le_zpow_iff_right₀ hp1]; exact hexp

private theorem faulhaber_term_padic_norm_le {p k N i : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hpN : p ∣ N) (hi : i < 2 * k) :
    ‖((((bernoulli (2 * k)).den : ℚ) * ((2 * k).choose i : ℚ) * bernoulli i *
        (N : ℚ) ^ (2 * k + 1 - i) / ((2 * k + 1 - i : ℕ) : ℚ) : ℚ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-((2 * multiplicity p N : ℕ) : ℤ)) := by
  set Q : ℕ := (bernoulli (2 * k)).den
  set m : ℕ := 2 * k + 1 - i
  set v : ℕ := multiplicity p N
  have hp : p.Prime := Fact.out
  have hN0 : N ≠ 0 := by omega
  have hv1 : 1 ≤ v := one_le_multiplicity_of_dvd hN0 hpN
  have hm2 : 2 ≤ m := by omega
  have hm0 : m ≠ 0 := by omega
  have hQ0 : ‖(Q : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(0 : ℤ)) := by
    simpa only [neg_zero, zpow_zero] using padic_norm_natCast_le_one (p := p) Q
  by_cases hm_eq2 : m = 2
  · by_cases hk1 : k = 1
    · subst hk1
      have hi1 : i = 1 := by omega
      subst hi1
      have hq_eq : (Q : ℚ) * ((2 * 1).choose 1 : ℚ) * bernoulli 1 * (N : ℚ) ^ m / (m : ℚ) =
          ((-3 : ℤ) : ℚ) * (N : ℚ) ^ 2 := by
        rw [show Q = 6 from PaperLib.NumberTheory.BernoulliEulerMaclaurin.bernoulli_two_den,
          hm_eq2, bernoulli_one]; norm_num [Nat.choose]; ring
      rw [hq_eq, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast, norm_mul,
        norm_pow, padic_norm_natCast_eq_zpow hN0, ← zpow_natCast, ← zpow_mul,
        show -(multiplicity p N : ℤ) * ((2 : ℕ) : ℤ) =
          -((2 * v : ℕ) : ℤ) by rw [Nat.cast_mul]; ring]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (Padic.norm_int_le_one (p := p) (-3))
        (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (-((2 * v : ℕ) : ℤ)))
    · have hB0 : bernoulli i = 0 := bernoulli_eq_zero_of_odd ⟨k - 1, by omega⟩ (by omega)
      simp only [hB0, mul_zero, zero_mul, zero_div, Rat.cast_zero, norm_zero]; positivity
  · by_cases hm_eq3 : m = 3
    · by_cases hp3 : p = 3
      · have h3dvd : p ^ 1 ∣ Q := by
          rw [pow_one, hp3]; exact Bernoulli.dvd_den_bernoulli (p := 3) (by omega) (by norm_num)
        refine faulhaber_term_bound_step (eQ := 1)
          (by simpa only [Nat.cast_one] using padic_norm_natCast_le_zpow_of_dvd h3dvd) hm0 hN0 ?_
        rw [show multiplicity p m =
          1 by rw [hm_eq3, hp3]; exact Nat.multiplicity_self (by norm_num),
          hm_eq3, Nat.cast_mul]; norm_num; omega
      · have hndvd3 : ¬ p ∣ 3 := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
        refine faulhaber_term_bound_step (eQ := 0) hQ0 hm0 hN0 ?_
        rw [show multiplicity p m = 0 by rw [hm_eq3]; exact multiplicity_eq_zero_of_not_dvd hndvd3,
          hm_eq3, Nat.cast_mul]; norm_num; omega
    · by_cases hm_eq4 : m = 4
      · by_cases hp2 : p = 2
        · have h2dvd : p ^ 1 ∣ Q := by
            rw [pow_one, hp2]; exact Bernoulli.dvd_den_bernoulli (p := 2) (by omega) (by norm_num)
          have hval4 : multiplicity p m = 2 := by
            rw [hm_eq4, hp2, show (4 : ℕ) = 2 ^ 2 by norm_num]
            exact Nat.multiplicity_prime_pow (p := 2) 2
          refine faulhaber_term_bound_step (eQ := 1)
            (by simpa only [Nat.cast_one] using padic_norm_natCast_le_zpow_of_dvd h2dvd) hm0 hN0 ?_
          rw [hval4, hm_eq4, Nat.cast_mul]; norm_num; omega
        · have hndvd4 : ¬ p ∣ 4 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (hp.dvd_of_dvd_pow (by simpa only [show (4 : ℕ) = 2 ^ 2 by norm_num] using h)))
          refine faulhaber_term_bound_step (eQ := 0) hQ0 hm0 hN0 ?_
          rw [show multiplicity p m =
            0 by rw [hm_eq4]; exact multiplicity_eq_zero_of_not_dvd hndvd4,
            hm_eq4, Nat.cast_mul]; norm_num; omega
      · have hval_le : multiplicity p m + 3 ≤ m := multiplicity_add_three_le hp (by omega)
        refine faulhaber_term_bound_step (eQ := 0) hQ0 hm0 hN0 ?_
        have hmv_ge : (m - 2) * 1 ≤ (m - 2) * v := Nat.mul_le_mul_left (m - 2) hv1
        have hmv_split : m * v = (m - 2) * v + 2 * v := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hm2]
        have hint : (1 : ℤ) + (multiplicity p m : ℤ) + ((2 * v : ℕ) : ℤ) ≤
            (m : ℤ) * (v : ℤ) := by
          exact_mod_cast (show 1 + multiplicity p m + 2 * v ≤ m * v by omega)
        linarith

private theorem faulhaber_diff_rat_eq (k N : ℕ) :
    ((((bernoulli (2 * k)).den : ℤ) * (∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k)) -
        (bernoulli (2 * k)).num * (N : ℤ) : ℤ) : ℚ) =
      ∑ i ∈ Finset.range (2 * k),
        ((bernoulli (2 * k)).den : ℚ) * ((2 * k).choose i : ℚ) * bernoulli i *
          (N : ℚ) ^ (2 * k + 1 - i) / ((2 * k + 1 - i : ℕ) : ℚ) := by
  have hfaul := sum_range_pow N (2 * k)
  rw [Finset.sum_range_succ] at hfaul
  have hlast : bernoulli (2 * k) * (((2 * k + 1).choose (2 * k) : ℕ) : ℚ) *
      (N : ℚ) ^ (2 * k + 1 - 2 * k) / (((2 * k : ℕ) : ℚ) + 1) = bernoulli (2 * k) * (N : ℚ) := by
    have hne : (((2 * k : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.choose_succ_self_right (2 * k), show 2 * k + 1 - 2 * k = 1 by omega, pow_one,
      Nat.cast_add, Nat.cast_one]; field_simp [hne]
  have hcast : ((((bernoulli (2 * k)).den : ℤ) * (∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k)) -
        (bernoulli (2 * k)).num * (N : ℤ) : ℤ) : ℚ) =
      ((bernoulli (2 * k)).den : ℚ) * (∑ j ∈ Finset.range N, (j : ℚ) ^ (2 * k)) -
        ((bernoulli (2 * k)).num : ℚ) * (N : ℚ) := by push_cast; rfl
  rw [hcast, hfaul, hlast, mul_add, ← mul_assoc, den_mul_rat_eq_num, add_sub_cancel_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hident : ((2 * k).choose i : ℚ) * (((2 * k : ℕ) : ℚ) + 1) =
      ((2 * k + 1).choose i : ℚ) * ((2 * k + 1 - i : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_mul_succ_eq (2 * k) i
  have h1 : (((2 * k : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((2 * k + 1 - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratio : ((2 * k + 1).choose i : ℚ) / (((2 * k : ℕ) : ℚ) + 1) =
      ((2 * k).choose i : ℚ) / ((2 * k + 1 - i : ℕ) : ℚ) := by
    rw [div_eq_div_iff h1 h2]; linarith
  have hlhs : ((bernoulli (2 * k)).den : ℚ) * (bernoulli i * ((2 * k + 1).choose i : ℚ) *
      (N : ℚ) ^ (2 * k + 1 - i) / (((2 * k : ℕ) : ℚ) + 1)) =
      ((bernoulli (2 * k)).den : ℚ) * bernoulli i * (N : ℚ) ^ (2 * k + 1 - i) *
        (((2 * k + 1).choose i : ℚ) / (((2 * k : ℕ) : ℚ) + 1)) := by ring
  rw [hlhs, hratio]; ring

private theorem faulhaber_diff_prime_pow_dvd {k N p e : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hp : p.Prime) (hpe : p ^ e ∣ N ^ 2) :
    p ^ e ∣ (((bernoulli (2 * k)).den : ℤ) * (∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k)) -
      (bernoulli (2 * k)).num * (N : ℤ)).natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases he0 : e = 0
  · subst he0; simp
  · have hpN : p ∣ N := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p he0) hpe)
    have he_le : e ≤ 2 * multiplicity p N := by
      have hle := (multiplicity_dvd_iff_le (pow_ne_zero 2 (by omega))).mp hpe
      rwa [Nat.multiplicity_pow N 2] at hle
    set D : ℤ := ((bernoulli (2 * k)).den : ℤ) * (∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k)) -
      (bernoulli (2 * k)).num * (N : ℤ)
    have hnorm_D : ‖((D : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((2 * multiplicity p N : ℕ) : ℤ)) := by
      rw [faulhaber_diff_rat_eq k N, Rat.cast_sum]
      exact padic_norm_sum_le (Finset.range (2 * k)) _ (by positivity)
        fun i hi ↦ faulhaber_term_padic_norm_le hk hN hpN (Finset.mem_range.mp hi)
    exact dvd_trans (Nat.pow_dvd_pow p he_le) (Int.natCast_dvd.mp
      (by simpa only [Rat.num_intCast] using (rat_coprime_den_and_pow_dvd_num_of_padic_norm_le
        hnorm_D).2))

/-- Faulhaber's power-sum congruence modulo $N^2$: for all $k \ge 1$ and $N \ge 1$,
$\mathrm{den}(B_{2k}) \sum_{j=0}^{N-1} j^{2k} \equiv \mathrm{num}(B_{2k}) \cdot N \pmod{N^2}$. -/
theorem faulhaber_powerSum_mod_sq {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    ((bernoulli (2 * k)).den : ℤ) * (∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k)) ≡
      (bernoulli (2 * k)).num * (N : ℤ) [ZMOD ((N : ℤ) ^ 2)] := by
  have hN2_dvd : (N ^ 2 : ℕ) ∣ (((bernoulli (2 * k)).den : ℤ) *
      (∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k)) - (bernoulli (2 * k)).num * (N : ℤ)).natAbs := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun p e hp hpe ↦ faulhaber_diff_prime_pow_dvd hk hN hp hpe
  exact Int.modEq_iff_dvd.mpr (by
    simpa only [neg_sub, Nat.cast_pow] using dvd_neg.mpr (Int.natCast_dvd.mpr hN2_dvd))

private theorem multiplicity_add_four_le {p m : ℕ} (hp : 5 ≤ p) (hm : 5 ≤ m) :
    multiplicity p m + 4 ≤ m := by
  set r := multiplicity p m
  rcases le_or_gt r 1 with hr1 | hr2
  · by_cases hr0 : r = 0
    · omega
    · have hpm : p ≤ m := by
        rw [← pow_one p]
        exact Nat.le_of_dvd (by omega)
          (dvd_trans (Nat.pow_dvd_pow p (by omega : 1 ≤ r)) (pow_multiplicity_dvd p m))
      omega
  · have h5r : r + 4 ≤ 5 ^ r := by
      induction r, (by omega : 2 ≤ r) using Nat.le_induction with
      | base => norm_num
      | succ k _ ih => rw [pow_succ]; omega
    exact le_trans h5r (le_trans (Nat.pow_le_pow_left hp r)
      (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p m)))

/-- Faulhaber's power-sum congruence modulo $p^3$: for any prime $p \ge 5$ and $k \ge 2$ with
$(p - 1) \nmid (2k - 2)$,
$\mathrm{den}(B_{2k}) \sum_{j=0}^{p-1} j^{2k} \equiv \mathrm{num}(B_{2k}) \cdot p \pmod{p^3}$. -/
theorem faulhaber_powerSum_mod_cube {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 2 ≤ k)
    (hndvd : ¬ (p - 1) ∣ 2 * k - 2) :
    ((bernoulli (2 * k)).den : ℤ) * (∑ j ∈ Finset.range p, (j : ℤ) ^ (2 * k)) ≡
      (bernoulli (2 * k)).num * (p : ℤ) [ZMOD ((p : ℤ) ^ 3)] := by
  have : Fact p.Prime := ⟨hp⟩
  set D : ℤ := ((bernoulli (2 * k)).den : ℤ) * (∑ j ∈ Finset.range p, (j : ℤ) ^ (2 * k)) -
    (bernoulli (2 * k)).num * (p : ℤ)
  have hQ0 : ‖((bernoulli (2 * k)).den : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(0 : ℤ)) := by
    simpa using padic_norm_natCast_le_one (p := p) (bernoulli (2 * k)).den
  have hp_mult : multiplicity p p = 1 := Nat.multiplicity_self hp.one_lt
  have hnorm_D : ‖((D : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(3 : ℤ)) := by
    rw [faulhaber_diff_rat_eq k p, Rat.cast_sum]
    refine padic_norm_sum_le (Finset.range (2 * k)) _ (by positivity) fun i hi ↦ ?_
    have hi_lt : i < 2 * k := Finset.mem_range.mp hi
    set m : ℕ := 2 * k + 1 - i
    by_cases hm2 : m = 2
    · have hB0 : bernoulli i = 0 := bernoulli_eq_zero_of_odd ⟨k - 1, by omega⟩ (by omega)
      simp [hB0]
    · by_cases hm3 : m = 3
      · have hnd_den : ¬ p ∣ (bernoulli (2 * (k - 1))).den := fun hd ↦ hndvd (by
          rw [show 2 * k - 2 = 2 * (k - 1) by omega]
          exact ((vonStaudtClausen_bernoulliDenominator_exact (k - 1)).2.2.2 (by omega) p hp).mp hd)
        have hB_le : ‖(bernoulli i : ℚ_[p])‖ ≤ 1 := by
          rw [show i = 2 * (k - 1) by omega]
          by_cases h0 : bernoulli (2 * (k - 1)) = 0
          · simp [h0]
          · rw [← zpow_zero (p : ℝ), ← neg_zero, padic_norm_ratCast_le_zpow_iff h0 0,
              padicValRat_def, multiplicity_eq_zero_of_not_dvd hnd_den, Nat.cast_zero, sub_zero]
            exact Nat.cast_nonneg _
        have hm_norm : ‖(m : ℚ_[p])‖ = 1 := by
          simpa [hm3] using padic_norm_intCast_eq_one_of_not_dvd (p := p) (z := 3)
            (fun hd ↦ by have := Nat.le_of_dvd (by decide) (Int.natCast_dvd.mp hd); omega)
        have hp_norm : ‖(p : ℚ_[p]) ^ m‖ = (p : ℝ) ^ (-(3 : ℤ)) := by
          rw [norm_pow, Padic.norm_p, hm3, inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
        push_cast; rw [norm_div, norm_mul, norm_mul, norm_mul, hm_norm, hp_norm, div_one]
        have h1 : ‖((bernoulli (2 * k)).den : ℚ_[p])‖ ≤ 1 := padic_norm_natCast_le_one _
        have h2 : ‖(((2 * k).choose i : ℕ) : ℚ_[p])‖ ≤ 1 := padic_norm_natCast_le_one _
        calc ‖((bernoulli (2 * k)).den : ℚ_[p])‖ * ‖(((2 * k).choose i : ℕ) : ℚ_[p])‖ *
              ‖(bernoulli i : ℚ_[p])‖ * (p : ℝ) ^ (-(3 : ℤ))
            ≤ 1 * 1 * 1 * (p : ℝ) ^ (-(3 : ℤ)) := by gcongr
          _ = (p : ℝ) ^ (-(3 : ℤ)) := by ring
      · by_cases hm4 : m = 4
        · have hm4_val : multiplicity p m = 0 := hm4 ▸ multiplicity_eq_zero_of_not_dvd
            (fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega)
          exact faulhaber_term_bound_step (eQ := 0) (eT := 3) hQ0 (by omega) hp.ne_zero
            (by rw [hm4_val, hp_mult, hm4]; norm_num)
        · have hm5_val := multiplicity_add_four_le hp5 (by omega : 5 ≤ m)
          exact faulhaber_term_bound_step (eQ := 0) (eT := 3) hQ0 (by omega) hp.ne_zero
            (by rw [hp_mult]; omega)
  have hdvd := (rat_coprime_den_and_pow_dvd_num_of_padic_norm_le hnorm_D).2
  rw [Rat.num_intCast, Nat.cast_pow] at hdvd; dsimp only [D] at hdvd
  exact Int.modEq_iff_dvd.mpr (by simpa only [neg_sub] using dvd_neg.mpr hdvd)

/-- Power-sum divisibility criterion modulo $p^2$ and $p^3$: for prime $p$, $k \ge 2$,
$2k + 3 \le p$, and $e \le 2$,
$p^e \mid \mathrm{num}(B_{2k}) \iff p^{e + 1} \mid \sum_{j = 0}^{p - 1} j^{2k}$. -/
theorem pow_dvd_num_bernoulli_iff_pow_dvd_powerSum {p k e : ℕ} (hp : p.Prime)
    (hk : 2 ≤ k) (hpk : 2 * k + 3 ≤ p) (he : e ≤ 2) :
    ((p ^ e : ℕ) : ℤ) ∣ (bernoulli (2 * k)).num ↔
      p ^ (e + 1) ∣ ∑ j ∈ Finset.range p, j ^ (2 * k) := by
  have hmod := faulhaber_powerSum_mod_cube hp (by omega) hk fun hd ↦ by
    have := Nat.le_of_dvd (by omega) hd; omega
  have hpe : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((p : ℤ) ^ 3) := by
    simpa only [Nat.cast_pow] using Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (by omega))
  have hdvd_diff := dvd_trans hpe (Int.modEq_iff_dvd.mp hmod)
  have hQ_cop : Nat.Coprime (p ^ (e + 1)) (bernoulli (2 * k)).den :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega)
        (((vonStaudtClausen_bernoulliDenominator_exact k).2.2.2 (by omega) p hp).mp hd)
      omega).pow_left (e + 1)
  have hnat_iff : p ^ (e + 1) ∣ ∑ j ∈ Finset.range p, j ^ (2 * k) ↔ ((p ^ (e + 1) : ℕ) : ℤ) ∣
      ((bernoulli (2 * k)).den : ℤ) * (∑ j ∈ Finset.range p, (j : ℤ) ^ (2 * k)) := by
    rw [← hQ_cop.dvd_mul_left, ← Int.natCast_dvd_natCast]; push_cast; rfl
  have hp_iff : ((p ^ e : ℕ) : ℤ) ∣ (bernoulli (2 * k)).num ↔
      ((p ^ (e + 1) : ℕ) : ℤ) ∣ (bernoulli (2 * k)).num * (p : ℤ) := by
    rw [Nat.pow_succ, Nat.cast_mul]
    exact (mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hp.ne_zero)).symm
  rw [hp_iff, hnat_iff]
  exact ⟨fun h ↦ by simpa only [sub_sub_cancel] using dvd_sub h hdvd_diff,
    fun h ↦ by simpa only [sub_add_cancel] using dvd_add hdvd_diff h⟩

private theorem multiplicity_eq_one_of_bounds {p n : ℕ} (hp : p ≠ 1)
    (hd1 : p ∣ n) (hnd2 : ¬ (p ^ 2 ∣ n)) : multiplicity p n = 1 := by
  have hnz : n ≠ 0 := fun hz ↦ hnd2 (hz ▸ dvd_zero _)
  exact le_antisymm (by by_contra hgt; exact hnd2 ((Nat.pow_dvd_iff_le_multiplicity hp hnz).mpr
    (by omega))) ((Nat.pow_dvd_iff_le_multiplicity hp hnz).mp (by simpa using hd1))

private theorem rat_div_nat_num_dvd (b : ℚ) {m : ℕ} (hm : m ≠ 0) :
    (b / (m : ℚ)).num.natAbs ∣ b.num.natAbs ∧ b.num.natAbs ∣ m * (b / (m : ℚ)).num.natAbs := by
  let qB : ℚ := b / (m : ℚ)
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hq1 : (b.num : ℚ) * (qB.den : ℚ) = (m : ℚ) * (qB.num : ℚ) * (b.den : ℚ) := by
    rw [← Rat.mul_den_eq_num b, ← Rat.mul_den_eq_num qB,
      show b = (m : ℚ) * qB by dsimp [qB]; field_simp]; ring
  have habs : b.num.natAbs * qB.den = (m * qB.num.natAbs) * b.den := by
    simpa [Int.natAbs_mul, mul_assoc] using congr_arg Int.natAbs
      (by exact_mod_cast hq1 : b.num * (qB.den : ℤ) = (m : ℤ) * qB.num * b.den)
  exact ⟨qB.reduced.dvd_of_dvd_mul_right ⟨m * b.den, by rw [habs]; ring⟩,
    b.reduced.dvd_of_dvd_mul_right ⟨qB.den, by rw [← habs]⟩⟩

private theorem bernoulli_num_dvd_of_powerSum {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : 2 * k + 3 ≤ p) (hSq : p ^ 2 ∣ ∑ j ∈ Finset.range p, j ^ (2 * k))
    (hCb : ¬ (p ^ 3 ∣ ∑ j ∈ Finset.range p, j ^ (2 * k))) :
    p ∣ (bernoulli (2 * k)).num.natAbs ∧ ¬ (p ^ 2 ∣ (bernoulli (2 * k)).num.natAbs) :=
  ⟨Int.natCast_dvd.mp (by simpa using
      (pow_dvd_num_bernoulli_iff_pow_dvd_powerSum hp hk hpk (e := 1) (by decide)).mpr hSq),
    fun h ↦ hCb ((pow_dvd_num_bernoulli_iff_pow_dvd_powerSum hp hk hpk (e := 2) (by decide)).mp
      (Int.natCast_dvd.mpr h))⟩

/-- Multiplicity-one irregularity criterion for $\mathrm{num}(B_{2k})$. -/
theorem multiplicity_bernoulli_num_eq_one_of_powerSum {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : 2 * k + 3 ≤ p) (hSq : p ^ 2 ∣ ∑ j ∈ Finset.range p, j ^ (2 * k))
    (hCb : ¬ (p ^ 3 ∣ ∑ j ∈ Finset.range p, j ^ (2 * k))) :
    multiplicity p (bernoulli (2 * k)).num.natAbs = 1 := by
  have h := bernoulli_num_dvd_of_powerSum hp hk hpk hSq hCb
  exact multiplicity_eq_one_of_bounds hp.ne_one h.1 h.2

/-- Multiplicity-one irregularity criterion for $\mathrm{num}(B_{2k} / (2k))$. -/
theorem multiplicity_bernoulli_div_eq_one_of_powerSum {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : 2 * k + 3 ≤ p) (hSq : p ^ 2 ∣ ∑ j ∈ Finset.range p, j ^ (2 * k))
    (hCb : ¬ (p ^ 3 ∣ ∑ j ∈ Finset.range p, j ^ (2 * k))) :
    multiplicity p ((bernoulli (2 * k) / ((2 * k : ℕ) : ℚ)).num.natAbs) = 1 := by
  have h := bernoulli_num_dvd_of_powerSum hp hk hpk hSq hCb
  have hrel := rat_div_nat_num_dvd (bernoulli (2 * k)) (by omega : 2 * k ≠ 0)
  have hcop : Nat.Coprime p (2 * k) := hp.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := Nat.le_of_dvd (by omega) hd; omega
  exact multiplicity_eq_one_of_bounds hp.ne_one
    (hcop.dvd_of_dvd_mul_left (dvd_trans h.1 hrel.2)) (fun hc ↦ h.2 (dvd_trans hc hrel.1))

private theorem intModEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem add_mul_pow_modEq_sq (r q N : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (r + N * q) ^ n ≡ r ^ n + (n : ℤ) * r ^ (n - 1) * (N * q) [ZMOD N ^ 2] := by
  induction n, hn using Nat.le_induction with
  | base => simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]; rfl
  | succ m hm ih =>
    have hmul := ih.mul_right (r + N * q)
    rw [← pow_succ] at hmul
    refine hmul.trans (Int.modEq_iff_dvd.mpr ⟨-((m : ℤ) * r ^ (m - 1) * q ^ 2), ?_⟩)
    have hpow : r ^ (m - 1) * r = r ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [show m + 1 - 1 = m by omega, pow_succ]; push_cast
    calc
      r ^ m * r + ((m : ℤ) + 1) * r ^ m * (N * q) -
          (r ^ m + (m : ℤ) * r ^ (m - 1) * (N * q)) * (r + N * q) =
        (m : ℤ) * (r ^ m - r ^ (m - 1) * r) * (N * q) +
          N ^ 2 * (-((m : ℤ) * r ^ (m - 1) * q ^ 2)) := by ring
      _ = N ^ 2 * (-((m : ℤ) * r ^ (m - 1) * q ^ 2)) := by
        rw [hpow, sub_self, mul_zero, zero_mul, zero_add]

private theorem sum_Ico_mod_pow_eq {N a n : ℕ} (hN : 1 ≤ N) (hcop : Nat.Coprime a N) :
    ∑ j ∈ Finset.Ico 1 N, ((a * j % N : ℕ) : ℤ) ^ n =
      ∑ j ∈ Finset.Ico 1 N, (j : ℤ) ^ n := by
  have hmaps : Set.MapsTo (fun j ↦ a * j % N) (Finset.Ico 1 N : Set ℕ) (Finset.Ico 1 N) := by
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_Ico] at hj ⊢
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_contra h0
    have hdvd : N ∣ a * j := Nat.dvd_of_mod_eq_zero (by omega)
    have hle : N ≤ j := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left hdvd)
    omega
  have hinj : Set.InjOn (fun j ↦ a * j % N) (Finset.Ico 1 N : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
    have hmod' : j₁ ≡ j₂ [MOD N] := Nat.ModEq.cancel_left_of_coprime hcop.symm heq
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hj₁.2, Nat.mod_eq_of_lt hj₂.2] at hmod'
  have hsurj := Finset.surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl
  refine Finset.sum_bij (fun j _ ↦ a * j % N) (fun j hj ↦ hmaps hj)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ hinj hj₁ hj₂ heq) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨j, hj, rfl⟩ := hsurj hb; exact ⟨j, hj, rfl⟩

/-- Voronoi's congruence (1890) for Bernoulli numbers: for all $k \ge 1$, $N \ge 1$, and
$a \in \mathbb{N}$ coprime to $N$,
$(a^{2k} - 1)\,\mathrm{num}(B_{2k}) \equiv 2k\,a^{2k-1}\,\mathrm{den}(B_{2k})
\sum_{j=1}^{N-1} j^{2k-1} \lfloor aj / N \rfloor \pmod{N}$. -/
theorem voronoiCongruence_almansiFaulhaber_bernoulli {k N a : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hcop : Nat.Coprime a N) :
    ((a : ℤ) ^ (2 * k) - 1) * (bernoulli (2 * k)).num ≡
      (2 * k : ℤ) * (a : ℤ) ^ (2 * k - 1) * ((bernoulli (2 * k)).den : ℤ) *
        ∑ j ∈ Finset.Ico 1 N, (j : ℤ) ^ (2 * k - 1) * ((a * j / N : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
  have hsum_eq :
      ∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k) = ∑ j ∈ Finset.Ico 1 N, (j : ℤ) ^ (2 * k) := by
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  have hterm_mod : ∀ j ∈ Finset.Ico 1 N,
      ((a : ℤ) * (j : ℤ)) ^ (2 * k) ≡
        ((a * j % N : ℕ) : ℤ) ^ (2 * k) +
          (2 * k : ℤ) * ((a : ℤ) * (j : ℤ)) ^ (2 * k - 1) *
            ((N : ℤ) * ((a * j / N : ℕ) : ℤ)) [ZMOD ((N : ℤ) ^ 2)] := by
    intro j _
    set r : ℤ := ((a * j % N : ℕ) : ℤ)
    set q : ℤ := ((a * j / N : ℕ) : ℤ)
    have hdiv : (a : ℤ) * (j : ℤ) = r + (N : ℤ) * q := by
      have hcast := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div (a * j) N).symm
      simpa only [r, q, Nat.cast_mul, Nat.cast_add] using hcast
    have h1 : ((a : ℤ) * (j : ℤ)) ^ (2 * k) ≡
        r ^ (2 * k) + ((2 * k : ℕ) : ℤ) * r ^ (2 * k - 1) * ((N : ℤ) * q) [ZMOD ((N : ℤ) ^ 2)] := by
      rw [hdiv]; exact add_mul_pow_modEq_sq r q (N : ℤ) (by omega)
    have hr_mod : r ≡ (a : ℤ) * (j : ℤ) [ZMOD (N : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨q, by rw [hdiv]; ring⟩
    rcases Int.modEq_iff_dvd.mp (hr_mod.pow (2 * k - 1)) with ⟨t, ht⟩
    refine h1.trans (Int.modEq_iff_dvd.mpr ⟨(2 * k : ℤ) * q * t, ?_⟩)
    push_cast
    calc
      r ^ (2 * k) + 2 * (k : ℤ) * ((a : ℤ) * (j : ℤ)) ^ (2 * k - 1) * ((N : ℤ) * q) -
          (r ^ (2 * k) + 2 * (k : ℤ) * r ^ (2 * k - 1) * ((N : ℤ) * q)) =
        2 * (k : ℤ) * (((a : ℤ) * (j : ℤ)) ^ (2 * k - 1) - r ^ (2 * k - 1)) * ((N : ℤ) * q) := by
          ring
      _ = (N : ℤ) ^ 2 * (2 * (k : ℤ) * q * t) := by rw [ht]; ring
  have hsum_mod := intModEq_sum hterm_mod
  rw [Finset.sum_add_distrib, sum_Ico_mod_pow_eq hN hcop] at hsum_mod
  have hlhs_eq : ∑ j ∈ Finset.Ico 1 N, ((a : ℤ) * (j : ℤ)) ^ (2 * k) =
      (a : ℤ) ^ (2 * k) * ∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k) := by
    rw [hsum_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_pow (a : ℤ) (j : ℤ) (2 * k)
  have hrhs_eq :
      ∑ j ∈ Finset.Ico 1 N,
          (2 * k : ℤ) * ((a : ℤ) * (j : ℤ)) ^ (2 * k - 1) * ((N : ℤ) * ((a * j / N : ℕ) : ℤ)) =
        (2 * k : ℤ) * (a : ℤ) ^ (2 * k - 1) * (N : ℤ) *
          ∑ j ∈ Finset.Ico 1 N, (j : ℤ) ^ (2 * k - 1) * ((a * j / N : ℕ) : ℤ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
  rw [hlhs_eq, ← hsum_eq, hrhs_eq] at hsum_mod
  have hdiff_mod :
      ((a : ℤ) ^ (2 * k) - 1) * ∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k) ≡
        (2 * k : ℤ) * (a : ℤ) ^ (2 * k - 1) * (N : ℤ) *
          ∑ j ∈ Finset.Ico 1 N, (j : ℤ) ^ (2 * k - 1) * ((a * j / N : ℕ) : ℤ)
          [ZMOD ((N : ℤ) ^ 2)] := by
    simpa only [sub_one_mul, add_sub_cancel_left] using
      hsum_mod.sub_right (∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k))
  set Q : ℤ := ((bernoulli (2 * k)).den : ℤ)
  set P : ℤ := (bernoulli (2 * k)).num
  set S : ℤ := ∑ j ∈ Finset.Ico 1 N, (j : ℤ) ^ (2 * k - 1) * ((a * j / N : ℕ) : ℤ)
  have hmulQ : ((a : ℤ) ^ (2 * k) - 1) * (Q * ∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k)) ≡
      ((2 * k : ℤ) * (a : ℤ) ^ (2 * k - 1) * Q * S) * (N : ℤ) [ZMOD ((N : ℤ) ^ 2)] := by
    have h := hdiff_mod.mul_left Q; convert h using 1 <;> ring
  have hfaul : ((a : ℤ) ^ (2 * k) - 1) * (Q * ∑ j ∈ Finset.range N, (j : ℤ) ^ (2 * k)) ≡
      (((a : ℤ) ^ (2 * k) - 1) * P) * (N : ℤ) [ZMOD ((N : ℤ) ^ 2)] := by
    simpa only [Q, P, mul_assoc] using
      (faulhaber_powerSum_mod_sq hk hN).mul_left ((a : ℤ) ^ (2 * k) - 1)
  rcases Int.modEq_iff_dvd.mp (hfaul.symm.trans hmulQ) with ⟨t, ht⟩
  refine Int.modEq_iff_dvd.mpr ⟨t, mul_right_cancel₀ (by omega : (N : ℤ) ≠ 0) ?_⟩
  rw [sub_mul, ht]; ring

/-! ### Part 3: Kummer's $p$-adic Congruence via Voronoi's Congruence -/

private theorem exists_primitive_root_not_dvd_pow_sub_one {p m : ℕ} [Fact p.Prime]
    (hndvd : ¬ (p - 1) ∣ m) :
    ∃ c : ℕ, Nat.Coprime c p ∧ ¬ (p : ℤ) ∣ ((c : ℤ) ^ m - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hpow_ne : g ^ m ≠ 1 := fun h ↦ hndvd (hord ▸ orderOf_dvd_of_pow_eq_one h)
  refine ⟨(g : ZMod p).val, ?_, ?_⟩
  · have hndvd_val : ¬ p ∣ (g : ZMod p).val := fun hdvd ↦ Units.ne_zero g <| by
      rw [← ZMod.natCast_zmod_val (g : ZMod p)]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    exact (hp.coprime_iff_not_dvd.mpr hndvd_val).symm
  · intro hdvd
    have hzero : ((((g : ZMod p).val : ℤ) ^ m - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at hzero; rw [ZMod.natCast_zmod_val] at hzero
    apply hpow_ne; ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using sub_eq_zero.mp hzero

private theorem pow_modEq_of_modEq_totient {x N e₁ e₂ : ℕ} (hcop : Nat.Coprime x N)
    (hmod : e₁ ≡ e₂ [MOD N.totient]) :
    ((x : ℤ) ^ e₁) ≡ ((x : ℤ) ^ e₂) [ZMOD (N : ℤ)] := by
  suffices hnat : x ^ e₁ ≡ x ^ e₂ [MOD N] by exact_mod_cast hnat
  have hle_case : ∀ {a b : ℕ}, a ≤ b → a ≡ b [MOD N.totient] → x ^ a ≡ x ^ b [MOD N] := by
    intro a b hab h
    rcases (Nat.modEq_iff_dvd' hab).mp h with ⟨t, ht⟩
    rw [show b = a + N.totient * t by omega, pow_add, pow_mul]
    have hpow : (x ^ N.totient) ^ t ≡ 1 ^ t [MOD N] := (Nat.ModEq.pow_totient hcop).pow t
    simpa only [one_pow, mul_one] using ((Nat.ModEq.refl (x ^ a)).mul hpow).symm
  rcases le_total e₁ e₂ with hle | hle
  · exact hle_case hle hmod
  · exact (hle_case hle hmod.symm).symm

private theorem voronoi_padic_approx {p k b c : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hndvd : ¬ (p - 1) ∣ 2 * k) (hcop : Nat.Coprime c p) :
    ‖(((c : ℚ_[p]) ^ (2 * k) - 1) * (bernoulli (2 * k) : ℚ_[p]) / ((2 * k : ℕ) : ℚ_[p])) -
        (c : ℚ_[p]) ^ (2 * k - 1) *
          ((∑ j ∈ Finset.Ico 1 (p ^ b),
              (j : ℤ) ^ (2 * k - 1) * ((c * j / p ^ b : ℕ) : ℤ) : ℤ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-((b : ℤ) - (multiplicity p (2 * k) : ℤ))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hvor := voronoiCongruence_almansiFaulhaber_bernoulli hk
    (Nat.one_le_pow b p hp.pos) (hcop.pow_right b)
  set S : ℤ := ∑ j ∈ Finset.Ico 1 (p ^ b), (j : ℤ) ^ (2 * k - 1) * ((c * j / p ^ b : ℕ) : ℤ)
  set Q : ℕ := (bernoulli (2 * k)).den
  set P : ℤ := (bernoulli (2 * k)).num
  have hnorm_num : ‖((((c : ℤ) ^ (2 * k) - 1) * P -
      (2 * k : ℤ) * (c : ℤ) ^ (2 * k - 1) * (Q : ℤ) * S : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(b : ℤ)) :=
    padic_norm_intCast_le_zpow_of_dvd (by
      have h := Int.modEq_iff_dvd.mp hvor
      simpa only [neg_sub] using dvd_neg.mpr h)
  have hndvd_Q : ¬ p ∣ Q := by
    rw [(vonStaudtClausen_bernoulliDenominator_exact k).2.2.2 hk p hp]; exact hndvd
  have hQ_norm : ‖(Q : ℚ_[p])‖ = 1 := by
    simpa using padic_norm_intCast_eq_one_of_not_dvd (p := p)
      (fun h ↦ hndvd_Q (Int.natCast_dvd_natCast.mp h))
  have h2k_ne : (2 * k : ℕ) ≠ 0 := by omega
  have hQ0 : (Q : ℚ_[p]) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hQ_norm; norm_num at hQ_norm
  have hk0 : (k : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_eq : (bernoulli (2 * k) : ℚ_[p]) = (P : ℚ_[p]) / (Q : ℚ_[p]) := by
    conv_lhs => rw [← Rat.num_div_den (bernoulli (2 * k))]
    push_cast; rfl
  have hdiv_eq :
      (((c : ℚ_[p]) ^ (2 * k) - 1) * (bernoulli (2 * k) : ℚ_[p]) / ((2 * k : ℕ) : ℚ_[p])) -
          (c : ℚ_[p]) ^ (2 * k - 1) * (S : ℚ_[p]) =
        ((((c : ℤ) ^ (2 * k) - 1) * P -
            (2 * k : ℤ) * (c : ℤ) ^ (2 * k - 1) * (Q : ℤ) * S : ℤ) : ℚ_[p]) /
          (((2 * k : ℕ) : ℚ_[p]) * (Q : ℚ_[p])) := by
    rw [hB_eq]; push_cast; field_simp [hQ0, hk0]
  rw [hdiv_eq, norm_div, norm_mul, hQ_norm, mul_one, padic_norm_natCast_eq_zpow h2k_ne]
  calc
    _ ≤ (p : ℝ) ^ (-(b : ℤ)) / (p : ℝ) ^ (-(multiplicity p (2 * k) : ℤ)) :=
          div_le_div_of_nonneg_right hnorm_num (by positivity)
    _ = (p : ℝ) ^ (-((b : ℤ) - (multiplicity p (2 * k) : ℤ))) := by
          rw [← zpow_sub₀ hp_pos.ne']; congr 1; ring

private theorem sum_Ico_prime_pow_split {p b c m : ℕ} (hp : p.Prime) (hb : 2 ≤ b) :
    (∑ j ∈ Finset.Ico 1 (p ^ b), (j : ℤ) ^ (m - 1) * ((c * j / p ^ b : ℕ) : ℤ)) -
        (p : ℤ) ^ (m - 1) *
          (∑ j ∈ Finset.Ico 1 (p ^ (b - 1)), (j : ℤ) ^ (m - 1) * ((c * j / p ^ (b - 1) : ℕ) : ℤ)) =
      ∑ j ∈ (Finset.Ico 1 (p ^ b)).filter (fun j ↦ ¬ p ∣ j),
        (j : ℤ) ^ (m - 1) * ((c * j / p ^ b : ℕ) : ℤ) := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (p ^ b)) (fun j ↦ p ∣ j)
    (fun j ↦ (j : ℤ) ^ (m - 1) * ((c * j / p ^ b : ℕ) : ℤ))).symm
  have hpb : p ^ b = p * p ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
  have hmul_sum :
      ∑ j ∈ (Finset.Ico 1 (p ^ b)).filter (fun j ↦ p ∣ j),
          (j : ℤ) ^ (m - 1) * ((c * j / p ^ b : ℕ) : ℤ) =
        (p : ℤ) ^ (m - 1) *
          ∑ j ∈ Finset.Ico 1 (p ^ (b - 1)),
            (j : ℤ) ^ (m - 1) * ((c * j / p ^ (b - 1) : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun j' _ ↦ p * j') ?_ ?_ ?_ ?_).symm
    · intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj' ⊢
      exact ⟨⟨Nat.mul_pos hp.pos (by omega),
        hpb ▸ Nat.mul_lt_mul_of_pos_left hj'.2 hp.pos⟩, dvd_mul_right p j'⟩
    · intro j₁ _ j₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hp.pos heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      rcases hj.2 with ⟨j', rfl⟩
      refine ⟨j', Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra h0
        have hj'0 : j' = 0 := by omega
        subst hj'0; simp only [mul_zero] at hj; omega
      · rw [hpb] at hj; exact Nat.lt_of_mul_lt_mul_left hj.1.2
    · intro j' _
      have hdiv : c * (p * j') / p ^ b = c * j' / p ^ (b - 1) := by
        rw [hpb, show c * (p * j') = p * (c * j') by ring, Nat.mul_div_mul_left _ _ hp.pos]
      rw [hdiv]; push_cast; rw [mul_pow]; ring
  linarith

private theorem voronoi_euler_padic_approx {p k b c : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hb : 2 ≤ b)
    (hndvd : ¬ (p - 1) ∣ 2 * k) (hcop : Nat.Coprime c p) :
    ‖((c : ℚ_[p]) ^ (2 * k) - 1) *
          ((1 - (p : ℚ_[p]) ^ (2 * k - 1)) * (bernoulli (2 * k) : ℚ_[p]) / ((2 * k : ℕ) : ℚ_[p])) -
        (((c : ℤ) ^ (2 * k - 1) *
            ∑ j ∈ (Finset.Ico 1 (p ^ b)).filter (fun j ↦ ¬ p ∣ j),
              (j : ℤ) ^ (2 * k - 1) * ((c * j / p ^ b : ℕ) : ℤ) : ℤ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-((b : ℤ) - (multiplicity p (2 * k) : ℤ))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  set S₁ : ℤ := ∑ j ∈ Finset.Ico 1 (p ^ b), (j : ℤ) ^ (2 * k - 1) * ((c * j / p ^ b : ℕ) : ℤ)
  set S₀ : ℤ := ∑ j ∈ Finset.Ico 1 (p ^ (b - 1)),
    (j : ℤ) ^ (2 * k - 1) * ((c * j / p ^ (b - 1) : ℕ) : ℤ)
  set A : ℚ_[p] := ((c : ℚ_[p]) ^ (2 * k) - 1) * (bernoulli (2 * k) : ℚ_[p]) /
    ((2 * k : ℕ) : ℚ_[p])
  have h1 : ‖A - (c : ℚ_[p]) ^ (2 * k - 1) * (S₁ : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-((b : ℤ) - (multiplicity p (2 * k) : ℤ))) :=
    voronoi_padic_approx (p := p) (b := b) hk hndvd hcop
  have h2 : ‖A - (c : ℚ_[p]) ^ (2 * k - 1) * (S₀ : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(((b - 1 : ℕ) : ℤ) - (multiplicity p (2 * k) : ℤ))) :=
    voronoi_padic_approx (p := p) (b := b - 1) hk hndvd hcop
  have h2_mul :
      ‖(p : ℚ_[p]) ^ (2 * k - 1) * (A - (c : ℚ_[p]) ^ (2 * k - 1) * (S₀ : ℚ_[p]))‖ ≤
        (p : ℝ) ^ (-((b : ℤ) - (multiplicity p (2 * k) : ℤ))) := by
    rw [norm_mul, norm_pow, Padic.norm_p, show ((p : ℝ)⁻¹) ^ (2 * k - 1) =
        (p : ℝ) ^ (-((2 * k - 1 : ℕ) : ℤ)) by rw [zpow_neg, zpow_natCast, inv_pow]]
    calc (p : ℝ) ^ (-((2 * k - 1 : ℕ) : ℤ)) * _
        ≤ (p : ℝ) ^ (-((2 * k - 1 : ℕ) : ℤ)) *
            (p : ℝ) ^ (-(((b - 1 : ℕ) : ℤ) - (multiplicity p (2 * k) : ℤ))) := by gcongr
      _ = (p : ℝ) ^ (-((2 * k - 1 : ℕ) : ℤ) +
            (-(((b - 1 : ℕ) : ℤ) - (multiplicity p (2 * k) : ℤ)))) :=
            (zpow_add₀ hp_pos.ne' _ _).symm
      _ ≤ (p : ℝ) ^ (-((b : ℤ) - (multiplicity p (2 * k) : ℤ))) := by
            rw [zpow_le_zpow_iff_right₀ hp1]; omega
  have hcast_split :
      (((c : ℤ) ^ (2 * k - 1) *
          ∑ j ∈ (Finset.Ico 1 (p ^ b)).filter (fun j ↦ ¬ p ∣ j),
            (j : ℤ) ^ (2 * k - 1) * ((c * j / p ^ b : ℕ) : ℤ) : ℤ) : ℚ_[p]) =
        (c : ℚ_[p]) ^ (2 * k - 1) * ((S₁ : ℚ_[p]) - (p : ℚ_[p]) ^ (2 * k - 1) * (S₀ : ℚ_[p])) := by
    rw [← sum_Ico_prime_pow_split hp hb (c := c) (m := 2 * k),
      Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hdiff_eq :
      ((c : ℚ_[p]) ^ (2 * k) - 1) *
          ((1 - (p : ℚ_[p]) ^ (2 * k - 1)) * (bernoulli (2 * k) : ℚ_[p]) / ((2 * k : ℕ) : ℚ_[p])) -
        (((c : ℤ) ^ (2 * k - 1) *
            ∑ j ∈ (Finset.Ico 1 (p ^ b)).filter (fun j ↦ ¬ p ∣ j),
              (j : ℤ) ^ (2 * k - 1) * ((c * j / p ^ b : ℕ) : ℤ) : ℤ) : ℚ_[p]) =
        (A - (c : ℚ_[p]) ^ (2 * k - 1) * (S₁ : ℚ_[p])) +
          -((p : ℚ_[p]) ^ (2 * k - 1) * (A - (c : ℚ_[p]) ^ (2 * k - 1) * (S₀ : ℚ_[p]))) := by
    rw [hcast_split]; simp only [A]; ring
  rw [hdiff_eq]
  exact le_trans (Padic.nonarchimedean _ _) (max_le h1 (by rwa [norm_neg]))

private theorem norm_one_sub_p_pow_mul_bernoulli_div_le_one {p m : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hndvd : ¬ (p - 1) ∣ m) :
    ‖(1 - (p : ℚ_[p]) ^ (m - 1)) * (bernoulli m : ℚ_[p]) / m‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    obtain ⟨c, hcop, hndvd_c⟩ := exists_primitive_root_not_dvd_pow_sub_one (p := p) hndvd
    set b : ℕ := multiplicity p (2 * k) + 2
    set T : ℤ := (c : ℤ) ^ (2 * k - 1) *
      ∑ j ∈ (Finset.Ico 1 (p ^ b)).filter (fun j ↦ ¬ p ∣ j),
        (j : ℤ) ^ (2 * k - 1) * ((c * j / p ^ b : ℕ) : ℤ)
    set X : ℚ_[p] := (1 - (p : ℚ_[p]) ^ (2 * k - 1)) * (bernoulli (2 * k) : ℚ_[p]) /
      ((2 * k : ℕ) : ℚ_[p])
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have happrox : ‖((c : ℚ_[p]) ^ (2 * k) - 1) * X - (T : ℚ_[p])‖ ≤ 1 :=
      le_trans (voronoi_euler_padic_approx (p := p) hk (by omega : 2 ≤ b) hndvd hcop)
        (by rw [← zpow_zero (p : ℝ), zpow_le_zpow_iff_right₀ hp1]; omega)
    have hprod_le : ‖((c : ℚ_[p]) ^ (2 * k) - 1) * X‖ ≤ 1 := by
      rw [show ((c : ℚ_[p]) ^ (2 * k) - 1) * X =
        (((c : ℚ_[p]) ^ (2 * k) - 1) * X - (T : ℚ_[p])) + (T : ℚ_[p]) by ring]
      exact le_trans (Padic.nonarchimedean _ _) (max_le happrox (Padic.norm_int_le_one T))
    have hc_norm : ‖((c : ℚ_[p]) ^ (2 * k) - 1)‖ = 1 := by
      simpa using padic_norm_intCast_eq_one_of_not_dvd (p := p) hndvd_c
    rw [norm_mul, hc_norm, one_mul] at hprod_le
    simpa only [X, Nat.cast_mul, Nat.cast_ofNat] using hprod_le
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)]

private theorem norm_one_sub_p_pow_mul_bernoulli_div_sub_le_even {p a k l : ℕ} [Fact p.Prime]
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hl : 1 ≤ l) (hndvd : ¬ (p - 1) ∣ 2 * k)
    (hndvd_l : ¬ (p - 1) ∣ 2 * l) (hmod : 2 * k ≡ 2 * l [MOD (p ^ a).totient]) :
    ‖((1 - (p : ℚ_[p]) ^ (2 * k - 1)) * (bernoulli (2 * k) : ℚ_[p]) / ((2 * k : ℕ) : ℚ_[p])) -
      ((1 - (p : ℚ_[p]) ^ (2 * l - 1)) * (bernoulli (2 * l) : ℚ_[p]) / ((2 * l : ℕ) : ℚ_[p]))‖ ≤
        (p : ℝ) ^ (-(a : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  obtain ⟨c, hcop, hndvd_c⟩ := exists_primitive_root_not_dvd_pow_sub_one (p := p) hndvd
  set b : ℕ := a + multiplicity p (2 * k) + multiplicity p (2 * l) + 2
  set Xm : ℚ_[p] := (1 - (p : ℚ_[p]) ^ (2 * k - 1)) * (bernoulli (2 * k) : ℚ_[p]) /
    ((2 * k : ℕ) : ℚ_[p])
  set Xn : ℚ_[p] := (1 - (p : ℚ_[p]) ^ (2 * l - 1)) * (bernoulli (2 * l) : ℚ_[p]) /
    ((2 * l : ℕ) : ℚ_[p])
  set Tm : ℤ := (c : ℤ) ^ (2 * k - 1) *
    ∑ j ∈ (Finset.Ico 1 (p ^ b)).filter (fun j ↦ ¬ p ∣ j),
      (j : ℤ) ^ (2 * k - 1) * ((c * j / p ^ b : ℕ) : ℤ)
  set Tn : ℤ := (c : ℤ) ^ (2 * l - 1) *
    ∑ j ∈ (Finset.Ico 1 (p ^ b)).filter (fun j ↦ ¬ p ∣ j),
      (j : ℤ) ^ (2 * l - 1) * ((c * j / p ^ b : ℕ) : ℤ)
  have happrox_m : ‖((c : ℚ_[p]) ^ (2 * k) - 1) * Xm - (Tm : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(a : ℤ)) :=
    le_trans (voronoi_euler_padic_approx (p := p) hk (by omega : 2 ≤ b) hndvd hcop)
      (by rw [zpow_le_zpow_iff_right₀ hp1]; omega)
  have happrox_n : ‖((c : ℚ_[p]) ^ (2 * l) - 1) * Xn - (Tn : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(a : ℤ)) :=
    le_trans (voronoi_euler_padic_approx (p := p) hl (by omega : 2 ≤ b) hndvd_l hcop)
      (by rw [zpow_le_zpow_iff_right₀ hp1]; omega)
  have hmod_sub1 : 2 * k - 1 ≡ 2 * l - 1 [MOD (p ^ a).totient] := by
    rcases le_total (2 * k) (2 * l) with hle | hle
    · exact (Nat.modEq_iff_dvd' (by omega)).mpr
        (by simpa only [show 2 * l - 1 - (2 * k - 1) = 2 * l - 2 * k by omega] using
          (Nat.modEq_iff_dvd' hle).mp hmod)
    · exact ((Nat.modEq_iff_dvd' (by omega)).mpr
        (by simpa only [show 2 * k - 1 - (2 * l - 1) = 2 * k - 2 * l by omega] using
          (Nat.modEq_iff_dvd' hle).mp hmod.symm)).symm
  have hT_diff_norm : ‖(Tm : ℚ_[p]) - (Tn : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by
    have hT_mod : Tm ≡ Tn [ZMOD ((p ^ a : ℕ) : ℤ)] :=
      (pow_modEq_of_modEq_totient (hcop.pow_right a) hmod_sub1).mul <|
        intModEq_sum fun j hj ↦
          (pow_modEq_of_modEq_totient
            (((hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hj).2).symm).pow_right a)
            hmod_sub1).mul_right _
    have hdvd_T : ((p ^ a : ℕ) : ℤ) ∣ (Tm - Tn) := by
      simpa only [neg_sub] using dvd_neg.mpr (Int.modEq_iff_dvd.mp hT_mod)
    simpa only [Int.cast_sub] using padic_norm_intCast_le_zpow_of_dvd (p := p) hdvd_T
  have hprod_diff :
      ‖((c : ℚ_[p]) ^ (2 * k) - 1) * Xm - ((c : ℚ_[p]) ^ (2 * l) - 1) * Xn‖ ≤
        (p : ℝ) ^ (-(a : ℤ)) := by
    rw [show ((c : ℚ_[p]) ^ (2 * k) - 1) * Xm - ((c : ℚ_[p]) ^ (2 * l) - 1) * Xn =
        (((c : ℚ_[p]) ^ (2 * k) - 1) * Xm - (Tm : ℚ_[p])) + (((Tm : ℚ_[p]) - (Tn : ℚ_[p])) +
          -(((c : ℚ_[p]) ^ (2 * l) - 1) * Xn - (Tn : ℚ_[p]))) by ring]
    exact le_trans (Padic.nonarchimedean _ _) (max_le happrox_m
      (le_trans (Padic.nonarchimedean _ _) (max_le hT_diff_norm (by rwa [norm_neg]))))
  have hcorr_le :
      ‖((c : ℚ_[p]) ^ (2 * k) - (c : ℚ_[p]) ^ (2 * l)) * Xn‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by
    have hdvd_c : ((p ^ a : ℕ) : ℤ) ∣ ((c : ℤ) ^ (2 * k) - (c : ℤ) ^ (2 * l)) := by
      simpa only [neg_sub] using dvd_neg.mpr
        (Int.modEq_iff_dvd.mp (pow_modEq_of_modEq_totient (hcop.pow_right a) hmod))
    have hc_pow_diff :
        ‖(c : ℚ_[p]) ^ (2 * k) - (c : ℚ_[p]) ^ (2 * l)‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using
        padic_norm_intCast_le_zpow_of_dvd (p := p) hdvd_c
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul hc_pow_diff
      (norm_one_sub_p_pow_mul_bernoulli_div_le_one (p := p) (m := 2 * l) (by omega) hndvd_l)
      (norm_nonneg _) (by positivity)
  have hscaled : ‖((c : ℚ_[p]) ^ (2 * k) - 1) * (Xm - Xn)‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by
    rw [show ((c : ℚ_[p]) ^ (2 * k) - 1) * (Xm - Xn) =
        (((c : ℚ_[p]) ^ (2 * k) - 1) * Xm - ((c : ℚ_[p]) ^ (2 * l) - 1) * Xn) +
          -(((c : ℚ_[p]) ^ (2 * k) - (c : ℚ_[p]) ^ (2 * l)) * Xn) by ring]
    exact le_trans (Padic.nonarchimedean _ _) (max_le hprod_diff (by rwa [norm_neg]))
  have hc_norm : ‖((c : ℚ_[p]) ^ (2 * k) - 1)‖ = 1 := by
    simpa using padic_norm_intCast_eq_one_of_not_dvd (p := p) hndvd_c
  rwa [norm_mul, hc_norm, one_mul] at hscaled

private theorem norm_one_sub_p_pow_mul_bernoulli_div_sub_le {p a m n : ℕ} [Fact p.Prime]
    (ha : 1 ≤ a) (hm : 1 ≤ m) (hn : 1 ≤ n) (hndvd : ¬ (p - 1) ∣ m)
    (hmod : m ≡ n [MOD (p ^ a).totient]) :
    ‖((1 - (p : ℚ_[p]) ^ (m - 1)) * (bernoulli m : ℚ_[p]) / m) -
      ((1 - (p : ℚ_[p]) ^ (n - 1)) * (bernoulli n : ℚ_[p]) / n)‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hdvd_tot : p - 1 ∣ (p ^ a).totient := by
    rw [Nat.totient_prime_pow hp ha]; exact dvd_mul_left (p - 1) _
  have hndvd_n : ¬ (p - 1) ∣ n :=
    fun h ↦ hndvd ((Nat.ModEq.dvd_iff (hmod.of_dvd hdvd_tot) dvd_rfl).mpr h)
  have hp_ne2 : p ≠ 2 := fun h2 ↦ hndvd (h2 ▸ one_dvd m)
  have h2_dvd_tot : 2 ∣ (p ^ a).totient := by
    rcases hp.odd_of_ne_two hp_ne2 with ⟨r, rfl⟩
    exact dvd_trans ⟨r, by omega⟩ hdvd_tot
  have hmod2 : m ≡ n [MOD 2] := hmod.of_dvd h2_dvd_tot
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases (Nat.even_iff.mpr (by rw [Nat.ModEq] at hmod2; omega) : Even n) with ⟨l, rfl⟩
    rw [show l + l = 2 * l by ring] at hmod hn hndvd_n ⊢
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using norm_one_sub_p_pow_mul_bernoulli_div_sub_le_even
      (p := p) ha (by omega) (by omega) hndvd hndvd_n hmod
  · have hn_odd : Odd n := Nat.odd_iff.mpr (by rw [Nat.ModEq] at hmod2; omega)
    have hodd_zero : ∀ r : ℕ, Odd r →
        (1 - (p : ℚ_[p]) ^ (r - 1)) * (bernoulli r : ℚ_[p]) / (r : ℚ_[p]) = 0 := by
      rintro r ⟨s, rfl⟩
      rcases eq_or_ne s 0 with rfl | hs
      · simp
      · simp [bernoulli_eq_zero_of_odd ⟨s, rfl⟩ (by omega)]
    rw [hodd_zero (2 * k + 1) ⟨k, rfl⟩, hodd_zero n hn_odd, sub_zero, norm_zero]
    positivity

/-- Kummer's $p$-adic congruence modulo prime powers $p^a$: for any prime $p$, $a \ge 1$,
$m, n \ge 1$ with $(p - 1) \nmid m$ and $m \equiv n \pmod{\varphi(p^a)}$, both Euler-modified
values $(1 - p^{m-1}) B_m / m$ and $(1 - p^{n-1}) B_n / n$ are $p$-integral in $\mathbb{Q}_p$
and $\mathbb{Q}$, their difference has $p$-adic norm at most $p^{-a}$, and as a reduced fraction
in $\mathbb{Q}$ its denominator is coprime to $p$ while $p^a$ divides its numerator. -/
theorem kummerCongruence_bernoulliOverN_modPrimePow {p a m n : ℕ} [Fact p.Prime]
    (ha : 1 ≤ a) (hm : 1 ≤ m) (hn : 1 ≤ n) (hndvd : ¬ (p - 1) ∣ m)
    (hmod : m ≡ n [MOD (p ^ a).totient]) :
    ‖(1 - (p : ℚ_[p]) ^ (m - 1)) * (bernoulli m : ℚ_[p]) / m‖ ≤ 1 ∧
      Nat.Coprime (((1 - (p : ℚ) ^ (m - 1)) * bernoulli m / m).den) p ∧
      ‖(1 - (p : ℚ_[p]) ^ (n - 1)) * (bernoulli n : ℚ_[p]) / n‖ ≤ 1 ∧
      Nat.Coprime (((1 - (p : ℚ) ^ (n - 1)) * bernoulli n / n).den) p ∧
      ‖((1 - (p : ℚ_[p]) ^ (m - 1)) * (bernoulli m : ℚ_[p]) / m) -
        ((1 - (p : ℚ_[p]) ^ (n - 1)) * (bernoulli n : ℚ_[p]) / n)‖ ≤ (p : ℝ) ^ (-(a : ℤ)) ∧
      Nat.Coprime (((1 - (p : ℚ) ^ (m - 1)) * bernoulli m / m -
        (1 - (p : ℚ) ^ (n - 1)) * bernoulli n / n).den) p ∧
      ((p ^ a : ℕ) : ℤ) ∣ (((1 - (p : ℚ) ^ (m - 1)) * bernoulli m / m -
        (1 - (p : ℚ) ^ (n - 1)) * bernoulli n / n).num) := by
  have hp : p.Prime := Fact.out
  have hdvd_tot : p - 1 ∣ (p ^ a).totient := by
    rw [Nat.totient_prime_pow hp ha]; exact dvd_mul_left (p - 1) _
  have hndvd_n : ¬ (p - 1) ∣ n :=
    fun h ↦ hndvd ((Nat.ModEq.dvd_iff (hmod.of_dvd hdvd_tot) dvd_rfl).mpr h)
  have hm_le := norm_one_sub_p_pow_mul_bernoulli_div_le_one (p := p) hm hndvd
  have hn_le := norm_one_sub_p_pow_mul_bernoulli_div_le_one (p := p) hn hndvd_n
  have hdiff_le := norm_one_sub_p_pow_mul_bernoulli_div_sub_le (p := p) ha hm hn hndvd hmod
  have hcast : ∀ r : ℕ, (((1 - (p : ℚ) ^ (r - 1)) * bernoulli r / r : ℚ) : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ (r - 1)) * (bernoulli r : ℚ_[p]) / r := fun _ ↦ by push_cast; rfl
  have hm_cop : Nat.Coprime (((1 - (p : ℚ) ^ (m - 1)) * bernoulli m / m).den) p :=
    (rat_coprime_den_and_pow_dvd_num_of_padic_norm_le (a := 0)
      (by simpa only [hcast m, Nat.cast_zero, neg_zero, zpow_zero] using hm_le)).1
  have hn_cop : Nat.Coprime (((1 - (p : ℚ) ^ (n - 1)) * bernoulli n / n).den) p :=
    (rat_coprime_den_and_pow_dvd_num_of_padic_norm_le (a := 0)
      (by simpa only [hcast n, Nat.cast_zero, neg_zero, zpow_zero] using hn_le)).1
  have hdiff_q := rat_coprime_den_and_pow_dvd_num_of_padic_norm_le (p := p) (a := a)
    (q := (1 - (p : ℚ) ^ (m - 1)) * bernoulli m / m - (1 - (p : ℚ) ^ (n - 1)) * bernoulli n / n)
    (by rwa [Rat.cast_sub, hcast m, hcast n])
  exact ⟨hm_le, hm_cop, hn_le, hn_cop, hdiff_le, hdiff_q.1, hdiff_q.2⟩

private theorem padic_norm_one_sub_p_pow_eq_one {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    ‖(1 : ℚ_[p]) - (p : ℚ_[p]) ^ k‖ = 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_lt : ‖(p : ℚ_[p]) ^ k‖ < 1 := by
    rw [norm_pow, Padic.norm_p]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) (by omega)
  have h := Padic.add_eq_max_of_ne (q := (1 : ℚ_[p])) (r := -((p : ℚ_[p]) ^ k))
    (by rw [norm_one, norm_neg]; exact ne_of_gt hp_lt)
  rw [norm_one, norm_neg, max_eq_left hp_lt.le] at h
  simpa only [sub_eq_add_neg] using h

private theorem padic_norm_bernoulli_div_le_one {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m)
    (hndvd : ¬ (p - 1) ∣ m) : ‖(bernoulli m : ℚ_[p]) / m‖ ≤ 1 := by
  have h := norm_one_sub_p_pow_mul_bernoulli_div_le_one (p := p) (by omega) hndvd
  rwa [mul_div_assoc, norm_mul, padic_norm_one_sub_p_pow_eq_one (by omega), one_mul] at h

private theorem padic_norm_p_pow_mul_bernoulli_div_le {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m)
    (hndvd : ¬ (p - 1) ∣ m) :
    ‖(p : ℚ_[p]) ^ (m - 1) * ((bernoulli m : ℚ_[p]) / m)‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [norm_mul, norm_pow, Padic.norm_p]
  have hpow_le : ((p : ℝ)⁻¹) ^ (m - 1) ≤ (p : ℝ)⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) (by omega)
  have hBm : ‖(bernoulli m : ℚ_[p]) / m‖ ≤ 1 := padic_norm_bernoulli_div_le_one hm hndvd
  calc
    ((p : ℝ)⁻¹) ^ (m - 1) * ‖(bernoulli m : ℚ_[p]) / m‖ ≤ (p : ℝ)⁻¹ * 1 := by gcongr
    _ = (p : ℝ) ^ (-1 : ℤ) := by rw [mul_one, zpow_neg_one]

/-- Classical modulo-$p$ Kummer congruence: for any prime $p$ and integers $m, n \ge 2$ with
$(p - 1) \nmid m$ and $m \equiv n \pmod{p - 1}$, the un-modified ratios $B_m / m$ and $B_n / n$
satisfy $\|B_m / m - B_n / n\|_p \le p^{-1}$, and in $\mathbb{Q}$ the reduced fraction
$B_m / m - B_n / n$ has denominator coprime to $p$ and numerator divisible by $p$. -/
theorem kummerCongruence_bernoulliOverN_modPrime {p m n : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hndvd : ¬ (p - 1) ∣ m) (hmod : m ≡ n [MOD p - 1]) :
    ‖(bernoulli m : ℚ_[p]) / m - (bernoulli n : ℚ_[p]) / n‖ ≤ (p : ℝ) ^ (-1 : ℤ) ∧
      Nat.Coprime ((bernoulli m / m - bernoulli n / n).den) p ∧
      (p : ℤ) ∣ (bernoulli m / m - bernoulli n / n).num := by
  have hmod1 : m ≡ n [MOD (p ^ 1).totient] := by rwa [pow_one, Nat.totient_prime Fact.out]
  have hndvd_n : ¬ (p - 1) ∣ n := fun h ↦ hndvd ((Nat.ModEq.dvd_iff hmod dvd_rfl).mpr h)
  have hkummer :=
    (kummerCongruence_bernoulliOverN_modPrimePow (p := p) (a := 1) le_rfl (by omega) (by omega)
      hndvd hmod1).2.2.2.2.1
  have hpm := padic_norm_p_pow_mul_bernoulli_div_le (p := p) hm hndvd
  have hpn := padic_norm_p_pow_mul_bernoulli_div_le (p := p) hn hndvd_n
  have hnorm_diff :
      ‖(bernoulli m : ℚ_[p]) / m - (bernoulli n : ℚ_[p]) / n‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    rw [show (bernoulli m : ℚ_[p]) / m - (bernoulli n : ℚ_[p]) / n =
        (((1 - (p : ℚ_[p]) ^ (m - 1)) * (bernoulli m : ℚ_[p]) / m) -
          ((1 - (p : ℚ_[p]) ^ (n - 1)) * (bernoulli n : ℚ_[p]) / n)) +
          ((p : ℚ_[p]) ^ (m - 1) * ((bernoulli m : ℚ_[p]) / m) +
            -((p : ℚ_[p]) ^ (n - 1) * ((bernoulli n : ℚ_[p]) / n))) by ring]
    exact le_trans (Padic.nonarchimedean _ _) (max_le (by simpa only [Nat.cast_one] using hkummer)
      (le_trans (Padic.nonarchimedean _ _) (max_le hpm (by rwa [norm_neg]))))
  have hq := rat_coprime_den_and_pow_dvd_num_of_padic_norm_le (p := p) (a := 1)
    (q := bernoulli m / m - bernoulli n / n)
    (by push_cast; simpa only [Nat.cast_one] using hnorm_diff)
  exact ⟨hnorm_diff, hq.1, by simpa only [pow_one] using hq.2⟩

/-! ### Part 4: Carlitz–Adams Numerator Theorems & $B_{12} = -691 / 2730$ Witness -/

/-- Adams's theorem: if $p$ is prime, $k \ge 1$, $(p - 1) \nmid 2k$, and $p^e \mid 2k$, then
$p^e \mid \mathrm{num}(B_{2k})$. -/
theorem adams_primePow_dvd_bernoulli_num {p k e : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hndvd : ¬ (p - 1) ∣ 2 * k) (hdvd : p ^ e ∣ 2 * k) :
    ((p ^ e : ℕ) : ℤ) ∣ (bernoulli (2 * k)).num := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : ‖(bernoulli (2 * k) : ℚ_[p]) / ((2 * k : ℕ) : ℚ_[p])‖ ≤ 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      padic_norm_bernoulli_div_le_one (p := p) (m := 2 * k) (by omega) hndvd
  have h2k_ne : ((2 * k : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_le : ‖(bernoulli (2 * k) : ℚ_[p])‖ ≤ ‖((2 * k : ℕ) : ℚ_[p])‖ := by
    rwa [norm_div, div_le_one (norm_pos_iff.mpr h2k_ne)] at hdiv
  exact (rat_coprime_den_and_pow_dvd_num_of_padic_norm_le
    (le_trans hB_le (padic_norm_natCast_le_zpow_of_dvd hdvd))).2

/-- Carlitz–Adams coprime-divisor theorem: if $k \ge 1$, $d \mid 2k$, and
$\gcd(d, \mathrm{den}(B_{2k})) = 1$, then $d \mid \mathrm{num}(B_{2k})$. -/
theorem carlitzAdams_coprime_dvd_bernoulli_num {k d : ℕ} (hk : 1 ≤ k) (hdvd : d ∣ 2 * k)
    (hcop : Nat.Coprime d (bernoulli (2 * k)).den) :
    (d : ℤ) ∣ (bernoulli (2 * k)).num := by
  have hd_dvd_abs : d ∣ (bernoulli (2 * k)).num.natAbs := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hpe
    by_cases he0 : e = 0
    · subst he0; simp
    · have hp_ndvd_den : ¬ p ∣ (bernoulli (2 * k)).den := fun hden ↦
        hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_trans (dvd_pow_self p he0) hpe) hden)
      have hndvd : ¬ (p - 1) ∣ 2 * k := by
        rw [← (vonStaudtClausen_bernoulliDenominator_exact k).2.2.2 hk p hp]; exact hp_ndvd_den
      exact Int.natCast_dvd.mp
        (adams_primePow_dvd_bernoulli_num hp hk hndvd (dvd_trans hpe hdvd))
  exact Int.natCast_dvd.mpr hd_dvd_abs

/-- von Staudt–Clausen numerator residue modulo $p$: for $k \ge 1$ and every prime $p$ with
$(p - 1) \mid 2k$,
$\mathrm{num}(B_{2k}) \equiv -\prod_{q \in S_k \setminus \{p\}} q \pmod{p}$ and
$p \nmid \mathrm{num}(B_{2k})$. -/
theorem vonStaudtClausen_bernoulli_num_mod_prime {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hpk : p - 1 ∣ 2 * k) :
    (bernoulli (2 * k)).num ≡ -((∏ q ∈ (vonStaudtPrimes k).erase p, q : ℕ) : ℤ) [ZMOD p] ∧
      ¬ (p : ℤ) ∣ (bernoulli (2 * k)).num := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨m, hm⟩, hden, -, -⟩ := vonStaudtClausen_bernoulliDenominator_exact k
  have hp_mem : p ∈ vonStaudtPrimes k := (mem_vonStaudtPrimes_iff hk).2 ⟨hp, hpk⟩
  set S : Finset ℕ := vonStaudtPrimes k
  set D : ℕ := (bernoulli (2 * k)).den
  set Q' : ℕ := ∏ q ∈ S.erase p, q
  have hD_mul : D = p * Q' := by rw [hden]; exact (Finset.mul_prod_erase S id hp_mem).symm
  have hrat_eq : ((bernoulli (2 * k)).num : ℚ) + ∑ q ∈ S, ((∏ r ∈ S.erase q, r : ℕ) : ℚ) =
      (D : ℚ) * (m : ℚ) := by
    have hmul := congrArg (fun x : ℚ ↦ (D : ℚ) * x) hm
    rw [mul_add, Finset.mul_sum, den_mul_rat_eq_num] at hmul
    have hsum : ∑ q ∈ S, (D : ℚ) * ((1 : ℚ) / (q : ℚ)) =
        ∑ q ∈ S, ((∏ r ∈ S.erase q, r : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (prime_of_mem_vonStaudtPrimes hq).ne_zero
      rw [show D = q * ∏ r ∈ S.erase q, r by rw [hden]; exact (Finset.mul_prod_erase S id hq).symm]
      push_cast; field_simp [hq0]
    rwa [hsum] at hmul
  have hint_eq : (bernoulli (2 * k)).num + ∑ q ∈ S, ((∏ r ∈ S.erase q, r : ℕ) : ℤ) =
    (D : ℤ) * m := by
    apply Rat.intCast_injective
    rw [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    simpa only [Int.cast_natCast] using hrat_eq
  have hsum_split : ∑ q ∈ S, ((∏ r ∈ S.erase q, r : ℕ) : ℤ) =
      (Q' : ℤ) + ∑ q ∈ S.erase p, ((∏ r ∈ S.erase q, r : ℕ) : ℤ) :=
    (Finset.add_sum_erase S (fun q ↦ ((∏ r ∈ S.erase q, r : ℕ) : ℤ)) hp_mem).symm
  have hp_dvd_rest : (p : ℤ) ∣ ∑ q ∈ S.erase p, ((∏ r ∈ S.erase q, r : ℕ) : ℤ) :=
    Finset.dvd_sum fun q hq ↦ Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm, hp_mem⟩))
  have hp_dvd_Dm : (p : ℤ) ∣ (D : ℤ) * m := by
    rw [hD_mul]; push_cast; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hmod : (bernoulli (2 * k)).num ≡ -(Q' : ℤ) [ZMOD p] := by
    rw [Int.modEq_iff_dvd, show -(Q' : ℤ) - (bernoulli (2 * k)).num =
      ∑ q ∈ S.erase p, ((∏ r ∈ S.erase q, r : ℕ) : ℤ) - (D : ℤ) * m by linarith]
    exact dvd_sub hp_dvd_rest hp_dvd_Dm
  exact ⟨hmod, Bernoulli.not_dvd_num_bernoulli (by omega) hpk⟩

private theorem bernoulli_odd_gt_one {n : ℕ} (ho : Odd n) (h1 : 1 < n) : bernoulli n = 0 :=
  bernoulli_eq_zero_of_odd ho h1

private theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at h
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_odd_gt_one (by decide) (by decide),
    bernoulli_four_eq, bernoulli_odd_gt_one (by decide) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

private theorem bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [show (9 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at h
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_odd_gt_one (by decide) (by decide),
    bernoulli_four_eq, bernoulli_odd_gt_one (by decide) (by decide), bernoulli_six_eq,
    bernoulli_odd_gt_one (by decide) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

private theorem bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [show (11 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at h
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_odd_gt_one (by decide) (by decide),
    bernoulli_four_eq, bernoulli_odd_gt_one (by decide) (by decide), bernoulli_six_eq,
    bernoulli_odd_gt_one (by decide) (by decide), bernoulli_eight_eq,
    bernoulli_odd_gt_one (by decide) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

/-- Exact rational evaluation of the twelfth Bernoulli number: $B_{12} = -691 / 2730$. -/
theorem bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  simp only [show (13 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at h
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_odd_gt_one (by decide) (by decide),
    bernoulli_four_eq, bernoulli_odd_gt_one (by decide) (by decide), bernoulli_six_eq,
    bernoulli_odd_gt_one (by decide) (by decide), bernoulli_eight_eq,
    bernoulli_odd_gt_one (by decide) (by decide), bernoulli_ten_eq,
    bernoulli_odd_gt_one (by decide) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

private theorem powSum37_eq_mod (M : ℕ) :
    (∑ j ∈ Finset.range 37, (j : ZMod M) ^ 32) =
      (((List.range 37).foldl (fun acc j ↦ (acc + j ^ 32) % M) 0 : ℕ) : ZMod M) := by
  have hfold (n acc : ℕ) :
      (((List.range n).foldl (fun a j ↦ (a + j ^ 32) % M) acc : ℕ) : ZMod M) =
        (acc : ZMod M) + ∑ j ∈ Finset.range n, (j : ZMod M) ^ 32 := by
    induction n generalizing acc with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ZMod.natCast_mod]
      push_cast; rw [ih acc, Finset.sum_range_succ, add_assoc]
  simpa using (hfold 37 0).symm

/-- Irregularity valuation at $(p, 2k) = (37, 32)$:
$37 \mid \mathrm{num}(B_{32})$, $37^2 \nmid \mathrm{num}(B_{32})$,
$v_{37}(\mathrm{num}(B_{32})) = 1$, and $v_{37}(\mathrm{num}(B_{32} / 32)) = 1$. -/
theorem bernoulli_thirtyTwo_irregular_thirtySeven :
    (37 : ℤ) ∣ (bernoulli 32).num ∧ ¬ ((37 ^ 2 : ℕ) : ℤ) ∣ (bernoulli 32).num ∧
      multiplicity 37 (bernoulli 32).num.natAbs = 1 ∧
      multiplicity 37 ((bernoulli 32 / (32 : ℚ)).num.natAbs) = 1 := by
  have hp37 : Nat.Prime 37 := by norm_num
  have hSq : 37 ^ 2 ∣ ∑ j ∈ Finset.range 37, j ^ (2 * 16) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hmod : (List.range 37).foldl (fun a j ↦ (a + j ^ 32) % (37 ^ 2)) 0 = 0 := by decide
    have hz : (∑ j ∈ Finset.range 37, (j : ZMod (37 ^ 2)) ^ 32) = 0 := by
      rw [powSum37_eq_mod (37 ^ 2), hmod]; rfl
    simpa using hz
  have hCb : ¬ (37 ^ 3 ∣ ∑ j ∈ Finset.range 37, j ^ (2 * 16)) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hmod : (List.range 37).foldl (fun a j ↦ (a + j ^ 32) % (37 ^ 3)) 0 = 43808 := by decide
    intro hc
    have hz : (∑ j ∈ Finset.range 37, (j : ZMod (37 ^ 3)) ^ 32) = 0 := by simpa using hc
    rw [powSum37_eq_mod (37 ^ 3), hmod] at hz
    exact (by decide : ((43808 : ℕ) : ZMod (37 ^ 3)) ≠ 0) hz
  have h1 := (pow_dvd_num_bernoulli_iff_pow_dvd_powerSum (k := 16) hp37 (by decide) (by decide)
    (e := 1) (by decide)).mpr hSq
  have h2 := fun hc ↦ hCb ((pow_dvd_num_bernoulli_iff_pow_dvd_powerSum (k := 16) hp37 (by decide)
    (by decide) (e := 2) (by decide)).mp hc)
  have h3 := multiplicity_bernoulli_num_eq_one_of_powerSum (k := 16) hp37 (by decide) (by decide)
    hSq hCb
  have h4 := multiplicity_bernoulli_div_eq_one_of_powerSum (k := 16) hp37 (by decide) (by decide)
    hSq hCb
  exact ⟨by simpa using h1, h2, h3, by simpa using h4⟩

private def strictAntiFinTwoEquivProd : {n : Fin 2 → ℕ // StrictAnti n} ≃ ℕ × ℕ where
  toFun m := (m.1 1, m.1 0 - m.1 1 - 1)
  invFun p :=
    ⟨![p.1 + p.2 + 1, p.1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  left_inv m := by
    have hlt : m.1 1 < m.1 0 := m.2 (show (0 : Fin 2) < 1 by decide)
    ext i; fin_cases i <;> simp; omega
  right_inv p := by ext <;> simp; omega

private theorem tendsto_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem telescoping_harmonic_sum (c N : ℕ) :
    ∑ b ∈ Finset.range N, (1 / ((b : ℝ) + 1) - 1 / ((b : ℝ) + (c : ℝ) + 2)) =
      ∑ j ∈ Finset.range (c + 1), (1 / ((j : ℝ) + 1) - 1 / ((N : ℝ) + (j : ℝ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have htele := Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((N : ℝ) + (j : ℝ) + 1)) (c + 1)
    rw [show (N : ℝ) + ((0 : ℕ) : ℝ) + 1 = (N : ℝ) + 1 by simp,
      show (N : ℝ) + ((c + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + (c : ℝ) + 2 by push_cast; ring] at htele
    rw [← htele, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring

private theorem hasSum_partial_fraction_row (c : ℕ) :
    HasSum (fun b : ℕ ↦ 1 / (((c : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + (b : ℝ) + 2)))
      ((1 / ((c : ℝ) + 1) ^ 2) * ∑ j ∈ Finset.range (c + 1), 1 / ((j : ℝ) + 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun b ↦ by positivity)]
  have hsum_eq (N : ℕ) :
      ∑ b ∈ Finset.range N, 1 / (((c : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + (b : ℝ) + 2)) =
        (1 / ((c : ℝ) + 1) ^ 2) *
          ∑ j ∈ Finset.range (c + 1), (1 / ((j : ℝ) + 1) - 1 / ((N : ℝ) + (j : ℝ) + 1)) := by
    rw [← telescoping_harmonic_sum c N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hc : (c : ℝ) + 1 ≠ 0 := by positivity
    have hb : (b : ℝ) + 1 ≠ 0 := by positivity
    have hcb : (b : ℝ) + (c : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hc, hb, hcb]; ring
  simp_rw [hsum_eq]
  have htend_sum : Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (c + 1),
        (1 / ((j : ℝ) + 1) - 1 / ((N : ℝ) + (j : ℝ) + 1)))
      Filter.atTop (nhds (∑ j ∈ Finset.range (c + 1), (1 / ((j : ℝ) + 1) - 0))) := by
    refine tendsto_sum_real (Finset.range (c + 1)) fun j _ ↦
      Filter.Tendsto.sub tendsto_const_nhds ?_
    simpa only [Function.comp_def, Nat.cast_add, add_assoc] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat j)
  simpa only [sub_zero] using htend_sum.const_mul (1 / ((c : ℝ) + 1) ^ 2)

private theorem multipleZeta_two_one_term_eq (p : ℕ × ℕ) :
    (∏ i : Fin 2, 1 / (((strictAntiFinTwoEquivProd.symm p).1 i + 1 : ℝ) ^ ([2, 1] : List ℕ)[i])) =
      1 / (((p.1 : ℝ) + (p.2 : ℝ) + 2) ^ 2 * ((p.1 : ℝ) + 1)) := by
  rw [Fin.prod_univ_two, show ([2, 1] : List ℕ)[(0 : Fin 2)] = 2 from rfl,
    show ([2, 1] : List ℕ)[(1 : Fin 2)] = 1 from rfl, pow_one]
  simp only [strictAntiFinTwoEquivProd, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.cast_add, Nat.cast_one]
  rw [show (p.1 : ℝ) + (p.2 : ℝ) + 1 + 1 = (p.1 : ℝ) + (p.2 : ℝ) + 2 by ring, one_div_mul_one_div]

private theorem summable_multipleZeta_two_one_strict :
    Summable (fun m : {n : Fin 2 → ℕ // StrictAnti n} ↦
      ∏ i : Fin 2, 1 / ((m.1 i + 1 : ℝ) ^ ([2, 1] : List ℕ)[i])) := by
  have hsum := MultipleZeta.antitoneFinTwoEquiv.symm.summable_iff.mpr
    MultipleZeta.summable_multipleZetaStar_two_one
  refine (hsum.comp_injective Sum.inl_injective).congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [MultipleZeta.antitoneFinTwoEquiv_symm_inl_apply]

private theorem multipleZeta_two_one_eq_three :
    MultipleZeta.multipleZeta [2, 1] = MultipleZeta.multipleZeta [3] := by
  let f : ℕ × ℕ → ℝ := fun p ↦ 1 / (((p.1 : ℝ) + (p.2 : ℝ) + 2) ^ 2 * ((p.1 : ℝ) + 1))
  let g : ℕ × ℕ → ℝ := fun p ↦
    1 / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * ((p.1 : ℝ) + (p.2 : ℝ) + 2))
  have hm21 : MultipleZeta.multipleZeta [2, 1] = ∑' p : ℕ × ℕ, f p := by
    have hlhs : MultipleZeta.multipleZeta [2, 1] =
        ∑' m : {n : Fin 2 → ℕ // StrictAnti n},
          ∏ i : Fin 2, 1 / ((m.1 i + 1 : ℝ) ^ ([2, 1] : List ℕ)[i]) := rfl
    rw [hlhs, ← strictAntiFinTwoEquivProd.symm.tsum_eq]
    exact tsum_congr multipleZeta_two_one_term_eq
  have hsumm_f : Summable f := ((strictAntiFinTwoEquivProd.symm.summable_iff).mpr
    summable_multipleZeta_two_one_strict).congr multipleZeta_two_one_term_eq
  have hsumm_swap : Summable (fun p : ℕ × ℕ ↦ f p.swap) :=
    hsumm_f.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have hswap_eq : (∑' p : ℕ × ℕ, f p.swap) = MultipleZeta.multipleZeta [2, 1] := by
    rw [hm21]; exact Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) f
  have hadd_eq (p : ℕ × ℕ) : f p + f p.swap = g p := by
    simp only [f, g, Prod.fst_swap, Prod.snd_swap]
    have ha : (p.1 : ℝ) + 1 ≠ 0 := by positivity
    have hb : (p.2 : ℝ) + 1 ≠ 0 := by positivity
    have hab : (p.1 : ℝ) + (p.2 : ℝ) + 2 ≠ 0 := by positivity
    rw [show (p.2 : ℝ) + (p.1 : ℝ) + 2 = (p.1 : ℝ) + (p.2 : ℝ) + 2 by ring]
    field_simp [ha, hb, hab]; ring
  have hsumm_g : Summable g := (hsumm_f.add hsumm_swap).congr hadd_eq
  have hdouble : 2 * MultipleZeta.multipleZeta [2, 1] = ∑' p : ℕ × ℕ, g p := by
    rw [two_mul]; nth_rw 1 [hm21]; rw [← hswap_eq, ← hsumm_f.tsum_add hsumm_swap]
    exact tsum_congr hadd_eq
  have hiter : 2 * MultipleZeta.multipleZeta [2, 1] = MultipleZeta.multipleZetaStar [2, 1] := by
    rw [hdouble, hsumm_g.tsum_prod' (fun c ↦ (hasSum_partial_fraction_row c).summable)]
    have hstar := MultipleZeta.multipleZetaStar_cons_replicate_eq 1 1
    simp only [List.replicate_one] at hstar
    rw [hstar]
    refine tsum_congr fun c ↦ ?_
    rw [(hasSum_partial_fraction_row c).tsum_eq, MultipleZeta.boundedAntitoneSum_succ c 0, pow_one]
    simp only [MultipleZeta.boundedAntitoneSum_zero]
    have hc : (c : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hc]
  have hpair := MultipleZeta.multipleZetaStar_pair (s₁ := 2) (s₂ := 1) (by decide) (by decide)
  linarith

/-- Joint witness linking Euler's multiple zeta duality $\zeta(2, 1) = \zeta(3)$ with the
twelfth Bernoulli number $B_{12} = -691 / 2730$, the primality of the irregular prime $691$,
and the von Staudt–Clausen denominator product $\prod_{p \in S_6} p = 2730$. -/
private theorem zeta21EqZeta3_vonStaudtB12_691_witness :
    MultipleZeta.multipleZeta [2, 1] = MultipleZeta.multipleZeta [3] ∧
      bernoulli 12 = -691 / 2730 ∧ (bernoulli 12).num = -691 ∧ (bernoulli 12).den = 2730 ∧
      (691 : ℕ).Prime ∧ ∏ p ∈ vonStaudtPrimes 6, p = 2730 := by
  refine ⟨multipleZeta_two_one_eq_three, bernoulli_twelve_eq, ?_, ?_, by norm_num,
    by rw [vonStaudtPrimes_six]; decide⟩ <;>
    [rw [bernoulli_twelve_eq]; rw [bernoulli_twelve_eq]] <;> norm_num

/-- Positive witness for Adams's theorem at $p = 5$, $k = 5$, $e = 1$: $4 \nmid 10$, $5 \mid 10$,
and $5 \mid \mathrm{num}(B_{10}) = 5$. -/
private theorem adams_primePow_dvd_witness_k5_p5 :
    Nat.Prime 5 ∧ ¬ (5 - 1) ∣ 2 * 5 ∧ 5 ^ 1 ∣ 2 * 5 ∧
      ((5 ^ 1 : ℕ) : ℤ) ∣ (bernoulli (2 * 5)).num :=
  ⟨by norm_num, by decide, by decide,
    adams_primePow_dvd_bernoulli_num (by norm_num) (by omega) (by decide) (by decide)⟩

/-- Negative sharpness witness for Adams's theorem at $p = 2$, $k = 1$, $e = 1$: when
$(p - 1) \mid 2k$, the conclusion $p^e \mid \mathrm{num}(B_{2k})$ fails since
$\mathrm{num}(B_2) = 1$. -/
private theorem adams_primePow_dvd_sharpness_witness :
    Nat.Prime 2 ∧ 1 ≤ 1 ∧ (2 - 1) ∣ 2 * 1 ∧ 2 ^ 1 ∣ 2 * 1 ∧
      ¬ ((2 ^ 1 : ℕ) : ℤ) ∣ (bernoulli (2 * 1)).num := by
  refine ⟨Nat.prime_two, le_rfl, by decide, by decide, ?_⟩
  rw [show 2 * 1 = 2 by rfl, bernoulli_two]; norm_num

end PaperLib.NumberTheory.OhnoKummerPocklington

end
