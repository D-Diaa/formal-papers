module

public import PaperLib.NumberTheory.Cyclotomic.Zsigmondy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Cyclotomic Coprime Parts, Cores, and Prime-Exponent Quotients

This module decomposes natural-number cyclotomic evaluations `Nat.cyclotomicEval n a` into their
$n$-coprime part `Nat.cyclotomicCoprimePart n a` ($P_n(a)$) and $n$-divisible part
`Nat.cyclotomicDivisiblePart n a` ($R_n(a)$), relates them to the $n$-coprime cyclotomic core
`Nat.cyclotomicCore n a` ($\Phi_n^{\mathrm{core}}(a)$), and develops the arithmetic of
exponent-$p$ cyclotomic quotients `Nat.cyclotomicQuotient p q` ($Q_p(q) = (q^p - 1)/(q - 1)$),
their $p$-coprime cores `Nat.cyclotomicQuotientCore p q`, finite-field Frobenius conjugates, and
least Zsigmondy prime selectors `Nat.minZsigmondyPrimeQuotient` and `Nat.minZsigmondyPrimeCore`.

## Main declarations

- `Nat.cyclotomicCoprimePart`, `Nat.cyclotomicDivisiblePart`, `Nat.cyclotomicCore`,
  `Nat.cyclotomicQuotientGcd`, `Nat.cyclotomicQuotient`, `Nat.cyclotomicQuotientCore`,
  `Nat.minZsigmondyPrimeQuotient`, `Nat.minZsigmondyPrimeCore`: prime-factorization splits,
  gcd-normalized cyclotomic cores, prime-exponent quotients, and least Zsigmondy prime selectors.
- `Nat.cyclotomicEval_eq_cyclotomicCoprimePart_mul_cyclotomicDivisiblePart`,
  `Nat.isZsigmondyPrime_of_prime_dvd_cyclotomicCoprimePart`, `Nat.cyclotomicDivisiblePart_eq_gcd`,
  `Nat.cyclotomicCore_eq_cyclotomicCoprimePart`, `Nat.one_lt_cyclotomicCore`,
  `Nat.two_rpow_sqrt_sub_logb_sub_two_lt_cyclotomicCore`,
  `Nat.padicValNat_pow_sub_one_of_prime_dvd_cyclotomicCoprimePart`: factorization, Zsigmondy prime
  divisors, archimedean lower bounds, and bounded-exponent $\ell$-adic valuations.
- `Nat.cyclotomicQuotient_eq_sum_range`, `Nat.not_cyclotomicQuotient_dvd_pow_sub_one`,
  `Nat.cyclotomicQuotient_sq_mul_add_one`,
  `FiniteField.natDegree_and_coeff_zero_minpoly_of_orderOf_eq_cyclotomicQuotient`: geometric sum
  identities, non-divisibility, and finite-field Frobenius conjugates of order $Q_p(|F|)$.
- `Nat.isZsigmondyPrime_of_prime_dvd_cyclotomicQuotient`,
  `Nat.isZsigmondyPrime_minZsigmondyPrimeQuotient`, `Nat.isZsigmondyPrime_minZsigmondyPrimeCore`,
  `Nat.lcm_two_dvd_pred_minZsigmondyPrimeCore`, `Nat.twenty_three_le_minZsigmondyPrimeCore_eleven`:
  odd-prime cyclotomic quotient cores, least Zsigmondy primes, and $p = 11$ lower bounds.
-/

public section

namespace Nat

section DefinitionsAndImmediateAPI
open Finset
/-- The $n$-coprime part $P_n(a)$ of `Nat.cyclotomicEval n a`: the product of
$\ell^{v_\ell(\lvert \Phi_n(a) \rvert)}$ over primes $\ell \mid \lvert \Phi_n(a) \rvert$ with
$\ell \nmid n$. -/
noncomputable def cyclotomicCoprimePart (n a : ℕ) : ℕ :=
  ∏ ℓ ∈ (cyclotomicEval n a).primeFactors.filter (fun ℓ ↦ ¬ ℓ ∣ n),
    ℓ ^ (cyclotomicEval n a).factorization ℓ

/-- Definitional unfolding of `Nat.cyclotomicCoprimePart`. -/
theorem cyclotomicCoprimePart_def (n a : ℕ) :
    cyclotomicCoprimePart n a = ∏ ℓ ∈ (cyclotomicEval n a).primeFactors.filter (fun ℓ ↦ ¬ ℓ ∣ n),
      ℓ ^ (cyclotomicEval n a).factorization ℓ := by rfl

/-- For every $a \in \mathbb{N}$, the $0$-coprime cyclotomic part equals $1$. -/
@[simp, grind =] theorem cyclotomicCoprimePart_zero_left (a : ℕ) : cyclotomicCoprimePart 0 a = 1 :=
  by simp [cyclotomicCoprimePart_def]

/-- For all $n, a \in \mathbb{N}$, `Nat.cyclotomicCoprimePart n a` is positive. -/
theorem cyclotomicCoprimePart_pos (n a : ℕ) : 0 < cyclotomicCoprimePart n a :=
  Finset.prod_pos fun _ hℓ ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos _

/-- For all $n, a \in \mathbb{N}$, `Nat.cyclotomicCoprimePart n a` is nonzero. -/
@[simp] theorem cyclotomicCoprimePart_ne_zero (n a : ℕ) : cyclotomicCoprimePart n a ≠ 0 :=
  (cyclotomicCoprimePart_pos n a).ne'

/-- For $a > 1$, the $1$-coprime cyclotomic part equals $a - 1$. -/
@[simp, grind =] theorem cyclotomicCoprimePart_one_left {a : ℕ} (ha : 1 < a) :
    cyclotomicCoprimePart 1 a = a - 1 := by
  rw [cyclotomicCoprimePart_def, cyclotomicEval_one ha.le,
    Finset.filter_true_of_mem fun ℓ hℓ ↦ (Nat.prime_of_mem_primeFactors hℓ).not_dvd_one,
    ← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self (by omega : a - 1 ≠ 0)

/-- The $n$-divisible part $R_n(a)$ of `Nat.cyclotomicEval n a`: the product of
$\ell^{v_\ell(\lvert \Phi_n(a) \rvert)}$ over primes $\ell \mid \lvert \Phi_n(a) \rvert$ with
$\ell \mid n$. -/
noncomputable def cyclotomicDivisiblePart (n a : ℕ) : ℕ :=
  ∏ ℓ ∈ (cyclotomicEval n a).primeFactors.filter (· ∣ n), ℓ ^ (cyclotomicEval n a).factorization ℓ

/-- Definitional unfolding of `Nat.cyclotomicDivisiblePart`. -/
theorem cyclotomicDivisiblePart_def (n a : ℕ) :
    cyclotomicDivisiblePart n a = ∏ ℓ ∈ (cyclotomicEval n a).primeFactors.filter (· ∣ n),
      ℓ ^ (cyclotomicEval n a).factorization ℓ := by rfl

/-- For every $a \in \mathbb{N}$, the $0$-divisible cyclotomic part equals $1$. -/
@[simp, grind =] theorem cyclotomicDivisiblePart_zero_left (a : ℕ) :
    cyclotomicDivisiblePart 0 a = 1 := by simp [cyclotomicDivisiblePart_def]

/-- For every $a \in \mathbb{N}$, the $1$-divisible cyclotomic part equals $1$. -/
@[simp, grind =] theorem cyclotomicDivisiblePart_one_left (a : ℕ) :
    cyclotomicDivisiblePart 1 a = 1 := by
  rw [cyclotomicDivisiblePart_def,
    Finset.filter_false_of_mem fun ℓ hℓ ↦ (Nat.prime_of_mem_primeFactors hℓ).not_dvd_one]; simp

/-- For all $n, a \in \mathbb{N}$, `Nat.cyclotomicDivisiblePart n a` is positive. -/
theorem cyclotomicDivisiblePart_pos (n a : ℕ) : 0 < cyclotomicDivisiblePart n a :=
  Finset.prod_pos fun _ hℓ ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos _

/-- For all $n, a \in \mathbb{N}$, `Nat.cyclotomicDivisiblePart n a` is nonzero. -/
@[simp] theorem cyclotomicDivisiblePart_ne_zero (n a : ℕ) : cyclotomicDivisiblePart n a ≠ 0 :=
  (cyclotomicDivisiblePart_pos n a).ne'

/-- The $n$-coprime cyclotomic core $\Phi_n^{\mathrm{core}}(a) :=
\lvert \Phi_n(a) \rvert / \gcd(\lvert \Phi_n(a) \rvert, n)$. -/
noncomputable def cyclotomicCore (n a : ℕ) : ℕ := cyclotomicEval n a / (cyclotomicEval n a).gcd n

/-- Definitional unfolding of `Nat.cyclotomicCore`. -/
theorem cyclotomicCore_def (n a : ℕ) :
    cyclotomicCore n a = cyclotomicEval n a / (cyclotomicEval n a).gcd n := by rfl

/-- For every $a \in \mathbb{N}$, the $0$-th cyclotomic core equals $1$. -/
@[simp, grind =] theorem cyclotomicCore_zero_left (a : ℕ) : cyclotomicCore 0 a = 1 := by
  simp [cyclotomicCore_def]

/-- For $a \ge 1$, the $1$-st cyclotomic core equals $a - 1$. -/
@[simp, grind =] theorem cyclotomicCore_one_left {a : ℕ} (ha : 1 ≤ a) :
    cyclotomicCore 1 a = a - 1 := by simp [cyclotomicCore_def, cyclotomicEval_one ha]

/-- For $a > 1$ and any $n \in \mathbb{N}$, `Nat.cyclotomicCore n a` is positive. -/
theorem cyclotomicCore_pos {n a : ℕ} (ha : 1 < a) : 0 < cyclotomicCore n a := by
  rw [cyclotomicCore_def]; have hpos := cyclotomicEval_pos (n := n) ha
  exact Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hpos)

/-- For $a > 1$ and any $n \in \mathbb{N}$, `Nat.cyclotomicCore n a` is nonzero. -/
theorem cyclotomicCore_ne_zero {n a : ℕ} (ha : 1 < a) : cyclotomicCore n a ≠ 0 :=
  (cyclotomicCore_pos ha).ne'

/-- Greatest common divisor $d_p(q) := \gcd(p, q - 1)$ for prime-exponent cyclotomic quotients. -/
def cyclotomicQuotientGcd (p q : ℕ) : ℕ := p.gcd (q - 1)

/-- Definitional unfolding of `Nat.cyclotomicQuotientGcd`. -/
theorem cyclotomicQuotientGcd_def (p q : ℕ) : cyclotomicQuotientGcd p q = p.gcd (q - 1) := by rfl

/-- For every $q \in \mathbb{N}$, `Nat.cyclotomicQuotientGcd 0 q` equals $q - 1$. -/
@[simp, grind =] theorem cyclotomicQuotientGcd_zero_left (q : ℕ) :
    cyclotomicQuotientGcd 0 q = q - 1 := by simp [cyclotomicQuotientGcd_def]

/-- For every $q \in \mathbb{N}$, `Nat.cyclotomicQuotientGcd 1 q` equals $1$. -/
@[simp, grind =] theorem cyclotomicQuotientGcd_one_left (q : ℕ) : cyclotomicQuotientGcd 1 q = 1 :=
  by simp [cyclotomicQuotientGcd_def]

/-- Exponent-$p$ cyclotomic quotient $Q_p(q) := (q^p - 1) / (q - 1)$. -/
def cyclotomicQuotient (p q : ℕ) : ℕ := (q ^ p - 1) / (q - 1)

/-- Definitional unfolding of `Nat.cyclotomicQuotient`. -/
theorem cyclotomicQuotient_def (p q : ℕ) : cyclotomicQuotient p q = (q ^ p - 1) / (q - 1) := by rfl

/-- For every $q \in \mathbb{N}$, `Nat.cyclotomicQuotient 0 q` equals $0$. -/
@[simp, grind =] theorem cyclotomicQuotient_zero_left (q : ℕ) : cyclotomicQuotient 0 q = 0 := by
  simp [cyclotomicQuotient_def]

/-- For $q \ge 2$, `Nat.cyclotomicQuotient 1 q` equals $1$. -/
@[simp, grind =] theorem cyclotomicQuotient_one_left {q : ℕ} (hq : 2 ≤ q) :
    cyclotomicQuotient 1 q = 1 := by rw [cyclotomicQuotient_def, pow_one, Nat.div_self (by omega)]

/-- The $p$-coprime core $Q_p^{\mathrm{core}}(q) := Q_p(q) / \gcd(Q_p(q), p)$. -/
def cyclotomicQuotientCore (p q : ℕ) : ℕ := cyclotomicQuotient p q / (cyclotomicQuotient p q).gcd p

/-- Definitional unfolding of `Nat.cyclotomicQuotientCore`. -/
theorem cyclotomicQuotientCore_def (p q : ℕ) :
    cyclotomicQuotientCore p q = cyclotomicQuotient p q / (cyclotomicQuotient p q).gcd p := by rfl

/-- For every $q \in \mathbb{N}$, `Nat.cyclotomicQuotientCore 0 q` equals $0$. -/
@[simp, grind =] theorem cyclotomicQuotientCore_zero_left (q : ℕ) :
    cyclotomicQuotientCore 0 q = 0 := by simp [cyclotomicQuotientCore_def]

/-- For $q \ge 2$, `Nat.cyclotomicQuotientCore 1 q` equals $1$. -/
@[simp, grind =] theorem cyclotomicQuotientCore_one_left {q : ℕ} (hq : 2 ≤ q) :
    cyclotomicQuotientCore 1 q = 1 := by
  simp [cyclotomicQuotientCore_def, cyclotomicQuotient_one_left hq]

/-- Canonical base-$q$ Zsigmondy prime $r_p(q) := \mathrm{minFac}(Q_p^{\mathrm{core}}(q))$. -/
def minZsigmondyPrimeQuotient (p q : ℕ) : ℕ := (cyclotomicQuotientCore p q).minFac

/-- Definitional unfolding of `Nat.minZsigmondyPrimeQuotient`. -/
theorem minZsigmondyPrimeQuotient_def (p q : ℕ) :
    minZsigmondyPrimeQuotient p q = (cyclotomicQuotientCore p q).minFac := by rfl

/-- For every $q \in \mathbb{N}$, `Nat.minZsigmondyPrimeQuotient 0 q` equals $2$. -/
@[simp, grind =] theorem minZsigmondyPrimeQuotient_zero_left (q : ℕ) :
    minZsigmondyPrimeQuotient 0 q = 2 := by simp [minZsigmondyPrimeQuotient_def]

/-- For $q \ge 2$, `Nat.minZsigmondyPrimeQuotient 1 q` equals $1$. -/
@[simp, grind =] theorem minZsigmondyPrimeQuotient_one_left {q : ℕ} (hq : 2 ≤ q) :
    minZsigmondyPrimeQuotient 1 q = 1 := by
  simp [minZsigmondyPrimeQuotient_def, cyclotomicQuotientCore_one_left hq]

/-- Canonical Zsigmondy prime $r_p(a, e) := \mathrm{minFac}(\Phi_{p e}^{\mathrm{core}}(a))$. -/
noncomputable def minZsigmondyPrimeCore (p a e : ℕ) : ℕ := (cyclotomicCore (p * e) a).minFac

/-- Definitional unfolding of `Nat.minZsigmondyPrimeCore`. -/
theorem minZsigmondyPrimeCore_def (p a e : ℕ) :
    minZsigmondyPrimeCore p a e = (cyclotomicCore (p * e) a).minFac := by rfl

/-- For all $a, e \in \mathbb{N}$, `Nat.minZsigmondyPrimeCore 0 a e` equals $1$. -/
@[simp, grind =] theorem minZsigmondyPrimeCore_zero_left (a e : ℕ) :
    minZsigmondyPrimeCore 0 a e = 1 := by simp [minZsigmondyPrimeCore_def]

/-- For all $p, a \in \mathbb{N}$, `Nat.minZsigmondyPrimeCore p a 0` equals $1$. -/
@[simp, grind =] theorem minZsigmondyPrimeCore_zero_right (p a : ℕ) :
    minZsigmondyPrimeCore p a 0 = 1 := by simp [minZsigmondyPrimeCore_def]
end DefinitionsAndImmediateAPI

section CoprimePartAndValuation
open Finset
private lemma factorization_prod_primeFactors_filter (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ ℓ ∈ m.primeFactors.filter P, ℓ ^ m.factorization ℓ).factorization =
      m.factorization.filter P := by
  have heq : ∏ ℓ ∈ m.primeFactors.filter P, ℓ ^ m.factorization ℓ =
      (m.factorization.filter P).prod (· ^ ·) := by
    rw [Finsupp.prod, Finsupp.support_filter, Nat.support_factorization]
    exact Finset.prod_congr rfl fun ℓ hℓ ↦ by
      rw [Finsupp.filter_apply_pos P m.factorization (Finset.mem_filter.mp hℓ).2]
  have hle : m.factorization.filter P ≤ m.factorization := fun p ↦ by
    rw [Finsupp.filter_apply]; split_ifs <;> simp
  rw [heq]
  exact Nat.factorization_prod_pow_eq_self_of_le_factorization hle

/-- For prime $\ell$, $v_\ell(P_n(a))$ is $0$ if $\ell \mid n$ and $v_\ell(\lvert \Phi_n(a) \rvert)$
otherwise. -/
theorem padicValNat_cyclotomicCoprimePart {ℓ n a : ℕ} (hℓ : ℓ.Prime) :
    padicValNat ℓ (cyclotomicCoprimePart n a) =
      if ℓ ∣ n then 0 else padicValNat ℓ (cyclotomicEval n a) := by
  rw [padicValNat_def, ← Nat.factorization_def _ hℓ, padicValNat_def, ← Nat.factorization_def _ hℓ,
    cyclotomicCoprimePart_def, factorization_prod_primeFactors_filter, Finsupp.filter_apply]
  by_cases h : ℓ ∣ n <;> simp [h]

/-- For prime $\ell$, $v_\ell(R_n(a))$ is $v_\ell(\lvert \Phi_n(a) \rvert)$ if $\ell \mid n$ and $0$
otherwise. -/
theorem padicValNat_cyclotomicDivisiblePart {ℓ n a : ℕ} (hℓ : ℓ.Prime) :
    padicValNat ℓ (cyclotomicDivisiblePart n a) =
      if ℓ ∣ n then padicValNat ℓ (cyclotomicEval n a) else 0 := by
  rw [padicValNat_def, ← Nat.factorization_def _ hℓ, padicValNat_def, ← Nat.factorization_def _ hℓ,
    cyclotomicDivisiblePart_def, factorization_prod_primeFactors_filter, Finsupp.filter_apply]

/-- For $a > 1$ and any $n \in \mathbb{N}$, $\lvert \Phi_n(a) \rvert = P_n(a) R_n(a)$. -/
theorem cyclotomicEval_eq_cyclotomicCoprimePart_mul_cyclotomicDivisiblePart {n a : ℕ} (ha : 1 < a) :
    cyclotomicEval n a = cyclotomicCoprimePart n a * cyclotomicDivisiblePart n a := by
  rw [cyclotomicCoprimePart_def, cyclotomicDivisiblePart_def, mul_comm,
    Finset.prod_filter_mul_prod_filter_not, ← Nat.prod_factorization_eq_prod_primeFactors,
    Nat.prod_factorization_pow_eq_self (cyclotomicEval_ne_zero ha)]

/-- For $a > 1$, `Nat.cyclotomicCoprimePart n a` divides `Nat.cyclotomicEval n a`. -/
theorem cyclotomicCoprimePart_dvd_cyclotomicEval {n a : ℕ} (ha : 1 < a) :
    cyclotomicCoprimePart n a ∣ cyclotomicEval n a :=
  ⟨cyclotomicDivisiblePart n a,
    cyclotomicEval_eq_cyclotomicCoprimePart_mul_cyclotomicDivisiblePart ha⟩

/-- For $a > 1$, `Nat.cyclotomicDivisiblePart n a` divides `Nat.cyclotomicEval n a`. -/
theorem cyclotomicDivisiblePart_dvd_cyclotomicEval {n a : ℕ} (ha : 1 < a) :
    cyclotomicDivisiblePart n a ∣ cyclotomicEval n a :=
  ⟨cyclotomicCoprimePart n a, by
    rw [mul_comm, ← cyclotomicEval_eq_cyclotomicCoprimePart_mul_cyclotomicDivisiblePart ha]⟩

/-- For all $n, a \in \mathbb{N}$, `Nat.cyclotomicCoprimePart n a` is coprime to $n$. -/
theorem coprime_cyclotomicCoprimePart (n a : ℕ) : (cyclotomicCoprimePart n a).Coprime n := by
  refine Nat.coprime_of_dvd' fun p hp hp_cop hp_n ↦ ?_
  have hpos := (hp.dvd_iff_one_le_factorization (cyclotomicCoprimePart_ne_zero n a)).mp hp_cop
  rw [cyclotomicCoprimePart_def, factorization_prod_primeFactors_filter, Finsupp.filter_apply]
    at hpos
  simp [hp_n] at hpos

/-- Every prime divisor of `Nat.cyclotomicDivisiblePart n a` divides $n$. -/
theorem dvd_of_prime_dvd_cyclotomicDivisiblePart {ℓ n a : ℕ} (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ cyclotomicDivisiblePart n a) : ℓ ∣ n := by
  by_contra hnot
  have hpos := (hℓ.dvd_iff_one_le_factorization (cyclotomicDivisiblePart_ne_zero n a)).mp hdvd
  rw [cyclotomicDivisiblePart_def, factorization_prod_primeFactors_filter, Finsupp.filter_apply]
    at hpos
  simp [hnot] at hpos

/-- Every divisor $d \mid \lvert \Phi_n(a) \rvert$ ($a > 1$) coprime to $n$ divides $P_n(a)$. -/
theorem dvd_cyclotomicCoprimePart_of_dvd_cyclotomicEval_of_coprime {d n a : ℕ} (ha : 1 < a)
    (hd : d ∣ cyclotomicEval n a) (hcop : d.Coprime n) : d ∣ cyclotomicCoprimePart n a := by
  rw [cyclotomicEval_eq_cyclotomicCoprimePart_mul_cyclotomicDivisiblePart ha, mul_comm] at hd
  refine (Nat.coprime_of_dvd' fun p hp hpd hp_div ↦ ?_).dvd_of_dvd_mul_left hd
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd
    (dvd_of_prime_dvd_cyclotomicDivisiblePart hp hp_div) hcop).elim

/-- If a prime $\ell$ divides $P_n(a)$, then $n \ge 1$. -/
theorem one_le_of_prime_dvd_cyclotomicCoprimePart {ℓ n a : ℕ} (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ cyclotomicCoprimePart n a) : 1 ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [cyclotomicCoprimePart_zero_left] at hdvd; exact absurd hdvd hℓ.not_dvd_one
  · omega

/-- For $a > 1$, every prime $\ell \mid P_n(a)$ satisfies
$\mathrm{ord}_{\mathbb{Z}/\ell\mathbb{Z}}(a) = n$. -/
theorem orderOf_zmod_eq_of_prime_dvd_cyclotomicCoprimePart {ℓ n a : ℕ} (ha : 1 < a) (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ cyclotomicCoprimePart n a) : orderOf (a : ZMod ℓ) = n := by
  have hℓn : ¬ ℓ ∣ n := fun h ↦
    hℓ.not_dvd_one ((coprime_cyclotomicCoprimePart n a).gcd_eq_one ▸ Nat.dvd_gcd hdvd h)
  exact orderOf_zmod_eq_of_prime_dvd_cyclotomicEval_of_not_dvd hℓ ha
    (hdvd.trans (cyclotomicCoprimePart_dvd_cyclotomicEval ha)) hℓn

/-- For $a > 1$, every prime $\ell \mid P_n(a)$ is a Zsigmondy prime for $(a, n)$. -/
theorem isZsigmondyPrime_of_prime_dvd_cyclotomicCoprimePart {ℓ n a : ℕ} (ha : 1 < a) (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ cyclotomicCoprimePart n a) : IsZsigmondyPrime a n ℓ :=
  (isZsigmondyPrime_iff_orderOf_eq_of_pos ha.le (one_le_of_prime_dvd_cyclotomicCoprimePart hℓ hdvd)
    hℓ).mpr (orderOf_zmod_eq_of_prime_dvd_cyclotomicCoprimePart ha hℓ hdvd)

/-- For $a > 1$ and prime $\ell \mid P_n(a)$, $n \mid \ell - 1$. -/
theorem dvd_sub_one_of_prime_dvd_cyclotomicCoprimePart {ℓ n a : ℕ} (ha : 1 < a) (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ cyclotomicCoprimePart n a) : n ∣ ℓ - 1 :=
  (isZsigmondyPrime_of_prime_dvd_cyclotomicCoprimePart ha hℓ hdvd).dvd_sub_one

/-- For $a > 1$ and prime $\ell \mid P_n(a)$, $n < \ell$. -/
theorem lt_of_prime_dvd_cyclotomicCoprimePart {ℓ n a : ℕ} (ha : 1 < a) (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ cyclotomicCoprimePart n a) : n < ℓ :=
  (isZsigmondyPrime_of_prime_dvd_cyclotomicCoprimePart ha hℓ hdvd).lt_prime

/-- For $n \ge 3$ and $a > 1$, `Nat.cyclotomicDivisiblePart n a` is squarefree. -/
theorem squarefree_cyclotomicDivisiblePart {n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a) :
    Squarefree (cyclotomicDivisiblePart n a) := by
  rw [Nat.squarefree_iff_factorization_le_one (cyclotomicDivisiblePart_ne_zero n a)]
  intro p; by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, ← padicValNat_def, padicValNat_cyclotomicDivisiblePart hp]
    split_ifs with hpn
    · exact padicValNat_cyclotomicEval_le_one_of_dvd hn ha hp hpn
    · omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- For $n \ge 3$ and $a > 1$, $R_n(a) = \gcd(\lvert \Phi_n(a) \rvert, n)$. -/
theorem cyclotomicDivisiblePart_eq_gcd {n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a) :
    cyclotomicDivisiblePart n a = (cyclotomicEval n a).gcd n := by
  have hgcd_ne := (Nat.gcd_pos_of_pos_right (cyclotomicEval n a) (by omega : 0 < n)).ne'
  refine Nat.eq_of_factorization_eq (cyclotomicDivisiblePart_ne_zero n a) hgcd_ne fun p ↦ ?_
  rw [Nat.factorization_gcd (cyclotomicEval_ne_zero ha) (by omega : n ≠ 0), Finsupp.inf_apply]
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, ← padicValNat_def, padicValNat_cyclotomicDivisiblePart hp,
      Nat.factorization_def (cyclotomicEval n a) hp, ← padicValNat_def]
    split_ifs with hpn
    · have hle1 := padicValNat_cyclotomicEval_le_one_of_dvd hn ha hp hpn
      have hge1 := (hp.dvd_iff_one_le_factorization (by omega)).mp hpn; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpn]; simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- For $n \ge 3$ and $a > 1$, $R_n(a) \mid n$. -/
theorem cyclotomicDivisiblePart_dvd {n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a) :
    cyclotomicDivisiblePart n a ∣ n := by
  rw [cyclotomicDivisiblePart_eq_gcd hn ha]; exact Nat.gcd_dvd_right _ _

/-- For $n \ge 3$ and $a > 1$, $R_n(a) \le n$. -/
theorem cyclotomicDivisiblePart_le {n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a) :
    cyclotomicDivisiblePart n a ≤ n := Nat.le_of_dvd (by omega) (cyclotomicDivisiblePart_dvd hn ha)

/-- For $n \ge 3$ and $a > 1$, $\Phi_n^{\mathrm{core}}(a) = P_n(a)$. -/
theorem cyclotomicCore_eq_cyclotomicCoprimePart {n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a) :
    cyclotomicCore n a = cyclotomicCoprimePart n a := by
  rw [cyclotomicCore_def, ← cyclotomicDivisiblePart_eq_gcd hn ha,
    cyclotomicEval_eq_cyclotomicCoprimePart_mul_cyclotomicDivisiblePart ha,
    Nat.mul_div_cancel _ (cyclotomicDivisiblePart_pos n a)]

/-- For $n \ge 3$ and $a > 1$, $\Phi_n^{\mathrm{core}}(a)$ is coprime to $n$. -/
theorem coprime_cyclotomicCore {n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a) :
    (cyclotomicCore n a).Coprime n := by
  rw [cyclotomicCore_eq_cyclotomicCoprimePart hn ha]; exact coprime_cyclotomicCoprimePart n a

/-- Every Zsigmondy prime $r$ for $(a, n)$ ($a > 1$) divides $P_n(a)$. -/
theorem IsZsigmondyPrime.dvd_cyclotomicCoprimePart {a n r : ℕ} (ha : 1 < a)
    (h : IsZsigmondyPrime a n r) : r ∣ cyclotomicCoprimePart n a :=
  dvd_cyclotomicCoprimePart_of_dvd_cyclotomicEval_of_coprime ha h.dvd_cyclotomicEval
    (h.prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h.pos h.lt_prime))

/-- For $n \ge 3$ and $a > 1$, every Zsigmondy prime $r$ for $(a, n)$ divides
$\Phi_n^{\mathrm{core}}(a)$. -/
theorem IsZsigmondyPrime.dvd_cyclotomicCore {a n r : ℕ} (hn : 3 ≤ n) (ha : 1 < a)
    (h : IsZsigmondyPrime a n r) : r ∣ cyclotomicCore n a := by
  rw [cyclotomicCore_eq_cyclotomicCoprimePart hn ha]; exact h.dvd_cyclotomicCoprimePart ha

/-- For $n \ge 3$ and $a > 1$ with $(a, n) \ne (2, 6)$, $1 < P_n(a)$. -/
theorem one_lt_cyclotomicCoprimePart {n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a)
    (hne : ¬ (a = 2 ∧ n = 6)) : 1 < cyclotomicCoprimePart n a := by
  have hex : ∃ r, IsZsigmondyPrime a n r := by
    rw [exists_isZsigmondyPrime_iff ha (by omega)]
    rintro (⟨hn2, -⟩ | ⟨rfl, rfl⟩); · omega
    · exact hne ⟨rfl, rfl⟩
  obtain ⟨r, hr⟩ := hex
  exact lt_of_lt_of_le hr.prime.one_lt
    (Nat.le_of_dvd (cyclotomicCoprimePart_pos n a) (hr.dvd_cyclotomicCoprimePart ha))

/-- For $n \ge 3$ and $a > 1$ with $(a, n) \ne (2, 6)$, $1 < \Phi_n^{\mathrm{core}}(a)$. -/
theorem one_lt_cyclotomicCore {n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a) (hne : ¬ (a = 2 ∧ n = 6)) :
    1 < cyclotomicCore n a := by
  rw [cyclotomicCore_eq_cyclotomicCoprimePart hn ha]; exact one_lt_cyclotomicCoprimePart hn ha hne

/-- Archimedean lower bound for $P_n(a)$ ($n \ge 3, a > 1$):
$2^{\sqrt{n / 2} - \log_2 n - 2} < P_n(a)$. -/
theorem two_rpow_sqrt_sub_logb_sub_two_lt_cyclotomicCoprimePart {n a : ℕ} (hn : 3 ≤ n)
    (ha : 1 < a) :
    (2 : ℝ) ^ (Real.sqrt ((n : ℝ) / 2) - Real.logb 2 (n : ℝ) - 2) <
      (cyclotomicCoprimePart n a : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcyc : (2 : ℝ) ^ ((n.totient : ℝ) - 2) < (cyclotomicEval n a : ℝ) := by
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    exact two_pow_totient_div_four_lt_cyclotomicEval (by omega) ha
  have hsqrt : (2 : ℝ) ^ (Real.sqrt ((n : ℝ) / 2) - 2) ≤ (2 : ℝ) ^ ((n.totient : ℝ) - 2) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [sqrt_half_le_totient n])
  have hprod : (cyclotomicEval n a : ℝ) ≤ (cyclotomicCoprimePart n a : ℝ) * (n : ℝ) := by
    have hnat : cyclotomicEval n a ≤ cyclotomicCoprimePart n a * n := by
      rw [cyclotomicEval_eq_cyclotomicCoprimePart_mul_cyclotomicDivisiblePart ha]
      exact Nat.mul_le_mul_left _ (cyclotomicDivisiblePart_le hn ha)
    exact_mod_cast hnat
  rw [show Real.sqrt ((n : ℝ) / 2) - Real.logb 2 (n : ℝ) - 2 =
      (Real.sqrt ((n : ℝ) / 2) - 2) - Real.logb 2 (n : ℝ) by ring,
    Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hn_pos, div_lt_iff₀ hn_pos]
  exact (hsqrt.trans_lt hcyc).trans_le hprod

/-- Archimedean lower bound for $\Phi_n^{\mathrm{core}}(a)$ ($n \ge 3, a > 1$):
$2^{\sqrt{n / 2} - \log_2 n - 2} < \Phi_n^{\mathrm{core}}(a)$. -/
theorem two_rpow_sqrt_sub_logb_sub_two_lt_cyclotomicCore {n a : ℕ} (hn : 3 ≤ n) (ha : 1 < a) :
    (2 : ℝ) ^ (Real.sqrt ((n : ℝ) / 2) - Real.logb 2 (n : ℝ) - 2) < (cyclotomicCore n a : ℝ) := by
  rw [cyclotomicCore_eq_cyclotomicCoprimePart hn ha]
  exact two_rpow_sqrt_sub_logb_sub_two_lt_cyclotomicCoprimePart hn ha

/-- If $a > 1$ and a prime $\ell$ divides $P_m(a)$, then $\ell \nmid a$. -/
theorem not_dvd_base_of_prime_dvd_cyclotomicCoprimePart {ℓ m a : ℕ} (ha : 1 < a) (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ cyclotomicCoprimePart m a) : ¬ ℓ ∣ a :=
  (isZsigmondyPrime_of_prime_dvd_cyclotomicCoprimePart ha hℓ hdvd).not_dvd_base

/-- If $a > 1$, $\ell$ is prime with $\ell \mid P_m(a)$, and $m \nmid n$, then
$v_\ell(a^n - 1) = 0$. -/
theorem padicValNat_pow_sub_one_eq_zero_of_prime_dvd_cyclotomicCoprimePart_of_not_dvd
    {ℓ m n a : ℕ} (ha : 1 < a) (hℓ : ℓ.Prime) (hdvd : ℓ ∣ cyclotomicCoprimePart m a)
    (hnot : ¬ m ∣ n) : padicValNat ℓ (a ^ n - 1) = 0 := by
  rw [padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd
    (mt (isZsigmondyPrime_of_prime_dvd_cyclotomicCoprimePart ha hℓ hdvd).dvd_pow_sub_one_iff_dvd.mp
      hnot)

/-- If $a > 1$, $\ell$ is prime with $\ell \mid P_m(a)$, $1 \le n < m \ell$, and $m \mid n$, then
$v_\ell(a^n - 1) = v_\ell(P_m(a))$. -/
theorem padicValNat_pow_sub_one_eq_of_prime_dvd_cyclotomicCoprimePart_of_dvd {ℓ m n a : ℕ}
    (ha : 1 < a) (hℓ : ℓ.Prime) (hdvd : ℓ ∣ cyclotomicCoprimePart m a) (hn1 : 1 ≤ n)
    (hn_lt : n < m * ℓ) (hmn : m ∣ n) :
    padicValNat ℓ (a ^ n - 1) = padicValNat ℓ (cyclotomicCoprimePart m a) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hprim := isZsigmondyPrime_of_prime_dvd_cyclotomicCoprimePart ha hℓ hdvd
  have hℓm : ¬ ℓ ∣ m := fun h ↦
    hℓ.not_dvd_one ((coprime_cyclotomicCoprimePart m a).gcd_eq_one ▸ Nat.dvd_gcd hdvd h)
  rw [padicValNat_pow_sub_one_eq_sum_cyclotomicEval hn1 ha, padicValNat_cyclotomicCoprimePart hℓ]
  simp only [hℓm, ↓reduceIte]
  refine Finset.sum_eq_single m (fun d hd hdm ↦ ?_) (fun hm_not ↦
    absurd (Nat.mem_divisors.mpr ⟨hmn, by omega⟩) hm_not)
  by_contra hval_ne
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hℓ_cyc_d : ℓ ∣ cyclotomicEval d a := by
    by_contra hnot_dvd
    rw [padicValNat_def, multiplicity_eq_zero_of_not_dvd hnot_dvd] at hval_ne
    exact hval_ne rfl
  have hmd : m ∣ d := hprim.dvd_pow_sub_one_iff_dvd.mp
    (hℓ_cyc_d.trans (cyclotomicEval_dvd_pow_sub_one dvd_rfl ha.le))
  have hdm_gt1 : 1 < d / m := by
    have hlt_md : m < d := lt_of_le_of_ne (Nat.le_of_dvd hd_pos hmd) (Ne.symm hdm)
    rwa [Nat.lt_div_iff_mul_lt' hmd, mul_one]
  have hp_eq : (d / m).minFac = ℓ := eq_of_prime_dvd_div_orderOf_of_dvd_cyclotomicEval hℓ
    (Nat.minFac_prime hdm_gt1.ne') hd_pos ha hℓ_cyc_d (hprim.orderOf_eq.symm ▸ Nat.minFac_dvd _)
  obtain ⟨k, hk⟩ : ℓ ∣ d / m := hp_eq ▸ Nat.minFac_dvd (d / m)
  have hmℓ_dvd : m * ℓ ∣ d := ⟨k, by rw [← Nat.mul_div_cancel' hmd, hk, mul_assoc]⟩
  have hle_dn := Nat.le_of_dvd hn1 (hmℓ_dvd.trans (Nat.dvd_of_mem_divisors hd)); omega

/-- Unified bounded-exponent $\ell$-adic valuation formula for primes $\ell \mid P_m(a)$
($a > 1, 1 \le n < m \ell$). -/
theorem padicValNat_pow_sub_one_of_prime_dvd_cyclotomicCoprimePart {ℓ m n a : ℕ} (ha : 1 < a)
    (hℓ : ℓ.Prime) (hdvd : ℓ ∣ cyclotomicCoprimePart m a) (hn1 : 1 ≤ n) (hn_lt : n < m * ℓ) :
    padicValNat ℓ (a ^ n - 1) = if m ∣ n then padicValNat ℓ (cyclotomicCoprimePart m a) else 0 := by
  split_ifs with hmn
  · exact padicValNat_pow_sub_one_eq_of_prime_dvd_cyclotomicCoprimePart_of_dvd ha hℓ hdvd hn1
      hn_lt hmn
  · exact padicValNat_pow_sub_one_eq_zero_of_prime_dvd_cyclotomicCoprimePart_of_not_dvd ha hℓ hdvd
      hmn
end CoprimePartAndValuation

section CyclotomicQuotientArithmetic
open Finset
/-- For $p \ge 1$ and any $q \in \mathbb{N}$, $0 < d_p(q) \le p$. -/
theorem cyclotomicQuotientGcd_pos_and_le {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    0 < cyclotomicQuotientGcd p q ∧ cyclotomicQuotientGcd p q ≤ p :=
  ⟨Nat.gcd_pos_of_pos_left _ hp, Nat.gcd_le_left _ hp⟩

/-- For all $p, q \in \mathbb{N}$, $Q_p(q) (q - 1) = q^p - 1$. -/
theorem cyclotomicQuotient_mul_sub_one (p q : ℕ) :
    cyclotomicQuotient p q * (q - 1) = q ^ p - 1 := by
  rw [cyclotomicQuotient_def]; exact Nat.div_mul_cancel (q.sub_one_dvd_pow_sub_one p)

/-- Geometric-sum expansion: for $q \ge 2$ and all $p \in \mathbb{N}$,
$Q_p(q) = \sum_{i=0}^{p-1} q^i$. -/
theorem cyclotomicQuotient_eq_sum_range {q : ℕ} (hq : 2 ≤ q) (p : ℕ) :
    cyclotomicQuotient p q = ∑ i ∈ range p, q ^ i := by
  refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) ?_
  rw [cyclotomicQuotient_mul_sub_one, geom_sum_mul_of_one_le (by omega) p]

/-- For $p \ge 1$ and $q \ge 2$, $0 < Q_p(q)$. -/
theorem cyclotomicQuotient_pos {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    0 < cyclotomicQuotient p q := by
  rw [cyclotomicQuotient_eq_sum_range hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos (by omega) i) ⟨0, Finset.mem_range.mpr hp⟩

/-- For $p \ge 2$ and $q \ge 2$, $q^{p - 1} < Q_p(q)$. -/
theorem pow_pred_lt_cyclotomicQuotient {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    q ^ (p - 1) < cyclotomicQuotient p q := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  rw [cyclotomicQuotient_eq_sum_range hq, Finset.sum_range_succ]
  have h1 : 1 ≤ ∑ i ∈ range (k + 1), q ^ i := by
    simpa using Finset.single_le_sum (f := fun i ↦ q ^ i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : 0 < k + 1))
  change q ^ (k + 1) < (∑ i ∈ range (k + 1), q ^ i) + q ^ (k + 1)
  omega

/-- For $q \ge 2$ and $1 \le j < p$, $Q_p(q) \nmid q^j - 1$. -/
theorem not_cyclotomicQuotient_dvd_pow_sub_one {p q j : ℕ} (hq : 2 ≤ q) (hj1 : 1 ≤ j)
    (hjp : j < p) : ¬ cyclotomicQuotient p q ∣ q ^ j - 1 := by
  have hpos : 0 < q ^ j - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
  have hle : q ^ j ≤ q ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.not_dvd_of_pos_of_lt hpos
    (lt_of_lt_of_le (by omega) (hle.trans (pow_pred_lt_cyclotomicQuotient (by omega) hq).le))

/-- For $p \ge 1$ and any $q \in \mathbb{N}$, $Q_p(q) \le p \, Q_p^{\mathrm{core}}(q)$. -/
theorem cyclotomicQuotient_le_mul_cyclotomicQuotientCore {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    cyclotomicQuotient p q ≤ p * cyclotomicQuotientCore p q :=
  calc cyclotomicQuotient p q
      = (cyclotomicQuotient p q).gcd p * cyclotomicQuotientCore p q := by
        rw [cyclotomicQuotientCore_def, mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    _ ≤ p * cyclotomicQuotientCore p q := Nat.mul_le_mul_right _ (Nat.gcd_le_right _ hp)

/-- Quadratic base identity: for $q_0 \ge 2$ and all $p \in \mathbb{N}$,
$Q_p(q_0^2)(q_0 + 1) = Q_p(q_0)(q_0^p + 1)$. -/
theorem cyclotomicQuotient_sq_mul_add_one {q₀ : ℕ} (hq₀ : 2 ≤ q₀) (p : ℕ) :
    cyclotomicQuotient p (q₀ ^ 2) * (q₀ + 1) = cyclotomicQuotient p q₀ * (q₀ ^ p + 1) := by
  refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₀ - 1) ?_
  have hsq : (q₀ + 1) * (q₀ - 1) = q₀ ^ 2 - 1 := by simpa using (Nat.sq_sub_sq q₀ 1).symm
  have hpow : (q₀ ^ p - 1) * (q₀ ^ p + 1) = (q₀ ^ 2) ^ p - 1 := by
    rw [mul_comm, ← pow_mul, mul_comm 2 p, pow_mul]; simpa using (Nat.sq_sub_sq (q₀ ^ p) 1).symm
  calc cyclotomicQuotient p (q₀ ^ 2) * (q₀ + 1) * (q₀ - 1)
      = cyclotomicQuotient p (q₀ ^ 2) * (q₀ ^ 2 - 1) := by rw [mul_assoc, hsq]
    _ = (q₀ ^ p - 1) * (q₀ ^ p + 1) := (cyclotomicQuotient_mul_sub_one p (q₀ ^ 2)).trans hpow.symm
    _ = cyclotomicQuotient p q₀ * (q₀ ^ p + 1) * (q₀ - 1) := by
        rw [← cyclotomicQuotient_mul_sub_one p q₀]; ring

/-- For $p \ge 1$ and $q \ge 2$, $Q_p(q)$ is coprime to $q$. -/
theorem coprime_cyclotomicQuotient_base {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    (cyclotomicQuotient p q).Coprime q := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  rw [cyclotomicQuotient_eq_sum_range hq, Finset.sum_range_succ', pow_zero]
  have hmul : ∑ x ∈ range k, q ^ (x + 1) = q * ∑ x ∈ range k, q ^ x := by
    simp_rw [pow_succ', ← Finset.mul_sum]
  rw [hmul]
  exact ((Nat.coprime_mul_left_add_right q 1 _).mpr (Nat.coprime_one_right q)).symm
end CyclotomicQuotientArithmetic

end Nat

namespace FiniteField
open _root_.Polynomial Finset
/-- Over a finite field $F$, if $\omega \in E$ has multiplicative order $Q_p(|F|)$ ($p \ge 1$), its
$p$ Frobenius powers $\omega^{|F|^j}$ ($0 \le j < p$) are pairwise distinct. -/
theorem eq_of_pow_card_pow_eq_of_orderOf_eq_cyclotomicQuotient {F E : Type*} [Field F] [Fintype F]
    [Field E] {p : ℕ} {ω : E} (hord : orderOf ω = Nat.cyclotomicQuotient p (Fintype.card F))
    ⦃i j : ℕ⦄ (hi : i < p) (hj : j < p)
    (heq : ω ^ (Fintype.card F ^ i) = ω ^ (Fintype.card F ^ j)) : i = j := by
  have hcard : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hp1 : 1 ≤ p := by omega
  have hpos : 0 < orderOf ω := hord ▸ Nat.cyclotomicQuotient_pos hp1 hcard
  have hω_ne : ω ≠ 0 := fun h0 ↦ by rw [h0, orderOf_zero] at hpos; exact lt_irrefl 0 hpos
  have haux : ∀ ⦃a b : ℕ⦄, a < b → b < p → ω ^ (Fintype.card F ^ a) ≠ ω ^ (Fintype.card F ^ b) := by
    intro a b hab hbp hpow_eq
    have hle : Fintype.card F ^ a ≤ Fintype.card F ^ b :=
      Nat.pow_le_pow_right (by omega) hab.le
    have hmul_eq : ω ^ (Fintype.card F ^ a) * ω ^ (Fintype.card F ^ b - Fintype.card F ^ a) =
        ω ^ (Fintype.card F ^ a) * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hpow_eq]
    have hpow1 : ω ^ (Fintype.card F ^ b - Fintype.card F ^ a) = 1 :=
      mul_left_cancel₀ (pow_ne_zero _ hω_ne) hmul_eq
    rw [show Fintype.card F ^ b - Fintype.card F ^ a =
        Fintype.card F ^ a * (Fintype.card F ^ (b - a) - 1) by
      rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_of_le hab.le]] at hpow1
    have hdvd := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
    have hcop := (Nat.coprime_cyclotomicQuotient_base hp1 hcard).pow_right a
    exact Nat.not_cyclotomicQuotient_dvd_pow_sub_one hcard (by omega) (by omega)
      (hcop.dvd_of_dvd_mul_left hdvd)
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd heq (haux hij hj)
  · rfl
  · exact absurd heq.symm (haux hji hi)

/-- `Set.InjOn` form of Frobenius conjugate distinctness for elements of order $Q_p(|F|)$. -/
theorem injOn_pow_card_pow_of_orderOf_eq_cyclotomicQuotient {F E : Type*} [Field F] [Fintype F]
    [Field E] {p : ℕ} {ω : E} (hord : orderOf ω = Nat.cyclotomicQuotient p (Fintype.card F)) :
    Set.InjOn (fun j ↦ ω ^ (Fintype.card F ^ j)) ↑(range p) := fun _ hi _ hj heq ↦
  eq_of_pow_card_pow_eq_of_orderOf_eq_cyclotomicQuotient hord
    (Finset.mem_coe.mp hi |> Finset.mem_range.mp)
    (Finset.mem_coe.mp hj |> Finset.mem_range.mp) heq

/-- For any finite field $F$ and $\omega \in M$ in a commutative monoid $M$,
$\prod_{j=0}^{p-1} \omega^{|F|^j} = \omega^{Q_p(|F|)}$. -/
theorem prod_pow_card_pow_eq_pow_cyclotomicQuotient {F M : Type*} [Field F] [Fintype F]
    [CommMonoid M] (p : ℕ) (ω : M) :
    ∏ j ∈ range p, ω ^ (Fintype.card F ^ j) = ω ^ Nat.cyclotomicQuotient p (Fintype.card F) := by
  rw [Finset.prod_pow_eq_pow_sum, Nat.cyclotomicQuotient_eq_sum_range Fintype.one_lt_card]

/-- If $\omega$ has multiplicative order $Q_p(|F|)$, then $\prod_{j=0}^{p-1} \omega^{|F|^j} = 1$. -/
theorem prod_pow_card_pow_eq_one_of_orderOf_eq_cyclotomicQuotient {F M : Type*} [Field F]
    [Fintype F] [CommMonoid M] {p : ℕ} {ω : M}
    (hord : orderOf ω = Nat.cyclotomicQuotient p (Fintype.card F)) :
    ∏ j ∈ range p, ω ^ (Fintype.card F ^ j) = 1 := by
  rw [prod_pow_card_pow_eq_pow_cyclotomicQuotient, ← hord, pow_orderOf_eq_one]

/-- In any degree-$p$ finite-field extension $E/F$, an element $\omega \in E$ of multiplicative
order $Q_p(|F|)$ has minimal polynomial of degree $p$ and constant term $(-1)^p$. -/
theorem natDegree_and_coeff_zero_minpoly_of_orderOf_eq_cyclotomicQuotient {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] [Module.Finite F E] {p : ℕ}
    (hdeg : Module.finrank F E = p) {ω : E}
    (hord : orderOf ω = Nat.cyclotomicQuotient p (Fintype.card F)) :
    (minpoly F ω).natDegree = p ∧ (minpoly F ω).coeff 0 = (-1 : F) ^ p := by
  classical
  have hinj := injOn_pow_card_pow_of_orderOf_eq_cyclotomicQuotient hord
  have hprod := prod_pow_card_pow_eq_one_of_orderOf_eq_cyclotomicQuotient hord
  have hmonic : (minpoly F ω).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral ω)
  let P : E[X] := (minpoly F ω).map (algebraMap F E)
  have hP_monic : P.Monic := hmonic.map _
  let S : Finset E := (range p).image (fun j ↦ ω ^ (Fintype.card F ^ j))
  have hS_card : #S = p := (card_image_of_injOn hinj).trans (card_range p)
  have hroot : ∀ x ∈ S, IsRoot P x := by
    intro x hx; rcases mem_image.mp hx with ⟨j, _, rfl⟩
    rw [IsRoot.def, eval_map, ← aeval_def]
    have hpow : ω ^ (Fintype.card F ^ j) = (FiniteField.frobeniusAlgHom F E ^ j) ω := by
      rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
    rw [hpow, aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdvd : (∏ x ∈ S, (X - C x)) ∣ P :=
    Finset.prod_dvd_of_coprime
      (fun x _ y _ hxy ↦ (_root_.Polynomial.pairwise_coprime_X_sub_C Function.injective_id) hxy)
      (fun x hx ↦ dvd_iff_isRoot.mpr (hroot x hx))
  have hQ_monic : (∏ x ∈ S, (X - C x)).Monic := monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C x
  have hQ_deg : (∏ x ∈ S, (X - C x)).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C x]; simp [hS_card]
  have hp_le : p ≤ (minpoly F ω).natDegree :=
    calc p = (∏ x ∈ S, (X - C x)).natDegree := hQ_deg.symm
      _ ≤ P.natDegree := natDegree_le_of_dvd hdvd hP_monic.ne_zero
      _ = (minpoly F ω).natDegree := hmonic.natDegree_map _
  have hnat : (minpoly F ω).natDegree = p := le_antisymm (hdeg ▸ minpoly.natDegree_le ω) hp_le
  have hPQ : P = ∏ x ∈ S, (X - C x) :=
    eq_of_monic_of_dvd_of_natDegree_le hQ_monic hP_monic hdvd
      ((hmonic.natDegree_map _).trans (hnat.trans hQ_deg.symm)).le
  have heval0 : eval 0 P = (-1 : E) ^ p := by
    rw [hPQ, Finset.prod_image hinj, eval_prod]
    simp only [eval_sub, eval_X, eval_C, zero_sub]
    rw [Finset.prod_neg, card_range, hprod, mul_one]
  have hmap0 : algebraMap F E ((minpoly F ω).coeff 0) = algebraMap F E ((-1 : F) ^ p) := by
    rw [map_pow, map_neg, map_one, ← heval0, ← coeff_zero_eq_eval_zero, coeff_map]
  exact ⟨hnat, (algebraMap F E).injective hmap0⟩

/-- Constant-term projection of
`FiniteField.natDegree_and_coeff_zero_minpoly_of_orderOf_eq_cyclotomicQuotient`. -/
theorem coeff_zero_minpoly_of_orderOf_eq_cyclotomicQuotient {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Module.Finite F E] {p : ℕ} (hdeg : Module.finrank F E = p) {ω : E}
    (hord : orderOf ω = Nat.cyclotomicQuotient p (Fintype.card F)) :
    (minpoly F ω).coeff 0 = (-1 : F) ^ p :=
  (natDegree_and_coeff_zero_minpoly_of_orderOf_eq_cyclotomicQuotient hdeg hord).2

/-- Concrete finite-field witness over `GaloisField 2 3 / ZMod 2` ($p = 3, |F| = 2, Q_3(2) = 7$). -/
theorem exists_nontrivial_orderOf_eq_cyclotomicQuotient_three_two :
    Nontrivial (GaloisField 2 3) ∧ Module.finrank (ZMod 2) (GaloisField 2 3) = 3 ∧
      ∃ ω : GaloisField 2 3,
        orderOf ω = Nat.cyclotomicQuotient 3 (Fintype.card (ZMod 2)) ∧
          (minpoly (ZMod 2) ω).natDegree = 3 ∧
          (minpoly (ZMod 2) ω).coeff 0 = (-1 : ZMod 2) ^ 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 3)ˣ)
  have hord : orderOf (u : GaloisField 2 3) = Nat.cyclotomicQuotient 3 (Fintype.card (ZMod 2)) := by
    rw [orderOf_units, hu, Nat.card_units, GaloisField.card 2 3 (by decide), ZMod.card 2,
      Nat.cyclotomicQuotient_def]
    decide
  obtain ⟨hdeg, hcoeff⟩ :=
    natDegree_and_coeff_zero_minpoly_of_orderOf_eq_cyclotomicQuotient hfin hord
  exact ⟨inferInstance, hfin, u, hord, hdeg, hcoeff⟩
end FiniteField

namespace Nat

section PrimeExponentAndMinPrime
open Finset Polynomial
/-- For odd $p$ and $q \ge 2$, $Q_p(q)$ is odd. -/
theorem odd_cyclotomicQuotient {p q : ℕ} (hp : Odd p) (hq : 2 ≤ q) :
    Odd (cyclotomicQuotient p q) := by
  rw [cyclotomicQuotient_eq_sum_range hq]
  obtain ⟨m, rfl⟩ := hp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, add_assoc]
    have hev : Even (q ^ (2 * m + 1) + q ^ (2 * m + 1 + 1)) := by
      rw [show q ^ (2 * m + 1) + q ^ (2 * m + 1 + 1) = q ^ (2 * m + 1) * (1 + q) by
        rw [pow_succ]; ring]
      rcases Nat.even_or_odd q with hq_ev | ⟨k, rfl⟩
      · exact (hq_ev.pow_of_ne_zero (by omega)).mul_right _
      · exact Even.mul_left ⟨k + 1, by ring⟩ _
    exact ih.add_even hev

/-- For a prime $p$ and $q \ge 2$, $Q_p(q) = \lvert \Phi_p(q) \rvert$. -/
theorem cyclotomicQuotient_eq_cyclotomicEval {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) :
    cyclotomicQuotient p q = cyclotomicEval p q := by
  have : Fact p.Prime := ⟨hp⟩
  refine Nat.cast_injective (R := ℤ) (Eq.symm ?_)
  rw [intCast_cyclotomicEval (by omega), Polynomial.cyclotomic_prime,
    ← Polynomial.coe_evalRingHom, map_sum, cyclotomicQuotient_eq_sum_range hq, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- For an odd prime $p \ge 3$ and $q \ge 2$, $p^2 \nmid Q_p(q)$. -/
theorem not_sq_dvd_cyclotomicQuotient {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : 2 ≤ q) :
    ¬ p ^ 2 ∣ cyclotomicQuotient p q := by
  have : Fact p.Prime := ⟨hp⟩
  rw [cyclotomicQuotient_eq_cyclotomicEval hp hq]; intro hsq
  have hval := padicValNat_cyclotomicEval_le_one_of_dvd hp3 (by omega : 1 < q) hp dvd_rfl
  rw [padicValNat_def] at hval
  have h2le := (multiplicity_dvd_iff_le (cyclotomicEval_ne_zero (by omega))).mp hsq; omega

/-- For a prime $p$ and $q \ge 2$, $Q_p^{\mathrm{core}}(q) = \Phi_p^{\mathrm{core}}(q)$. -/
theorem cyclotomicQuotientCore_eq_cyclotomicCore {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) :
    cyclotomicQuotientCore p q = cyclotomicCore p q := by
  rw [cyclotomicQuotientCore_def, cyclotomicCore_def, cyclotomicQuotient_eq_cyclotomicEval hp hq]

/-- For an odd prime $p \ge 3$ and $q \ge 2$, $Q_p^{\mathrm{core}}(q) = P_p(q)$. -/
theorem cyclotomicQuotientCore_eq_cyclotomicCoprimePart {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : 2 ≤ q) : cyclotomicQuotientCore p q = cyclotomicCoprimePart p q := by
  rw [cyclotomicQuotientCore_eq_cyclotomicCore hp hq,
    cyclotomicCore_eq_cyclotomicCoprimePart hp3 (by omega)]

/-- For an odd prime $p \ge 3$ and $q \ge 2$, $1 < Q_p^{\mathrm{core}}(q)$. -/
theorem one_lt_cyclotomicQuotientCore {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : 2 ≤ q) :
    1 < cyclotomicQuotientCore p q := by
  rw [cyclotomicQuotientCore_eq_cyclotomicCore hp hq]
  refine one_lt_cyclotomicCore hp3 (by omega) ?_; rintro ⟨-, rfl⟩; exact absurd hp (by decide)

/-- For an odd prime $p \ge 3$ and $q \ge 2$, $\gcd(Q_p^{\mathrm{core}}(q), p) = 1$. -/
theorem coprime_cyclotomicQuotientCore {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : 2 ≤ q) :
    (cyclotomicQuotientCore p q).Coprime p := by
  rw [cyclotomicQuotientCore_eq_cyclotomicCoprimePart hp hp3 hq]
  exact coprime_cyclotomicCoprimePart p q

/-- For prime $p$ and $q \ge 2$, every prime $r \ne p$ dividing $Q_p(q)$ is a Zsigmondy prime for
$(q, p)$. -/
theorem isZsigmondyPrime_of_prime_dvd_cyclotomicQuotient {p q r : ℕ} (hp : p.Prime) (hq : 2 ≤ q)
    (hr : r.Prime) (hrp : r ≠ p) (hdvd : r ∣ cyclotomicQuotient p q) : IsZsigmondyPrime q p r := by
  rw [cyclotomicQuotient_eq_cyclotomicEval hp hq] at hdvd
  have hr_cop := dvd_cyclotomicCoprimePart_of_dvd_cyclotomicEval_of_coprime (by omega) hdvd
    (hr.coprime_iff_not_dvd.mpr (mt (prime_dvd_prime_iff_eq hr hp).mp hrp))
  exact isZsigmondyPrime_of_prime_dvd_cyclotomicCoprimePart (by omega) hr hr_cop

/-- For odd prime $p \ge 3$ and $q \ge 2$, every divisor $r$ of $Q_p(q)$ is odd. -/
theorem odd_of_dvd_cyclotomicQuotient {p q r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : 2 ≤ q)
    (hdvd : r ∣ cyclotomicQuotient p q) : Odd r :=
  Odd.of_dvd_nat (odd_cyclotomicQuotient (hp.odd_of_ne_two (by omega)) hq) hdvd

/-- For odd prime $p \ge 3$ and $q \ge 2$, every prime $r \ne p$ dividing $Q_p(q)$ satisfies
$2 p \mid r - 1$. -/
theorem two_mul_dvd_pred_of_prime_dvd_cyclotomicQuotient {p q r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : 2 ≤ q) (hr : r.Prime) (hrp : r ≠ p) (hdvd : r ∣ cyclotomicQuotient p q) :
    2 * p ∣ r - 1 := by
  have hprim := isZsigmondyPrime_of_prime_dvd_cyclotomicQuotient hp hq hr hrp hdvd
  have hodd : Odd r := odd_of_dvd_cyclotomicQuotient hp hp3 hq hdvd
  have h2 : 2 ∣ r - 1 := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by omega⟩
  exact (prime_two.coprime_iff_not_dvd.mpr
    (hp.odd_of_ne_two (by omega)).not_two_dvd_nat).mul_dvd_of_dvd_of_dvd h2 hprim.dvd_sub_one

/-- For odd prime $p \ge 3$ and $q \ge 2$, every prime $r \ne p$ dividing $Q_p(q)$ satisfies
$2 p + 1 \le r$. -/
theorem two_mul_add_one_le_of_prime_dvd_cyclotomicQuotient {p q r : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (hq : 2 ≤ q) (hr : r.Prime) (hrp : r ≠ p) (hdvd : r ∣ cyclotomicQuotient p q) :
    2 * p + 1 ≤ r := by
  have hr2 := hr.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < r - 1)
    (two_mul_dvd_pred_of_prime_dvd_cyclotomicQuotient hp hp3 hq hr hrp hdvd); omega

/-- For prime $p$ and $q \ge 2$, no prime $r \ne p$ dividing $Q_p(q)$ divides $q^i - 1$
($0 < i < p$). -/
theorem not_dvd_pow_sub_one_of_prime_dvd_cyclotomicQuotient {p q r i : ℕ} (hp : p.Prime)
    (hq : 2 ≤ q) (hr : r.Prime) (hrp : r ≠ p) (hdvd : r ∣ cyclotomicQuotient p q) (hi0 : 0 < i)
    (hip : i < p) : ¬ r ∣ q ^ i - 1 :=
  (isZsigmondyPrime_of_prime_dvd_cyclotomicQuotient hp hq hr hrp hdvd).not_dvd_of_lt hi0 hip

/-- For odd prime $p \ge 3$ and $q \ge 2$, no prime $r \ne p$ dividing $Q_p(q)$ divides $q^i + 1$
($0 < i \le p$). -/
theorem not_dvd_pow_add_one_of_prime_dvd_cyclotomicQuotient {p q r i : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (hq : 2 ≤ q) (hr : r.Prime) (hrp : r ≠ p) (hdvd : r ∣ cyclotomicQuotient p q)
    (hi0 : 0 < i) (hip : i ≤ p) : ¬ r ∣ q ^ i + 1 := by
  have hprim := isZsigmondyPrime_of_prime_dvd_cyclotomicQuotient hp hq hr hrp hdvd
  have hr_ge := two_mul_add_one_le_of_prime_dvd_cyclotomicQuotient hp hp3 hq hr hrp hdvd
  intro hdvd_add
  have hdvd_2i : r ∣ q ^ (2 * i) - 1 := by
    rw [mul_comm 2 i, pow_mul, show (q ^ i) ^ 2 - 1 = (q ^ i + 1) * (q ^ i - 1) by
      simpa using Nat.sq_sub_sq (q ^ i) 1]
    exact dvd_mul_of_dvd_left hdvd_add _
  have hcop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (mt (prime_dvd_prime_iff_eq hp prime_two).mp (by omega))
  have hpi : p ∣ i := hcop.dvd_of_dvd_mul_left (hprim.dvd_pow_sub_one_iff_dvd.mp hdvd_2i)
  obtain rfl : i = p := le_antisymm hip (Nat.le_of_dvd hi0 hpi)
  have hdvd2 : r ∣ (q ^ i + 1) - (q ^ i - 1) := Nat.dvd_sub hdvd_add hprim.dvd
  have hpos : 1 ≤ q ^ i := Nat.one_le_pow i q (by omega)
  rw [show (q ^ i + 1) - (q ^ i - 1) = 2 by omega] at hdvd2
  have hle2 := Nat.le_of_dvd (by decide) hdvd2; omega

private lemma minZsigmondyPrimeQuotient_prime_ne_and_dvd {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : 2 ≤ q) :
    (minZsigmondyPrimeQuotient p q).Prime ∧ minZsigmondyPrimeQuotient p q ≠ p ∧
      minZsigmondyPrimeQuotient p q ∣ cyclotomicQuotient p q := by
  have h1lt := one_lt_cyclotomicQuotientCore hp hp3 hq
  have hr_prime : (minZsigmondyPrimeQuotient p q).Prime := by
    rw [minZsigmondyPrimeQuotient_def]; exact Nat.minFac_prime h1lt.ne'
  have hr_core : minZsigmondyPrimeQuotient p q ∣ cyclotomicQuotientCore p q := by
    rw [minZsigmondyPrimeQuotient_def]; exact Nat.minFac_dvd _
  have hr_ne : minZsigmondyPrimeQuotient p q ≠ p := fun heq ↦ by
    rw [heq] at hr_core
    exact hp.not_dvd_one ((coprime_cyclotomicQuotientCore hp hp3 hq).gcd_eq_one ▸
      Nat.dvd_gcd hr_core dvd_rfl)
  exact ⟨hr_prime, hr_ne, hr_core.trans (by
    rw [cyclotomicQuotientCore_def]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))⟩

/-- For odd prime $p \ge 3$ and $q \ge 2$, $r_p(q)$ is a Zsigmondy prime for $(q, p)$. -/
theorem isZsigmondyPrime_minZsigmondyPrimeQuotient {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : 2 ≤ q) : IsZsigmondyPrime q p (minZsigmondyPrimeQuotient p q) := by
  obtain ⟨hr, hrp, hdvd⟩ := minZsigmondyPrimeQuotient_prime_ne_and_dvd hp hp3 hq
  exact isZsigmondyPrime_of_prime_dvd_cyclotomicQuotient hp hq hr hrp hdvd

/-- For odd prime $p \ge 3$ and $q \ge 2$, $r_p(q)$ is odd. -/
theorem odd_minZsigmondyPrimeQuotient {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : 2 ≤ q) :
    Odd (minZsigmondyPrimeQuotient p q) := by
  obtain ⟨_, _, hdvd⟩ := minZsigmondyPrimeQuotient_prime_ne_and_dvd hp hp3 hq
  exact odd_of_dvd_cyclotomicQuotient hp hp3 hq hdvd

/-- For odd prime $p \ge 3$ and $q \ge 2$, $q \bmod r_p(q)$ has multiplicative order $p$. -/
theorem orderOf_zmod_minZsigmondyPrimeQuotient {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : 2 ≤ q) : orderOf (q : ZMod (minZsigmondyPrimeQuotient p q)) = p :=
  (isZsigmondyPrime_minZsigmondyPrimeQuotient hp hp3 hq).orderOf_eq

/-- For odd prime $p \ge 3$ and $q \ge 2$, $2 p \mid r_p(q) - 1$. -/
theorem two_mul_dvd_pred_minZsigmondyPrimeQuotient {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : 2 ≤ q) : 2 * p ∣ minZsigmondyPrimeQuotient p q - 1 := by
  obtain ⟨hr, hrp, hdvd⟩ := minZsigmondyPrimeQuotient_prime_ne_and_dvd hp hp3 hq
  exact two_mul_dvd_pred_of_prime_dvd_cyclotomicQuotient hp hp3 hq hr hrp hdvd

/-- For odd prime $p \ge 3$ and $q \ge 2$, $2 p + 1 \le r_p(q)$. -/
theorem two_mul_add_one_le_minZsigmondyPrimeQuotient {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : 2 ≤ q) : 2 * p + 1 ≤ minZsigmondyPrimeQuotient p q := by
  obtain ⟨hr, hrp, hdvd⟩ := minZsigmondyPrimeQuotient_prime_ne_and_dvd hp hp3 hq
  exact two_mul_add_one_le_of_prime_dvd_cyclotomicQuotient hp hp3 hq hr hrp hdvd

/-- For odd prime $p \ge 3$, $q \ge 2$, and $0 < i < p$, $r_p(q) \nmid q^i - 1$. -/
theorem not_minZsigmondyPrimeQuotient_dvd_pow_sub_one {p q i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : 2 ≤ q) (hi0 : 0 < i) (hip : i < p) : ¬ minZsigmondyPrimeQuotient p q ∣ q ^ i - 1 :=
  (isZsigmondyPrime_minZsigmondyPrimeQuotient hp hp3 hq).not_dvd_of_lt hi0 hip

/-- For odd prime $p \ge 3$, $q \ge 2$, and $0 < i \le p$, $r_p(q) \nmid q^i + 1$. -/
theorem not_minZsigmondyPrimeQuotient_dvd_pow_add_one {p q i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : 2 ≤ q) (hi0 : 0 < i) (hip : i ≤ p) : ¬ minZsigmondyPrimeQuotient p q ∣ q ^ i + 1 := by
  obtain ⟨hr, hrp, hdvd⟩ := minZsigmondyPrimeQuotient_prime_ne_and_dvd hp hp3 hq
  exact not_dvd_pow_add_one_of_prime_dvd_cyclotomicQuotient hp hp3 hq hr hrp hdvd hi0 hip

/-- For all $p, a, e \in \mathbb{N}$, $r_p(a, e)$ divides $\Phi_{p e}^{\mathrm{core}}(a)$. -/
theorem minZsigmondyPrimeCore_dvd_cyclotomicCore (p a e : ℕ) :
    minZsigmondyPrimeCore p a e ∣ cyclotomicCore (p * e) a := by
  rw [minZsigmondyPrimeCore_def]; exact Nat.minFac_dvd _

/-- For $p \ge 3$, $a \ge 2$, $e \ge 1$, and $(a, p e) \ne (2, 6)$, $r_p(a, e)$ is a Zsigmondy
prime for $(a, p e)$. -/
theorem isZsigmondyPrime_minZsigmondyPrimeCore {p a e : ℕ} (hp3 : 3 ≤ p) (ha : 2 ≤ a) (he : 1 ≤ e)
    (hne : ¬ (a = 2 ∧ p * e = 6)) : IsZsigmondyPrime a (p * e) (minZsigmondyPrimeCore p a e) := by
  have hpe3 : 3 ≤ p * e := le_trans hp3 (Nat.le_mul_of_pos_right p he)
  have h1lt := one_lt_cyclotomicCore hpe3 (by omega) hne
  have hr_prime : (minZsigmondyPrimeCore p a e).Prime := by
    rw [minZsigmondyPrimeCore_def]; exact Nat.minFac_prime h1lt.ne'
  have hr_dvd : minZsigmondyPrimeCore p a e ∣ cyclotomicCoprimePart (p * e) a := by
    rw [← cyclotomicCore_eq_cyclotomicCoprimePart hpe3 (by omega)]
    exact minZsigmondyPrimeCore_dvd_cyclotomicCore p a e
  exact isZsigmondyPrime_of_prime_dvd_cyclotomicCoprimePart (by omega) hr_prime hr_dvd

/-- For $p \ge 3$, $a \ge 2$, $e \ge 1$, and $(a, p e) \ne (2, 6)$, $r_p(a, e)$ divides
$\lvert \Phi_{p e}(a) \rvert$. -/
theorem minZsigmondyPrimeCore_dvd_cyclotomicEval {p a e : ℕ} (hp3 : 3 ≤ p) (ha : 2 ≤ a)
    (he : 1 ≤ e) (hne : ¬ (a = 2 ∧ p * e = 6)) :
    minZsigmondyPrimeCore p a e ∣ cyclotomicEval (p * e) a :=
  (isZsigmondyPrime_minZsigmondyPrimeCore hp3 ha he hne).dvd_cyclotomicEval

/-- For $p \ge 3$, $a \ge 2$, $e \ge 1$, and $(a, p e) \ne (2, 6)$, $r_p(a, e)$ divides
$a^{p e} - 1$. -/
theorem minZsigmondyPrimeCore_dvd_pow_sub_one {p a e : ℕ} (hp3 : 3 ≤ p) (ha : 2 ≤ a) (he : 1 ≤ e)
    (hne : ¬ (a = 2 ∧ p * e = 6)) : minZsigmondyPrimeCore p a e ∣ a ^ (p * e) - 1 :=
  (isZsigmondyPrime_minZsigmondyPrimeCore hp3 ha he hne).dvd

/-- For $p \ge 3$, $a \ge 2$, $e \ge 1$, and $(a, p e) \ne (2, 6)$, $r_p(a, e)$ divides
$Q_p(a^e)$. -/
theorem minZsigmondyPrimeCore_dvd_cyclotomicQuotient {p a e : ℕ} (hp3 : 3 ≤ p) (ha : 2 ≤ a)
    (he : 1 ≤ e) (hne : ¬ (a = 2 ∧ p * e = 6)) :
    minZsigmondyPrimeCore p a e ∣ cyclotomicQuotient p (a ^ e) := by
  have hprim := isZsigmondyPrime_minZsigmondyPrimeCore hp3 ha he hne
  have hdvd_prod : minZsigmondyPrimeCore p a e ∣ cyclotomicQuotient p (a ^ e) * (a ^ e - 1) := by
    rw [cyclotomicQuotient_mul_sub_one, ← pow_mul, mul_comm e p]
    exact hprim.dvd
  have he_lt : e < p * e := (one_mul e).symm.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) he)
  exact (hprim.prime.dvd_mul.mp hdvd_prod).resolve_right (hprim.not_dvd_of_lt he he_lt)

/-- For odd prime $p \ge 3$, $a \ge 2$, $e \ge 1$, and $(a, p e) \ne (2, 6)$,
$\mathrm{lcm}(2, p e) \mid r_p(a, e) - 1$. -/
theorem lcm_two_dvd_pred_minZsigmondyPrimeCore {p a e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : 2 ≤ a) (he : 1 ≤ e) (hne : ¬ (a = 2 ∧ p * e = 6)) :
    Nat.lcm 2 (p * e) ∣ minZsigmondyPrimeCore p a e - 1 := by
  have hprim := isZsigmondyPrime_minZsigmondyPrimeCore hp3 ha he hne
  have hae2 : 2 ≤ a ^ e := le_trans ha (Nat.le_self_pow (by omega) a)
  have hodd := odd_of_dvd_cyclotomicQuotient hp hp3 hae2
    (minZsigmondyPrimeCore_dvd_cyclotomicQuotient hp3 ha he hne)
  have h2 : 2 ∣ minZsigmondyPrimeCore p a e - 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  exact Nat.lcm_dvd h2 hprim.dvd_sub_one

/-- When $e$ is odd ($p \ge 3$ prime, $a \ge 2$, $(a, p e) \ne (2, 6)$),
$2 p e \mid r_p(a, e) - 1$. -/
theorem two_mul_dvd_pred_minZsigmondyPrimeCore_of_odd {p a e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : 2 ≤ a) (he : Odd e) (hne : ¬ (a = 2 ∧ p * e = 6)) :
    2 * (p * e) ∣ minZsigmondyPrimeCore p a e - 1 := by
  have hodd_pe : Odd (p * e) := (hp.odd_of_ne_two (by omega)).mul he
  rw [← (prime_two.coprime_iff_not_dvd.mpr hodd_pe.not_two_dvd_nat).lcm_eq_mul]
  exact lcm_two_dvd_pred_minZsigmondyPrimeCore hp hp3 ha he.pos hne

/-- For odd prime $p \ge 3$, $a \ge 2$, $e \ge 1$, and $(a, p e) \ne (2, 6)$,
$\mathrm{lcm}(2, p e) + 1 \le r_p(a, e)$. -/
theorem lcm_two_add_one_le_minZsigmondyPrimeCore {p a e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : 2 ≤ a) (he : 1 ≤ e) (hne : ¬ (a = 2 ∧ p * e = 6)) :
    Nat.lcm 2 (p * e) + 1 ≤ minZsigmondyPrimeCore p a e := by
  have hr2 := (isZsigmondyPrime_minZsigmondyPrimeCore hp3 ha he hne).prime.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < minZsigmondyPrimeCore p a e - 1)
    (lcm_two_dvd_pred_minZsigmondyPrimeCore hp hp3 ha he hne); omega

/-- For odd prime $p \ge 3$, $a \ge 2$, $e \ge 1$, and $(a, p e) \ne (2, 6)$,
$2 p + 1 \le r_p(a, e)$. -/
theorem two_mul_add_one_le_minZsigmondyPrimeCore {p a e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : 2 ≤ a) (he : 1 ≤ e) (hne : ¬ (a = 2 ∧ p * e = 6)) :
    2 * p + 1 ≤ minZsigmondyPrimeCore p a e := by
  have hlcm_pos : 0 < Nat.lcm 2 (p * e) := Nat.lcm_pos two_pos (by positivity)
  have h2p_le : 2 * p ≤ Nat.lcm 2 (p * e) := by
    rcases Nat.even_or_odd e with ⟨k, rfl⟩ | he_odd
    · exact (mul_comm 2 p ▸ Nat.mul_le_mul_left p (by omega : 2 ≤ k + k)).trans
        (Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_right 2 _))
    · have hodd_pe : Odd (p * e) := (hp.odd_of_ne_two (by omega)).mul he_odd
      rw [(prime_two.coprime_iff_not_dvd.mpr hodd_pe.not_two_dvd_nat).lcm_eq_mul, ← mul_assoc]
      exact Nat.le_mul_of_pos_right (2 * p) he
  have hlcm_lt := lcm_two_add_one_le_minZsigmondyPrimeCore hp hp3 ha he hne; omega

/-- For $p \ge 3$, $a \ge 2$, $e \ge 1$, $(a, p e) \ne (2, 6)$, and $0 < i < p e$,
$r_p(a, e) \nmid a^i - 1$. -/
theorem not_minZsigmondyPrimeCore_dvd_pow_sub_one {p a e i : ℕ} (hp3 : 3 ≤ p) (ha : 2 ≤ a)
    (he : 1 ≤ e) (hne : ¬ (a = 2 ∧ p * e = 6)) (hi0 : 0 < i) (hipe : i < p * e) :
    ¬ minZsigmondyPrimeCore p a e ∣ a ^ i - 1 :=
  (isZsigmondyPrime_minZsigmondyPrimeCore hp3 ha he hne).not_dvd_of_lt hi0 hipe

/-- For odd prime $p \ge 3$, $a \ge 2$, $e \ge 1$, $(a, p e) \ne (2, 6)$, and $1 \le k \le p$,
$r_p(a, e) \nmid (a^e)^k + 1$. -/
theorem not_minZsigmondyPrimeCore_dvd_pow_add_one {p a e k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : 2 ≤ a) (he : 1 ≤ e) (hne : ¬ (a = 2 ∧ p * e = 6)) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    ¬ minZsigmondyPrimeCore p a e ∣ (a ^ e) ^ k + 1 := by
  have hprim := isZsigmondyPrime_minZsigmondyPrimeCore hp3 ha he hne
  have hae2 : 2 ≤ a ^ e := le_trans ha (Nat.le_self_pow (by omega) a)
  have hr_ne_p : minZsigmondyPrimeCore p a e ≠ p := by
    have hgt := hprim.lt_prime; have hple := Nat.le_mul_of_pos_right p he; omega
  exact not_dvd_pow_add_one_of_prime_dvd_cyclotomicQuotient hp hp3 hae2 hprim.prime hr_ne_p
    (minZsigmondyPrimeCore_dvd_cyclotomicQuotient hp3 ha he hne) hk1 hkp

private lemma not_two_and_mul_eq_six_of_five_le {p a e : ℕ} (hp5 : 5 ≤ p) (hp_ne6 : p ≠ 6) :
    ¬ (a = 2 ∧ p * e = 6) := by
  rintro ⟨-, hpe⟩
  by_cases he1 : e ≤ 1
  · interval_cases e <;> omega
  · have hge : 5 * 2 ≤ p * e := Nat.mul_le_mul hp5 (by omega); omega

/-- Unconditional Zsigmondy prime property of $r_p(a, e)$ for primes $p \ge 5$ ($a \ge 2$,
$e \ge 1$). -/
theorem isZsigmondyPrime_minZsigmondyPrimeCore_of_five_le {p a e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 2 ≤ a) (he : 1 ≤ e) : IsZsigmondyPrime a (p * e) (minZsigmondyPrimeCore p a e) :=
  isZsigmondyPrime_minZsigmondyPrimeCore (by omega) ha he
    (not_two_and_mul_eq_six_of_five_le hp5 (fun h6 ↦ by rw [h6] at hp; exact absurd hp (by decide)))

/-- Unconditional lower bound $2 p + 1 \le r_p(a, e)$ for primes $p \ge 5$ ($a \ge 2, e \ge 1$). -/
theorem two_mul_add_one_le_minZsigmondyPrimeCore_of_five_le {p a e : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (ha : 2 ≤ a) (he : 1 ≤ e) : 2 * p + 1 ≤ minZsigmondyPrimeCore p a e :=
  two_mul_add_one_le_minZsigmondyPrimeCore hp (by omega) ha he
    (not_two_and_mul_eq_six_of_five_le hp5 (fun h6 ↦ by rw [h6] at hp; exact absurd hp (by decide)))

/-- For $q \ge 2$, $2047 \le Q_{11}(q)$. -/
theorem two_thousand_forty_seven_le_cyclotomicQuotient_eleven {q : ℕ} (hq : 2 ≤ q) :
    2047 ≤ cyclotomicQuotient 11 q := by
  have h2047 : cyclotomicQuotient 11 2 = 2047 := by rw [cyclotomicQuotient_def]; decide
  rw [← h2047, cyclotomicQuotient_eq_sum_range (by decide), cyclotomicQuotient_eq_sum_range hq]
  exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hq i

/-- For $q \ge 2$, $\gcd(6, Q_{11}(q)) = 1$. -/
theorem coprime_six_cyclotomicQuotient_eleven {q : ℕ} (hq : 2 ≤ q) :
    Nat.Coprime 6 (cyclotomicQuotient 11 q) := by
  have hcop2 : Nat.Coprime 2 (cyclotomicQuotient 11 q) :=
    prime_two.coprime_iff_not_dvd.mpr
      (odd_cyclotomicQuotient (by decide : Odd 11) hq).not_two_dvd_nat
  have hnot3 : ¬ 3 ∣ cyclotomicQuotient 11 q := by
    rw [← ZMod.natCast_eq_zero_iff, cyclotomicQuotient_eq_sum_range hq, Nat.cast_sum]
    simp only [Nat.cast_pow]
    have hne : ∀ x : ZMod 3, ∑ i ∈ range 11, x ^ i ≠ 0 := by decide
    exact hne (q : ZMod 3)
  simpa using hcop2.mul_left (prime_three.coprime_iff_not_dvd.mpr hnot3)

/-- For $q \ge 2$, $23 \le r_{11}(q)$. -/
theorem twenty_three_le_minZsigmondyPrimeQuotient_eleven {q : ℕ} (hq : 2 ≤ q) :
    23 ≤ minZsigmondyPrimeQuotient 11 q :=
  two_mul_add_one_le_minZsigmondyPrimeQuotient (by decide : Nat.Prime 11) (by decide) hq

/-- For $a \ge 2$ and $e \ge 1$, $23 \le r_{11}(a, e)$. -/
theorem twenty_three_le_minZsigmondyPrimeCore_eleven {a e : ℕ} (ha : 2 ≤ a) (he : 1 ≤ e) :
    23 ≤ minZsigmondyPrimeCore 11 a e :=
  two_mul_add_one_le_minZsigmondyPrimeCore_of_five_le (by decide : Nat.Prime 11) (by decide) ha he

/-- Concrete witness at $(p, q) = (3, 2)$: $Q_3(2) = 7$. -/
theorem cyclotomicQuotient_three_two : cyclotomicQuotient 3 2 = 7 := by
  rw [cyclotomicQuotient_def]; decide

/-- Concrete witness at $(p, q) = (3, 2)$: $r_3(2) = 7$. -/
theorem minZsigmondyPrimeQuotient_three_two : minZsigmondyPrimeQuotient 3 2 = 7 := by
  rw [minZsigmondyPrimeQuotient_def, cyclotomicQuotientCore_def, cyclotomicQuotient_three_two,
    show 7 / Nat.gcd 7 3 = 7 by decide]
  exact (by decide : Nat.Prime 7).minFac_eq

/-- Sharpness witness at $(a, n) = (2, 6)$: $\Phi_6^{\mathrm{core}}(2) = 1$, showing
$(a, n) \ne (2, 6)$ is essential in `Nat.one_lt_cyclotomicCore`. -/
theorem cyclotomicCore_six_two : cyclotomicCore 6 2 = 1 := by
  have hprod := prod_cyclotomicEval_eq_pow_sub_one (n := 6) (a := 2) (by decide) (by decide)
  rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide] at hprod
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, or_self,
    not_false_eq_true, Nat.reduceEqDiff, Finset.prod_singleton] at hprod
  rw [cyclotomicEval_one (by decide), cyclotomicEval_two,
    ← cyclotomicQuotient_eq_cyclotomicEval prime_three (by decide),
    cyclotomicQuotient_three_two] at hprod
  have heval : cyclotomicEval 6 2 = 3 := by omega
  rw [cyclotomicCore_def, heval]; decide
end PrimeExponentAndMinPrime

end Nat

end
