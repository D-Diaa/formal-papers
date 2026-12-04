module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The $k$-th Radical, Predicate-Filtered Prime-Power Parts, and Odd-Prime Half Sums

This module extends `Mathlib.RingTheory.Radical.NatInt` with:
1. `Nat.kthRadical` and `Int.kthRadical`: product of primes $p \mid n$ with $k \nmid v_p(n)$.
2. `Nat.primePowerPart`: filtered prime-power products $\prod_{p \mid n,\, P(p)} p^{v_p(n)}$
   and logarithmic expansions `Nat.log_primePowerPart` and `Nat.log_radical_eq_sum`.
3. `Nat.lDivPart` and `Nat.lCoprimePart`: the $l$-divisible and $l$-coprime parts of $n$.
4. `Nat.oddPrimeHalf`: $(l - 1) / 2$ and exact finite-sum averages over $[1, (l - 1) / 2]$.
-/

@[expose] public section

open UniqueFactorizationMonoid

namespace Nat

private lemma padicValNat_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hp]

private lemma padicValNat_pow {p n m : ℕ} (hp : p.Prime) :
    padicValNat p (n ^ m) = m * padicValNat p n := by
  rw [padicValNat_eq_factorization hp, padicValNat_eq_factorization hp,
    Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma padicValNat_prime_pow_self {p m : ℕ} (hp : p.Prime) :
    padicValNat p (p ^ m) = m := by
  rw [padicValNat_eq_factorization hp, hp.factorization_pow, Finsupp.single_eq_same]

private lemma padicValNat_mul_left_mem {p m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) (hp : p ∈ m.primeFactors) :
    padicValNat p (m * n) = padicValNat p m := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ndvd : ¬ p ∣ n :=
    fun h ↦ hp_prime.not_dvd_one (hmn ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
  have hval_n : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd
  rw [padicValNat_eq_factorization hp_prime, Nat.factorization_mul hm hn, Finsupp.coe_add,
    Pi.add_apply, hval_n, add_zero, padicValNat_eq_factorization hp_prime]

private lemma prod_primeFactors_pow_padicValNat {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ padicValNat p n = n := by
  calc ∏ p ∈ n.primeFactors, p ^ padicValNat p n
      = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_congr rfl fun p hp ↦ by
          rw [padicValNat_eq_factorization (Nat.prime_of_mem_primeFactors hp)]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-! ### The $k$-th radical on `ℕ` -/

/-- The $k$-th radical of $n \in \mathbb{N}$, defined as $\prod_{p \mid n,\, k \nmid v_p(n)} p$. -/
def kthRadical (k n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ k ∣ padicValNat p n), p

/-- Definitional unfolding of `Nat.kthRadical`. -/
theorem kthRadical_def (k n : ℕ) :
    kthRadical k n = ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ k ∣ padicValNat p n), p := rfl

/-- The $k$-th radical of $0$ is $1$. -/
@[simp] theorem kthRadical_zero_right (k : ℕ) : kthRadical k 0 = 1 := by simp [kthRadical_def]

/-- The $k$-th radical of $1$ is $1$. -/
@[simp] theorem kthRadical_one_right (k : ℕ) : kthRadical k 1 = 1 := by simp [kthRadical_def]

/-- For $k = 0$, `Nat.kthRadical 0 n = radical n` since $v_p(n) \ge 1$ for all $p \mid n$. -/
@[simp]
theorem kthRadical_zero_left (n : ℕ) : kthRadical 0 n = radical n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [kthRadical_def, radical_eq_prod_primeFactors]
  congr 1
  refine Finset.filter_true_of_mem fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [padicValNat_eq_factorization hp_prime, zero_dvd_iff]
  exact (hp_prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)).ne'

/-- For $k = 1$, `Nat.kthRadical 1 n = 1`. -/
@[simp] theorem kthRadical_one_left (n : ℕ) : kthRadical 1 n = 1 := by simp [kthRadical_def]

/-- `Nat.kthRadical k n` is strictly positive for all $k, n \in \mathbb{N}$. -/
theorem kthRadical_pos (k n : ℕ) : 0 < kthRadical k n := by
  rw [kthRadical_def]
  exact Finset.prod_pos fun p hp ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- `Nat.kthRadical k n` is nonzero for all $k, n \in \mathbb{N}$. -/
theorem kthRadical_ne_zero (k n : ℕ) : kthRadical k n ≠ 0 := (kthRadical_pos k n).ne'

/-- `Nat.kthRadical k n` divides `radical n`. -/
theorem kthRadical_dvd_radical (k n : ℕ) : kthRadical k n ∣ radical n := by
  rw [kthRadical_def, radical_eq_prod_primeFactors]
  exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

/-- `Nat.kthRadical k n ≤ radical n` for all $k, n \in \mathbb{N}$. -/
theorem kthRadical_le_radical (k n : ℕ) : kthRadical k n ≤ radical n :=
  Nat.le_of_dvd (radical_pos n) (kthRadical_dvd_radical k n)

/-- `Nat.kthRadical k n` divides $n$. -/
theorem kthRadical_dvd_self (k n : ℕ) : kthRadical k n ∣ n :=
  dvd_trans (kthRadical_dvd_radical k n) radical_dvd_self

/-- A prime $p$ divides `Nat.kthRadical k n` (for $n \neq 0$) iff $p \mid n$ and
$k \nmid v_p(n)$. -/
theorem prime_dvd_kthRadical_iff {k n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ∣ kthRadical k n ↔ p ∣ n ∧ ¬ k ∣ padicValNat p n := by
  rw [kthRadical_def, _root_.Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    obtain ⟨hq_mem, hq_ndvd⟩ := Finset.mem_filter.mp hq
    obtain rfl : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq_mem)).mp hpq
    exact ⟨Nat.dvd_of_mem_primeFactors hq_mem, hq_ndvd⟩
  · rintro ⟨hdvd, hndvd⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩, hndvd⟩, dvd_rfl⟩

/-- `Nat.kthRadical k` is multiplicative on coprime natural numbers. -/
theorem kthRadical_mul_of_coprime {k m n : ℕ} (hmn : m.Coprime n) :
    kthRadical k (m * n) = kthRadical k m * kthRadical k n := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain rfl : n = 1 := (Nat.coprime_zero_left n).mp hmn; simp
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : m = 1 := (Nat.coprime_zero_right m).mp hmn; simp
  rw [kthRadical_def, kthRadical_def, kthRadical_def, hmn.primeFactors_mul, Finset.filter_union,
    Finset.prod_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      hmn.disjoint_primeFactors)]
  congr 1
  · exact Finset.prod_congr
      (Finset.filter_congr fun p hp ↦ by rw [padicValNat_mul_left_mem hm hn hmn hp])
      fun _ _ ↦ rfl
  · exact Finset.prod_congr
      (Finset.filter_congr fun p hp ↦ by rw [mul_comm, padicValNat_mul_left_mem hn hm hmn.symm hp])
      fun _ _ ↦ rfl

/-- Evaluation of `Nat.kthRadical k` on a prime power $p^m$. -/
theorem kthRadical_prime_pow {k p m : ℕ} (hp : p.Prime) :
    kthRadical k (p ^ m) = if k ∣ m then 1 else p := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [kthRadical_def, Nat.primeFactors_prime_pow hm hp, Finset.filter_singleton]
  by_cases hkm : k ∣ m <;> simp [hkm, padicValNat_prime_pow_self hp]

/-- If $k \mid m$, then the $k$-th radical of $n^m$ is $1$. -/
theorem kthRadical_pow_of_dvd {k m n : ℕ} (hkm : k ∣ m) : kthRadical k (n ^ m) = 1 := by
  rw [kthRadical_def, Finset.filter_eq_empty_iff.mpr fun p hp ↦ ?_, Finset.prod_empty]
  rw [not_not, padicValNat_pow (Nat.prime_of_mem_primeFactors hp)]
  exact dvd_mul_of_dvd_left hkm _

end Nat

/-! ### The $k$-th radical on `ℤ` -/

namespace Int

/-- The $k$-th radical of $n \in \mathbb{Z}$, defined as `Nat.kthRadical k n.natAbs`. -/
def kthRadical (k : ℕ) (n : ℤ) : ℕ := Nat.kthRadical k n.natAbs

/-- Definitional unfolding of `Int.kthRadical`. -/
theorem kthRadical_def (k : ℕ) (n : ℤ) : kthRadical k n = Nat.kthRadical k n.natAbs := rfl

/-- Negation invariance of `Int.kthRadical`. -/
@[simp] theorem kthRadical_neg (k : ℕ) (n : ℤ) : kthRadical k (-n) = kthRadical k n := by
  simp [kthRadical_def, Int.natAbs_neg]

/-- Compatibility of `Int.kthRadical` with natural-number coercion. -/
@[simp, norm_cast]
theorem kthRadical_natCast (k n : ℕ) : kthRadical k (n : ℤ) = Nat.kthRadical k n := by
  simp [kthRadical_def]

/-- `Int.kthRadical k n` is strictly positive for all $k \in \mathbb{N}$ and $n \in \mathbb{Z}$. -/
theorem kthRadical_pos (k : ℕ) (n : ℤ) : 0 < kthRadical k n := Nat.kthRadical_pos k n.natAbs

/-- `Int.kthRadical k n` is nonzero for all $k \in \mathbb{N}$ and $n \in \mathbb{Z}$. -/
theorem kthRadical_ne_zero (k : ℕ) (n : ℤ) : kthRadical k n ≠ 0 := (kthRadical_pos k n).ne'

/-- `Int.kthRadical k n` divides `radical n` in `ℤ`. -/
theorem kthRadical_dvd_radical (k : ℕ) (n : ℤ) : (kthRadical k n : ℤ) ∣ radical n := by
  rw [kthRadical_def, ← Int.radical_natAbs_eq_radical]
  exact Int.natCast_dvd_natCast.mpr (Nat.kthRadical_dvd_radical k n.natAbs)

end Int

/-! ### Predicate-filtered prime-power parts and logarithmic identities -/

namespace Nat

/-- The $P$-part of $n \in \mathbb{N}$, defined as $\prod_{p \mid n,\, P(p)} p^{v_p(n)}$. -/
def primePowerPart (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter P, p ^ padicValNat p n

/-- Definitional unfolding of `Nat.primePowerPart`. -/
theorem primePowerPart_def (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    primePowerPart P n = ∏ p ∈ n.primeFactors.filter P, p ^ padicValNat p n := rfl

/-- The $P$-part of $0$ is $1$. -/
@[simp]
theorem primePowerPart_zero (P : ℕ → Prop) [DecidablePred P] : primePowerPart P 0 = 1 := by
  simp [primePowerPart_def]

/-- The $P$-part of $1$ is $1$. -/
@[simp]
theorem primePowerPart_one (P : ℕ → Prop) [DecidablePred P] : primePowerPart P 1 = 1 := by
  simp [primePowerPart_def]

/-- `Nat.primePowerPart P n` is strictly positive for all predicates $P$ and $n \in \mathbb{N}$. -/
theorem primePowerPart_pos (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    0 < primePowerPart P n :=
  Finset.prod_pos fun _ hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

/-- `Nat.primePowerPart P n` is nonzero for all predicates $P$ and $n \in \mathbb{N}$. -/
theorem primePowerPart_ne_zero (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    primePowerPart P n ≠ 0 := (primePowerPart_pos P n).ne'

/-- `Nat.primePowerPart P n` divides $n$. -/
theorem primePowerPart_dvd (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    primePowerPart P n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  conv_rhs => rw [← prod_primeFactors_pow_padicValNat hn]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset P n.primeFactors)

/-- For a prime $p$ and $n \neq 0$, `padicValNat p (primePowerPart P n)` equals $v_p(n)$ if
$P(p)$ holds and $0$ otherwise. -/
theorem padicValNat_primePowerPart {P : ℕ → Prop} [DecidablePred P] {p n : ℕ}
    (hp : p.Prime) (hn : n ≠ 0) :
    padicValNat p (primePowerPart P n) = if P p then padicValNat p n else 0 := by
  rw [primePowerPart_def, padicValNat_eq_factorization hp, Nat.factorization_prod_apply fun q hq ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero]
  have hterm : ∑ q ∈ n.primeFactors.filter P, (q ^ padicValNat q n).factorization p =
      ∑ q ∈ n.primeFactors.filter P, if q = p then padicValNat q n else 0 :=
    Finset.sum_congr rfl fun q hq ↦ by
      rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).factorization_pow,
        Finsupp.single_apply]
  rw [hterm, Finset.sum_ite_eq']
  by_cases hP : P p
  · simp only [hP, ↓reduceIte]
    split_ifs with hmem
    · rfl
    · rw [padicValNat_eq_factorization hp]
      exact (Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hmem (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩, hP⟩)).symm
  · simp [hP]

/-- Complementary prime-power factorization for $n \neq 0$. -/
theorem primePowerPart_mul_compl (P : ℕ → Prop) [DecidablePred P] {n : ℕ} (hn : n ≠ 0) :
    primePowerPart P n * primePowerPart (fun p ↦ ¬ P p) n = n := by
  rw [primePowerPart_def, primePowerPart_def,
    Finset.prod_filter_mul_prod_filter_not n.primeFactors P (fun p ↦ p ^ padicValNat p n),
    prod_primeFactors_pow_padicValNat hn]

/-- Evaluation of `Nat.primePowerPart P` on a prime power $p^m$. -/
theorem primePowerPart_prime_pow (P : ℕ → Prop) [DecidablePred P] {p m : ℕ} (hp : p.Prime) :
    primePowerPart P (p ^ m) = if P p then p ^ m else 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [primePowerPart_def, Nat.primeFactors_prime_pow hm hp, Finset.filter_singleton]
  by_cases hP : P p <;> simp [hP, padicValNat_prime_pow_self hp]

private lemma prod_filter_padicValNat_mul_left (Q : ℕ → ℕ → Prop)
    [∀ k, DecidablePred (fun p ↦ Q p (padicValNat p k))]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) :
    (∏ p ∈ m.primeFactors.filter (fun p ↦ Q p (padicValNat p (m * n))),
      p ^ padicValNat p (m * n)) =
      ∏ p ∈ m.primeFactors.filter (fun p ↦ Q p (padicValNat p m)), p ^ padicValNat p m :=
  Finset.prod_congr
    (Finset.filter_congr fun p hp ↦ by rw [padicValNat_mul_left_mem hm hn hmn hp])
    fun p hp ↦ by rw [padicValNat_mul_left_mem hm hn hmn (Finset.mem_filter.mp hp).1]

private lemma primePowerPart_mul_of_coprime_val (Q : ℕ → ℕ → Prop)
    [∀ m, DecidablePred (fun p ↦ Q p (padicValNat p m))] {m n : ℕ} (hmn : m.Coprime n) :
    primePowerPart (fun p ↦ Q p (padicValNat p (m * n))) (m * n) =
      primePowerPart (fun p ↦ Q p (padicValNat p m)) m *
        primePowerPart (fun p ↦ Q p (padicValNat p n)) n := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain rfl : n = 1 := (Nat.coprime_zero_left n).mp hmn; simp
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : m = 1 := (Nat.coprime_zero_right m).mp hmn; simp
  rw [primePowerPart_def, primePowerPart_def, primePowerPart_def, hmn.primeFactors_mul,
    Finset.filter_union, Finset.prod_union (Disjoint.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) hmn.disjoint_primeFactors),
    prod_filter_padicValNat_mul_left Q hm hn hmn]
  congr 1
  simpa only [mul_comm m n] using prod_filter_padicValNat_mul_left Q hn hm hmn.symm

/-- `Nat.primePowerPart P` is multiplicative on coprime natural numbers. -/
theorem primePowerPart_mul_of_coprime (P : ℕ → Prop) [DecidablePred P] {m n : ℕ}
    (hmn : m.Coprime n) :
    primePowerPart P (m * n) = primePowerPart P m * primePowerPart P n :=
  primePowerPart_mul_of_coprime_val (fun p _ ↦ P p) hmn

/-- Logarithmic expansion of `Nat.primePowerPart P n`. -/
theorem log_primePowerPart (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Real.log (primePowerPart P n : ℝ) =
      ∑ p ∈ n.primeFactors.filter P, (padicValNat p n : ℝ) * Real.log (p : ℝ) := by
  rw [primePowerPart_def, Nat.cast_prod, Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]

/-- Logarithmic expansion of `radical n` as a sum over `n.primeFactors`. -/
theorem log_radical_eq_sum (n : ℕ) :
    Real.log ((radical n : ℕ) : ℝ) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
  rw [radical_eq_prod_primeFactors, Nat.cast_prod]
  exact Real.log_prod fun p hp ↦
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero

/-! ### The $l$-divisible and $l$-coprime prime-power parts -/

/-- The $l$-divisible prime-power part of $n$, collecting
$\prod_{p \mid n,\, l \mid v_p(n)} p^{v_p(n)}$. -/
def lDivPart (l n : ℕ) : ℕ := primePowerPart (fun p ↦ l ∣ padicValNat p n) n

/-- Definitional unfolding of `Nat.lDivPart`. -/
theorem lDivPart_def (l n : ℕ) :
    lDivPart l n = primePowerPart (fun p ↦ l ∣ padicValNat p n) n := rfl

/-- The $l$-coprime prime-power part of $n$, collecting
$\prod_{p \mid n,\, p \neq l,\, l \nmid v_p(n)} p^{v_p(n)}$. -/
def lCoprimePart (l n : ℕ) : ℕ := primePowerPart (fun p ↦ p ≠ l ∧ ¬ l ∣ padicValNat p n) n

/-- Definitional unfolding of `Nat.lCoprimePart`. -/
theorem lCoprimePart_def (l n : ℕ) :
    lCoprimePart l n = primePowerPart (fun p ↦ p ≠ l ∧ ¬ l ∣ padicValNat p n) n := rfl

/-- `Nat.lDivPart l n` is strictly positive for all $l, n \in \mathbb{N}$. -/
theorem lDivPart_pos (l n : ℕ) : 0 < lDivPart l n := primePowerPart_pos _ n

/-- `Nat.lCoprimePart l n` is strictly positive for all $l, n \in \mathbb{N}$. -/
theorem lCoprimePart_pos (l n : ℕ) : 0 < lCoprimePart l n := primePowerPart_pos _ n

/-- `Nat.lDivPart l n` divides $n$. -/
theorem lDivPart_dvd (l n : ℕ) : lDivPart l n ∣ n := primePowerPart_dvd _ n

/-- `Nat.lCoprimePart l n` divides $n$. -/
theorem lCoprimePart_dvd (l n : ℕ) : lCoprimePart l n ∣ n := primePowerPart_dvd _ n

/-- `Nat.lDivPart l` is multiplicative on coprime natural numbers. -/
theorem lDivPart_mul_of_coprime {l m n : ℕ} (hmn : m.Coprime n) :
    lDivPart l (m * n) = lDivPart l m * lDivPart l n :=
  primePowerPart_mul_of_coprime_val (fun _ v ↦ l ∣ v) hmn

/-- `Nat.lCoprimePart l` is multiplicative on coprime natural numbers. -/
theorem lCoprimePart_mul_of_coprime {l m n : ℕ} (hmn : m.Coprime n) :
    lCoprimePart l (m * n) = lCoprimePart l m * lCoprimePart l n :=
  primePowerPart_mul_of_coprime_val (fun p v ↦ p ≠ l ∧ ¬ l ∣ v) hmn

/-- Evaluation of `Nat.lDivPart l` on a prime power $p^m$. -/
theorem lDivPart_prime_pow {l p m : ℕ} (hp : p.Prime) :
    lDivPart l (p ^ m) = if l ∣ m then p ^ m else 1 := by
  rw [lDivPart_def, primePowerPart_prime_pow _ hp]
  rcases eq_or_ne m 0 with rfl | _
  · simp
  · rw [padicValNat_prime_pow_self hp]

/-- Evaluation of `Nat.lCoprimePart l` on a prime power $p^m$. -/
theorem lCoprimePart_prime_pow {l p m : ℕ} (hp : p.Prime) :
    lCoprimePart l (p ^ m) = if p ≠ l ∧ ¬ l ∣ m then p ^ m else 1 := by
  rw [lCoprimePart_def, primePowerPart_prime_pow _ hp]
  rcases eq_or_ne m 0 with rfl | _
  · simp
  · rw [padicValNat_prime_pow_self hp]

/-- Logarithmic expansion of `Nat.lDivPart l n`. -/
theorem log_lDivPart (l n : ℕ) :
    Real.log (lDivPart l n : ℝ) =
      ∑ p ∈ n.primeFactors.filter (fun p ↦ l ∣ padicValNat p n),
        (padicValNat p n : ℝ) * Real.log (p : ℝ) :=
  log_primePowerPart _ n

/-- Logarithmic expansion of `Nat.lCoprimePart l n`. -/
theorem log_lCoprimePart (l n : ℕ) :
    Real.log (lCoprimePart l n : ℝ) =
      ∑ p ∈ n.primeFactors.filter (fun p ↦ p ≠ l ∧ ¬ l ∣ padicValNat p n),
        (padicValNat p n : ℝ) * Real.log (p : ℝ) :=
  log_primePowerPart _ n

/-- Logarithmic decomposition of $n \neq 0$ into `Nat.lCoprimePart l n` and the remaining prime
factors satisfying $p = l$ or $l \mid v_p(n)$. -/
theorem log_eq_log_lCoprimePart_add_sum (l : ℕ) {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = Real.log (lCoprimePart l n : ℝ) +
      ∑ p ∈ n.primeFactors.filter (fun p ↦ p = l ∨ l ∣ padicValNat p n),
        (padicValNat p n : ℝ) * Real.log (p : ℝ) := by
  let P : ℕ → Prop := fun p ↦ p ≠ l ∧ ¬ l ∣ padicValNat p n
  have hlog : Real.log (n : ℝ) =
      Real.log (primePowerPart P n : ℝ) + Real.log (primePowerPart (fun p ↦ ¬ P p) n : ℝ) := by
    conv_lhs => rw [← primePowerPart_mul_compl P hn, Nat.cast_mul]
    exact Real.log_mul (Nat.cast_ne_zero.mpr (primePowerPart_ne_zero P n))
      (Nat.cast_ne_zero.mpr (primePowerPart_ne_zero (fun p ↦ ¬ P p) n))
  rw [hlog, ← lCoprimePart_def, log_primePowerPart]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun p _ ↦ ?_) fun _ _ ↦ rfl
  simp only [P, not_and, not_not, ne_eq]; tauto

private lemma primePowerPart_sq (Q : ℕ → ℕ → Prop)
    [∀ m, DecidablePred (fun p ↦ Q p (padicValNat p m))]
    (hQ : ∀ p v, Q p (2 * v) ↔ Q p v) (n : ℕ) :
    primePowerPart (fun p ↦ Q p (padicValNat p (n ^ 2))) (n ^ 2) =
      primePowerPart (fun p ↦ Q p (padicValNat p n)) n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [primePowerPart_def, primePowerPart_def, Nat.primeFactors_pow n two_ne_zero,
    Finset.filter_congr fun p hp ↦ by
      rw [padicValNat_pow (Nat.prime_of_mem_primeFactors hp), hQ],
    ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p hp ↦ by
    rw [padicValNat_pow (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1),
      mul_comm, pow_mul]

/-- For odd $l$, `Nat.lDivPart l` commutes with squaring. -/
theorem lDivPart_sq {l : ℕ} (hl : Odd l) (n : ℕ) :
    lDivPart l (n ^ 2) = lDivPart l n ^ 2 :=
  primePowerPart_sq (fun _ v ↦ l ∣ v)
    (fun _ _ ↦ (Nat.coprime_two_left.mpr hl).symm.dvd_mul_left) n

/-- For odd $l$, `Nat.lCoprimePart l` commutes with squaring. -/
theorem lCoprimePart_sq {l : ℕ} (hl : Odd l) (n : ℕ) :
    lCoprimePart l (n ^ 2) = lCoprimePart l n ^ 2 :=
  primePowerPart_sq (fun p v ↦ p ≠ l ∧ ¬ l ∣ v)
    (fun _ _ ↦ and_congr_right fun _ ↦ not_congr (Nat.coprime_two_left.mpr hl).symm.dvd_mul_left)
    n

/-- For a prime $l \neq 2$, `Nat.lDivPart l` commutes with squaring. -/
theorem Prime.lDivPart_sq {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (n : ℕ) :
    lDivPart l (n ^ 2) = lDivPart l n ^ 2 :=
  Nat.lDivPart_sq (hl.odd_of_ne_two hl2) n

/-- For a prime $l \neq 2$, `Nat.lCoprimePart l` commutes with squaring. -/
theorem Prime.lCoprimePart_sq {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (n : ℕ) :
    lCoprimePart l (n ^ 2) = lCoprimePart l n ^ 2 :=
  Nat.lCoprimePart_sq (hl.odd_of_ne_two hl2) n

/-! ### Odd-prime half-interval sums -/

/-- Half of $l - 1$ for an odd integer $l$, namely `(l - 1) / 2`. -/
def oddPrimeHalf (l : ℕ) : ℕ := (l - 1) / 2

/-- Definitional unfolding of `Nat.oddPrimeHalf`. -/
theorem oddPrimeHalf_def (l : ℕ) : oddPrimeHalf l = (l - 1) / 2 := rfl

/-- For odd $l$, `2 * oddPrimeHalf l = l - 1`. -/
theorem two_mul_oddPrimeHalf {l : ℕ} (hl : Odd l) : 2 * oddPrimeHalf l = l - 1 := by
  obtain ⟨k, rfl⟩ := hl; rw [oddPrimeHalf_def]; omega

/-- For $3 \le l$, `oddPrimeHalf l` is strictly positive. -/
theorem oddPrimeHalf_pos {l : ℕ} (hl : 3 ≤ l) : 0 < oddPrimeHalf l := by
  rw [oddPrimeHalf_def]; omega

private lemma cast_oddPrimeHalf {l : ℕ} (hl : Odd l) :
    (oddPrimeHalf l : ℝ) = ((l : ℝ) - 1) / 2 := by
  have h2 : (2 : ℝ) * (oddPrimeHalf l : ℝ) = (l : ℝ) - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) (two_mul_oddPrimeHalf hl)
    push_cast [Nat.cast_sub hl.pos] at this; exact this
  linarith

private lemma sum_Icc_id_real (m : ℕ) :
    (2 : ℝ) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; push_cast; ring

private lemma sum_Icc_sq_real (m : ℕ) :
    (6 : ℝ) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; push_cast; ring

/-- Average of $j + 1$ over $j \in [1, (l - 1) / 2]$ for odd $l \ge 3$. -/
theorem sum_Icc_oddPrimeHalf_add_one {l : ℕ} (hl_odd : Odd l) (hl3 : 3 ≤ l) :
    (∑ j ∈ Finset.Icc 1 (oddPrimeHalf l), ((j + 1 : ℕ) : ℝ)) / (oddPrimeHalf l : ℝ) =
      ((l : ℝ) + 5) / 4 := by
  set m := oddPrimeHalf l
  have hl_ne : (l : ℝ) - 1 ≠ 0 := by have : (3 : ℝ) ≤ l := Nat.ofNat_le_cast.mpr hl3; linarith
  have hsum : ∑ j ∈ Finset.Icc 1 m, ((j + 1 : ℕ) : ℝ) =
      (∑ j ∈ Finset.Icc 1 m, (j : ℝ)) + (m : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hid : ∑ j ∈ Finset.Icc 1 m, (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    linarith [sum_Icc_id_real m]
  rw [hsum, hid, cast_oddPrimeHalf hl_odd]; field_simp; ring

/-- Average of $j^2$ over $j \in [1, (l - 1) / 2]$ for odd $l \ge 3$. -/
theorem sum_Icc_oddPrimeHalf_sq {l : ℕ} (hl_odd : Odd l) (hl3 : 3 ≤ l) :
    (∑ j ∈ Finset.Icc 1 (oddPrimeHalf l), ((j : ℝ) ^ 2)) / (oddPrimeHalf l : ℝ) =
      ((l : ℝ) * ((l : ℝ) + 1)) / 12 := by
  set m := oddPrimeHalf l
  have hl_ne : (l : ℝ) - 1 ≠ 0 := by have : (3 : ℝ) ≤ l := Nat.ofNat_le_cast.mpr hl3; linarith
  have hsq : ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
    linarith [sum_Icc_sq_real m]
  rw [hsq, cast_oddPrimeHalf hl_odd]; field_simp; ring

/-! ### Concrete witnesses -/

/-- Positive witness: `Nat.kthRadical 2 12 = 3` since $12 = 2^2 \cdot 3^1$. -/
theorem kthRadical_two_twelve : kthRadical 2 12 = 3 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num, kthRadical_mul_of_coprime (by decide),
    kthRadical_prime_pow Nat.prime_two, kthRadical_prime_pow Nat.prime_three]
  norm_num

/-- Negative witness: `Nat.kthRadical 2 36 = 1` since $36 = 6^2$ is a square. -/
theorem kthRadical_two_thirtysix : kthRadical 2 36 = 1 := by
  rw [show (36 : ℕ) = 6 ^ 2 by norm_num]; exact kthRadical_pow_of_dvd dvd_rfl

/-- Witness for `Nat.lDivPart`: `Nat.lDivPart 3 72 = 8` since $72 = 2^3 \cdot 3^2$. -/
theorem lDivPart_three_seventytwo : lDivPart 3 72 = 8 := by
  rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num, lDivPart_mul_of_coprime (by decide),
    lDivPart_prime_pow Nat.prime_two, lDivPart_prime_pow Nat.prime_three]
  norm_num

/-- Witness for `Nat.lCoprimePart`: `Nat.lCoprimePart 3 72 = 1` since $72 = 2^3 \cdot 3^2$ has
$3 \mid v_2(72)$ and $p = 3$ is excluded. -/
theorem lCoprimePart_three_seventytwo : lCoprimePart 3 72 = 1 := by
  rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num, lCoprimePart_mul_of_coprime (by decide),
    lCoprimePart_prime_pow Nat.prime_two, lCoprimePart_prime_pow Nat.prime_three]
  norm_num

/-- Positive witness for `Nat.lCoprimePart`: `Nat.lCoprimePart 3 600 = 25` since
$600 = 2^3 \cdot 3^1 \cdot 5^2$. -/
theorem lCoprimePart_three_sixhundred : lCoprimePart 3 600 = 25 := by
  rw [show (600 : ℕ) = (2 ^ 3 * 3 ^ 1) * 5 ^ 2 by norm_num,
    lCoprimePart_mul_of_coprime (by decide), lCoprimePart_mul_of_coprime (by decide),
    lCoprimePart_prime_pow Nat.prime_two, lCoprimePart_prime_pow Nat.prime_three,
    lCoprimePart_prime_pow Nat.prime_five]
  norm_num

/-- Concrete evaluation `Nat.oddPrimeHalf 5 = 2`. -/
theorem oddPrimeHalf_five : oddPrimeHalf 5 = 2 := by decide

end Nat

/-- Integer witness: `Int.kthRadical 2 (-12) = 3`. -/
theorem Int.kthRadical_two_neg_twelve : Int.kthRadical 2 (-12) = 3 := by
  rw [Int.kthRadical_def]; exact Nat.kthRadical_two_twelve

end
