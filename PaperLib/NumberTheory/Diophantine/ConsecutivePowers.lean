module

public import PaperLib.NumberTheory.Prime.Mersenne.Wagstaff

import PaperLib.NumberTheory.Cyclotomic.Zsigmondy
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime Divisor Sets, Arithmetic Progressions, Fermat–Mersenne Primes, and Base-2 Consecutive Powers

This module develops unconditional, (under standard Lean axioms) Diophantine and arithmetic
infrastructure covering:

1. **Prime divisor sets** (`Nat.primeDivisorSet`): the set `{p | p.Prime ∧ p ∣ n}` of prime
   divisors of a natural number, with algebraic identities for products, powers, coprimality,
   finiteness, and prime-power smoothness (`Nat.primeDivisorSet_subset_singleton_iff`).
2. **Chinese Remainder Theorem for infinite arithmetic progressions**: simultaneous congruence
   systems with pairwise coprime positive moduli over `ℤ` and `ℕ` admit arbitrarily large solutions
   and infinitely many positive arithmetic-progression solutions, including specialized forms for
   finite sets of prime moduli.
3. **Dirichlet's theorem on positive arithmetic progressions**: clean wrappers around Mathlib's
   `Nat.forall_exists_prime_gt_and_modEq` yielding arbitrarily large primes and infinitude in
   `a + b * k` with `0 < k`.
4. **Fermat primes and Mersenne primes**: canonical predicates `Nat.IsFermatPrime`,
   `Nat.IsMersennePrime`, and `Nat.IsFermatMersennePrime`, the $2^k$-exponent characterization of
   Fermat primes, the bridge to `PaperLib.Nat.IsMersennePrimeExponent`, the unique intersection
   `{3}`, and concrete positive and negative witnesses.
5. **Unconditional base-2 consecutive power equations and `{2, p}`-smooth differences**: using
   Zsigmondy's primitive prime divisor theorem (`PaperLib.NumberTheory.Cyclotomic.Zsigmondy`),
   we classify all solutions to `y ^ v + 1 = 2 ^ u`, `y ^ v - 1 = 2 ^ u`, and
   `|2 ^ u - y ^ v| = 1` for `y ≥ 2, v ≥ 2`, and deduce complete characterizations of prime powers
   and `{2, p}`-smooth differences `p ^ v - 1`, `2 ^ u - 1`, and `|2 ^ u - p ^ v|` (for the full
   arbitrary-base Catalan–Mihăilescu theorem, see
   `PaperLib.NumberTheory.Diophantine.CatalanMihailescu`).

## Main declarations

- `Nat.primeDivisorSet`, `Nat.primeDivisorSet_def`, `Nat.mem_primeDivisorSet_iff`,
  `Nat.primeDivisorSet_eq_coe_primeFactors`, `Nat.primeDivisorSet_zero`,
  `Nat.primeDivisorSet_one`, `Nat.primeDivisorSet_eq_empty_iff`, `Nat.primeDivisorSet_prime`,
  `Nat.primeDivisorSet_mul`, `Nat.primeDivisorSet_pow`, `Nat.primeDivisorSet_mono_of_dvd`,
  `Nat.coprime_iff_disjoint_primeDivisorSet`, `Nat.finite_primeDivisorSet`,
  `Nat.primeDivisorSet_subset_singleton_iff`:
  prime divisor set API and prime-power smoothness characterization.
- `Int.exists_gt_and_modEq_of_pairwise_coprime`, `Nat.exists_gt_and_modEq_of_pairwise_coprime`,
  `Nat.infinite_setOf_forall_modEq_of_pairwise_coprime`, `Nat.exists_gt_and_modEq_of_primes`,
  `Nat.infinite_setOf_pos_and_modEq_int_of_primes`, `Nat.infinite_biInter_arithProgPos`,
  `Int.infinite_biInter_arithProgPos`:
  Chinese Remainder Theorem for arbitrarily large solutions and infinite intersections of positive
  arithmetic progressions.
- `Nat.exists_prime_gt_and_exists_add_mul`, `Nat.infinite_setOf_prime_add_mul`:
  Dirichlet's theorem in positive arithmetic progression form `a + b * k` (`0 < k`).
- `Nat.IsFermatPrime`, `Nat.isFermatPrime_def`, `Nat.isFermatPrime_iff`,
  `Nat.IsFermatPrime.prime`, `Nat.IsFermatPrime.ne_two`, `Nat.IsFermatPrime.three_le`,
  `Nat.isFermatPrime_iff_exists_two_pow_pow`, `Nat.IsMersennePrime`, `Nat.isMersennePrime_def`,
  `Nat.isMersennePrime_iff`, `Nat.IsMersennePrime.prime`, `Nat.IsMersennePrime.ne_two`,
  `Nat.IsMersennePrime.three_le`, `Nat.isMersennePrime_iff_exists_isMersennePrimeExponent`,
  `Nat.IsFermatMersennePrime`, `Nat.isFermatMersennePrime_def`, `Nat.isFermatMersennePrime_iff`,
  `Nat.isFermatPrime_and_isMersennePrime_iff`, and concrete positive/negative witnesses:
  Fermat and Mersenne prime predicates, exponent characterizations, and witnesses.
- `Nat.pow_add_one_ne_two_pow`, `Nat.pow_ne_two_pow_sub_one`, `Nat.pow_sub_one_eq_two_pow_iff`,
  `Nat.abs_two_pow_sub_pow_eq_one_iff`, `Nat.two_pow_eq_prime_pow_add_one_iff`,
  `Nat.prime_pow_eq_two_pow_add_one_iff`, `Nat.abs_two_pow_sub_prime_pow_eq_one_iff`,
  `Nat.primeDivisorSet_prime_pow_sub_one_subset_pair_iff`,
  `Nat.primeDivisorSet_two_pow_sub_one_subset_pair_iff`,
  `Nat.primeDivisorSet_natAbs_two_pow_sub_prime_pow_subset_pair_iff`:
  unconditional base-2 consecutive power classifications and `{2, p}`-smooth difference
  characterizations.
-/

public section

open scoped Function

/-! ### 1. Prime Divisor Sets -/

namespace Nat

/-- The set of all prime divisors of a natural number `n`. -/
@[expose]
def primeDivisorSet (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ p ∣ n}

/-- Definitional equality for `Nat.primeDivisorSet`. -/
lemma primeDivisorSet_def (n : ℕ) : primeDivisorSet n = {p | p.Prime ∧ p ∣ n} :=
  rfl

/-- Membership characterization of `Nat.primeDivisorSet`. -/
@[simp, grind =]
theorem mem_primeDivisorSet_iff {n p : ℕ} : p ∈ primeDivisorSet n ↔ p.Prime ∧ p ∣ n :=
  Iff.rfl

/-- For nonzero `n`, `Nat.primeDivisorSet n` coincides with the coercion of `n.primeFactors`. -/
theorem primeDivisorSet_eq_coe_primeFactors {n : ℕ} (hn : n ≠ 0) :
    primeDivisorSet n = (n.primeFactors : Set ℕ) := by
  ext p
  simp [mem_primeDivisorSet_iff, Nat.mem_primeFactors, hn]

/-- The prime divisor set of `0` is the set of all prime numbers. -/
theorem primeDivisorSet_zero : primeDivisorSet 0 = {p | p.Prime} := by
  ext p
  simp [mem_primeDivisorSet_iff]

/-- The prime divisor set of `1` is empty. -/
@[simp]
theorem primeDivisorSet_one : primeDivisorSet 1 = ∅ := by
  ext p
  simp only [mem_primeDivisorSet_iff, Nat.dvd_one, Set.mem_empty_iff_false, iff_false, not_and]
  intro hp h1
  exact hp.ne_one h1

/-- A natural number has empty prime divisor set if and only if it equals `1`. -/
theorem primeDivisorSet_eq_empty_iff {n : ℕ} : primeDivisorSet n = ∅ ↔ n = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, primeDivisorSet_one]⟩
  by_contra h1
  have hmem : n.minFac ∈ primeDivisorSet n :=
    ⟨Nat.minFac_prime h1, Nat.minFac_dvd n⟩
  rw [h] at hmem
  exact hmem

/-- The prime divisor set of a prime number `p` is `{p}`. -/
theorem primeDivisorSet_prime {p : ℕ} (hp : p.Prime) : primeDivisorSet p = {p} := by
  ext q
  simp only [mem_primeDivisorSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hq, hdvd⟩ ↦ (Nat.dvd_prime hp).mp hdvd |>.resolve_left hq.ne_one, ?_⟩
  rintro rfl
  exact ⟨hp, dvd_rfl⟩

/-- The prime divisor set of a product is the union of the prime divisor sets of its factors. -/
theorem primeDivisorSet_mul (a b : ℕ) :
    primeDivisorSet (a * b) = primeDivisorSet a ∪ primeDivisorSet b := by
  ext p
  simp only [mem_primeDivisorSet_iff, Set.mem_union]
  exact ⟨fun ⟨hp, hdvd⟩ ↦ (hp.dvd_mul.mp hdvd).imp (⟨hp, ·⟩) (⟨hp, ·⟩),
    fun h ↦ h.elim (fun ⟨hp, ha⟩ ↦ ⟨hp, dvd_mul_of_dvd_left ha b⟩)
      (fun ⟨hp, hb⟩ ↦ ⟨hp, dvd_mul_of_dvd_right hb a⟩)⟩

/-- For any positive exponent `k ≠ 0`, `a ^ k` and `a` have the same prime divisors. -/
theorem primeDivisorSet_pow (a : ℕ) {k : ℕ} (hk : k ≠ 0) :
    primeDivisorSet (a ^ k) = primeDivisorSet a := by
  ext p
  simp only [mem_primeDivisorSet_iff]
  exact ⟨fun ⟨hp, hdvd⟩ ↦ ⟨hp, hp.dvd_of_dvd_pow hdvd⟩,
    fun ⟨hp, hdvd⟩ ↦ ⟨hp, dvd_pow hdvd hk⟩⟩

/-- Divisibility implies inclusion of prime divisor sets. -/
theorem primeDivisorSet_mono_of_dvd {a b : ℕ} (h : a ∣ b) :
    primeDivisorSet a ⊆ primeDivisorSet b :=
  fun _ ⟨hp, hdvd⟩ ↦ ⟨hp, hdvd.trans h⟩

/-- Two natural numbers are coprime if and only if their prime divisor sets are disjoint. -/
theorem coprime_iff_disjoint_primeDivisorSet {a b : ℕ} :
    a.Coprime b ↔ Disjoint (primeDivisorSet a) (primeDivisorSet b) := by
  rw [Set.disjoint_left]
  refine ⟨fun hcop p hpa hpb ↦ ?_, fun hdisj ↦ ?_⟩
  · have hdvd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa.2 hpb.2
    rw [hcop.gcd_eq_one] at hdvd
    exact hpa.1.not_dvd_one hdvd
  · by_contra hnot
    have hgcd_ne1 : Nat.gcd a b ≠ 1 := hnot
    by_cases hgcd0 : Nat.gcd a b = 0
    · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hgcd0
      exact hdisj ⟨Nat.prime_two, dvd_zero 2⟩ ⟨Nat.prime_two, dvd_zero 2⟩
    · set p := (Nat.gcd a b).minFac
      have hp : p.Prime := Nat.minFac_prime hgcd_ne1
      have hdvd : p ∣ Nat.gcd a b := Nat.minFac_dvd _
      exact hdisj ⟨hp, hdvd.trans (Nat.gcd_dvd_left a b)⟩
        ⟨hp, hdvd.trans (Nat.gcd_dvd_right a b)⟩

/-- Every nonzero natural number has finitely many prime divisors. -/
theorem finite_primeDivisorSet {n : ℕ} (hn : n ≠ 0) : (primeDivisorSet n).Finite := by
  rw [primeDivisorSet_eq_coe_primeFactors hn]
  exact n.primeFactors.finite_toSet

/-- A nonzero natural number has all prime divisors contained in `{p}` (for prime `p`) if and only
if it is a power of `p`. -/
theorem primeDivisorSet_subset_singleton_iff {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    primeDivisorSet n ⊆ {p} ↔ ∃ k : ℕ, n = p ^ k := by
  refine ⟨fun hsub ↦ ?_, ?_⟩
  · refine ⟨n.factorization p, ?_⟩
    have hprod := Nat.prod_factorization_pow_eq_self hn
    have hsupp : n.factorization.support ⊆ {p} := by
      intro q hq
      have hq' := Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hq)
      exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (hsub ⟨hq'.1, hq'.2.1⟩))
    calc n = n.factorization.prod (fun q k ↦ q ^ k) := hprod.symm
      _ = ∏ q ∈ {p}, q ^ n.factorization q := by
        rw [Finsupp.prod]
        exact Finset.prod_subset hsupp fun q _ hq ↦ by
          simp [Finsupp.notMem_support_iff.mp hq]
      _ = p ^ n.factorization p := Finset.prod_singleton _ _
  · rintro ⟨k, rfl⟩ q ⟨hq, hdvd⟩
    exact Set.mem_singleton_iff.mpr
      (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hdvd)).resolve_left hq.ne_one)

end Nat

/-! ### 2. Chinese Remainder Theorem for Infinite Arithmetic Progressions -/

namespace Int

/-- **Chinese Remainder Theorem (arbitrarily large integer solutions)**: given a finite family of
pairwise coprime positive integer moduli `b i` and arbitrary residues `a i : ℤ`, for every bound
`M : ℤ` there exists `x > M` solving `x ≡ a i [ZMOD b i]` for all `i ∈ s`. -/
theorem exists_gt_and_modEq_of_pairwise_coprime {ι : Type*} (s : Finset ι) (a b : ι → ℤ)
    (hb : ∀ i ∈ s, 0 < b i)
    (hcop : Set.Pairwise (s : Set ι) fun i j ↦ IsCoprime (b i) (b j)) (M : ℤ) :
    ∃ x > M, ∀ i ∈ s, x ≡ a i [ZMOD b i] := by
  let b' : ι → ℕ := fun i ↦ (b i).natAbs
  let a' : ι → ℕ := fun i ↦ (a i % b i).toNat
  have hb'_ne : ∀ i ∈ s, b' i ≠ 0 := fun i hi ↦ Int.natAbs_ne_zero.mpr (hb i hi).ne'
  have hcop' : Set.Pairwise (s : Set ι) (Nat.Coprime on b') := fun i hi j hj hij ↦
    Int.isCoprime_iff_nat_coprime.mp (hcop hi hj hij)
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a' b' s hb'_ne hcop'
  let B : ℤ := ∏ i ∈ s, b i
  have hB_pos : 0 < B := Finset.prod_pos hb
  let t : ℤ := max 1 (M - (k : ℤ) + 1)
  have ht_pos : 1 ≤ t := le_max_left _ _
  have ht_ge : M - (k : ℤ) + 1 ≤ t := le_max_right _ _
  refine ⟨(k : ℤ) + t * B, ?_, fun i hi ↦ ?_⟩
  · have htB : t ≤ t * B := le_mul_of_one_le_right (by omega) hB_pos
    omega
  · have hbi_dvd : b i ∣ B := Finset.dvd_prod_of_mem b hi
    have hshift : (k : ℤ) + t * B ≡ (k : ℤ) [ZMOD b i] := by
      rw [Int.modEq_iff_dvd]
      have hdvd : b i ∣ (-t) * B := dvd_mul_of_dvd_right hbi_dvd
      simpa [sub_eq_add_neg, neg_mul] using hdvd
    have hki : (k : ℤ) ≡ (a' i : ℤ) [ZMOD b i] := by
      have hcast : ((b' i : ℕ) : ℤ) = b i := Int.natAbs_of_nonneg (hb i hi).le
      simpa [hcast] using Int.natCast_modEq_iff.mpr (hk i hi)
    have hai : (a' i : ℤ) ≡ a i [ZMOD b i] := by
      have hnonneg : 0 ≤ a i % b i := Int.emod_nonneg (a i) (hb i hi).ne'
      have htoNat : (a' i : ℤ) = a i % b i := Int.toNat_of_nonneg hnonneg
      rw [htoNat]
      exact Int.mod_modEq (a i) (b i)
    exact (hshift.trans hki).trans hai

/-- Helper: every value `a i` for `i ∈ s` is bounded above by `s.fold max 0 a`. -/
private lemma le_fold_max_zero {ι : Type*} (s : Finset ι) (a : ι → ℤ) {i : ι} (hi : i ∈ s) :
    a i ≤ s.fold max 0 a := by
  classical
  induction s using Finset.induction with
  | empty => simp at hi
  | insert j t hjt ih =>
    rw [Finset.fold_insert hjt]
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact le_max_left _ _
    · exact (ih hit).trans (le_max_right _ _)

/-- **Chinese Remainder Theorem for infinite arithmetic progressions over `ℤ`**: for pairwise
coprime positive integer moduli `b i` and arbitrary shifts `a i : ℤ`, the intersection
`⋂ i ∈ s, {x : ℤ | ∃ k : ℤ, 0 < k ∧ x = a i + b i * k}` is infinite. -/
theorem infinite_biInter_arithProgPos {ι : Type*} (s : Finset ι) (a b : ι → ℤ)
    (hb : ∀ i ∈ s, 0 < b i)
    (hcop : Set.Pairwise (s : Set ι) fun i j ↦ IsCoprime (b i) (b j)) :
    (⋂ i ∈ s, {x : ℤ | ∃ k : ℤ, 0 < k ∧ x = a i + b i * k}).Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  let A : ℤ := s.fold max 0 a
  obtain ⟨x, hx_gt, hx_mod⟩ := exists_gt_and_modEq_of_pairwise_coprime s a b hb hcop (max M A)
  have hx_mem : x ∈ ⋂ i ∈ s, {y : ℤ | ∃ k : ℤ, 0 < k ∧ y = a i + b i * k} := by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro i hi
    have hbi_pos : 0 < b i := hb i hi
    have hai_lt : a i < x :=
      lt_of_le_of_lt ((le_fold_max_zero s a hi).trans (le_max_right M A)) hx_gt
    have hdvd : b i ∣ x - a i := Int.modEq_iff_dvd.mp (hx_mod i hi).symm
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 0 < k := by nlinarith
    exact ⟨k, hk_pos, by linarith⟩
  have hx_le : x ≤ M := hM hx_mem
  have hM_lt : M < x := lt_of_le_of_lt (le_max_left M A) hx_gt
  omega

end Int

namespace Nat

/-- **Chinese Remainder Theorem (arbitrarily large natural solutions)**: given a finite family of
pairwise coprime positive moduli `b i : ℕ` and arbitrary residues `a i : ℕ`, for every bound
`M : ℕ` there exists `x > M` solving `x ≡ a i [MOD b i]` for all `i ∈ s`. -/
theorem exists_gt_and_modEq_of_pairwise_coprime {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (hb : ∀ i ∈ s, 0 < b i) (hcop : Set.Pairwise (s : Set ι) (Nat.Coprime on b)) (M : ℕ) :
    ∃ x > M, ∀ i ∈ s, x ≡ a i [MOD b i] := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a b s (fun i hi ↦ (hb i hi).ne') hcop
  let B : ℕ := ∏ i ∈ s, b i
  have hB_pos : 0 < B := Finset.prod_pos hb
  refine ⟨k + (M + 1) * B, ?_, fun i hi ↦ ?_⟩
  · have h1 : M + 1 ≤ (M + 1) * B := Nat.le_mul_of_pos_right (M + 1) hB_pos
    omega
  · have hbi_dvd : b i ∣ B := Finset.dvd_prod_of_mem b hi
    have hshift : k + (M + 1) * B ≡ k [MOD b i] := by
      have h0 : (M + 1) * B ≡ 0 [MOD b i] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hbi_dvd (M + 1))
      simpa using (Nat.ModEq.refl k).add h0
    exact hshift.trans (hk i hi)

/-- The set of natural numbers simultaneously satisfying `x ≡ a i [MOD b i]` for a finite family
of pairwise coprime positive moduli `b i` is infinite. -/
theorem infinite_setOf_forall_modEq_of_pairwise_coprime {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (hb : ∀ i ∈ s, 0 < b i) (hcop : Set.Pairwise (s : Set ι) (Nat.Coprime on b)) :
    {x : ℕ | ∀ i ∈ s, x ≡ a i [MOD b i]}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  obtain ⟨x, hx_gt, hx_mod⟩ := exists_gt_and_modEq_of_pairwise_coprime s a b hb hcop M
  exact absurd (hM hx_mod) (not_le_of_gt hx_gt)

/-- **Chinese Remainder Theorem for prime moduli**: given a finite set `P` of primes, integer
residues `r : ℕ → ℤ`, and a bound `M : ℕ`, there exists `x > M` with `(x : ℤ) ≡ r p [ZMOD p]`
for every `p ∈ P`. -/
theorem exists_gt_and_modEq_of_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (r : ℕ → ℤ) (M : ℕ) :
    ∃ x > M, ∀ p ∈ P, (x : ℤ) ≡ r p [ZMOD p] := by
  have hb : ∀ p ∈ P, (0 : ℤ) < (p : ℤ) := fun p hp ↦ Int.natCast_pos.mpr (hP p hp).pos
  have hcop : Set.Pairwise (P : Set ℕ) fun p q ↦ IsCoprime (p : ℤ) (q : ℤ) :=
    fun p hp q hq hpq ↦
      Int.isCoprime_iff_nat_coprime.mpr ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
  obtain ⟨z, hz_gt, hz_mod⟩ :=
    Int.exists_gt_and_modEq_of_pairwise_coprime P r (fun p ↦ (p : ℤ)) hb hcop (M : ℤ)
  have hz_nonneg : 0 ≤ z := by omega
  refine ⟨z.toNat, ?_, fun p hp ↦ ?_⟩
  · omega
  · simpa [Int.toNat_of_nonneg hz_nonneg] using hz_mod p hp

/-- Given a finite set `P` of primes and integer residues `r : ℕ → ℤ`, infinitely many positive
natural numbers `x` satisfy `(x : ℤ) ≡ r p [ZMOD p]` for all `p ∈ P`. -/
theorem infinite_setOf_pos_and_modEq_int_of_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (r : ℕ → ℤ) :
    {x : ℕ | 0 < x ∧ ∀ p ∈ P, (x : ℤ) ≡ r p [ZMOD p]}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  obtain ⟨x, hx_gt, hx_mod⟩ := exists_gt_and_modEq_of_primes P hP r M
  exact absurd (hM ⟨by omega, hx_mod⟩) (not_le_of_gt hx_gt)

/-- **Chinese Remainder Theorem for infinite arithmetic progressions over `ℕ`**: for pairwise
coprime positive moduli `b i : ℕ` and arbitrary shifts `a i : ℕ`, the intersection
`⋂ i ∈ s, {x : ℕ | ∃ k : ℕ, 0 < k ∧ x = a i + b i * k}` is infinite. -/
theorem infinite_biInter_arithProgPos {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (hb : ∀ i ∈ s, 0 < b i) (hcop : Set.Pairwise (s : Set ι) (Nat.Coprime on b)) :
    (⋂ i ∈ s, {x : ℕ | ∃ k : ℕ, 0 < k ∧ x = a i + b i * k}).Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  let A : ℕ := s.sup a
  obtain ⟨x, hx_gt, hx_mod⟩ :=
    exists_gt_and_modEq_of_pairwise_coprime s a b hb hcop (max M A)
  have hx_mem : x ∈ ⋂ i ∈ s, {y : ℕ | ∃ k : ℕ, 0 < k ∧ y = a i + b i * k} := by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro i hi
    have hai_lt : a i < x :=
      lt_of_le_of_lt ((Finset.le_sup (f := a) hi).trans (le_max_right M A)) hx_gt
    have hdvd : b i ∣ x - a i := (Nat.modEq_iff_dvd' hai_lt.le).mp (hx_mod i hi).symm
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', mul_zero] at hk
      omega
    exact ⟨k, hk_pos, by omega⟩
  have hx_le : x ≤ M := hM hx_mem
  have hM_lt : M < x := lt_of_le_of_lt (le_max_left M A) hx_gt
  omega

/-! ### 3. Dirichlet's Theorem on Positive Arithmetic Progressions -/

/-- **Dirichlet's theorem in positive arithmetic progression form**: for coprime `a, b : ℕ` with
`0 < b` and any bound `M : ℕ`, there exists a prime `p > M` of the form `p = a + b * k` with
`0 < k`. -/
theorem exists_prime_gt_and_exists_add_mul {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b)
    (M : ℕ) :
    ∃ p > M, p.Prime ∧ ∃ k : ℕ, 0 < k ∧ p = a + b * k := by
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max M a) hb.ne' hcop
  have ha_lt : a < p := lt_of_le_of_lt (le_max_right M a) hp_gt
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' ha_lt.le).mp hp_mod.symm
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', mul_zero] at hk
    omega
  exact ⟨p, lt_of_le_of_lt (le_max_left M a) hp_gt, hp_prime, k, hk_pos, by omega⟩

/-- For coprime `a, b : ℕ` with `0 < b`, there are infinitely many primes of the form `a + b * k`
with `0 < k`. -/
theorem infinite_setOf_prime_add_mul {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    {p : ℕ | p.Prime ∧ ∃ k : ℕ, 0 < k ∧ p = a + b * k}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  obtain ⟨p, hp_gt, hp_prime, hk⟩ := exists_prime_gt_and_exists_add_mul hb hcop M
  exact absurd (hM ⟨hp_prime, hk⟩) (not_le_of_gt hp_gt)

/-! ### 4. Fermat Primes and Mersenne Primes -/

/-- A natural number `p` is a **Fermat prime** if `p` is prime and `p = 2 ^ n + 1` for some
`n > 0`. -/
@[expose]
def IsFermatPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, 0 < n ∧ p = 2 ^ n + 1

/-- Definitional equality for `Nat.IsFermatPrime`. -/
lemma isFermatPrime_def (p : ℕ) :
    IsFermatPrime p = (p.Prime ∧ ∃ n : ℕ, 0 < n ∧ p = 2 ^ n + 1) :=
  rfl

/-- Unfolding characterization of `Nat.IsFermatPrime`. -/
@[simp, grind =]
theorem isFermatPrime_iff (p : ℕ) :
    IsFermatPrime p ↔ p.Prime ∧ ∃ n : ℕ, 0 < n ∧ p = 2 ^ n + 1 :=
  Iff.rfl

/-- Every Fermat prime is prime. -/
theorem IsFermatPrime.prime {p : ℕ} (hp : IsFermatPrime p) : p.Prime :=
  hp.1

/-- Every Fermat prime is at least `3`. -/
theorem IsFermatPrime.three_le {p : ℕ} (hp : IsFermatPrime p) : 3 ≤ p := by
  obtain ⟨-, n, hn, rfl⟩ := hp
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

/-- Every Fermat prime is different from `2`. -/
theorem IsFermatPrime.ne_two {p : ℕ} (hp : IsFermatPrime p) : p ≠ 2 := by
  have := hp.three_le
  omega

/-- Helper: for any odd `m : ℕ` and any `a : ℕ`, `a + 1 ∣ a ^ m + 1`. -/
private lemma add_one_dvd_pow_add_one_of_odd {a m : ℕ} (hm : Odd m) : a + 1 ∣ a ^ m + 1 := by
  have hz : ((a ^ m + 1 : ℕ) : ZMod (a + 1)) = 0 := by
    have ha : (a : ZMod (a + 1)) = -1 := by
      have h0 : ((a + 1 : ℕ) : ZMod (a + 1)) = 0 := ZMod.natCast_self (a + 1)
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    push_cast
    rw [ha, hm.neg_one_pow, neg_add_cancel]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

/-- **Fermat exponent theorem**: a natural number `p` is a Fermat prime if and only if `p` is
prime and `p = 2 ^ (2 ^ k) + 1` for some `k : ℕ`. -/
theorem isFermatPrime_iff_exists_two_pow_pow {p : ℕ} :
    IsFermatPrime p ↔ p.Prime ∧ ∃ k : ℕ, p = 2 ^ (2 ^ k) + 1 := by
  refine ⟨fun ⟨hp, n, hn, hp_eq⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, k, hk⟩ ↦
    ⟨hp, 2 ^ k, Nat.two_pow_pos k, hk⟩⟩
  obtain ⟨k, m, hm_odd, hn_eq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  refine ⟨k, ?_⟩
  by_cases hm1 : m = 1
  · rw [hp_eq, hn_eq, hm1, mul_one]
  · exfalso
    have hm3 : 3 ≤ m := by
      rcases hm_odd with ⟨r, rfl⟩
      omega
    set a : ℕ := 2 ^ (2 ^ k)
    have ha2 : 2 ≤ a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.one_le_two_pow (n := k))
    have hp_pow : p = a ^ m + 1 := by
      rw [hp_eq, hn_eq, pow_mul]
    have hdvd : a + 1 ∣ p := hp_pow ▸ add_one_dvd_pow_add_one_of_odd hm_odd
    have hlt : a + 1 < p := by
      have hpow_gt : a < a ^ m := by
        simpa using Nat.pow_lt_pow_right (by omega : 1 < a) (by omega : 1 < m)
      omega
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
    · omega
    · omega

/-- A natural number `p` is a **Mersenne prime** if `p` is prime and `p = 2 ^ n - 1` for some
`n > 0`. -/
@[expose]
def IsMersennePrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, 0 < n ∧ p = 2 ^ n - 1

/-- Definitional equality for `Nat.IsMersennePrime`. -/
lemma isMersennePrime_def (p : ℕ) :
    IsMersennePrime p = (p.Prime ∧ ∃ n : ℕ, 0 < n ∧ p = 2 ^ n - 1) :=
  rfl

/-- Unfolding characterization of `Nat.IsMersennePrime`. -/
@[simp, grind =]
theorem isMersennePrime_iff (p : ℕ) :
    IsMersennePrime p ↔ p.Prime ∧ ∃ n : ℕ, 0 < n ∧ p = 2 ^ n - 1 :=
  Iff.rfl

/-- Every Mersenne prime is prime. -/
theorem IsMersennePrime.prime {p : ℕ} (hp : IsMersennePrime p) : p.Prime :=
  hp.1

/-- Every Mersenne prime is different from `2`. -/
theorem IsMersennePrime.ne_two {p : ℕ} (hp : IsMersennePrime p) : p ≠ 2 := by
  rintro rfl
  obtain ⟨-, n, hn, h2⟩ := hp
  have hdvd : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  have h2n : 2 ^ n = 3 := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [h2n] at hdvd
  omega

/-- Every Mersenne prime is at least `3`. -/
theorem IsMersennePrime.three_le {p : ℕ} (hp : IsMersennePrime p) : 3 ≤ p := by
  have h2 := hp.prime.two_le
  have hne := hp.ne_two
  omega

/-- Bridge to `PaperLib.Nat.IsMersennePrimeExponent`: `p` is a Mersenne prime if and only if
`p = 2 ^ q - 1` for some Mersenne prime exponent `q`. -/
theorem isMersennePrime_iff_exists_isMersennePrimeExponent {p : ℕ} :
    IsMersennePrime p ↔ ∃ q : ℕ, PaperLib.Nat.IsMersennePrimeExponent q ∧ p = 2 ^ q - 1 := by
  refine ⟨fun ⟨hp, n, _, hEq⟩ ↦ ?_, fun ⟨q, hq, hEq⟩ ↦ ?_⟩
  · refine ⟨n, (PaperLib.Nat.isMersennePrimeExponent_iff_pow_sub_one_prime).mpr (hEq ▸ hp), hEq⟩
  · exact ⟨hEq ▸ hq.mersenne_prime, q, hq.prime.pos, hEq⟩

/-- A natural number `p` is a **Fermat–Mersenne prime** if it is either a Fermat prime or a
Mersenne prime. -/
@[expose]
def IsFermatMersennePrime (p : ℕ) : Prop :=
  IsFermatPrime p ∨ IsMersennePrime p

/-- Definitional equality for `Nat.IsFermatMersennePrime`. -/
lemma isFermatMersennePrime_def (p : ℕ) :
    IsFermatMersennePrime p = (IsFermatPrime p ∨ IsMersennePrime p) :=
  rfl

/-- Unfolding characterization of `Nat.IsFermatMersennePrime`. -/
@[simp, grind =]
theorem isFermatMersennePrime_iff (p : ℕ) :
    IsFermatMersennePrime p ↔ IsFermatPrime p ∨ IsMersennePrime p :=
  Iff.rfl

/-- Positive witness: `3 = 2 ^ 1 + 1` is a Fermat prime. -/
theorem isFermatPrime_three : IsFermatPrime 3 :=
  ⟨by norm_num, 1, by decide, by decide⟩

/-- Positive witness: `5 = 2 ^ 2 + 1` is a Fermat prime. -/
theorem isFermatPrime_five : IsFermatPrime 5 :=
  ⟨by norm_num, 2, by decide, by decide⟩

/-- Positive witness: `17 = 2 ^ 4 + 1` is a Fermat prime. -/
theorem isFermatPrime_seventeen : IsFermatPrime 17 :=
  ⟨by norm_num, 4, by decide, by decide⟩

/-- Positive witness: `3 = 2 ^ 2 - 1` is a Mersenne prime. -/
theorem isMersennePrime_three : IsMersennePrime 3 :=
  ⟨by norm_num, 2, by decide, by decide⟩

/-- Positive witness: `7 = 2 ^ 3 - 1` is a Mersenne prime. -/
theorem isMersennePrime_seven : IsMersennePrime 7 :=
  ⟨by norm_num, 3, by decide, by decide⟩

/-- Positive witness: `31 = 2 ^ 5 - 1` is a Mersenne prime. -/
theorem isMersennePrime_thirtyOne : IsMersennePrime 31 :=
  ⟨by norm_num, 5, by decide, by decide⟩

/-- `3` is the unique natural number that is both a Fermat prime and a Mersenne prime. -/
theorem isFermatPrime_and_isMersennePrime_iff {p : ℕ} :
    IsFermatPrime p ∧ IsMersennePrime p ↔ p = 3 := by
  refine ⟨fun ⟨⟨_, m, hm, hpm⟩, ⟨_, n, hn, hpn⟩⟩ ↦ ?_, fun h ↦ by
    subst h; exact ⟨isFermatPrime_three, isMersennePrime_three⟩⟩
  have h1n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have heq : 2 ^ m + 2 = 2 ^ n := by omega
  by_cases hm1 : m = 1
  · subst hm1; omega
  · exfalso
    have hm2 : 2 ≤ m := by omega
    have h4m : 4 ∣ 2 ^ m := Nat.pow_dvd_pow 2 hm2
    have hn2 : 2 ≤ n := by
      by_contra! hn1
      have hle : 2 ^ n ≤ 2 := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 1)
      have h4le : 4 ≤ 2 ^ m := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm2
      omega
    have h4n : 4 ∣ 2 ^ n := Nat.pow_dvd_pow 2 hn2
    exact absurd ((Nat.dvd_add_right h4m).mp (heq ▸ h4n)) (by decide)

/-- Negative witness: `2` is not a Fermat prime. -/
theorem not_isFermatPrime_two : ¬ IsFermatPrime 2 :=
  fun h ↦ h.ne_two rfl

/-- Negative witness: `2` is not a Mersenne prime. -/
theorem not_isMersennePrime_two : ¬ IsMersennePrime 2 :=
  fun h ↦ h.ne_two rfl

/-- Negative witness: `7` is not a Fermat prime (`6` is not a power of `2`). -/
theorem not_isFermatPrime_seven : ¬ IsFermatPrime 7 := by
  rintro ⟨-, n, -, h7⟩
  have h2n : 2 ^ n = 6 := by omega
  have h3 : 3 ∣ 2 ^ n := by rw [h2n]; decide
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

/-- Negative witness: `5` is not a Mersenne prime (`6` is not a power of `2`). -/
theorem not_isMersennePrime_five : ¬ IsMersennePrime 5 := by
  rintro ⟨-, n, -, h5⟩
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2n : 2 ^ n = 6 := by omega
  have h3 : 3 ∣ 2 ^ n := by rw [h2n]; decide
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

/-- Negative witness: `11` is neither a Fermat prime nor a Mersenne prime. -/
theorem not_isFermatMersennePrime_eleven : ¬ IsFermatMersennePrime 11 := by
  rintro (⟨-, n, -, h11⟩ | ⟨-, n, -, h11⟩)
  · have h2n : 2 ^ n = 10 := by omega
    have h5 : 5 ∣ 2 ^ n := by rw [h2n]; decide
    have := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) h5
    omega
  · have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2n : 2 ^ n = 12 := by omega
    have h3 : 3 ∣ 2 ^ n := by rw [h2n]; decide
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega

/-! ### 5. Unconditional Base-2 Consecutive Power Equations and `{2, p}`-Smooth Differences -/

/-- Helper: if a prime `q` divides `a ^ k - 1` with `1 ≤ k`, then `q ≠ a`. -/
private lemma prime_not_mem_primeDivisorSet_pow_sub_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ∉ primeDivisorSet (p ^ k - 1) := by
  rintro ⟨-, hdvd⟩
  have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hp_dvd_pow : p ∣ p ^ k := dvd_pow_self p (by omega)
  exact hp.not_dvd_one ((Nat.dvd_add_right hdvd).mp ((Nat.sub_add_cancel h1).symm ▸ hp_dvd_pow))

/-- For `y ≥ 2` and `v ≥ 2`, `y ^ v + 1` is never a power of `2`. -/
theorem pow_add_one_ne_two_pow {y v u : ℕ} (hy : 2 ≤ y) (hv : 2 ≤ v) :
    y ^ v + 1 ≠ 2 ^ u := by
  intro h
  have hyv4 : 4 ≤ y ^ v := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ y ^ 2 := Nat.pow_le_pow_left hy 2
      _ ≤ y ^ v := Nat.pow_le_pow_right (by omega) hv
  have hu3 : 3 ≤ u := by
    by_contra! hu2
    have h2u : 2 ^ u ≤ 4 :=
      (Nat.pow_le_pow_right (by decide) (by omega : u ≤ 2)).trans_eq (by norm_num)
    omega
  have h4_dvd : 4 ∣ 2 ^ u := Nat.pow_dvd_pow 2 (by omega : 2 ≤ u)
  have hy_odd : ¬ 2 ∣ y := fun h2y ↦ by
    have h21 : 2 ∣ 1 :=
      (Nat.dvd_add_right (dvd_pow h2y (by omega : v ≠ 0))).mp (h ▸ dvd_pow_self 2 (by omega))
    omega
  have hv_odd : Odd v := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨k, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, y = 2 * m + 1 := ⟨y / 2, by omega⟩
    have hsq : (2 * m + 1) ^ 2 % 4 = 1 := by
      rw [show (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 by ring]; omega
    have hpow : (2 * m + 1) ^ (k + k) % 4 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]; rfl
    omega
  have hv3 : 3 ≤ v := by rcases hv_odd with ⟨r, rfl⟩; omega
  obtain ⟨q, hq_zsig, hq_dvd⟩ :=
    exists_isZsigmondyPrime_two_mul_and_dvd_pow_add_one (a := y) (n := v)
      (by omega) (by omega) (fun ⟨_h2, _⟩ ↦ by omega) (fun hv1 ↦ by omega)
  have hq2 : q = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp
      (hq_zsig.prime.dvd_of_dvd_pow (h ▸ hq_dvd))).resolve_left hq_zsig.prime.ne_one
  have h2_not_dvd : ¬ 2 ∣ y ^ 1 - 1 := by
    simpa [hq2] using hq_zsig.not_dvd_of_lt (by omega : 0 < 1) (by omega : 1 < 2 * v)
  exact h2_not_dvd (by rw [pow_one]; omega)

/-- For `y ≥ 2` and `v ≥ 2`, `y ^ v` is never of the form `2 ^ u - 1`. -/
theorem pow_ne_two_pow_sub_one {y v u : ℕ} (hy : 2 ≤ y) (hv : 2 ≤ v) :
    y ^ v ≠ 2 ^ u - 1 := by
  intro h
  have h1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  exact pow_add_one_ne_two_pow (u := u) hy hv (by omega)

/-- Unconditional classification of `y ^ v - 1 = 2 ^ u` for `y ≥ 2` and `v ≥ 2`: the unique
solution is `(y, v, u) = (3, 2, 3)`. -/
theorem pow_sub_one_eq_two_pow_iff {y v u : ℕ} (hy : 2 ≤ y) (hv : 2 ≤ v) :
    y ^ v - 1 = 2 ^ u ↔ y = 3 ∧ v = 2 ∧ u = 3 := by
  refine ⟨fun h ↦ ?_, fun ⟨hy3, hv2, hu3⟩ ↦ by rw [hy3, hv2, hu3]; norm_num⟩
  have hyv4 : 4 ≤ y ^ v := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ y ^ 2 := Nat.pow_le_pow_left hy 2
      _ ≤ y ^ v := Nat.pow_le_pow_right (by omega) hv
  have hu1 : 1 ≤ u := by
    by_contra! hu0
    have : u = 0 := by omega
    rw [this, pow_zero] at h; omega
  have hy_odd : ¬ 2 ∣ y := fun h2y ↦ by
    have h2sub : 2 ∣ y ^ v - 1 := h.symm ▸ dvd_pow_self 2 (by omega)
    have h21 : 2 ∣ 1 :=
      (Nat.dvd_add_right h2sub).mp ((by omega : y ^ v - 1 + 1 = y ^ v).symm ▸
        dvd_pow h2y (by omega))
    omega
  have hno_zsig : ¬ ∃ q, IsZsigmondyPrime y v q := by
    rintro ⟨q, hq⟩
    have hq2 : q = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp
        (hq.prime.dvd_of_dvd_pow (h ▸ hq.dvd))).resolve_left hq.prime.ne_one
    have h2_not_dvd : ¬ 2 ∣ y ^ 1 - 1 := by
      simpa [hq2] using hq.not_dvd_of_lt (by omega : 0 < 1) (by omega : 1 < v)
    exact h2_not_dvd (by rw [pow_one]; omega)
  have hexc : IsZsigmondyException y v := not_not.mp
    ((exists_isZsigmondyPrime_iff_not_isZsigmondyException (q := y) (N := v)
      (by omega) (by omega)).not.mp hno_zsig)
  rw [isZsigmondyException_iff] at hexc
  rcases hexc with ⟨rfl, i, hi2, hy_eq⟩ | ⟨-, hy2⟩
  · have hi2_eq : i = 2 := by
      by_contra hi_ne2
      have hi3 : 3 ≤ i := by omega
      have h2i_ge : 8 ≤ 2 ^ i := (Nat.pow_le_pow_right (by decide) hi3).trans_eq' (by norm_num)
      have hfact : y ^ 2 - 1 = 2 ^ (i + 1) * (2 ^ (i - 1) - 1) := by
        have h1 : 1 ≤ 2 ^ (i - 1) := Nat.one_le_two_pow
        have h2 : 2 ^ i = 2 * 2 ^ (i - 1) := by
          rw [← pow_succ', show (i - 1).succ = i by omega]
        have h3 : 2 ^ (i + 1) = 2 * (2 * 2 ^ (i - 1)) := by rw [pow_succ', h2]
        zify [show 1 ≤ y ^ 2 by omega, show 1 ≤ 2 ^ i by omega, h1] at hy_eq ⊢
        rw [hy_eq, show (2 ^ i : ℤ) = 2 * 2 ^ (i - 1) by exact_mod_cast h2,
          show (2 ^ (i + 1) : ℤ) = 2 * (2 * 2 ^ (i - 1)) by exact_mod_cast h3]
        ring
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show 2 ^ (i - 1) - 1 ∣ 2 ^ u from h ▸ hfact ▸ dvd_mul_left _ _)
      have hodd_gt : 3 ≤ 2 ^ (i - 1) - 1 := by
        have : 4 ≤ 2 ^ (i - 1) :=
          (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ i - 1)).trans_eq' (by norm_num)
        omega
      have hj1 : 1 ≤ j := by
        by_contra! hj0
        have : j = 0 := by omega
        rw [this, pow_zero] at hj; omega
      have h2_dvd_one : 2 ∣ 1 :=
        (Nat.dvd_add_right (hj ▸ dvd_pow_self 2 (by omega))).mp
          ((by omega : 2 ^ (i - 1) - 1 + 1 = 2 ^ (i - 1)).symm ▸ dvd_pow_self 2 (by omega))
      omega
    subst hi2_eq
    have hy3_eq : y = 3 := by omega
    subst hy3_eq
    have hu3 : u = 3 :=
      Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ u = 2 ^ 3 by norm_num at h; omega)
    exact ⟨rfl, rfl, hu3⟩
  · omega

/-- Helper: for natural numbers `a` and `b`, `Int.natAbs ((a : ℤ) - b) = 1` if and only if
`a = b + 1 ∨ b = a + 1`. -/
private lemma natAbs_sub_eq_one_iff (a b : ℕ) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 ↔ a = b + 1 ∨ b = a + 1 := by
  rw [Int.natAbs_eq_iff]
  constructor <;> (rintro (h | h) <;> [left; right] <;> omega)

/-- Unconditional base-2 case of Mihăilescu's theorem: for `y ≥ 2` and `v ≥ 2`,
`|2 ^ u - y ^ v| = 1` if and only if `(u, y, v) = (3, 3, 2)` (see
`Nat.catalanMihailescu` and `Nat.properPowers_abs_sub_eq_one_iff` in
`PaperLib.NumberTheory.Diophantine.CatalanMihailescu` for the general arbitrary-base pillar). -/
theorem abs_two_pow_sub_pow_eq_one_iff {u y v : ℕ} (hy : 2 ≤ y) (hv : 2 ≤ v) :
    Int.natAbs ((2 ^ u : ℤ) - y ^ v) = 1 ↔ u = 3 ∧ y = 3 ∧ v = 2 := by
  have hyv1 : 1 ≤ y ^ v := Nat.one_le_pow v y (by omega)
  have hcast :
      Int.natAbs ((2 ^ u : ℤ) - y ^ v) = Int.natAbs (((2 ^ u : ℕ) : ℤ) - ((y ^ v : ℕ) : ℤ)) := by
    push_cast; rfl
  rw [hcast, natAbs_sub_eq_one_iff]
  have hiff : 2 ^ u = y ^ v + 1 ∨ y ^ v = 2 ^ u + 1 ↔ y ^ v + 1 = 2 ^ u ∨ y ^ v - 1 = 2 ^ u := by
    constructor <;> (rintro (h | h); exact Or.inl h.symm; exact Or.inr (by omega))
  rw [hiff, or_iff_right (pow_add_one_ne_two_pow hy hv), pow_sub_one_eq_two_pow_iff hy hv]
  tauto

/-- For a prime `p` and `v ≥ 1`, `2 ^ u = p ^ v + 1` if and only if `v = 1` and
`p = 2 ^ u - 1`. -/
theorem two_pow_eq_prime_pow_add_one_iff {p u v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    2 ^ u = p ^ v + 1 ↔ v = 1 ∧ p = 2 ^ u - 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hv1, hp_eq⟩ ↦ by
    rw [hv1, pow_one, hp_eq, Nat.sub_add_cancel Nat.one_le_two_pow]⟩
  by_cases hv1 : v = 1
  · subst hv1; rw [pow_one] at h; exact ⟨rfl, by omega⟩
  · exact absurd h.symm (pow_add_one_ne_two_pow hp.two_le (by omega))

/-- For a prime `p`, `p ^ v = 2 ^ u + 1` if and only if either `v = 1` and `p = 2 ^ u + 1`, or
`(p, v, u) = (3, 2, 3)`. -/
theorem prime_pow_eq_two_pow_add_one_iff {p u v : ℕ} (hp : p.Prime) :
    p ^ v = 2 ^ u + 1 ↔ (v = 1 ∧ p = 2 ^ u + 1) ∨ (p = 3 ∧ v = 2 ∧ u = 3) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_ne v 0 with rfl | hv0
    · have := Nat.one_le_two_pow (n := u); rw [pow_zero] at h; omega
    · by_cases hv1 : v = 1
      · subst hv1; exact Or.inl ⟨rfl, by simpa using h⟩
      · exact Or.inr ((pow_sub_one_eq_two_pow_iff hp.two_le (by omega)).mp
          (Nat.sub_eq_of_eq_add h))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rw [pow_one]
    · norm_num

/-- For a prime `p` and `v ≥ 1`, `|2 ^ u - p ^ v| = 1` if and only if either `v = 1` and
`p ∈ {2 ^ u - 1, 2 ^ u + 1}`, or `(p, v, u) = (3, 2, 3)`. -/
theorem abs_two_pow_sub_prime_pow_eq_one_iff {p u v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    Int.natAbs ((2 ^ u : ℤ) - p ^ v) = 1 ↔
      (v = 1 ∧ (p = 2 ^ u - 1 ∨ p = 2 ^ u + 1)) ∨ (p = 3 ∧ v = 2 ∧ u = 3) := by
  have hcast :
      Int.natAbs ((2 ^ u : ℤ) - p ^ v) = Int.natAbs (((2 ^ u : ℕ) : ℤ) - ((p ^ v : ℕ) : ℤ)) := by
    push_cast; rfl
  rw [hcast, natAbs_sub_eq_one_iff, two_pow_eq_prime_pow_add_one_iff hp hv,
    prime_pow_eq_two_pow_add_one_iff hp]
  tauto

/-- For an odd prime `p` and `v ≥ 1`, the prime divisors of `p ^ v - 1` lie in `{2, p}` if and
only if either `v = 1` and `p` is a Fermat prime, or `(p, v) = (3, 2)`. -/
theorem primeDivisorSet_prime_pow_sub_one_subset_pair_iff {p v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hv : 1 ≤ v) :
    primeDivisorSet (p ^ v - 1) ⊆ {2, p} ↔ (v = 1 ∧ IsFermatPrime p) ∨ (p = 3 ∧ v = 2) := by
  have hpv_ge3 : 3 ≤ p ^ v := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hv
  have hsub_iff : primeDivisorSet (p ^ v - 1) ⊆ {2, p} ↔ primeDivisorSet (p ^ v - 1) ⊆ {2} :=
    ⟨fun h _ hq ↦ (h hq).resolve_right fun hqp ↦
      prime_not_mem_primeDivisorSet_pow_sub_one hp hv (hqp ▸ hq), fun h _ hq ↦ Or.inl (h hq)⟩
  rw [hsub_iff, primeDivisorSet_subset_singleton_iff (by omega) Nat.prime_two]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hu_pos : 0 < u := by
      by_contra! hu0
      have : u = 0 := by omega
      rw [this, pow_zero] at hu; omega
    rcases (prime_pow_eq_two_pow_add_one_iff hp).mp (by omega : p ^ v = 2 ^ u + 1) with
      ⟨rfl, hp_eq⟩ | ⟨rfl, rfl, -⟩
    · exact Or.inl ⟨rfl, hp, u, hu_pos, hp_eq⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, -, u, -, hp_eq⟩ | ⟨rfl, rfl⟩)
    · exact ⟨u, by rw [pow_one, hp_eq, Nat.add_sub_cancel]⟩
    · exact ⟨3, by norm_num⟩

/-- For a prime `p` and `u ≥ 1`, the prime divisors of `2 ^ u - 1` lie in `{2, p}` if and only if
either `u = 1`, or `p` is a Mersenne prime with `p = 2 ^ u - 1`. -/
theorem primeDivisorSet_two_pow_sub_one_subset_pair_iff {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) :
    primeDivisorSet (2 ^ u - 1) ⊆ {2, p} ↔ u = 1 ∨ (IsMersennePrime p ∧ p = 2 ^ u - 1) := by
  have h2u_ge2 : 2 ≤ 2 ^ u := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hu
  have hsub_iff : primeDivisorSet (2 ^ u - 1) ⊆ {2, p} ↔ primeDivisorSet (2 ^ u - 1) ⊆ {p} :=
    ⟨fun h _ hq ↦ (h hq).resolve_left fun hq2 ↦
      prime_not_mem_primeDivisorSet_pow_sub_one Nat.prime_two hu (hq2 ▸ hq),
      fun h _ hq ↦ Or.inr (h hq)⟩
  rw [hsub_iff, primeDivisorSet_subset_singleton_iff (by omega) hp]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [pow_zero] at hv
      exact Or.inl (Nat.pow_right_injective (by decide : 2 ≤ 2) (by omega : 2 ^ u = 2 ^ 1))
    · obtain ⟨rfl, hp_eq⟩ := (two_pow_eq_prime_pow_add_one_iff hp (by omega)).mp
        (by omega : 2 ^ u = p ^ v + 1)
      exact Or.inr ⟨⟨hp, u, hu, hp_eq⟩, hp_eq⟩
  · rintro (rfl | ⟨-, hp_eq⟩)
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by rw [pow_one, hp_eq]⟩

/-- For an odd prime `p` and positive exponents `u, v ≥ 1`, the prime divisors of `|2 ^ u - p ^ v|`
lie in `{2, p}` if and only if either `v = 1` and `p ∈ {2 ^ u - 1, 2 ^ u + 1}`, or
`(p, v, u) = (3, 2, 3)`. -/
theorem primeDivisorSet_natAbs_two_pow_sub_prime_pow_subset_pair_iff {p u v : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    primeDivisorSet (Int.natAbs ((2 ^ u : ℤ) - p ^ v)) ⊆ {2, p} ↔
      (v = 1 ∧ (p = 2 ^ u - 1 ∨ p = 2 ^ u + 1)) ∨ (p = 3 ∧ v = 2 ∧ u = 3) := by
  set d : ℕ := Int.natAbs ((2 ^ u : ℤ) - p ^ v)
  have h2_dvd_2u : (2 : ℤ) ∣ (2 ^ u : ℤ) := by
    exact_mod_cast dvd_pow_self 2 (by omega : u ≠ 0)
  have h2_not_dvd_d : ¬ 2 ∣ d := fun h2d ↦ by
    have h2sub : (2 : ℤ) ∣ (2 ^ u : ℤ) - (p ^ v : ℤ) := by
      simpa [d] using Int.ofNat_dvd_left.mpr h2d
    have h2pv : 2 ∣ p ^ v := by
      exact_mod_cast (show (2 : ℤ) ∣ (p ^ v : ℤ) by
        simpa [sub_sub_cancel] using Int.dvd_sub h2_dvd_2u h2sub)
    exact hp2 (((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2pv)).resolve_left
      (by decide)).symm
  have hp_not_dvd_d : ¬ p ∣ d := fun hpd ↦ by
    have hpsub : (p : ℤ) ∣ (2 ^ u : ℤ) - (p ^ v : ℤ) := by
      simpa [d] using Int.ofNat_dvd_left.mpr hpd
    have hp_dvd_pv : (p : ℤ) ∣ (p ^ v : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : v ≠ 0)
    have hp_dvd_2u : p ∣ 2 ^ u := by
      exact_mod_cast (show (p : ℤ) ∣ (2 ^ u : ℤ) by
        simpa [sub_add_cancel] using Int.dvd_add hpsub hp_dvd_pv)
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hp_dvd_2u)).resolve_left
      hp.ne_one)
  have hsub_empty : primeDivisorSet d ⊆ {2, p} ↔ primeDivisorSet d = ∅ :=
    ⟨fun hsub ↦ Set.eq_empty_iff_forall_notMem.mpr fun _ hq ↦
      (hsub hq).elim (fun h2 ↦ h2_not_dvd_d (h2 ▸ hq.2)) (fun hp' ↦ hp_not_dvd_d (hp' ▸ hq.2)),
      fun hemp ↦ by rw [hemp]; exact Set.empty_subset _⟩
  rw [hsub_empty, primeDivisorSet_eq_empty_iff]
  exact abs_two_pow_sub_prime_pow_eq_one_iff hp hv

end Nat
