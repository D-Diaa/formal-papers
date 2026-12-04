module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.RingTheory.HabiroRing.QMultinomial

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

/-!
# Integer-Order $q$-Pochhammer Symbols and Negative-Argument Gaussian Binomials

This module develops integer-order $q$-Pochhammer symbols $(a; q)_n$ ($n \in \mathbb{Z}$),
Formichella--Straub Gaussian $q$-binomial coefficients $\binom{n}{k}_q$ with integer upper
arguments ($n \in \mathbb{Z}$, $k \in \mathbb{N}$), characteristic-free $q$-trinomial and
$q$-multinomial $q$-Pochhammer bridges, and the unified analytic Cauchy $q$-binomial identity
under standard Lean axioms, following Gasper and Rahman (1990), *Basic Hypergeometric Series*, and
Formichella and Straub (2019), *Gaussian Binomial Coefficients with Negative Arguments*, *Annals of
Combinatorics* 23, 725--748:

1. **Finite Cauchy $q$-binomial expansions, $q$-trinomial symmetry, and $q$-multinomial bridges**
   (`namespace QAnalogue`): shifted finite Cauchy expansions for $(-a; q)_n$, $(-c q; q)_n$, and
   $(-c q^{m + 1}; q)_n$ over commutative rings; the unconditional subset-of-subset identity
   $\binom{M - i}{k}_q \binom{M}{i}_q = \binom{M}{i + k}_q \binom{i + k}{k}_q$ and its $(i, k)$
   symmetry over arbitrary semirings; and denominator-cleared / quotient bridges linking
   `QAnalogue.qMultinom` to `TauCeti.qPochhammer`.
2. **Integer-order $q$-Pochhammer symbols** (`namespace QAnalogue`): `QAnalogue.intQPochhammer` over
   arbitrary fields, nonvanishing criteria, successor/predecessor recurrences, the additive cocycle
   law $(a; q)_{m + n} = (a; q)_m (a q^m; q)_n$, rising $q^n$-shift factorizations, quotient
   representation $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$, and $L \to \infty$ limits over
   complete normed fields.
3. **Formichella--Straub integer-argument Gaussian $q$-binomial coefficients**
   (`namespace QAnalogue`): `QAnalogue.signedQBinom` over arbitrary fields, boundary evaluations,
   primary and dual $q$-Pascal recurrences for all $n \in \mathbb{Z}$, the unified rising
   $q$-Pochhammer formula $\binom{n}{k}_q (q; q)_k = (q^{n - k + 1}; q)_k$, the extended
   $q$-trinomial identity for all $n \in \mathbb{Z}$, and $L \to \infty$ convergence to
   $(q; q)_k^{-1}$ over normed fields.
4. **Unified Cauchy $q$-binomial theorem and sharpness witnesses** (`namespace QAnalogue`):
   absolute convergence and evaluation of $\sum_{k = 0}^\infty c^k q^{k(k + 1)/2} \binom{n}{k}_q =
   (-c q; q)_n$ for all $n \in \mathbb{Z}$ under $n < 0 \implies \lVert c q^{n + 1} \rVert < 1$,
   general divergence for $n < 0$ when $\lVert c q^{n + 1} \rVert \ge 1$, and concrete rational and
   real evaluations and boundary divergence witnesses.

## Main declarations

* `QAnalogue.qPochhammer_neg_eq_sum_qBinom`, `QAnalogue.qPochhammer_neg_mul_self_eq_sum_qBinom`,
  `QAnalogue.qPochhammer_neg_mul_pow_eq_sum_qBinom`: shifted finite Cauchy $q$-binomial expansions.
* `QAnalogue.qBinom_sub_mul_qBinom`, `QAnalogue.qBinom_sub_mul_qBinom_comm`: unconditional
  characteristic-free subset-of-subset ($q$-trinomial) identity and symmetry.
* `QAnalogue.qMultinom_mul_prod_qPochhammer`, `QAnalogue.qMultinom_eq_qPochhammer_div`,
  `QAnalogue.qMultinom_ofFn_mul_prod_qPochhammer`, `QAnalogue.qMultinom_ofFn_eq_qPochhammer_div`,
  `QAnalogue.qMultinom_ofFn_eq_qPochhammer_div_of_norm_lt_one`,
  `QAnalogue.qMultinom_three_eq_qBinom_mul_qBinom`: $q$-multinomial `TauCeti.qPochhammer` bridges.
* `QAnalogue.intQPochhammer`, `QAnalogue.intQPochhammer_succ`, `QAnalogue.intQPochhammer_sub_one`,
  `QAnalogue.intQPochhammer_add`, `QAnalogue.qPochhammer_mul_intQPochhammer_sub`,
  `QAnalogue.qPochhammer_zpow_add`, `QAnalogue.qPochhammer_neg_zpow_add`,
  `QAnalogue.intQPochhammer_eq_qPochhammerInf_div`, `QAnalogue.tendsto_intQPochhammer_sub_atTop`:
  integer-order $q$-Pochhammer symbol, cocycle identities, and analytic bridges.
* `QAnalogue.signedQBinom`, `QAnalogue.signedQBinom_succ_succ`,
  `QAnalogue.signedQBinom_succ_succ'`, `QAnalogue.signedQBinom_mul_qPochhammer`,
  `QAnalogue.signedQBinom_eq_qPochhammer_div`,
  `QAnalogue.signedQBinom_sub_mul_signedQBinom`,
  `QAnalogue.signedQBinom_sub_mul_signedQBinom_comm`,
  `QAnalogue.tendsto_qBinom_atTop_of_norm_lt_one`,
  `QAnalogue.tendsto_signedQBinom_sub_atTop`: Formichella--Straub integer-argument Gaussian
  $q$-binomial coefficients, recurrences, Pochhammer formula, trinomial identity, and asymptotic
  limits.
* `QAnalogue.summable_norm_signedQBinom_cauchy`, `QAnalogue.summable_signedQBinom_cauchy`,
  `QAnalogue.hasSum_signedQBinom_cauchy`, `QAnalogue.tsum_signedQBinom_cauchy`,
  `QAnalogue.not_summable_signedQBinom_cauchy_of_one_le_norm`: Formichella--Straub Cauchy
  $q$-binomial series and sharp divergence criterion.
* `QAnalogue.signedQBinom_one_half_neg_two_two`,
  `QAnalogue.hasSum_signedQBinom_cauchy_witness_neg_one`,
  `QAnalogue.hasSum_signedQBinom_cauchy_witness_neg_two`,
  `QAnalogue.not_summable_signedQBinom_cauchy_witness_at_one`,
  `QAnalogue.not_summable_signedQBinom_cauchy_witness_neg_two`: concrete rational and real
  witnesses.
-/

public section

namespace QAnalogue

/-! ### Finite Cauchy $q$-binomial expansions, $q$-trinomials, and $q$-multinomial bridges -/

private lemma tri_pred_add_self (k : ℕ) : k * (k - 1) / 2 + k = k * (k + 1) / 2 := by
  cases k with
  | zero => rfl
  | succ m =>
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
    have h1 : (m + 1) * m = 2 * t := by linarith
    have h2 : (m + 1) * (m + 2) = 2 * (t + m + 1) := by linarith
    rw [Nat.add_sub_cancel, h1, h2]
    omega

section FiniteCauchyCommRing

variable {R : Type*} [CommRing R]

/-- Finite Cauchy $q$-binomial expansion in a commutative ring `R`:
$(-a; q)_n = \sum_{k = 0}^n a^k q^{k(k - 1)/2} \binom{n}{k}_q$. -/
theorem qPochhammer_neg_eq_sum_qBinom (a q : R) (n : ℕ) :
    TauCeti.qPochhammer (-a) q n =
      ∑ k ∈ Finset.range (n + 1), a ^ k * q ^ (k * (k - 1) / 2) * qBinom q n k := by
  have hprod : TauCeti.qPochhammer (-a) q n = ∏ i ∈ Finset.range n, (1 + a * q ^ i) := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hprod, prod_one_add_mul_pow q a n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Shifted finite Cauchy $q$-binomial expansion in a commutative ring `R`:
$(-c q; q)_n = \sum_{k = 0}^n c^k q^{k(k + 1)/2} \binom{n}{k}_q$. -/
theorem qPochhammer_neg_mul_self_eq_sum_qBinom (c q : R) (n : ℕ) :
    TauCeti.qPochhammer (-c * q) q n =
      ∑ k ∈ Finset.range (n + 1), c ^ k * q ^ (k * (k + 1) / 2) * qBinom q n k := by
  rw [show -c * q = -(c * q) by ring, qPochhammer_neg_eq_sum_qBinom (c * q) q n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, mul_assoc (c ^ k), ← pow_add, add_comm k, tri_pred_add_self]

/-- Higher-shift finite Cauchy $q$-binomial expansion in a commutative ring `R`:
$(-c q^{m + 1}; q)_n = \sum_{k = 0}^n c^k q^{k(k + 1)/2 + m k} \binom{n}{k}_q$. -/
theorem qPochhammer_neg_mul_pow_eq_sum_qBinom (c q : R) (m n : ℕ) :
    TauCeti.qPochhammer (-c * q ^ (m + 1)) q n =
      ∑ k ∈ Finset.range (n + 1), c ^ k * q ^ (k * (k + 1) / 2 + m * k) * qBinom q n k := by
  rw [pow_succ, show -c * (q ^ m * q) = -(c * q ^ m) * q by ring,
    qPochhammer_neg_mul_self_eq_sum_qBinom (c * q ^ m) q n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, ← pow_mul, mul_assoc (c ^ k), ← pow_add, add_comm (m * k)]

end FiniteCauchyCommRing

section QTrinomialAndMultinomial

open scoped Polynomial

/-- Characteristic-free subset-of-subset ($q$-trinomial) identity in any semiring `A`:
$\binom{M - i}{k}_q \binom{M}{i}_q = \binom{M}{i + k}_q \binom{i + k}{k}_q$ for all
$M, i, k \in \mathbb{N}$ (including $i > M$ and $i + k > M$). -/
theorem qBinom_sub_mul_qBinom {A : Type*} [Semiring A] (q : A) (M i k : ℕ) :
    qBinom q (M - i) k * qBinom q M i = qBinom q M (i + k) * qBinom q (i + k) k := by
  have hZ : polyQBinom ℤ (M - i) k * polyQBinom ℤ M i =
      polyQBinom ℤ M (i + k) * polyQBinom ℤ (i + k) k := by
    rcases lt_or_ge M i with hMi | hiM
    · have hMik : M < i + k := by omega
      simp only [polyQBinom_def, qBinom_eq_zero_of_lt _ hMi, qBinom_eq_zero_of_lt _ hMik,
        mul_zero, zero_mul]
    · rcases lt_or_ge M (i + k) with hMik | hikM
      · have hsub : M - i < k := by omega
        simp only [polyQBinom_def, qBinom_eq_zero_of_lt _ hsub, qBinom_eq_zero_of_lt _ hMik,
          zero_mul]
      · have hkMi : k ≤ M - i := by omega
        have hreg : IsRegular
            (polyQFactorial ℤ i * polyQFactorial ℤ k * polyQFactorial ℤ (M - (i + k))) :=
          ((isRegular_polyQFactorial ℤ i).mul (isRegular_polyQFactorial ℤ k)).mul
            (isRegular_polyQFactorial ℤ (M - (i + k)))
        apply hreg.right
        have h1 : polyQBinom ℤ (M - i) k *
            (polyQFactorial ℤ k * polyQFactorial ℤ (M - (i + k))) =
            polyQFactorial ℤ (M - i) := by
          have hsub : M - i - k = M - (i + k) := by omega
          simpa [polyQBinom_def, polyQFactorial_def, hsub] using
            qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) hkMi
        have h2 : polyQBinom ℤ M i * (polyQFactorial ℤ i * polyQFactorial ℤ (M - i)) =
            polyQFactorial ℤ M := by
          simpa [polyQBinom_def, polyQFactorial_def] using
            qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) hiM
        have h3 : polyQBinom ℤ (i + k) k * (polyQFactorial ℤ k * polyQFactorial ℤ i) =
            polyQFactorial ℤ (i + k) := by
          simpa [polyQBinom_def, polyQFactorial_def, Nat.add_sub_cancel_right] using
            qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) (Nat.le_add_left k i)
        have h4 : polyQBinom ℤ M (i + k) *
            (polyQFactorial ℤ (i + k) * polyQFactorial ℤ (M - (i + k))) =
            polyQFactorial ℤ M := by
          simpa [polyQBinom_def, polyQFactorial_def] using
            qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) hikM
        calc
          polyQBinom ℤ (M - i) k * polyQBinom ℤ M i *
              (polyQFactorial ℤ i * polyQFactorial ℤ k * polyQFactorial ℤ (M - (i + k)))
              = polyQBinom ℤ M i * (polyQFactorial ℤ i *
                  (polyQBinom ℤ (M - i) k *
                    (polyQFactorial ℤ k * polyQFactorial ℤ (M - (i + k))))) := by ring
          _ = polyQFactorial ℤ M := by rw [h1, h2]
          _ = polyQBinom ℤ M (i + k) *
                ((polyQBinom ℤ (i + k) k * (polyQFactorial ℤ k * polyQFactorial ℤ i)) *
                  polyQFactorial ℤ (M - (i + k))) := by rw [h3, h4]
          _ = polyQBinom ℤ M (i + k) * polyQBinom ℤ (i + k) k *
                (polyQFactorial ℤ i * polyQFactorial ℤ k * polyQFactorial ℤ (M - (i + k))) := by
                ring
  have hN : polyQBinom ℕ (M - i) k * polyQBinom ℕ M i =
      polyQBinom ℕ M (i + k) * polyQBinom ℕ (i + k) k := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    simpa [Polynomial.map_mul, map_polyQBinom] using hZ
  have hA := congrArg (Polynomial.aeval q) hN
  simpa only [map_mul, aeval_polyQBinom] using hA

/-- Symmetry of the subset-of-subset product in any semiring `A`:
$\binom{M - i}{k}_q \binom{M}{i}_q = \binom{M - k}{i}_q \binom{M}{k}_q$. -/
theorem qBinom_sub_mul_qBinom_comm {A : Type*} [Semiring A] (q : A) (M i k : ℕ) :
    qBinom q (M - i) k * qBinom q M i = qBinom q (M - k) i * qBinom q M k := by
  rw [qBinom_sub_mul_qBinom q M i k, qBinom_sub_mul_qBinom q M k i, add_comm k i]
  have hsym := qBinom_sub_self q (Nat.le_add_left k i)
  rw [Nat.add_sub_cancel_right] at hsym
  rw [hsym]

/-- Three-part $q$-multinomial reduction in any semiring `A`: for $i + k \le M$,
$\binom{M}{i, k, M - i - k}_q = \binom{M - i}{k}_q \binom{M}{i}_q$. -/
theorem qMultinom_three_eq_qBinom_mul_qBinom {A : Type*} [Semiring A] (q : A) {M i k : ℕ}
    (hik : i + k ≤ M) :
    qMultinom q [i, k, M - i - k] = qBinom q (M - i) k * qBinom q M i := by
  have hsum1 : [k, M - i - k].sum = M - i := by simp; omega
  have hsum2 : i + (M - i) = M := by omega
  have hsum3 : k + (M - i - k) = M - i := by omega
  have hN : polyQMultinom ℕ [i, k, M - i - k] = polyQBinom ℕ (M - i) k * polyQBinom ℕ M i := by
    rw [polyQMultinom_cons, hsum1, hsum2, polyQMultinom_pair, hsum3, mul_comm]
  have hA := congrArg (Polynomial.aeval q) hN
  simpa only [map_mul, aeval_polyQMultinom, aeval_polyQBinom] using hA

/-- Denominator-cleared $q$-Pochhammer identity for Gaussian $q$-multinomial coefficients in any
commutative ring `R`: $\binom{\sum l}{l}_q \prod_{a \in l} (q; q)_a = (q; q)_{\sum l}$. -/
theorem qMultinom_mul_prod_qPochhammer {R : Type*} [CommRing R] (q : R) (l : List ℕ) :
    qMultinom q l * (l.map (TauCeti.qPochhammer q q)).prod = TauCeti.qPochhammer q q l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    calc
      qMultinom q (a :: l) * ((a :: l).map (TauCeti.qPochhammer q q)).prod
          = qBinom q (a + l.sum) a *
              (TauCeti.qPochhammer q q a *
                (qMultinom q l * (l.map (TauCeti.qPochhammer q q)).prod)) := by
            simp only [qMultinom_cons, List.map_cons, List.prod_cons]
            ring
      _ = qBinom q (a + l.sum) a *
            (TauCeti.qPochhammer q q a * TauCeti.qPochhammer q q l.sum) := by rw [ih]
      _ = TauCeti.qPochhammer q q (a + l.sum) := by
            simpa only [Nat.add_sub_cancel_left] using
              QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q (Nat.le_add_right a l.sum)
      _ = TauCeti.qPochhammer q q (a :: l).sum := by simp

/-- Quotient formula for `QAnalogue.qMultinom` in a field `K` when each $(q; q)_a$ ($a \in l$) is
nonzero. -/
theorem qMultinom_eq_qPochhammer_div {K : Type*} [Field K] {q : K} {l : List ℕ}
    (hl : ∀ a ∈ l, TauCeti.qPochhammer q q a ≠ 0) :
    qMultinom q l = TauCeti.qPochhammer q q l.sum / (l.map (TauCeti.qPochhammer q q)).prod := by
  have hprod : (l.map (TauCeti.qPochhammer q q)).prod ≠ 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (hl a List.mem_cons_self)
        (ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb))
  exact eq_div_of_mul_eq hprod (qMultinom_mul_prod_qPochhammer q l)

/-- Tuple-indexed denominator-cleared $q$-Pochhammer identity for `QAnalogue.qMultinom` in a
commutative ring `R`. -/
theorem qMultinom_ofFn_mul_prod_qPochhammer {R : Type*} [CommRing R] (q : R) {r : ℕ}
    (ν : Fin r → ℕ) :
    qMultinom q (List.ofFn ν) * (∏ i : Fin r, TauCeti.qPochhammer q q (ν i)) =
      TauCeti.qPochhammer q q (∑ i : Fin r, ν i) := by
  have h := qMultinom_mul_prod_qPochhammer q (List.ofFn ν)
  rwa [List.map_ofFn, List.prod_ofFn, List.sum_ofFn] at h

/-- Tuple-indexed quotient formula for `QAnalogue.qMultinom` in a field `K` when each
$(q; q)_{\nu_i}$ is nonzero. -/
theorem qMultinom_ofFn_eq_qPochhammer_div {K : Type*} [Field K] {q : K} {r : ℕ}
    (ν : Fin r → ℕ) (hν : ∀ i : Fin r, TauCeti.qPochhammer q q (ν i) ≠ 0) :
    qMultinom q (List.ofFn ν) =
      TauCeti.qPochhammer q q (∑ i : Fin r, ν i) /
        ∏ i : Fin r, TauCeti.qPochhammer q q (ν i) :=
  eq_div_of_mul_eq (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hν i)
    (qMultinom_ofFn_mul_prod_qPochhammer q ν)

/-- Tuple-indexed quotient formula for `QAnalogue.qMultinom` in a normed field `𝕜` with
$\lVert q \rVert < 1$. -/
theorem qMultinom_ofFn_eq_qPochhammer_div_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {r : ℕ} (ν : Fin r → ℕ) :
    qMultinom q (List.ofFn ν) =
      TauCeti.qPochhammer q q (∑ i : Fin r, ν i) /
        ∏ i : Fin r, TauCeti.qPochhammer q q (ν i) :=
  qMultinom_ofFn_eq_qPochhammer_div ν fun i ↦
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (ν i)

end QTrinomialAndMultinomial

/-! ### Integer-order $q$-Pochhammer symbol -/

section IntQPochhammerField

open TauCeti

variable {K : Type*} [Field K]

/-- The integer-order $q$-Pochhammer symbol $(a; q)_n$ ($n \in \mathbb{Z}$) over a field `K`,
extending `TauCeti.qPochhammer` on $\mathbb{N}$ by
$(a; q)_{-(m + 1)} = \bigl((a (q^{m + 1})^{-1}; q)_{m + 1}\bigr)^{-1}$. -/
def intQPochhammer (a q : K) : ℤ → K
  | Int.ofNat m => TauCeti.qPochhammer a q m
  | Int.negSucc m => (TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1))⁻¹

/-- Explicit structural unfolding of `QAnalogue.intQPochhammer`. -/
theorem intQPochhammer_def (a q : K) (n : ℤ) :
    intQPochhammer a q n =
      match n with
      | Int.ofNat m => TauCeti.qPochhammer a q m
      | Int.negSucc m => (TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1))⁻¹ := by
  cases n <;> rfl

/-- At order $0$, $(a; q)_0 = 1$. -/
@[simp, grind =]
theorem intQPochhammer_zero (a q : K) : intQPochhammer a q 0 = 1 := by
  exact TauCeti.qPochhammer_zero a q

/-- At order $1$, $(a; q)_1 = 1 - a$. -/
@[simp, grind =]
theorem intQPochhammer_one (a q : K) : intQPochhammer a q 1 = 1 - a := by
  exact TauCeti.qPochhammer_one a q

/-- At a nonnegative integer $m \in \mathbb{N}$, `QAnalogue.intQPochhammer` agrees with
`TauCeti.qPochhammer`. -/
@[simp, grind =]
theorem intQPochhammer_natCast (a q : K) (m : ℕ) :
    intQPochhammer a q (m : ℤ) = TauCeti.qPochhammer a q m := by
  rfl

/-- Constructor-level nonnegative specialization of `QAnalogue.intQPochhammer`. -/
theorem intQPochhammer_ofNat (a q : K) (m : ℕ) :
    intQPochhammer a q (Int.ofNat m) = TauCeti.qPochhammer a q m := by
  rfl

/-- At a negative integer $-(m + 1)$, $(a; q)_{-(m + 1)} = ((a (q^{m + 1})^{-1}; q)_{m + 1})^{-1}$.
-/
@[grind =]
theorem intQPochhammer_negSucc (a q : K) (m : ℕ) :
    intQPochhammer a q (Int.negSucc m) =
      (TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1))⁻¹ := by
  rfl

/-- Negated natural-number formula $(a; q)_{-m} = ((a (q^m)^{-1}; q)_m)^{-1}$ for all
$m \in \mathbb{N}$ (including $m = 0$). -/
theorem intQPochhammer_neg_nat (a q : K) (m : ℕ) :
    intQPochhammer a q (-(m : ℤ)) = (TauCeti.qPochhammer (a * (q ^ m)⁻¹) q m)⁻¹ := by
  cases m with
  | zero => simp
  | succ k => rfl

/-- Evaluating `QAnalogue.intQPochhammer` at $a = 0$ gives $(0; q)_n = 1$ for all
$n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem intQPochhammer_zero_left (q : K) (n : ℤ) : intQPochhammer 0 q n = 1 := by
  cases n <;> simp [intQPochhammer_def]

/-- Field homomorphisms preserve `QAnalogue.intQPochhammer`. -/
theorem map_intQPochhammer {L : Type*} [Field L] (f : K →+* L) (a q : K) (n : ℤ) :
    f (intQPochhammer a q n) = intQPochhammer (f a) (f q) n := by
  cases n with
  | ofNat m => exact TauCeti.map_qPochhammer f a q m
  | negSucc m => simp [intQPochhammer_negSucc, TauCeti.map_qPochhammer]

/-- If $1 - a q^r \ne 0$ for all $r \in \mathbb{Z}$, then $(a; q)_n \ne 0$ for all
$n \in \mathbb{Z}$. -/
theorem intQPochhammer_ne_zero {a q : K} (ha : ∀ r : ℤ, 1 - a * q ^ r ≠ 0) (n : ℤ) :
    intQPochhammer a q n ≠ 0 := by
  cases n with
  | ofNat m =>
    rw [intQPochhammer_ofNat, TauCeti.qPochhammer_ne_zero_iff]
    intro k _ hk
    exact ha (k : ℤ) (by rw [zpow_natCast, hk, sub_self])
  | negSucc m =>
    rw [intQPochhammer_negSucc]
    apply inv_ne_zero
    by_cases hq : q = 0
    · subst hq
      simp
    · rw [TauCeti.qPochhammer_ne_zero_iff]
      intro k _ hk
      have hzpow : a * (q ^ (m + 1))⁻¹ * q ^ k = a * q ^ ((k : ℤ) - ((m + 1 : ℕ) : ℤ)) := by
        rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast]
        ring
      exact ha ((k : ℤ) - ((m + 1 : ℕ) : ℤ)) (by rw [← hzpow, hk, sub_self])

/-- Rightward step recurrence $(a; q)_{n + 1} = (a; q)_n (1 - a q^n)$ for all $n \in \mathbb{Z}$
when $q \ne 0$ and $1 - a q^r \ne 0$ for all $r \in \mathbb{Z}$. -/
theorem intQPochhammer_succ {a q : K} (hq : q ≠ 0) (ha : ∀ r : ℤ, 1 - a * q ^ r ≠ 0) (n : ℤ) :
    intQPochhammer a q (n + 1) = intQPochhammer a q n * (1 - a * q ^ n) := by
  cases n with
  | ofNat m =>
    change TauCeti.qPochhammer a q (m + 1) = TauCeti.qPochhammer a q m * (1 - a * q ^ (m : ℤ))
    rw [zpow_natCast, TauCeti.qPochhammer_succ]
  | negSucc m =>
    cases m with
    | zero =>
      change intQPochhammer a q 0 =
        intQPochhammer a q (Int.negSucc 0) * (1 - a * q ^ (-1 : ℤ))
      have hne : 1 - a * q⁻¹ ≠ 0 := by simpa [zpow_neg_one] using ha (-1)
      rw [intQPochhammer_zero, intQPochhammer_negSucc, pow_one, TauCeti.qPochhammer_one,
        zpow_neg_one]
      exact (inv_mul_cancel₀ hne).symm
    | succ k =>
      change intQPochhammer a q (Int.negSucc k) =
        intQPochhammer a q (Int.negSucc (k + 1)) * (1 - a * q ^ (Int.negSucc (k + 1)))
      have hshift : a * (q ^ (k + 2))⁻¹ * q = a * (q ^ (k + 1))⁻¹ := by
        rw [pow_succ, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hq, mul_one]
      have hzpow : q ^ (Int.negSucc (k + 1)) = (q ^ (k + 2))⁻¹ := by
        change q ^ (-((k + 2 : ℕ) : ℤ)) = (q ^ (k + 2))⁻¹
        rw [zpow_neg, zpow_natCast]
      have hne : 1 - a * (q ^ (k + 2))⁻¹ ≠ 0 := by
        simpa [hzpow] using ha (Int.negSucc (k + 1))
      rw [intQPochhammer_negSucc, intQPochhammer_negSucc, hzpow,
        show k + 1 + 1 = k + 2 from rfl,
        TauCeti.qPochhammer_succ_left (a * (q ^ (k + 2))⁻¹) q (k + 1),
        hshift, mul_inv, mul_comm (1 - a * (q ^ (k + 2))⁻¹)⁻¹, mul_assoc, inv_mul_cancel₀ hne,
        mul_one]

/-- Predecessor recurrence $(a; q)_{n - 1} = (a; q)_n / (1 - a q^{n - 1})$ for all
$n \in \mathbb{Z}$ when $q \ne 0$ and $1 - a q^r \ne 0$ for all $r \in \mathbb{Z}$. -/
theorem intQPochhammer_sub_one {a q : K} (hq : q ≠ 0) (ha : ∀ r : ℤ, 1 - a * q ^ r ≠ 0)
    (n : ℤ) :
    intQPochhammer a q (n - 1) = intQPochhammer a q n / (1 - a * q ^ (n - 1)) := by
  have h := intQPochhammer_succ hq ha (n - 1)
  rw [sub_add_cancel] at h
  exact eq_div_of_mul_eq (ha (n - 1)) h.symm

/-- Additive cocycle identity $(a; q)_{m + n} = (a; q)_m (a q^m; q)_n$ for all
$m, n \in \mathbb{Z}$ when $q \ne 0$ and $1 - a q^r \ne 0$ for all $r \in \mathbb{Z}$. -/
theorem intQPochhammer_add {a q : K} (hq : q ≠ 0) (ha : ∀ r : ℤ, 1 - a * q ^ r ≠ 0)
    (m n : ℤ) :
    intQPochhammer a q (m + n) = intQPochhammer a q m * intQPochhammer (a * q ^ m) q n := by
  have ham : ∀ r : ℤ, 1 - a * q ^ m * q ^ r ≠ 0 := fun r ↦ by
    rw [mul_assoc, ← zpow_add₀ hq]
    exact ha (m + r)
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, intQPochhammer_succ hq ha (m + k), ih,
      intQPochhammer_succ hq ham k, mul_assoc, mul_assoc, zpow_add₀ hq]
  | pred k ih =>
    rw [← add_sub_assoc, intQPochhammer_sub_one hq ha (m + -(k : ℤ)), ih,
      intQPochhammer_sub_one hq ham (-(k : ℤ)), mul_div_assoc, mul_assoc a (q ^ m),
      ← zpow_add₀ hq, add_sub_assoc]

/-- Nonnegative specialization $(a; q)_{m + n} = (a; q)_m (a q^m; q)_n$ for $m, n \in \mathbb{N}$
without nonvanishing hypotheses. -/
theorem intQPochhammer_natCast_add (a q : K) (m n : ℕ) :
    intQPochhammer a q ((m : ℤ) + (n : ℤ)) =
      intQPochhammer a q (m : ℤ) * intQPochhammer (a * q ^ m) q (n : ℤ) := by
  rw [← Nat.cast_add, intQPochhammer_natCast, intQPochhammer_natCast, intQPochhammer_natCast,
    TauCeti.qPochhammer_add]

/-- Prefix-suffix split identity $(a; q)_i (a q^i; q)_{L - i} = (a; q)_L$ for $i \in \mathbb{N}$
and $L \in \mathbb{Z}$ when $q \ne 0$ and $1 - a q^r \ne 0$ for all $r \in \mathbb{Z}$. -/
theorem qPochhammer_mul_intQPochhammer_sub {a q : K} (hq : q ≠ 0)
    (ha : ∀ r : ℤ, 1 - a * q ^ r ≠ 0) (i : ℕ) (L : ℤ) :
    TauCeti.qPochhammer a q i * intQPochhammer (a * q ^ i) q (L - (i : ℤ)) =
      intQPochhammer a q L := by
  have h := (intQPochhammer_add hq ha (i : ℤ) (L - (i : ℤ))).symm
  rwa [add_sub_cancel, intQPochhammer_natCast, zpow_natCast] at h

/-- Rising-$q^n$ shift identity for all $b \in \mathbb{Z}$ and $i, j \in \mathbb{N}$ ($q \ne 0$):
$(q^{b - j - i + 1}; q)_{i + j} = (q^{b - j - i + 1}; q)_i (q^{b - j + 1}; q)_j$. -/
theorem qPochhammer_zpow_add {q : K} (hq : q ≠ 0) (b : ℤ) (i j : ℕ) :
    TauCeti.qPochhammer (q ^ (b - (j : ℤ) - (i : ℤ) + 1)) q (i + j) =
      TauCeti.qPochhammer (q ^ (b - (j : ℤ) - (i : ℤ) + 1)) q i *
        TauCeti.qPochhammer (q ^ (b - (j : ℤ) + 1)) q j := by
  have hexp : b - (j : ℤ) - (i : ℤ) + 1 + (i : ℤ) = b - (j : ℤ) + 1 := by omega
  rw [TauCeti.qPochhammer_add, ← zpow_natCast q i, ← zpow_add₀ hq, hexp]

/-- Negated rising-$q^n$ shift identity for all $b \in \mathbb{Z}$ and $i, j \in \mathbb{N}$
($q \ne 0$):
$(-q^{b - j - i + 1}; q)_{i + j} = (-q^{b - j - i + 1}; q)_i (-q^{b - j + 1}; q)_j$. -/
theorem qPochhammer_neg_zpow_add {q : K} (hq : q ≠ 0) (b : ℤ) (i j : ℕ) :
    TauCeti.qPochhammer (-q ^ (b - (j : ℤ) - (i : ℤ) + 1)) q (i + j) =
      TauCeti.qPochhammer (-q ^ (b - (j : ℤ) - (i : ℤ) + 1)) q i *
        TauCeti.qPochhammer (-q ^ (b - (j : ℤ) + 1)) q j := by
  have hexp : b - (j : ℤ) - (i : ℤ) + 1 + (i : ℤ) = b - (j : ℤ) + 1 := by omega
  rw [TauCeti.qPochhammer_add, neg_mul, ← zpow_natCast q i, ← zpow_add₀ hq, hexp]

end IntQPochhammerField

section IntQPochhammerNormedField

open TauCeti

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Infinite-product quotient formula $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$ over a
complete normed field `𝕜` when $q \ne 0$, $\lVert q \rVert < 1$, and $(a q^n; q)_\infty \ne 0$. -/
theorem intQPochhammer_eq_qPochhammerInf_div {a q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {n : ℤ}
    (hn : qPochhammerInf (a * q ^ n) q ≠ 0) :
    intQPochhammer a q n = qPochhammerInf a q / qPochhammerInf (a * q ^ n) q := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hn ⊢
    rw [intQPochhammer_natCast, qPochhammerInf_eq_qPochhammer_mul hq a m,
      mul_div_cancel_right₀ _ hn]
  | negSucc m =>
    rw [intQPochhammer_negSucc]
    have hzpow : a * q ^ (Int.negSucc m) = a * (q ^ (m + 1))⁻¹ := by
      change a * q ^ (-((m + 1 : ℕ) : ℤ)) = a * (q ^ (m + 1))⁻¹
      rw [zpow_neg, zpow_natCast]
    set b : 𝕜 := a * (q ^ (m + 1))⁻¹
    rw [hzpow] at hn ⊢
    have hbmul : b * q ^ (m + 1) = a := by
      dsimp only [b]
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (m + 1) hq0), mul_one]
    have hfac : qPochhammerInf b q = TauCeti.qPochhammer b q (m + 1) * qPochhammerInf a q := by
      simpa only [hbmul] using qPochhammerInf_eq_qPochhammer_mul hq b (m + 1)
    have hbfin : TauCeti.qPochhammer b q (m + 1) ≠ 0 := left_ne_zero_of_mul (hfac ▸ hn)
    have hainf : qPochhammerInf a q ≠ 0 := right_ne_zero_of_mul (hfac ▸ hn)
    rw [hfac]
    field_simp [hbfin, hainf]

/-- Infinite-product quotient formula $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$ over a
complete normed field `𝕜` when $q \ne 0$, $\lVert q \rVert < 1$, and $\lVert a q^n \rVert < 1$. -/
theorem intQPochhammer_eq_qPochhammerInf_div_of_norm_lt_one {a q : 𝕜} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) {n : ℤ} (han : ‖a * q ^ n‖ < 1) :
    intQPochhammer a q n = qPochhammerInf a q / qPochhammerInf (a * q ^ n) q :=
  intQPochhammer_eq_qPochhammerInf_div hq0 hq (qPochhammerInf_ne_zero_of_norm_lt_one hq han)

/-- Along integer shifts $L \in \mathbb{Z}$ tending to $+\infty$, $(a; q)_{L - m} \to
(a; q)_\infty$ for $\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem tendsto_intQPochhammer_sub_atTop {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (m : ℤ) :
    Filter.Tendsto (fun L : ℤ ↦ intQPochhammer a q (L - m))
      Filter.atTop (nhds (qPochhammerInf a q)) := by
  have htoNat : Filter.Tendsto (fun L : ℤ ↦ (L - m).toNat) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    refine ⟨m + (N : ℤ), fun L hL ↦ ?_⟩
    omega
  refine ((tendsto_qPochhammer hq a).comp htoNat).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop m] with L hL
  have hcast : (((L - m).toNat : ℕ) : ℤ) = L - m := Int.toNat_of_nonneg (sub_nonneg.mpr hL)
  rw [Function.comp_apply, ← intQPochhammer_natCast, hcast]

/-- Natural-indexed asymptotic limit $(a; q)_{L - m} \to (a; q)_\infty$ as $L \in \mathbb{N}$
tends to $\infty$ for $\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem tendsto_intQPochhammer_natCast_sub_atTop {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (m : ℤ) :
    Filter.Tendsto (fun L : ℕ ↦ intQPochhammer a q ((L : ℤ) - m))
      Filter.atTop (nhds (qPochhammerInf a q)) :=
  (tendsto_intQPochhammer_sub_atTop hq a m).comp tendsto_natCast_atTop_atTop

end IntQPochhammerNormedField

/-! ### Formichella--Straub Gaussian $q$-binomial coefficients with integer upper arguments -/

section IntQBinomField

variable {K : Type*} [Field K]

/-- The Formichella--Straub Gaussian $q$-binomial coefficient $\binom{n}{k}_q$ for
$n \in \mathbb{Z}$ and $k \in \mathbb{N}$ over a field `K`, extending `QAnalogue.qBinom` on
$\mathbb{N}$ by
$\binom{-(m + 1)}{k}_q = (-1)^k \bigl(q^{(m + 1) k + k(k - 1)/2}\bigr)^{-1} \binom{m + k}{k}_q$. -/
def signedQBinom (q : K) : ℤ → ℕ → K
  | Int.ofNat m, k => qBinom q m k
  | Int.negSucc m, k =>
      (-1 : K) ^ k * (q ^ ((m + 1) * k + k * (k - 1) / 2))⁻¹ * qBinom q (m + k) k

/-- Explicit structural unfolding of `QAnalogue.signedQBinom`. -/
theorem signedQBinom_def (q : K) (n : ℤ) (k : ℕ) :
    signedQBinom q n k =
      match n with
      | Int.ofNat m => qBinom q m k
      | Int.negSucc m =>
          (-1 : K) ^ k * (q ^ ((m + 1) * k + k * (k - 1) / 2))⁻¹ * qBinom q (m + k) k := by
  cases n <;> rfl

/-- Right-zero boundary value $\binom{n}{0}_q = 1$ for all $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem signedQBinom_zero_right (q : K) (n : ℤ) : signedQBinom q n 0 = 1 := by
  cases n <;> simp [signedQBinom_def]

/-- At a nonnegative upper argument $m \in \mathbb{N}$, `QAnalogue.signedQBinom` agrees with
`QAnalogue.qBinom`. -/
@[simp, grind =]
theorem signedQBinom_natCast (q : K) (m k : ℕ) : signedQBinom q (m : ℤ) k = qBinom q m k := by
  rfl

/-- Constructor-level nonnegative specialization of `QAnalogue.signedQBinom`. -/
theorem signedQBinom_ofNat (q : K) (m k : ℕ) : signedQBinom q (Int.ofNat m) k = qBinom q m k := by
  rfl

/-- Negative-upper-argument unfolding of `QAnalogue.signedQBinom` at `Int.negSucc m`. -/
@[grind =]
theorem signedQBinom_negSucc (q : K) (m k : ℕ) :
    signedQBinom q (Int.negSucc m) k =
      (-1 : K) ^ k * (q ^ ((m + 1) * k + k * (k - 1) / 2))⁻¹ * qBinom q (m + k) k := by
  rfl

/-- Left-zero boundary value $\binom{0}{k + 1}_q = 0$ for `QAnalogue.signedQBinom`. -/
@[simp, grind =]
theorem signedQBinom_zero_left_succ (q : K) (k : ℕ) : signedQBinom q 0 (k + 1) = 0 := by
  rfl

/-- Closed form at $n = -1$: $\binom{-1}{k}_q = (-1)^k (q^{k(k + 1)/2})^{-1}$ for all
$k \in \mathbb{N}$. -/
theorem signedQBinom_neg_one (q : K) (k : ℕ) :
    signedQBinom q (-1) k = (-1 : K) ^ k * (q ^ (k * (k + 1) / 2))⁻¹ := by
  change signedQBinom q (Int.negSucc 0) k = (-1 : K) ^ k * (q ^ (k * (k + 1) / 2))⁻¹
  rw [signedQBinom_negSucc, zero_add, zero_add, one_mul, qBinom_self, mul_one, add_comm k,
    tri_pred_add_self]

/-- Evaluation at $k = 1$ for all $n \in \mathbb{Z}$ (covering $n = 0$, $n > 0$, and $n < 0$). -/
@[simp, grind =]
theorem signedQBinom_one_right (q : K) (n : ℤ) :
    signedQBinom q n 1 =
      if 0 ≤ n then qInt q n.toNat else -(q ^ n.natAbs)⁻¹ * qInt q n.natAbs := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    have hnot : ¬ (0 : ℤ) ≤ Int.negSucc m := by omega
    simp [signedQBinom_negSucc, hnot]

/-- Identification $\binom{n}{1}_q = [n]_q$ with `QAnalogue.signedQInt` whenever $q \ne 0$. -/
theorem signedQBinom_one_right_eq_signedQInt {q : K} (hq : q ≠ 0) (n : ℤ) :
    signedQBinom q n 1 = signedQInt (Units.mk0 q hq) n := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    rw [signedQBinom_negSucc, signedQInt_negSucc]
    simp [inv_pow]

/-- Closed rational form $\binom{n}{1}_q = (1 - q^n) / (1 - q)$ for all $n \in \mathbb{Z}$ when
$q \ne 0$ and $q \ne 1$. -/
theorem signedQBinom_one_right_eq_div {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℤ) :
    signedQBinom q n 1 = (1 - q ^ n) / (1 - q) := by
  rw [signedQBinom_one_right_eq_signedQInt hq0]
  refine eq_div_of_mul_eq (sub_ne_zero.mpr hq1.symm) ?_
  have h := one_sub_mul_signedQInt (Units.mk0 q hq0) n
  simpa [mul_comm] using h

/-- Classical limit specialization at $q = 1$ for all $n \in \mathbb{Z}$ and $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem signedQBinom_one_left (n : ℤ) (k : ℕ) :
    signedQBinom (1 : K) n k =
      if 0 ≤ n then (Nat.choose n.toNat k : K)
      else (-1 : K) ^ k * (Nat.choose (n.natAbs - 1 + k) k : K) := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    have hnot : ¬ (0 : ℤ) ≤ Int.negSucc m := by omega
    simp [signedQBinom_negSucc, hnot]

/-- Field homomorphisms preserve `QAnalogue.signedQBinom`. -/
theorem map_signedQBinom {L : Type*} [Field L] (f : K →+* L) (q : K) (n : ℤ) (k : ℕ) :
    f (signedQBinom q n k) = signedQBinom (f q) n k := by
  cases n with
  | ofNat m => exact map_qBinom f q m k
  | negSucc m => simp [signedQBinom_negSucc, map_qBinom]

/-- Primary $q$-Pascal recurrence $\binom{n + 1}{k + 1}_q = q^{k + 1} \binom{n}{k + 1}_q +
\binom{n}{k}_q$ for all $n \in \mathbb{Z}$ and $k \in \mathbb{N}$ when $q \ne 0$. -/
theorem signedQBinom_succ_succ {q : K} (hq : q ≠ 0) (n : ℤ) (k : ℕ) :
    signedQBinom q (n + 1) (k + 1) =
      q ^ (k + 1) * signedQBinom q n (k + 1) + signedQBinom q n k := by
  cases n with
  | ofNat m =>
    exact qBinom_succ_succ q m k
  | negSucc m =>
    cases m with
    | zero =>
      change signedQBinom q 0 (k + 1) =
        q ^ (k + 1) * signedQBinom q (-1) (k + 1) + signedQBinom q (-1) k
      have hexp : (k + 1) * (k + 2) / 2 = (k + 1) + k * (k + 1) / 2 := by
        have h := tri_pred_add_self (k + 1)
        rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k, add_comm] at h
        exact h.symm
      rw [signedQBinom_zero_left_succ, signedQBinom_neg_one, signedQBinom_neg_one,
        show k + 1 + 1 = k + 2 from rfl, hexp, pow_add q (k + 1) (k * (k + 1) / 2), mul_inv,
        pow_succ (-1 : K) k]
      have hinv : q ^ (k + 1) * (q ^ (k + 1))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero (k + 1) hq)
      linear_combination ((-1 : K) ^ k * (q ^ (k * (k + 1) / 2))⁻¹) * hinv
    | succ m =>
      change signedQBinom q (Int.negSucc m) (k + 1) =
        q ^ (k + 1) * signedQBinom q (Int.negSucc (m + 1)) (k + 1) +
          signedQBinom q (Int.negSucc (m + 1)) k
      set E : ℕ := (m + 1) * (k + 1) + (k + 1) * k / 2
      have hE1 : (m + 2) * (k + 1) + (k + 1) * k / 2 = (k + 1) + E := by
        dsimp only [E]; ring
      have hE2 : E = ((m + 2) * k + k * (k - 1) / 2) + (m + 1) := by
        dsimp only [E]
        have hk : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
          rw [Nat.mul_comm (k + 1) k, ← tri_pred_add_self]
        rw [hk]
        ring
      have hq1 : q ^ (k + 1) * (q ^ ((k + 1) + E))⁻¹ = (q ^ E)⁻¹ := by
        rw [pow_add q (k + 1) E, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero (k + 1) hq), one_mul]
      have hq2 : (q ^ ((m + 2) * k + k * (k - 1) / 2))⁻¹ = q ^ (m + 1) * (q ^ E)⁻¹ := by
        rw [hE2, pow_add q _ (m + 1), mul_inv, mul_comm (q ^ (m + 1)), mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero (m + 1) hq), mul_one]
      have hdual : qBinom q (m + 1 + (k + 1)) (k + 1) =
          qBinom q (m + (k + 1)) (k + 1) + q ^ (m + 1) * qBinom q (m + (k + 1)) k := by
        rw [show m + 1 + (k + 1) = (m + (k + 1)) + 1 by omega, qBinom_succ_succ',
          show m + (k + 1) - k = m + 1 by omega]
      rw [signedQBinom_negSucc, signedQBinom_negSucc, signedQBinom_negSucc]
      simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 from rfl]
      rw [hE1]
      calc
        (-1 : K) ^ (k + 1) * (q ^ E)⁻¹ * qBinom q (m + (k + 1)) (k + 1)
            = (-1 : K) ^ (k + 1) * (q ^ E)⁻¹ *
                (qBinom q (m + (k + 1)) (k + 1) + q ^ (m + 1) * qBinom q (m + (k + 1)) k) +
              (-1 : K) ^ k * (q ^ (m + 1) * (q ^ E)⁻¹) * qBinom q (m + 1 + k) k := by
              rw [pow_succ (-1 : K) k, show m + 1 + k = m + (k + 1) by omega]
              ring
        _ = q ^ (k + 1) * ((-1 : K) ^ (k + 1) * (q ^ ((k + 1) + E))⁻¹ *
              qBinom q (m + 1 + (k + 1)) (k + 1)) +
            (-1 : K) ^ k * (q ^ ((m + 2) * k + k * (k - 1) / 2))⁻¹ *
              qBinom q (m + 1 + k) k := by
              rw [← hdual, ← hq2, ← hq1]
              ring

/-- Dual $q$-Pascal recurrence $\binom{n + 1}{k + 1}_q = \binom{n}{k + 1}_q +
q^{n - k} \binom{n}{k}_q$ for all $n \in \mathbb{Z}$ and $k \in \mathbb{N}$ when $q \ne 0$. -/
theorem signedQBinom_succ_succ' {q : K} (hq : q ≠ 0) (n : ℤ) (k : ℕ) :
    signedQBinom q (n + 1) (k + 1) =
      signedQBinom q n (k + 1) + q ^ (n - (k : ℤ)) * signedQBinom q n k := by
  cases n with
  | ofNat m =>
    change qBinom q (m + 1) (k + 1) =
      qBinom q m (k + 1) + q ^ ((m : ℤ) - (k : ℤ)) * qBinom q m k
    rcases le_or_gt k m with hkm | hmk
    · have hsub : (m : ℤ) - (k : ℤ) = ((m - k : ℕ) : ℤ) := by omega
      rw [hsub, zpow_natCast, qBinom_succ_succ']
    · have h1 : m + 1 < k + 1 := by omega
      have h2 : m < k + 1 := by omega
      rw [qBinom_eq_zero_of_lt q h1, qBinom_eq_zero_of_lt q h2, qBinom_eq_zero_of_lt q hmk,
        mul_zero, add_zero]
  | negSucc m =>
    cases m with
    | zero =>
      change signedQBinom q 0 (k + 1) =
        signedQBinom q (-1) (k + 1) + q ^ ((-1 : ℤ) - (k : ℤ)) * signedQBinom q (-1) k
      have hexp : (k + 1) * (k + 2) / 2 = (k + 1) + k * (k + 1) / 2 := by
        have h := tri_pred_add_self (k + 1)
        rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k, add_comm] at h
        exact h.symm
      have hzpow : q ^ ((-1 : ℤ) - (k : ℤ)) = (q ^ (k + 1))⁻¹ := by
        rw [show (-1 : ℤ) - (k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      rw [signedQBinom_zero_left_succ, signedQBinom_neg_one, signedQBinom_neg_one,
        hzpow, show k + 1 + 1 = k + 2 from rfl, hexp, pow_add q (k + 1), mul_inv,
        pow_succ (-1 : K) k]
      ring
    | succ m =>
      change signedQBinom q (Int.negSucc m) (k + 1) =
        signedQBinom q (Int.negSucc (m + 1)) (k + 1) +
          q ^ (Int.negSucc (m + 1) - (k : ℤ)) * signedQBinom q (Int.negSucc (m + 1)) k
      set E : ℕ := (m + 1) * (k + 1) + (k + 1) * k / 2
      have hE1 : (m + 2) * (k + 1) + (k + 1) * k / 2 = (k + 1) + E := by
        dsimp only [E]; ring
      have hE2 : (m + 2 + k) + ((m + 2) * k + k * (k - 1) / 2) = (k + 1) + E := by
        dsimp only [E]
        have hk : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
          rw [Nat.mul_comm (k + 1) k, ← tri_pred_add_self]
        rw [hk]
        ring
      have hzpow : q ^ (Int.negSucc (m + 1) - (k : ℤ)) = (q ^ (m + 2 + k))⁻¹ := by
        rw [show Int.negSucc (m + 1) - (k : ℤ) = -((m + 2 + k : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast]
      have hpas : qBinom q (m + 1 + (k + 1)) (k + 1) =
          q ^ (k + 1) * qBinom q (m + 1 + k) (k + 1) + qBinom q (m + 1 + k) k := by
        simpa only [show m + 1 + k + 1 = m + 1 + (k + 1) by omega] using
          qBinom_succ_succ q (m + 1 + k) k
      have hprod_inv : (q ^ (m + 2 + k))⁻¹ * (q ^ ((m + 2) * k + k * (k - 1) / 2))⁻¹ =
          (q ^ (k + 1))⁻¹ * (q ^ E)⁻¹ := by
        rw [← mul_inv, ← pow_add, hE2, pow_add q (k + 1) E, mul_inv]
      rw [signedQBinom_negSucc, signedQBinom_negSucc, signedQBinom_negSucc, hzpow]
      simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 from rfl]
      rw [show (q ^ (m + 2 + k))⁻¹ *
            ((-1 : K) ^ k * (q ^ ((m + 2) * k + k * (k - 1) / 2))⁻¹ * qBinom q (m + 1 + k) k) =
            (-1 : K) ^ k * ((q ^ (m + 2 + k))⁻¹ * (q ^ ((m + 2) * k + k * (k - 1) / 2))⁻¹) *
              qBinom q (m + 1 + k) k by ring,
        hprod_inv, hE1, hpas, pow_add q (k + 1) E, mul_inv, pow_succ (-1 : K) k,
        show m + (k + 1) = m + 1 + k by omega]
      have hinv : q ^ (k + 1) * (q ^ (k + 1))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero (k + 1) hq)
      linear_combination
        ((-1 : K) ^ k * -1 * (q ^ E)⁻¹ * qBinom q (m + 1 + k) (k + 1)) * hinv.symm

/-- Unified rising-$q$-Pochhammer identity for Formichella--Straub Gaussian $q$-binomial
coefficients over a field `K`: for $q \ne 0$, all $n \in \mathbb{Z}$, and all $k \in \mathbb{N}$,
$\binom{n}{k}_q (q; q)_k = (q^{n - k + 1}; q)_k$. -/
theorem signedQBinom_mul_qPochhammer {q : K} (hq : q ≠ 0) (n : ℤ) (k : ℕ) :
    signedQBinom q n k * TauCeti.qPochhammer q q k =
      TauCeti.qPochhammer (q ^ (n - (k : ℤ) + 1)) q k := by
  have hrec_lhs : ∀ (m : ℤ) (r : ℕ),
      signedQBinom q (m + 1) (r + 1) * TauCeti.qPochhammer q q (r + 1) =
        q ^ (r + 1) * (signedQBinom q m (r + 1) * TauCeti.qPochhammer q q (r + 1)) +
          (1 - q ^ (r + 1)) * (signedQBinom q m r * TauCeti.qPochhammer q q r) := by
    intro m r
    rw [signedQBinom_succ_succ hq m r, TauCeti.qPochhammer_succ q q r, ← pow_succ' q r]
    ring
  have hrec_rhs : ∀ (m : ℤ) (r : ℕ),
      TauCeti.qPochhammer (q ^ (m + 1 - ((r + 1 : ℕ) : ℤ) + 1)) q (r + 1) =
        q ^ (r + 1) * TauCeti.qPochhammer (q ^ (m - ((r + 1 : ℕ) : ℤ) + 1)) q (r + 1) +
          (1 - q ^ (r + 1)) * TauCeti.qPochhammer (q ^ (m - (r : ℤ) + 1)) q r := by
    intro m r
    have he1 : m + 1 - ((r + 1 : ℕ) : ℤ) + 1 = m - (r : ℤ) + 1 := by omega
    have he2 : m - ((r + 1 : ℕ) : ℤ) + 1 = m - (r : ℤ) := by omega
    have hmul1 : q ^ (m - (r : ℤ) + 1) * q ^ r = q ^ (m + 1) := by
      rw [← zpow_natCast q r, ← zpow_add₀ hq]; congr 1; omega
    have hmul2 : q ^ (m - (r : ℤ)) * q = q ^ (m - (r : ℤ) + 1) := (zpow_add_one₀ hq _).symm
    have hmul3 : q ^ (r + 1) * q ^ (m - (r : ℤ)) = q ^ (m + 1) := by
      rw [← zpow_natCast q (r + 1), ← zpow_add₀ hq]; congr 1; omega
    rw [he1, he2, TauCeti.qPochhammer_succ _ q r, hmul1,
      TauCeti.qPochhammer_succ_left (q ^ (m - (r : ℤ))) q r, hmul2]
    linear_combination -TauCeti.qPochhammer (q ^ (m - (r : ℤ) + 1)) q r * hmul3.symm
  induction n using Int.induction_on generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ r =>
      have hexp : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by omega
      rw [signedQBinom_zero_left_succ, zero_mul, hexp,
        QCalculus.qPochhammer_zpow_neg_eq_zero_of_lt hq (Nat.lt_succ_self r)]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ r => rw [hrec_lhs, hrec_rhs, ih (r + 1), ih r]
  | pred m ih =>
    induction k with
    | zero => simp
    | succ r ihr =>
      have hl := hrec_lhs (-(m : ℤ) - 1) r
      have hr := hrec_rhs (-(m : ℤ) - 1) r
      rw [sub_add_cancel] at hl hr
      rw [ih (r + 1), ihr] at hl
      have heq : q ^ (r + 1) *
          (signedQBinom q (-(m : ℤ) - 1) (r + 1) * TauCeti.qPochhammer q q (r + 1)) =
          q ^ (r + 1) *
            TauCeti.qPochhammer (q ^ (-(m : ℤ) - 1 - ((r + 1 : ℕ) : ℤ) + 1)) q (r + 1) := by
        linear_combination hr - hl
      exact mul_left_cancel₀ (pow_ne_zero (r + 1) hq) heq

/-- Quotient rising-$q$-Pochhammer formula for `QAnalogue.signedQBinom` over a field `K` when
$q \ne 0$ and $(q; q)_k \ne 0$. -/
theorem signedQBinom_eq_qPochhammer_div {q : K} {k : ℕ} (hq : q ≠ 0)
    (hk : TauCeti.qPochhammer q q k ≠ 0) (n : ℤ) :
    signedQBinom q n k = TauCeti.qPochhammer (q ^ (n - (k : ℤ) + 1)) q k /
      TauCeti.qPochhammer q q k :=
  eq_div_of_mul_eq hk (signedQBinom_mul_qPochhammer hq n k)

/-- Extended subset-of-subset ($q$-trinomial) identity for all $n \in \mathbb{Z}$ and
$i, k \in \mathbb{N}$ over any field `K` with $q \ne 0$:
$\binom{n - i}{k}_q \binom{n}{i}_q = \binom{n}{i + k}_q \binom{i + k}{k}_q$. -/
theorem signedQBinom_sub_mul_signedQBinom {q : K} (hq : q ≠ 0) (n : ℤ) (i k : ℕ) :
    signedQBinom q (n - (i : ℤ)) k * signedQBinom q n i =
      signedQBinom q n (i + k) * qBinom q (i + k) k := by
  let A : ℤ → ℕ → ℕ → K := fun m a b ↦ signedQBinom q (m - (a : ℤ)) b * signedQBinom q m a
  let B : ℤ → ℕ → ℕ → K := fun m a b ↦ signedQBinom q m (a + b) * qBinom q (a + b) b
  change A n i k = B n i k
  have hzero_left : ∀ (m : ℤ) (b : ℕ), A m 0 b = B m 0 b := fun m b ↦ by
    simp [A, B]
  have hzero_right : ∀ (m : ℤ) (a : ℕ), A m a 0 = B m a 0 := fun m a ↦ by
    simp [A, B]
  have hrecA : ∀ (m : ℤ) (a b : ℕ),
      A (m + 1) (a + 1) (b + 1) =
        q ^ (a + b + 2) * A m (a + 1) (b + 1) +
          q ^ (a + 1) * A m (a + 1) b + A m a (b + 1) := by
    intro m a b
    dsimp only [A]
    have hsh : m + 1 - ((a + 1 : ℕ) : ℤ) = (m - ((a + 1 : ℕ) : ℤ)) + 1 := by omega
    have hsh2 : m + 1 - ((a + 1 : ℕ) : ℤ) = m - (a : ℤ) := by omega
    rw [signedQBinom_succ_succ hq m a, mul_add]
    conv_lhs =>
      arg 1
      rw [hsh, signedQBinom_succ_succ hq (m - ((a + 1 : ℕ) : ℤ)) b]
    conv_lhs =>
      arg 2
      rw [hsh2]
    rw [show a + b + 2 = (a + 1) + (b + 1) by omega, pow_add q (a + 1) (b + 1)]
    ring
  have hrecB : ∀ (m : ℤ) (a b : ℕ),
      B (m + 1) (a + 1) (b + 1) =
        q ^ (a + b + 2) * B m (a + 1) (b + 1) +
          q ^ (a + 1) * B m (a + 1) b + B m a (b + 1) := by
    intro m a b
    dsimp only [B]
    have hsum : (a + 1) + (b + 1) = (a + b + 1) + 1 := by omega
    have hdual : qBinom q ((a + b + 1) + 1) (b + 1) =
        qBinom q (a + b + 1) (b + 1) + q ^ (a + 1) * qBinom q (a + b + 1) b := by
      simpa only [show a + b + 1 - b = a + 1 by omega] using qBinom_succ_succ' q (a + b + 1) b
    have ha2 : a + b + 1 = (a + 1) + b := by omega
    rw [hsum, signedQBinom_succ_succ hq m (a + b + 1), add_mul]
    conv_rhs => rw [add_assoc]
    congr 1
    · rw [show a + b + 1 + 1 = a + b + 2 by omega]
      ring
    · rw [hdual, mul_add, add_comm]
      congr 1
      rw [ha2]
      ring
  have hmain : ∀ (m : ℤ) (s a b : ℕ), a + b = s → A m a b = B m a b := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      intro _ a b _
      cases a with
      | zero => exact hzero_left 0 b
      | succ a =>
        dsimp only [A, B]
        rw [signedQBinom_zero_left_succ, mul_zero, show a + 1 + b = (a + b) + 1 by omega,
          signedQBinom_zero_left_succ, zero_mul]
    | succ m ih =>
      intro _ a b _
      cases a with
      | zero => exact hzero_left (m + 1) b
      | succ a =>
        cases b with
        | zero => exact hzero_right (m + 1) (a + 1)
        | succ b =>
          rw [hrecA, hrecB, ih _ (a + 1) (b + 1) rfl, ih _ (a + 1) b rfl, ih _ a (b + 1) rfl]
    | pred m ih =>
      intro s
      induction s with
      | zero =>
        intro a b hs
        obtain rfl : a = 0 := by omega
        exact hzero_left (-(m : ℤ) - 1) b
      | succ s ihs =>
        intro a b hs
        cases a with
        | zero => exact hzero_left (-(m : ℤ) - 1) b
        | succ a =>
          cases b with
          | zero => exact hzero_right (-(m : ℤ) - 1) (a + 1)
          | succ b =>
            have hl := hrecA (-(m : ℤ) - 1) a b
            have hr := hrecB (-(m : ℤ) - 1) a b
            rw [sub_add_cancel] at hl hr
            rw [ih _ (a + 1) (b + 1) rfl,
              ihs (a + 1) b (by omega),
              ihs a (b + 1) (by omega)] at hl
            have heq : q ^ (a + b + 2) * A (-(m : ℤ) - 1) (a + 1) (b + 1) =
                q ^ (a + b + 2) * B (-(m : ℤ) - 1) (a + 1) (b + 1) := by
              linear_combination hr - hl
            exact mul_left_cancel₀ (pow_ne_zero (a + b + 2) hq) heq
  exact hmain n (i + k) i k rfl

/-- Symmetry of the extended subset-of-subset product for all $n \in \mathbb{Z}$ and
$i, k \in \mathbb{N}$ over any field `K` with $q \ne 0$:
$\binom{n - i}{k}_q \binom{n}{i}_q = \binom{n - k}{i}_q \binom{n}{k}_q$. -/
theorem signedQBinom_sub_mul_signedQBinom_comm {q : K} (hq : q ≠ 0) (n : ℤ) (i k : ℕ) :
    signedQBinom q (n - (i : ℤ)) k * signedQBinom q n i =
      signedQBinom q (n - (k : ℤ)) i * signedQBinom q n k := by
  rw [signedQBinom_sub_mul_signedQBinom hq n i k, signedQBinom_sub_mul_signedQBinom hq n k i,
    add_comm k i]
  have hsym := qBinom_sub_self q (Nat.le_add_left k i)
  rw [Nat.add_sub_cancel_right] at hsym
  rw [hsym]

end IntQBinomField

/-! ### Asymptotics and Formichella--Straub Cauchy $q$-binomial series over normed fields -/

section IntQBinomNormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Quotient rising-$q$-Pochhammer formula for `QAnalogue.signedQBinom` in a normed field `𝕜` when
$q \ne 0$ and $\lVert q \rVert < 1$. -/
theorem signedQBinom_eq_qPochhammer_div_of_norm_lt_one {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (n : ℤ) (k : ℕ) :
    signedQBinom q n k = TauCeti.qPochhammer (q ^ (n - (k : ℤ) + 1)) q k /
      TauCeti.qPochhammer q q k :=
  signedQBinom_eq_qPochhammer_div hq0 (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k) n

/-- For $\lVert q \rVert < 1$ in any normed field `𝕜` (without requiring `[CompleteSpace 𝕜]`, unlike
`QAnalogue.tendsto_qBinom_atTop`), $\binom{M}{k}_q \to (q; q)_k^{-1}$ as $M \in \mathbb{N}$
tends to $\infty$. -/
theorem tendsto_qBinom_atTop_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun M : ℕ ↦ qBinom q M k) Filter.atTop
      (nhds (TauCeti.qPochhammer q q k)⁻¹) := by
  have hsub : Filter.Tendsto (fun M : ℕ ↦ M - k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + k, fun M hM ↦ by omega⟩
  have hqpow : Filter.Tendsto (fun M : ℕ ↦ q ^ (M - k)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hsub
  have hnum : ∀ r : ℕ,
      Filter.Tendsto (fun M : ℕ ↦ TauCeti.qPochhammer (q * q ^ (M - k)) q r)
        Filter.atTop (nhds 1) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ihr =>
      simp_rw [TauCeti.qPochhammer_succ]
      have hterm : Filter.Tendsto (fun M : ℕ ↦ q * q ^ (M - k) * q ^ r)
          Filter.atTop (nhds 0) := by
        simpa using (hqpow.const_mul q).mul_const (q ^ r)
      simpa using ihr.mul (tendsto_const_nhds.sub hterm)
  have hdiv : Filter.Tendsto
      (fun M : ℕ ↦ TauCeti.qPochhammer (q * q ^ (M - k)) q k / TauCeti.qPochhammer q q k)
      Filter.atTop (nhds (TauCeti.qPochhammer q q k)⁻¹) := by
    simpa only [one_div] using (hnum k).div_const (TauCeti.qPochhammer q q k)
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with M hM
  have hMk : TauCeti.qPochhammer q q (M - k) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (M - k)
  have hsplit : TauCeti.qPochhammer q q M =
      TauCeti.qPochhammer q q (M - k) * TauCeti.qPochhammer (q * q ^ (M - k)) q k := by
    conv_lhs => rw [show M = M - k + k by omega]
    exact TauCeti.qPochhammer_add q q (M - k) k
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hM, hsplit,
    mul_comm (TauCeti.qPochhammer q q k), mul_div_mul_left _ _ hMk]

/-- Along integer shifts $L \in \mathbb{Z}$ tending to $+\infty$,
$\binom{L - m}{k}_q \to (q; q)_k^{-1}$ for $\lVert q \rVert < 1$ in any normed field `𝕜`. -/
theorem tendsto_signedQBinom_sub_atTop {q : 𝕜} (hq : ‖q‖ < 1) (m : ℤ) (k : ℕ) :
    Filter.Tendsto (fun L : ℤ ↦ signedQBinom q (L - m) k)
      Filter.atTop (nhds (TauCeti.qPochhammer q q k)⁻¹) := by
  have htoNat : Filter.Tendsto (fun L : ℤ ↦ (L - m).toNat) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    refine ⟨m + (N : ℤ), fun L hL ↦ ?_⟩
    omega
  refine ((tendsto_qBinom_atTop_of_norm_lt_one hq k).comp htoNat).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop m] with L hL
  have hcast : (((L - m).toNat : ℕ) : ℤ) = L - m := Int.toNat_of_nonneg (sub_nonneg.mpr hL)
  rw [Function.comp_apply, ← signedQBinom_natCast, hcast]

/-- Natural-indexed asymptotic limit $\binom{L - m}{k}_q \to (q; q)_k^{-1}$ as $L \in \mathbb{N}$
tends to $\infty$ for $\lVert q \rVert < 1$ in any normed field `𝕜`. -/
theorem tendsto_signedQBinom_natCast_sub_atTop {q : 𝕜} (hq : ‖q‖ < 1) (m : ℤ) (k : ℕ) :
    Filter.Tendsto (fun L : ℕ ↦ signedQBinom q ((L : ℤ) - m) k)
      Filter.atTop (nhds (TauCeti.qPochhammer q q k)⁻¹) :=
  (tendsto_signedQBinom_sub_atTop hq m k).comp tendsto_natCast_atTop_atTop

private lemma signedQBinom_negSucc_cauchy_term_eq (c : 𝕜) {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (m k : ℕ) :
    c ^ k * q ^ (k * (k + 1) / 2) * signedQBinom q (Int.negSucc m) k =
      TauCeti.qPochhammer (q ^ (m + 1)) q k / TauCeti.qPochhammer q q k *
        (-c * (q ^ m)⁻¹) ^ k := by
  have hexp : (m + 1) * k + k * (k - 1) / 2 = m * k + k * (k + 1) / 2 := by
    rw [add_mul, one_mul, add_assoc, add_comm k (k * (k - 1) / 2), tri_pred_add_self]
  have hqcancel : q ^ (k * (k + 1) / 2) * (q ^ ((m + 1) * k + k * (k - 1) / 2))⁻¹ =
      ((q ^ m)⁻¹) ^ k := by
    rw [hexp, pow_add q (m * k), mul_inv, mul_comm (q ^ (m * k))⁻¹, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hq0), one_mul, pow_mul, inv_pow]
  have hbin : qBinom q (m + k) k =
      TauCeti.qPochhammer (q ^ (m + 1)) q k / TauCeti.qPochhammer q q k := by
    have hqm : TauCeti.qPochhammer q q m ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_left k m),
      Nat.add_sub_cancel_right, TauCeti.qPochhammer_add q q m k, ← pow_succ' q m,
      mul_comm (TauCeti.qPochhammer q q k), mul_div_mul_left _ _ hqm]
  rw [signedQBinom_negSucc, hbin]
  calc
    c ^ k * q ^ (k * (k + 1) / 2) *
        ((-1 : 𝕜) ^ k * (q ^ ((m + 1) * k + k * (k - 1) / 2))⁻¹ *
          (TauCeti.qPochhammer (q ^ (m + 1)) q k / TauCeti.qPochhammer q q k))
        = (TauCeti.qPochhammer (q ^ (m + 1)) q k / TauCeti.qPochhammer q q k) *
            (c ^ k * (-1 : 𝕜) ^ k *
              (q ^ (k * (k + 1) / 2) * (q ^ ((m + 1) * k + k * (k - 1) / 2))⁻¹)) := by ring
    _ = TauCeti.qPochhammer (q ^ (m + 1)) q k / TauCeti.qPochhammer q q k *
          (-c * (q ^ m)⁻¹) ^ k := by
          rw [hqcancel, ← mul_pow, ← mul_pow]
          congr 2
          ring

end IntQBinomNormedField

section CauchySeriesCompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute summability of the Formichella--Straub Cauchy $q$-binomial series over a complete
normed field `𝕜` when $q \ne 0$, $\lVert q \rVert < 1$, and $n < 0 \implies
\lVert c q^{n + 1} \rVert < 1$. -/
theorem summable_norm_signedQBinom_cauchy {q c : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {n : ℤ}
    (hc : n < 0 → ‖c * q ^ (n + 1)‖ < 1) :
    Summable fun k : ℕ ↦ ‖c ^ k * q ^ (k * (k + 1) / 2) * signedQBinom q n k‖ := by
  cases n with
  | ofNat m =>
    refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun k hk ↦ ?_
    have hmk : m < k := by rw [Finset.mem_range] at hk; omega
    simp [qBinom_eq_zero_of_lt q hmk]
  | negSucc m =>
    have hz : ‖-c * (q ^ m)⁻¹‖ < 1 := by
      have hc' := hc (Int.negSucc_lt_zero m)
      have hsh : Int.negSucc m + 1 = -(m : ℤ) := by omega
      rw [hsh, zpow_neg, zpow_natCast] at hc'
      rwa [neg_mul, norm_neg]
    exact (QCalculus.summable_norm_qBinomial_term (q ^ (m + 1)) hq hz).congr fun k ↦
      congrArg norm (signedQBinom_negSucc_cauchy_term_eq c hq0 hq m k).symm

/-- Summability of the Formichella--Straub Cauchy $q$-binomial series over a complete normed
field `𝕜` when $q \ne 0$, $\lVert q \rVert < 1$, and
$n < 0 \implies \lVert c q^{n + 1} \rVert < 1$. -/
theorem summable_signedQBinom_cauchy {q c : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {n : ℤ}
    (hc : n < 0 → ‖c * q ^ (n + 1)‖ < 1) :
    Summable fun k : ℕ ↦ c ^ k * q ^ (k * (k + 1) / 2) * signedQBinom q n k :=
  (summable_norm_signedQBinom_cauchy hq0 hq hc).of_norm

/-- Formichella--Straub Cauchy $q$-binomial theorem (`HasSum` form) over any complete normed field
`𝕜`: for $q \ne 0$, $\lVert q \rVert < 1$, and $n \in \mathbb{Z}$, $c \in \mathbb{K}$ satisfying
$n < 0 \implies \lVert c q^{n + 1} \rVert < 1$,
$\sum_{k = 0}^\infty c^k q^{k(k + 1)/2} \binom{n}{k}_q = (-c q; q)_n$. -/
theorem hasSum_signedQBinom_cauchy {q c : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℤ)
    (hc : n < 0 → ‖c * q ^ (n + 1)‖ < 1) :
    HasSum (fun k : ℕ ↦ c ^ k * q ^ (k * (k + 1) / 2) * signedQBinom q n k)
      (intQPochhammer (-c * q) q n) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, intQPochhammer_natCast,
      qPochhammer_neg_mul_self_eq_sum_qBinom c q m]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hmk : m < k := by rw [Finset.mem_range] at hk; omega
    simp [qBinom_eq_zero_of_lt q hmk]
  | negSucc m =>
    have hz : ‖-c * (q ^ m)⁻¹‖ < 1 := by
      have hc' := hc (Int.negSucc_lt_zero m)
      have hsh : Int.negSucc m + 1 = -(m : ℤ) := by omega
      rw [hsh, zpow_neg, zpow_natCast] at hc'
      rwa [neg_mul, norm_neg]
    have hsum := QCalculus.hasSum_qBinomial_pow (m + 1) hq hz
    have hzeq : -c * (q ^ m)⁻¹ = (-c * q) * (q ^ (m + 1))⁻¹ := by
      rw [pow_succ, mul_inv]
      have hqinv : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
      linear_combination (c * (q ^ m)⁻¹) * hqinv
    rw [intQPochhammer_negSucc, ← one_div, ← hzeq]
    exact hsum.congr_fun fun k ↦ signedQBinom_negSucc_cauchy_term_eq c hq0 hq m k

/-- Formichella--Straub Cauchy $q$-binomial theorem (`tsum` form) over any complete normed field
`𝕜`: for $q \ne 0$, $\lVert q \rVert < 1$, and $n < 0 \implies \lVert c q^{n + 1} \rVert < 1$,
$\sum_{k = 0}^\infty c^k q^{k(k + 1)/2} \binom{n}{k}_q = (-c q; q)_n$. -/
theorem tsum_signedQBinom_cauchy {q c : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℤ)
    (hc : n < 0 → ‖c * q ^ (n + 1)‖ < 1) :
    (∑' k : ℕ, c ^ k * q ^ (k * (k + 1) / 2) * signedQBinom q n k) =
      intQPochhammer (-c * q) q n :=
  (hasSum_signedQBinom_cauchy hq0 hq n hc).tsum_eq

/-- Sharpness of the convergence condition $\lVert c q^{n + 1} \rVert < 1$ for negative $n$: when
$q \ne 0$, $\lVert q \rVert < 1$, $n < 0$, and $1 \le \lVert c q^{n + 1} \rVert$, the Cauchy
$q$-binomial series fails to be summable. -/
theorem not_summable_signedQBinom_cauchy_of_one_le_norm {q c : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {n : ℤ} (hn : n < 0) (hc : 1 ≤ ‖c * q ^ (n + 1)‖) :
    ¬ Summable fun k : ℕ ↦ c ^ k * q ^ (k * (k + 1) / 2) * signedQBinom q n k := by
  cases n with
  | ofNat m => exact absurd hn (not_lt_of_ge (Int.natCast_nonneg m))
  | negSucc m =>
    intro hs
    have hsh : Int.negSucc m + 1 = -(m : ℤ) := by omega
    rw [hsh, zpow_neg, zpow_natCast] at hc
    have hz : 1 ≤ ‖-c * (q ^ m)⁻¹‖ := by rwa [neg_mul, norm_neg]
    have hqm1 : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
    have ha : TauCeti.qPochhammerInf (q ^ (m + 1)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqm1
    exact QCalculus.not_summable_qBinomial_of_one_le_norm hq hz ha <|
      hs.congr fun k ↦ signedQBinom_negSucc_cauchy_term_eq c hq0 hq m k

end CauchySeriesCompleteNormedField

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete rational evaluation witness $\binom{-2}{2}_{1/2} = 56$ in $\mathbb{Q}$. -/
theorem signedQBinom_one_half_neg_two_two :
    signedQBinom (1 / 2 : ℚ) (-2) 2 = 56 := by
  change signedQBinom (1 / 2 : ℚ) (Int.negSucc 1) 2 = 56
  rw [signedQBinom_negSucc]
  have hbin : qBinom (1 / 2 : ℚ) 3 2 = qInt (1 / 2 : ℚ) 3 := by
    rw [← qBinom_sub_self (1 / 2 : ℚ) (by decide : 2 ≤ 3)]
    exact qBinom_one_right (1 / 2 : ℚ) 3
  rw [show 1 + 2 = 3 from rfl, hbin]
  norm_num [qInt_succ]

/-- Concrete convergent witness for the Formichella--Straub Cauchy $q$-binomial theorem on
$\mathbb{R}$ at $q = 1 / 2$, $n = -1$, and $c = 1 / 3$:
$\sum_{k = 0}^\infty (1 / 3)^k (1 / 2)^{k(k + 1)/2} \binom{-1}{k}_{1/2} = 3 / 4$. -/
theorem hasSum_signedQBinom_cauchy_witness_neg_one :
    HasSum
      (fun k : ℕ ↦ (1 / 3 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k * (k + 1) / 2) *
        signedQBinom (1 / 2 : ℝ) (-1) k)
      (3 / 4 : ℝ) := by
  have h := hasSum_signedQBinom_cauchy (q := (1 / 2 : ℝ)) (c := (1 / 3 : ℝ))
    (by norm_num) (by norm_num) (-1) (fun _ ↦ by norm_num)
  have hrhs : intQPochhammer (-(1 / 3 : ℝ) * (1 / 2)) (1 / 2) (-1) = 3 / 4 := by
    change intQPochhammer (-(1 / 3 : ℝ) * (1 / 2)) (1 / 2) (Int.negSucc 0) = 3 / 4
    rw [intQPochhammer_negSucc]
    norm_num [TauCeti.qPochhammer_one]
  rwa [hrhs] at h

/-- Concrete convergent witness for the Formichella--Straub Cauchy $q$-binomial theorem on
$\mathbb{R}$ at $q = 1 / 2$, $n = -2$, and $c = 1 / 3$:
$\sum_{k = 0}^\infty (1 / 3)^k (1 / 2)^{k(k + 1)/2} \binom{-2}{k}_{1/2} = 9 / 20$. -/
theorem hasSum_signedQBinom_cauchy_witness_neg_two :
    HasSum
      (fun k : ℕ ↦ (1 / 3 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k * (k + 1) / 2) *
        signedQBinom (1 / 2 : ℝ) (-2) k)
      (9 / 20 : ℝ) := by
  have h := hasSum_signedQBinom_cauchy (q := (1 / 2 : ℝ)) (c := (1 / 3 : ℝ))
    (by norm_num) (by norm_num) (-2) (fun _ ↦ by norm_num)
  have hrhs : intQPochhammer (-(1 / 3 : ℝ) * (1 / 2)) (1 / 2) (-2) = 9 / 20 := by
    change intQPochhammer (-(1 / 3 : ℝ) * (1 / 2)) (1 / 2) (Int.negSucc 1) = 9 / 20
    rw [intQPochhammer_negSucc]
    norm_num [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
  rwa [hrhs] at h

/-- Boundary sharpness witness at $q = 1 / 2$, $n = -1$, and $c = 1$ on $\mathbb{R}$ (where
$\lVert c q^{-1 + 1} \rVert = 1$ violates $\lVert c q^{n + 1} \rVert < 1$): every term has norm $1$
and the series diverges. -/
theorem not_summable_signedQBinom_cauchy_witness_at_one :
    ¬ Summable fun k : ℕ ↦
      (1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k * (k + 1) / 2) * signedQBinom (1 / 2 : ℝ) (-1) k :=
  not_summable_signedQBinom_cauchy_of_one_le_norm (by norm_num) (by norm_num) (by omega)
    (by norm_num)

/-- Shifted-radius sharpness witness at $q = 1 / 2$, $n = -2$, and $c = 1 / 2$ on $\mathbb{R}$:
although $\lVert c \rVert = 1 / 2 < 1$, one has $\lVert c q^{-2 + 1} \rVert = 1$, and the Cauchy
$q$-binomial series diverges. -/
theorem not_summable_signedQBinom_cauchy_witness_neg_two :
    ¬ Summable fun k : ℕ ↦
      (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k * (k + 1) / 2) * signedQBinom (1 / 2 : ℝ) (-2) k :=
  not_summable_signedQBinom_cauchy_of_one_le_norm (by norm_num) (by norm_num) (by omega)
    (by norm_num)

end Witnesses

end QAnalogue
