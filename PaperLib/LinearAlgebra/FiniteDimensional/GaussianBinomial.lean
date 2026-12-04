module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Gaussian Binomial Coefficients

This module defines the Gaussian $q$-binomial coefficients $\binom{n}{k}_q$ (`qBinom`) over an
arbitrary semiring $R$ by the $q$-Pascal recurrence and develops their algebraic and arithmetic
theory: vanishing above the diagonal, boundary and geometric-sum evaluations, the dual $q$-Pascal
recurrence, reflection symmetry, ring-homomorphism functoriality, specializations at $q = 1$ and
$q = 0$, the multiplicative step identity over rings and over $\mathbb{N}$, positivity on
$\mathbb{N}$, and the algebraic subspace-step identity used in counting subspaces over finite
division rings.

## Main declarations

- `qBinom`: the Gaussian $q$-binomial coefficient $\binom{n}{k}_q$ over a semiring $R$.
- `qBinom_def`, `qBinom_zero_right`, `qBinom_zero_left_succ`, `qBinom_succ_succ`: defining cases
  and primary $q$-Pascal recurrence.
- `qBinom_eq_zero_of_lt`, `qBinom_self`, `qBinom_one_right`, `commute_qBinom`,
  `commute_pow_qBinom`: above-diagonal vanishing, diagonal evaluation, geometric-sum formula for
  $k = 1$, and multiplicative commutation with $q$ and $q^m$.
- `qBinom_succ_succ_dual`, `qBinom_symm`: dual $q$-Pascal recurrence and reflection symmetry.
- `RingHom.map_qBinom`, `qBinom_one_eq_choose`, `qBinom_zero_eq_ite`: functoriality under ring
  homomorphisms and specializations at $q = 1$ and $q = 0$.
- `qBinom_mul_pow_sub_one_ring`: multiplicative step identity over an arbitrary ring.
- `Nat.qBinom_pos`, `qBinom_one_right_mul_sub_one`, `qBinom_succ_self_mul_sub_one`,
  `qBinom_mul_pow_sub_one`, `qBinom_subspace_step_eq`: positivity and multiplicative and subspace
  step identities over $\mathbb{N}$.
- `qBinom_two_three_one`, `qBinom_two_four_two`, `qBinom_neg_two_three_one`: concrete evaluation
  witnesses over $\mathbb{N}$ and $\mathbb{Z}$.
-/

@[expose] public section

section GaussianBinomialSemiring

variable {R : Type*} [Semiring R]

/-- The Gaussian $q$-binomial coefficient $\binom{n}{k}_q$ over a semiring $R$, defined recursively
by $\binom{n}{0}_q = 1$, $\binom{0}{k+1}_q = 0$, and
$\binom{n+1}{k+1}_q = q^{k+1}\binom{n}{k+1}_q + \binom{n}{k}_q$. -/
def qBinom (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k

/-- Explicit pattern-matching characterization of `qBinom` over a semiring $R$. -/
theorem qBinom_def (q : R) (n k : ℕ) :
    qBinom q n k =
      match n, k with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, k + 1 => q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k := by
  cases n <;> cases k <;> rfl

/-- Over any semiring $R$, $\binom{n}{0}_q = 1$ for all $q \in R$ and $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem qBinom_zero_right (q : R) (n : ℕ) : qBinom q n 0 = 1 := by
  cases n <;> rfl

/-- Over any semiring $R$, $\binom{0}{k+1}_q = 0$ for all $q \in R$ and $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem qBinom_zero_left_succ (q : R) (k : ℕ) : qBinom q 0 (k + 1) = 0 := rfl

/-- Primary $q$-Pascal recurrence over any semiring $R$:
$\binom{n+1}{k+1}_q = q^{k+1}\binom{n}{k+1}_q + \binom{n}{k}_q$. -/
theorem qBinom_succ_succ (q : R) (n k : ℕ) :
    qBinom q (n + 1) (k + 1) = q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k := rfl

/-- Over any semiring $R$, $\binom{n}{k}_q = 0$ whenever $n < k$. -/
theorem qBinom_eq_zero_of_lt (q : R) {n k : ℕ} (h : n < k) : qBinom q n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    exact qBinom_zero_left_succ q k
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    have hnk : n < k := Nat.lt_of_succ_lt_succ h
    rw [qBinom_succ_succ, ih (Nat.lt_succ_of_lt hnk), ih hnk, mul_zero, add_zero]

/-- Over any semiring $R$, $\binom{n}{n}_q = 1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem qBinom_self (q : R) (n : ℕ) : qBinom q n n = 1 := by
  induction n with
  | zero => exact qBinom_zero_right q 0
  | succ n ih =>
    rw [qBinom_succ_succ, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero, zero_add, ih]

/-- Over any semiring $R$, $\binom{n}{1}_q = \sum_{i=0}^{n-1} q^i$ for every $n \in \mathbb{N}$. -/
theorem qBinom_one_right (q : R) (n : ℕ) :
    qBinom q n 1 = ∑ i ∈ Finset.range n, q ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qBinom_succ_succ, qBinom_zero_right, ih, pow_one, Finset.mul_sum, Finset.sum_range_succ',
      pow_zero]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ (pow_succ' _ _).symm

/-- Over any semiring $R$, for every $q \in R$ and $n, k \in \mathbb{N}$, the Gaussian
$q$-binomial coefficient satisfies the dual $q$-Pascal recurrence
$\binom{n+1}{k+1}_q = q^{n-k} \binom{n}{k}_q + \binom{n}{k+1}_q$. -/
theorem qBinom_succ_succ_dual (q : R) (n k : ℕ) :
    qBinom q (n + 1) (k + 1) = q ^ (n - k) * qBinom q n k + qBinom q n (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [qBinom_succ_succ]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.sub_zero, qBinom_zero_right, mul_one, qBinom_one_right, qBinom_one_right,
        Finset.sum_range_succ, add_comm]
    | succ k =>
      rw [Nat.succ_sub_succ_eq_sub]
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · rw [qBinom_eq_zero_of_lt q (by omega : n + 2 < k + 2),
          qBinom_eq_zero_of_lt q (Nat.succ_lt_succ hlt),
          qBinom_eq_zero_of_lt q (by omega : n + 1 < k + 2), mul_zero, add_zero]
      · rw [qBinom_self, Nat.sub_self, pow_zero, one_mul, qBinom_self,
          qBinom_eq_zero_of_lt q (Nat.lt_succ_self (n + 1)), add_zero]
      · have hexp : k + 2 + (n - (k + 1)) = n - k + (k + 1) := by omega
        have hpow :
            q ^ (k + 2) * (q ^ (n - (k + 1)) * qBinom q n (k + 1)) =
              q ^ (n - k) * (q ^ (k + 1) * qBinom q n (k + 1)) := by
          rw [← mul_assoc, ← pow_add, hexp, pow_add, mul_assoc]
        calc qBinom q (n + 2) (k + 2)
            = q ^ (k + 2) * qBinom q (n + 1) (k + 2) + qBinom q (n + 1) (k + 1) :=
              qBinom_succ_succ q (n + 1) (k + 1)
          _ = q ^ (k + 2) * (q ^ (n - (k + 1)) * qBinom q n (k + 1) + qBinom q n (k + 2)) +
                (q ^ (n - k) * qBinom q n k + qBinom q n (k + 1)) := by
              rw [ih (k + 1), ih k]
          _ = (q ^ (n - k) * (q ^ (k + 1) * qBinom q n (k + 1)) +
                q ^ (k + 2) * qBinom q n (k + 2)) +
                (q ^ (n - k) * qBinom q n k + qBinom q n (k + 1)) := by
              rw [mul_add, hpow]
          _ = (q ^ (n - k) * (q ^ (k + 1) * qBinom q n (k + 1)) + q ^ (n - k) * qBinom q n k) +
                (q ^ (k + 2) * qBinom q n (k + 2) + qBinom q n (k + 1)) := by
              ac_rfl
          _ = q ^ (n - k) * qBinom q (n + 1) (k + 1) + qBinom q (n + 1) (k + 2) := by
              rw [← mul_add, ← qBinom_succ_succ, ← qBinom_succ_succ]

/-- Over any semiring $R$, for every $q \in R$ and $k \le n$, the Gaussian $q$-binomial
coefficient satisfies reflection symmetry $\binom{n}{n-k}_q = \binom{n}{k}_q$. -/
theorem qBinom_symm (q : R) {n k : ℕ} (h : k ≤ n) : qBinom q n (n - k) = qBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    rfl
  | succ n ih =>
    cases k with
    | zero => rw [Nat.sub_zero, qBinom_self, qBinom_zero_right]
    | succ k =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with rfl | hkn
      · rw [Nat.sub_self, qBinom_zero_right, qBinom_self]
      · have hsub : n + 1 - (k + 1) = n - (k + 1) + 1 := by omega
        have hsub2 : n - (n - (k + 1)) = k + 1 := by omega
        have hsub3 : n - (k + 1) + 1 = n - k := by omega
        rw [hsub, qBinom_succ_succ_dual q n (n - (k + 1)), hsub2, hsub3,
          ih (Nat.succ_le_of_lt hkn), ih (Nat.le_of_lt hkn), ← qBinom_succ_succ]

/-- Ring homomorphisms commute with Gaussian $q$-binomial coefficients: for any semiring
homomorphism $f : R \to+* S$, $f\bigl(\binom{n}{k}_q\bigr) = \binom{n}{k}_{f(q)}$. -/
theorem RingHom.map_qBinom {S : Type*} [Semiring S] (f : R →+* S) (q : R) (n k : ℕ) :
    f (qBinom q n k) = qBinom (f q) n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ, qBinom_succ_succ, map_add, map_mul, map_pow, ih, ih]

/-- Evaluating the Gaussian $q$-binomial coefficient at $q = 1$ in any semiring $R$ recovers the
cast of the ordinary binomial coefficient $\binom{n}{k}$. -/
@[simp]
theorem qBinom_one_eq_choose (n k : ℕ) : qBinom (1 : R) n k = (n.choose k : R) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ, one_pow, one_mul, ih, ih, Nat.choose_succ_succ', Nat.cast_add, add_comm]

/-- Evaluating the Gaussian $q$-binomial coefficient at $q = 0$ in any semiring $R$ yields $1$ when
$k \le n$ and $0$ otherwise. -/
theorem qBinom_zero_eq_ite (n k : ℕ) : qBinom (0 : R) n k = if k ≤ n then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp [qBinom_succ_succ, zero_pow (Nat.succ_ne_zero k), ih]

/-- Over any semiring $R$, $q$ commutes multiplicatively with $\binom{n}{k}_q$:
$q \binom{n}{k}_q = \binom{n}{k}_q q$. -/
theorem commute_qBinom (q : R) (n k : ℕ) : Commute q (qBinom q n k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact Commute.one_right q
    | succ k => exact Commute.zero_right q
  | succ n ih =>
    cases k with
    | zero => exact Commute.one_right q
    | succ k =>
      rw [qBinom_succ_succ]
      exact (((Commute.refl q).pow_right (k + 1)).mul_right (ih (k + 1))).add_right (ih k)

/-- Over any semiring $R$, every power $q^m$ commutes multiplicatively with $\binom{n}{k}_q$:
$q^m \binom{n}{k}_q = \binom{n}{k}_q q^m$. -/
theorem commute_pow_qBinom (q : R) (m n k : ℕ) : Commute (q ^ m) (qBinom q n k) :=
  (commute_qBinom q n k).pow_left m

end GaussianBinomialSemiring

section GaussianBinomialRing

variable {R : Type*} [Ring R]

/-- Multiplicative step identity over any ring $R$: for all $q \in R$ and $n, k \in \mathbb{N}$
(with truncated natural-number subtraction $n - k$),
$\binom{n}{k+1}_q (q^{k+1} - 1) = \binom{n}{k}_q (q^{n-k} - 1)$. -/
theorem qBinom_mul_pow_sub_one_ring (q : R) (n k : ℕ) :
    qBinom q n (k + 1) * (q ^ (k + 1) - 1) = qBinom q n k * (q ^ (n - k) - 1) := by
  have h1 := qBinom_succ_succ q n k
  have h2 := qBinom_succ_succ_dual q n k
  have hc1 : qBinom q n (k + 1) * q ^ (k + 1) = q ^ (k + 1) * qBinom q n (k + 1) :=
    (commute_pow_qBinom q (k + 1) n (k + 1)).symm
  have hc2 : qBinom q n k * q ^ (n - k) = q ^ (n - k) * qBinom q n k :=
    (commute_pow_qBinom q (n - k) n k).symm
  rw [mul_sub, mul_one, hc1, mul_sub, mul_one, hc2, sub_eq_sub_iff_add_eq_add]
  exact h1.symm.trans h2

end GaussianBinomialRing

section GaussianBinomialNat

/-- For natural numbers $q, n, k \in \mathbb{N}$ with $k \le n$, the Gaussian $q$-binomial
coefficient $\binom{n}{k}_q$ is strictly positive. -/
theorem Nat.qBinom_pos (q : ℕ) {n k : ℕ} (h : k ≤ n) : 0 < qBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ]
      exact Nat.add_pos_right _ (ih (Nat.le_of_succ_le_succ h))

/-- Geometric-sum telescoping identity for natural-number Gaussian $q$-binomial coefficients:
for all $q, n \in \mathbb{N}$, $\binom{n}{1}_q (q - 1) = q^n - 1$. -/
theorem qBinom_one_right_mul_sub_one (q n : ℕ) : qBinom q n 1 * (q - 1) = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
      have hpow : 1 ≤ q ^ n := Nat.one_le_pow n q hq1
      have hle : q ≤ q ^ (n + 1) := by
        rw [pow_succ]
        exact Nat.le_mul_of_pos_left q hpow
      rw [qBinom_succ_succ, qBinom_zero_right, add_mul, one_mul, pow_one, mul_assoc, ih,
        Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
      omega

/-- Subdiagonal telescoping identity for natural-number Gaussian $q$-binomial coefficients:
for all $q, n \in \mathbb{N}$, $\binom{n+1}{n}_q (q - 1) = q^{n+1} - 1$. -/
theorem qBinom_succ_self_mul_sub_one (q n : ℕ) :
    qBinom q (n + 1) n * (q - 1) = q ^ (n + 1) - 1 := by
  have h := qBinom_symm q (Nat.le_succ n)
  rw [(by omega : n + 1 - n = 1)] at h
  rw [← h, qBinom_one_right_mul_sub_one]

/-- Multiplicative step identity for natural-number Gaussian $q$-binomial coefficients: for all
$q, n, k \in \mathbb{N}$, $\binom{n}{k+1}_q (q^{k+1} - 1) = \binom{n}{k}_q (q^{n-k} - 1)$. -/
theorem qBinom_mul_pow_sub_one (q n k : ℕ) :
    qBinom q n (k + 1) * (q ^ (k + 1) - 1) = qBinom q n k * (q ^ (n - k) - 1) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rcases n - k with _ | m <;> simp
  · rcases lt_or_ge n k with hlt | hkn
    · rw [qBinom_eq_zero_of_lt q (Nat.lt_succ_of_lt hlt), qBinom_eq_zero_of_lt q hlt,
        zero_mul, zero_mul]
    · have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      have h1 := qBinom_succ_succ q n k
      have h2 := qBinom_succ_succ_dual q n k
      have hk1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q hq
      have hnk : 1 ≤ q ^ (n - k) := Nat.one_le_pow (n - k) q hq
      apply Nat.add_right_cancel (m := qBinom q n (k + 1) + qBinom q n k)
      calc qBinom q n (k + 1) * (q ^ (k + 1) - 1) + (qBinom q n (k + 1) + qBinom q n k)
          = qBinom q n (k + 1) * (q ^ (k + 1) - 1 + 1) + qBinom q n k := by ring
        _ = q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k := by
              rw [Nat.sub_add_cancel hk1, mul_comm (qBinom q n (k + 1))]
        _ = q ^ (n - k) * qBinom q n k + qBinom q n (k + 1) := h1.symm.trans h2
        _ = qBinom q n k * (q ^ (n - k) - 1 + 1) + qBinom q n (k + 1) := by
              rw [Nat.sub_add_cancel hnk, mul_comm]
        _ = qBinom q n k * (q ^ (n - k) - 1) + (qBinom q n (k + 1) + qBinom q n k) := by ring

/-- Algebraic step identity for counting subspaces with a prescribed intersection: for natural
numbers $q, n, m, h, d \in \mathbb{N}$ satisfying $h \le m$ and $m + d \le n$,
$\binom{n - m}{d + 1}_q q^{(m - h)(d + 1)} \binom{d + 1}{d}_q (q^{h + d + 1} - q^{h + d}) =
\binom{n - m}{d}_q q^{(m - h) d} (q^n - q^{m + d})$. -/
theorem qBinom_subspace_step_eq {q n m h d : ℕ} (hm : h ≤ m) (hmd : m + d ≤ n) :
    qBinom q (n - m) (d + 1) * q ^ ((m - h) * (d + 1)) *
      (qBinom q (d + 1) d * (q ^ (h + d + 1) - q ^ (h + d))) =
      qBinom q (n - m) d * q ^ ((m - h) * d) * (q ^ n - q ^ (m + d)) := by
  have h1 : q ^ (h + d + 1) - q ^ (h + d) = q ^ (h + d) * (q - 1) := by
    rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
  have h2 :
      qBinom q (d + 1) d * (q ^ (h + d + 1) - q ^ (h + d)) =
        q ^ (h + d) * (q ^ (d + 1) - 1) := by
    rw [h1, ← mul_assoc, mul_comm (qBinom q (d + 1) d), mul_assoc, qBinom_succ_self_mul_sub_one]
  have hexp : (m - h) * (d + 1) + (h + d) = (m - h) * d + (m + d) := by
    rw [mul_add, mul_one]
    omega
  calc qBinom q (n - m) (d + 1) * q ^ ((m - h) * (d + 1)) *
        (qBinom q (d + 1) d * (q ^ (h + d + 1) - q ^ (h + d)))
      = (qBinom q (n - m) (d + 1) * (q ^ (d + 1) - 1)) *
          (q ^ ((m - h) * (d + 1)) * q ^ (h + d)) := by
          rw [h2]
          ring
    _ = (qBinom q (n - m) d * (q ^ (n - m - d) - 1)) *
          q ^ ((m - h) * d + (m + d)) := by
          rw [qBinom_mul_pow_sub_one, ← pow_add, hexp]
    _ = qBinom q (n - m) d * q ^ ((m - h) * d) *
          (q ^ (m + d) * (q ^ (n - m - d) - 1)) := by
          rw [pow_add]
          ring
    _ = qBinom q (n - m) d * q ^ ((m - h) * d) * (q ^ n - q ^ (m + d)) := by
          congr 1
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add,
            (by omega : m + d + (n - m - d) = n)]

end GaussianBinomialNat

section GaussianBinomialWitnesses

/-- Concrete evaluation witness over $\mathbb{N}$: $\binom{3}{1}_2 = 7$ (the number of lines in
$\mathbb{F}_2^3$, i.e., points of the Fano plane). -/
theorem qBinom_two_three_one : qBinom (2 : ℕ) 3 1 = 7 := by decide

/-- Concrete evaluation witness over $\mathbb{N}$: $\binom{4}{2}_2 = 35$ (the number of planes in
$\mathbb{F}_2^4$). -/
theorem qBinom_two_four_two : qBinom (2 : ℕ) 4 2 = 35 := by decide

/-- Concrete evaluation witness over $\mathbb{Z}$ at a negative parameter:
$\binom{3}{1}_{-2} = 1 + (-2) + (-2)^2 = 3$. -/
theorem qBinom_neg_two_three_one : qBinom (-2 : ℤ) 3 1 = 3 := by decide

end GaussianBinomialWitnesses
