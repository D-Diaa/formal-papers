module

public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Ring

/-!
# Cauchy's $q$-Binomial Identity, Gauss Inversion, and Scaled $q$-Integer Products

This module develops characteristic-free $q$-binomial product cancellation, Cauchy's finite
$q$-binomial expansion, upper- and lower-index signed $q$-binomial orthogonality, Gauss
($q$-binomial) Möbius inversion on finite initial segments of $\mathbb{N}$, and scaled and signed
$q$-integer product identities over commutative rings and commutative semirings, proved under
standard Lean axioms.

## Main declarations

- `QAnalogue.qBinom_mul_qBinom_inversion`: characteristic-free product cancellation
  $\binom{n}{k}_q \binom{k}{r}_q = \binom{n}{r}_q \binom{n - r}{k - r}_q$ for $r \le k \le n$.
- `QAnalogue.prod_one_sub_mul_pow_eq_sum_qBinom`, `QAnalogue.qPochhammer_eq_sum_qBinom`: Cauchy's
  finite $q$-binomial expansion for $\prod_{i = 0}^{n - 1} (1 - x q^i) = (x; q)_n$.
- `QAnalogue.sum_neg_one_pow_mul_pow_choose_two_mul_qBinom`,
  `QAnalogue.sum_Icc_neg_one_pow_mul_qBinom_mul_qBinom`,
  `QAnalogue.sum_Icc_neg_one_pow_sub_mul_qBinom_mul_qBinom`: signed $q$-binomial orthogonality
  identities.
- `QAnalogue.gauss_qBinom_inversion`, `QAnalogue.gauss_qBinom_inversion_sub`,
  `QAnalogue.gauss_qBinom_inversion_iff`, `QAnalogue.gauss_qBinom_inversion_sub_iff`: Gauss
  ($q$-binomial) inversion in direct, complementary-index, and truncated equivalence forms.
- `QAnalogue.prod_qInt_mul_eq_pow_mul_qFactorial`, `QAnalogue.qBinom_pow_mul_prod_qInt_sub`,
  `QAnalogue.one_add_mul_qInt_neg_of_even`, `QAnalogue.qInt_neg_mul_qInt_eq_qInt_sq_of_odd`,
  `QAnalogue.qInt_neg_one_of_even`, `QAnalogue.qInt_neg_one_of_odd`: scaled $q$-integer products,
  parity identities at $-q$, and specializations at $q = -1$.
-/

public section

open scoped Polynomial

namespace QAnalogue

/-! ### $q$-binomial product cancellation -/

private lemma polyQBinom_mul_polyQBinom_int {n k r : ℕ} (hrk : r ≤ k) (hkn : k ≤ n) :
    polyQBinom ℤ n k * polyQBinom ℤ k r = polyQBinom ℤ n r * polyQBinom ℤ (n - r) (k - r) := by
  have hD : IsRegular (polyQFactorial ℤ r * polyQFactorial ℤ (k - r) * polyQFactorial ℤ (n - k)) :=
    ((isRegular_polyQFactorial ℤ r).mul (isRegular_polyQFactorial ℤ (k - r))).mul
      (isRegular_polyQFactorial ℤ (n - k))
  apply hD.right
  simp only [polyQBinom_def, polyQFactorial_def]
  have h1 :
      (qBinom (Polynomial.X : ℤ[X]) n k * qBinom (Polynomial.X : ℤ[X]) k r) *
        (qFactorial (Polynomial.X : ℤ[X]) r * qFactorial (Polynomial.X : ℤ[X]) (k - r) *
          qFactorial (Polynomial.X : ℤ[X]) (n - k)) =
      qBinom (Polynomial.X : ℤ[X]) n k *
        (qBinom (Polynomial.X : ℤ[X]) k r * qFactorial (Polynomial.X : ℤ[X]) r *
          qFactorial (Polynomial.X : ℤ[X]) (k - r)) *
        qFactorial (Polynomial.X : ℤ[X]) (n - k) := by ring
  rw [h1, qBinom_mul_qFactorial_mul_qFactorial _ hrk, qBinom_mul_qFactorial_mul_qFactorial _ hkn]
  have hsub : n - k = (n - r) - (k - r) := by omega
  have h2 :
      (qBinom (Polynomial.X : ℤ[X]) n r * qBinom (Polynomial.X : ℤ[X]) (n - r) (k - r)) *
        (qFactorial (Polynomial.X : ℤ[X]) r * qFactorial (Polynomial.X : ℤ[X]) (k - r) *
          qFactorial (Polynomial.X : ℤ[X]) (n - k)) =
      qBinom (Polynomial.X : ℤ[X]) n r * qFactorial (Polynomial.X : ℤ[X]) r *
        (qBinom (Polynomial.X : ℤ[X]) (n - r) (k - r) * qFactorial (Polynomial.X : ℤ[X]) (k - r) *
          qFactorial (Polynomial.X : ℤ[X]) ((n - r) - (k - r))) := by
    rw [← hsub]
    ring
  rw [h2, qBinom_mul_qFactorial_mul_qFactorial _ (Nat.sub_le_sub_right hkn r),
    qBinom_mul_qFactorial_mul_qFactorial _ (hrk.trans hkn)]

/-- Characteristic-free $q$-binomial product cancellation
$\binom{n}{k}_q \binom{k}{r}_q = \binom{n}{r}_q \binom{n - r}{k - r}_q$ for $r \le k \le n$ over
any commutative ring. -/
theorem qBinom_mul_qBinom_inversion {R : Type*} [CommRing R] (q : R) {n k r : ℕ}
    (hrk : r ≤ k) (hkn : k ≤ n) :
    qBinom q n k * qBinom q k r = qBinom q n r * qBinom q (n - r) (k - r) := by
  have h := congr_arg (fun p : ℤ[X] ↦ (p.map (Int.castRingHom R)).eval q)
    (polyQBinom_mul_polyQBinom_int hrk hkn)
  simpa only [Polynomial.map_mul, map_polyQBinom, Polynomial.eval_mul, eval_polyQBinom] using h

/-! ### Cauchy's $q$-binomial theorem and signed orthogonality -/

/-- Cauchy's finite $q$-binomial theorem:
$\prod_{i = 0}^{n - 1} (1 - x q^i) = \sum_{k = 0}^{n} (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q x^k$
over any commutative ring. -/
theorem prod_one_sub_mul_pow_eq_sum_qBinom {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 - x * q ^ i)) =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * x ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, mul_sub, mul_one, Finset.sum_mul]
    have hpad :
        (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * x ^ k) =
          ∑ k ∈ Finset.range (n + 2), (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * x ^ k := by
      rw [Finset.sum_range_succ _ (n + 1), qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
      simp
    rw [hpad, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1)]
    simp only [pow_zero, Nat.choose_zero_succ, mul_one, qBinom_zero_right]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    have hexp : k.choose 2 + n = (k + 1).choose 2 + (n - k) := by omega
    rw [qBinom_succ_succ' q n k]
    calc
      (-1 : R) ^ (k + 1) * q ^ ((k + 1).choose 2) * qBinom q n (k + 1) * x ^ (k + 1) -
          (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * x ^ k * (x * q ^ n) =
        (-1 : R) ^ (k + 1) * q ^ ((k + 1).choose 2) * qBinom q n (k + 1) * x ^ (k + 1) +
          (-1 : R) ^ (k + 1) * q ^ (k.choose 2 + n) * qBinom q n k * x ^ (k + 1) := by
        rw [pow_succ (-1 : R) k, pow_add q (k.choose 2) n, pow_succ x k]
        ring
      _ = (-1 : R) ^ (k + 1) * q ^ ((k + 1).choose 2) *
            (qBinom q n (k + 1) + q ^ (n - k) * qBinom q n k) * x ^ (k + 1) := by
        rw [hexp, pow_add q ((k + 1).choose 2) (n - k)]
        ring

/-- Cauchy's finite $q$-binomial expansion phrased in terms of `QAnalogue.qPochhammer`:
$(a; q)_n = \sum_{k = 0}^{n} (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q a^k$. -/
theorem qPochhammer_eq_sum_qBinom {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    qPochhammer a q n =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * a ^ k := by
  rw [qPochhammer_def, prod_one_sub_mul_pow_eq_sum_qBinom]

/-- Signed alternating sum of $q$-binomial coefficients:
$\sum_{k = 0}^{n} (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q$ equals $1$ at $n = 0$ and $0$ for
$n \ge 1$. -/
theorem sum_neg_one_pow_mul_pow_choose_two_mul_qBinom {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k) =
      if n = 0 then 1 else 0 := by
  have h := (prod_one_sub_mul_pow_eq_sum_qBinom q (1 : R) n).symm
  simp only [one_pow, mul_one, one_mul] at h
  rw [h]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (by simp)

/-- Upper-index signed $q$-binomial orthogonality: for $r \le m$,
$\sum_{k = r}^{m} (-1)^{m - k} q^{\binom{m - k}{2}} \binom{m}{k}_q \binom{k}{r}_q$ equals $1$ when
$r = m$ and $0$ when $r < m$. -/
theorem sum_Icc_neg_one_pow_mul_qBinom_mul_qBinom {R : Type*} [CommRing R] (q : R) {m r : ℕ}
    (hrm : r ≤ m) :
    (∑ k ∈ Finset.Icc r m,
        (-1 : R) ^ (m - k) * q ^ ((m - k).choose 2) * qBinom q m k * qBinom q k r) =
      if r = m then 1 else 0 := by
  have hbij :
      (∑ k ∈ Finset.Icc r m,
          (-1 : R) ^ (m - k) * q ^ ((m - k).choose 2) * qBinom q m k * qBinom q k r) =
        ∑ j ∈ Finset.range (m - r + 1),
          (-1 : R) ^ j * q ^ (j.choose 2) * qBinom q (m - r) j * qBinom q m r := by
    symm
    refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      have hjr : r ≤ m - j := by omega
      have hjm : m - j ≤ m := Nat.sub_le m j
      have hmj : m - (m - j) = j := by omega
      have hsub : m - j - r = m - r - j := by omega
      have hprod := qBinom_mul_qBinom_inversion q hjr hjm
      rw [hsub, qBinom_sub_self q (by omega : j ≤ m - r)] at hprod
      calc
        (-1 : R) ^ j * q ^ j.choose 2 * qBinom q (m - r) j * qBinom q m r =
            (-1 : R) ^ (m - (m - j)) * q ^ (m - (m - j)).choose 2 *
              (qBinom q m r * qBinom q (m - r) j) := by
          rw [hmj]
          ring
        _ = (-1 : R) ^ (m - (m - j)) * q ^ (m - (m - j)).choose 2 *
              qBinom q m (m - j) * qBinom q (m - j) r := by
          rw [← hprod]
          ring
  rw [hbij, ← Finset.sum_mul, sum_neg_one_pow_mul_pow_choose_two_mul_qBinom]
  by_cases h : r = m
  · subst h
    simp
  · have hsub : m - r ≠ 0 := by omega
    simp [h, hsub]

/-- Lower-index signed $q$-binomial orthogonality: for $r \le m$,
$\sum_{k = r}^{m} (-1)^{k - r} q^{\binom{k - r}{2}} \binom{m}{k}_q \binom{k}{r}_q$ equals $1$ when
$r = m$ and $0$ when $r < m$. -/
theorem sum_Icc_neg_one_pow_sub_mul_qBinom_mul_qBinom {R : Type*} [CommRing R] (q : R) {m r : ℕ}
    (hrm : r ≤ m) :
    (∑ k ∈ Finset.Icc r m,
        (-1 : R) ^ (k - r) * q ^ ((k - r).choose 2) * qBinom q m k * qBinom q k r) =
      if r = m then 1 else 0 := by
  have hbij :
      (∑ k ∈ Finset.Icc r m,
          (-1 : R) ^ (k - r) * q ^ ((k - r).choose 2) * qBinom q m k * qBinom q k r) =
        ∑ j ∈ Finset.range (m - r + 1),
          (-1 : R) ^ j * q ^ (j.choose 2) * qBinom q (m - r) j * qBinom q m r := by
    symm
    refine Finset.sum_bij (fun j _ ↦ r + j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ heq
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      have hrj : r ≤ r + j := Nat.le_add_right r j
      have hrjm : r + j ≤ m := by omega
      have hprod := qBinom_mul_qBinom_inversion q hrj hrjm
      rw [Nat.add_sub_cancel_left] at hprod
      calc
        (-1 : R) ^ j * q ^ j.choose 2 * qBinom q (m - r) j * qBinom q m r =
            (-1 : R) ^ (r + j - r) * q ^ (r + j - r).choose 2 *
              (qBinom q m r * qBinom q (m - r) j) := by
          rw [Nat.add_sub_cancel_left]
          ring
        _ = (-1 : R) ^ (r + j - r) * q ^ (r + j - r).choose 2 *
              qBinom q m (r + j) * qBinom q (r + j) r := by
          rw [← hprod]
          ring
  rw [hbij, ← Finset.sum_mul, sum_neg_one_pow_mul_pow_choose_two_mul_qBinom]
  by_cases h : r = m
  · subst h
    simp
  · have hsub : m - r ≠ 0 := by omega
    simp [h, hsub]

/-! ### Gauss ($q$-binomial) inversion -/

/-- Gauss ($q$-binomial) inversion: if $g(m) = \sum_{k = 0}^{m} \binom{m}{k}_q f(k)$ for every
$m \le n$, then $f(n) = \sum_{k = 0}^{n} \binom{n}{k}_q (-1)^{n - k} q^{\binom{n - k}{2}} g(k)$. -/
theorem gauss_qBinom_inversion {R : Type*} [CommRing R] (q : R) (f g : ℕ → R) {n : ℕ}
    (hfg : ∀ m ≤ n, g m = ∑ k ∈ Finset.range (m + 1), qBinom q m k * f k) :
    f n = ∑ k ∈ Finset.range (n + 1),
      qBinom q n k * (-1 : R) ^ (n - k) * q ^ ((n - k).choose 2) * g k := by
  symm
  calc
    (∑ k ∈ Finset.range (n + 1),
        qBinom q n k * (-1 : R) ^ (n - k) * q ^ ((n - k).choose 2) * g k) =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - k) * q ^ ((n - k).choose 2) * qBinom q n k * qBinom q k r * f r := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hfg k hkn]
      have hext :
          (∑ r ∈ Finset.range (k + 1), qBinom q k r * f r) =
            ∑ r ∈ Finset.range (n + 1), qBinom q k r * f r := by
        refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hkn 1)) ?_
        intro r _ hrk
        have hlt : k < r := by
          rw [Finset.mem_range] at hrk
          omega
        simp [qBinom_eq_zero_of_lt q hlt]
      rw [hext, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ∑ r ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - k) * q ^ ((n - k).choose 2) * qBinom q n k * qBinom q k r) * f r := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul]
    _ = ∑ r ∈ Finset.range (n + 1), (if r = n then 1 else 0) * f r := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub :
          (∑ k ∈ Finset.Icc r n,
              (-1 : R) ^ (n - k) * q ^ ((n - k).choose 2) * qBinom q n k * qBinom q k r) =
            ∑ k ∈ Finset.range (n + 1),
              (-1 : R) ^ (n - k) * q ^ ((n - k).choose 2) * qBinom q n k * qBinom q k r := by
        refine Finset.sum_subset ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          exact Finset.mem_range.mpr (by omega)
        · intro k hk hkr
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Icc] at hkr
          have hlt : k < r := by omega
          simp [qBinom_eq_zero_of_lt q hlt]
      rw [← hsub, sum_Icc_neg_one_pow_mul_qBinom_mul_qBinom q hrn]
    _ = f n := by simp

private lemma sum_qBinom_inversion_sub_eq {R : Type*} [CommRing R] (q : R) (g : ℕ → R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        qBinom q n k * (-1 : R) ^ (n - k) * q ^ ((n - k).choose 2) * g k) =
      ∑ k ∈ Finset.range (n + 1),
        qBinom q n k * (-1 : R) ^ k * q ^ (k.choose 2) * g (n - k) := by
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [qBinom_sub_self q hkn, Nat.sub_sub_self hkn]

/-- Complementary-index Gauss ($q$-binomial) inversion: if
$g(m) = \sum_{k = 0}^{m} \binom{m}{k}_q f(k)$ for every $m \le n$, then
$f(n) = \sum_{k = 0}^{n} \binom{n}{k}_q (-1)^k q^{\binom{k}{2}} g(n - k)$. -/
theorem gauss_qBinom_inversion_sub {R : Type*} [CommRing R] (q : R) (f g : ℕ → R) {n : ℕ}
    (hfg : ∀ m ≤ n, g m = ∑ k ∈ Finset.range (m + 1), qBinom q m k * f k) :
    f n = ∑ k ∈ Finset.range (n + 1),
      qBinom q n k * (-1 : R) ^ k * q ^ (k.choose 2) * g (n - k) := by
  rw [gauss_qBinom_inversion q f g hfg, sum_qBinom_inversion_sub_eq]

/-- Truncated equivalence form of Gauss ($q$-binomial) inversion on $\{0, \dots, N\}$. -/
theorem gauss_qBinom_inversion_iff {R : Type*} [CommRing R] (q : R) (f g : ℕ → R) (N : ℕ) :
    (∀ m ≤ N, g m = ∑ k ∈ Finset.range (m + 1), qBinom q m k * f k) ↔
      ∀ m ≤ N, f m = ∑ k ∈ Finset.range (m + 1),
        qBinom q m k * (-1 : R) ^ (m - k) * q ^ ((m - k).choose 2) * g k := by
  constructor
  · intro hfg m hm
    exact gauss_qBinom_inversion q f g (fun j hj ↦ hfg j (hj.trans hm))
  · intro hgf m hm
    symm
    calc
      (∑ k ∈ Finset.range (m + 1), qBinom q m k * f k) =
        ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
          (-1 : R) ^ (k - r) * q ^ ((k - r).choose 2) * qBinom q m k * qBinom q k r * g r := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hgf k (hkm.trans hm)]
        have hext :
            (∑ r ∈ Finset.range (k + 1),
                qBinom q k r * (-1 : R) ^ (k - r) * q ^ ((k - r).choose 2) * g r) =
              ∑ r ∈ Finset.range (m + 1),
                qBinom q k r * (-1 : R) ^ (k - r) * q ^ ((k - r).choose 2) * g r := by
          refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hkm 1)) ?_
          intro r _ hrk
          have hlt : k < r := by
            rw [Finset.mem_range] at hrk
            omega
          simp [qBinom_eq_zero_of_lt q hlt]
        rw [hext, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = ∑ r ∈ Finset.range (m + 1),
            (∑ k ∈ Finset.range (m + 1),
              (-1 : R) ^ (k - r) * q ^ ((k - r).choose 2) * qBinom q m k * qBinom q k r) * g r := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_mul]
      _ = ∑ r ∈ Finset.range (m + 1), (if r = m then 1 else 0) * g r := by
        apply Finset.sum_congr rfl
        intro r hr
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsub :
            (∑ k ∈ Finset.Icc r m,
                (-1 : R) ^ (k - r) * q ^ ((k - r).choose 2) * qBinom q m k * qBinom q k r) =
              ∑ k ∈ Finset.range (m + 1),
                (-1 : R) ^ (k - r) * q ^ ((k - r).choose 2) * qBinom q m k * qBinom q k r := by
          refine Finset.sum_subset ?_ ?_
          · intro k hk
            rw [Finset.mem_Icc] at hk
            exact Finset.mem_range.mpr (by omega)
          · intro k hk hkr
            rw [Finset.mem_range] at hk
            rw [Finset.mem_Icc] at hkr
            have hlt : k < r := by omega
            simp [qBinom_eq_zero_of_lt q hlt]
        rw [← hsub, sum_Icc_neg_one_pow_sub_mul_qBinom_mul_qBinom q hrm]
      _ = g m := by simp

/-- Complementary-index truncated equivalence form of Gauss ($q$-binomial) inversion on
$\{0, \dots, N\}$. -/
theorem gauss_qBinom_inversion_sub_iff {R : Type*} [CommRing R] (q : R) (f g : ℕ → R) (N : ℕ) :
    (∀ m ≤ N, g m = ∑ k ∈ Finset.range (m + 1), qBinom q m k * f k) ↔
      ∀ m ≤ N, f m = ∑ k ∈ Finset.range (m + 1),
        qBinom q m k * (-1 : R) ^ k * q ^ (k.choose 2) * g (m - k) := by
  rw [gauss_qBinom_inversion_iff]
  constructor <;> intro h m hm <;> specialize h m hm
  · rwa [sum_qBinom_inversion_sub_eq] at h
  · rwa [← sum_qBinom_inversion_sub_eq] at h

/-! ### Scaled and alternating $q$-integer product identities -/

/-- Scaled $q$-integer factorial factorization:
$\prod_{i = 1}^{n} [c i]_q = [c]_q^n \, [n]_{q^c}!$ over any commutative semiring. -/
theorem prod_qInt_mul_eq_pow_mul_qFactorial {R : Type*} [CommSemiring R] (q : R) (c n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, qInt q (c * i)) = qInt q c ^ n * qFactorial (q ^ c) n := by
  have hmul :
      (∏ i ∈ Finset.Icc 1 n, qInt q (c * i)) =
        ∏ i ∈ Finset.Icc 1 n, (qInt q c * qInt (q ^ c) i) := by
    apply Finset.prod_congr rfl
    intro i _
    exact qInt_mul q c i
  rw [hmul, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    ← qFactorial_eq_prod_Icc]

private lemma isRegular_prod_polyQInt_int {c k : ℕ} (hc : 0 < c) :
    IsRegular (∏ i ∈ Finset.Icc 1 k, qInt (Polynomial.X : ℤ[X]) (c * i)) := by
  refine Finset.prod_induction _ IsRegular (fun _ _ ha hb ↦ ha.mul hb) isRegular_one ?_
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [← polyQInt_def]
  exact isRegular_polyQInt ℤ (Nat.mul_pos hc (by omega))

private lemma qBinom_pow_mul_prod_qInt_sub_poly_int {c n k : ℕ} (hc : 0 < c) (hkn : k ≤ n) :
    qBinom ((Polynomial.X : ℤ[X]) ^ c) n k *
        (∏ i ∈ Finset.Icc 1 (n - k), qInt (Polynomial.X : ℤ[X]) (c * i)) =
      ∏ i ∈ Finset.Icc (k + 1) n, qInt (Polynomial.X : ℤ[X]) (c * i) := by
  apply (isRegular_prod_polyQInt_int (k := k) hc).right
  dsimp only
  have hsplit : Finset.Icc 1 k ∪ Finset.Icc (k + 1) n = Finset.Icc 1 n := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_Icc] at hi1 hi2
    omega
  have hrhs :
      (∏ i ∈ Finset.Icc (k + 1) n, qInt (Polynomial.X : ℤ[X]) (c * i)) *
          (∏ i ∈ Finset.Icc 1 k, qInt (Polynomial.X : ℤ[X]) (c * i)) =
        ∏ i ∈ Finset.Icc 1 n, qInt (Polynomial.X : ℤ[X]) (c * i) := by
    rw [mul_comm, ← Finset.prod_union hdisj, hsplit]
  rw [hrhs, prod_qInt_mul_eq_pow_mul_qFactorial, prod_qInt_mul_eq_pow_mul_qFactorial,
    prod_qInt_mul_eq_pow_mul_qFactorial]
  calc
    qBinom ((Polynomial.X : ℤ[X]) ^ c) n k *
        (qInt (Polynomial.X : ℤ[X]) c ^ (n - k) *
          qFactorial (((Polynomial.X : ℤ[X]) ^ c)) (n - k)) *
        (qInt (Polynomial.X : ℤ[X]) c ^ k * qFactorial (((Polynomial.X : ℤ[X]) ^ c)) k) =
      (qInt (Polynomial.X : ℤ[X]) c ^ k * qInt (Polynomial.X : ℤ[X]) c ^ (n - k)) *
        (qBinom ((Polynomial.X : ℤ[X]) ^ c) n k * qFactorial ((Polynomial.X : ℤ[X]) ^ c) k *
          qFactorial ((Polynomial.X : ℤ[X]) ^ c) (n - k)) := by ring
    _ = qInt (Polynomial.X : ℤ[X]) c ^ n * qFactorial ((Polynomial.X : ℤ[X]) ^ c) n := by
      rw [← pow_add, Nat.add_sub_of_le hkn, qBinom_mul_qFactorial_mul_qFactorial _ hkn]

/-- Scaled $q$-binomial falling-product identity:
$\binom{n}{k}_{q^c} \prod_{i = 1}^{n - k} [c i]_q = \prod_{i = k + 1}^{n} [c i]_q$ for $k \le n$
over any commutative ring. -/
theorem qBinom_pow_mul_prod_qInt_sub {R : Type*} [CommRing R] (q : R) (c : ℕ) {n k : ℕ}
    (hkn : k ≤ n) :
    qBinom (q ^ c) n k * (∏ i ∈ Finset.Icc 1 (n - k), qInt q (c * i)) =
      ∏ i ∈ Finset.Icc (k + 1) n, qInt q (c * i) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · have hl : (∏ i ∈ Finset.Icc 1 (n - k), qInt q (0 * i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (by simp)
      have hr : (∏ i ∈ Finset.Icc (k + 1) n, qInt q (0 * i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (by simp)
      rw [hl, hr, mul_zero]
  · let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) q
    have hX : φ Polynomial.X = q := Polynomial.eval₂_X (Int.castRingHom R) q
    have h := congr_arg φ (qBinom_pow_mul_prod_qInt_sub_poly_int hc hkn)
    simpa only [map_mul, map_pow, map_prod, map_qBinom, map_qInt, hX] using h

/-- Even-index telescoping identity $(1 + q) [m]_{-q} = (1 - q) [m]_q$ over any commutative ring. -/
theorem one_add_mul_qInt_neg_of_even {R : Type*} [CommRing R] (q : R) {m : ℕ} (hm : Even m) :
    (1 + q) * qInt (-q) m = (1 - q) * qInt q m := by
  have h1 : (1 + q) * qInt (-q) m = (1 - (-q)) * qInt (-q) m := by ring
  rw [h1, one_sub_mul_qInt (-q) m, hm.neg_pow, one_sub_mul_qInt q m]

private lemma qInt_neg_mul_qInt_eq_qInt_sq_of_odd_poly_int {c : ℕ} (hc : Odd c) :
    qInt (-(Polynomial.X : ℤ[X])) c * qInt (Polynomial.X : ℤ[X]) c =
      qInt ((Polynomial.X : ℤ[X]) ^ 2) c := by
  have hmonic : ((Polynomial.X : ℤ[X]) ^ 2 - 1).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (by decide : 2 ≠ 0)
  apply hmonic.isRegular.left
  dsimp only
  calc
    ((Polynomial.X : ℤ[X]) ^ 2 - 1) *
        (qInt (-(Polynomial.X : ℤ[X])) c * qInt (Polynomial.X : ℤ[X]) c) =
      -(((1 - -(Polynomial.X : ℤ[X])) * qInt (-(Polynomial.X : ℤ[X])) c) *
        ((1 - (Polynomial.X : ℤ[X])) * qInt (Polynomial.X : ℤ[X]) c)) := by ring
    _ = -((1 - (-(Polynomial.X : ℤ[X])) ^ c) * (1 - (Polynomial.X : ℤ[X]) ^ c)) := by
      rw [one_sub_mul_qInt, one_sub_mul_qInt]
    _ = -(1 - ((Polynomial.X : ℤ[X]) ^ 2) ^ c) := by
      rw [hc.neg_pow]
      ring
    _ = -((1 - (Polynomial.X : ℤ[X]) ^ 2) * qInt ((Polynomial.X : ℤ[X]) ^ 2) c) := by
      rw [one_sub_mul_qInt ((Polynomial.X : ℤ[X]) ^ 2) c]
    _ = ((Polynomial.X : ℤ[X]) ^ 2 - 1) * qInt ((Polynomial.X : ℤ[X]) ^ 2) c := by ring

/-- Odd-index signed quadratic factorization $[c]_{-q} [c]_q = [c]_{q^2}$ over any commutative
ring. -/
theorem qInt_neg_mul_qInt_eq_qInt_sq_of_odd {R : Type*} [CommRing R] (q : R) {c : ℕ}
    (hc : Odd c) :
    qInt (-q) c * qInt q c = qInt (q ^ 2) c := by
  let φ : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hX : φ Polynomial.X = q := Polynomial.eval₂_X (Int.castRingHom R) q
  have h := congr_arg φ (qInt_neg_mul_qInt_eq_qInt_sq_of_odd_poly_int hc)
  simpa only [map_mul, map_neg, map_pow, map_qInt, hX] using h

/-- Specialization $[m]_{-1} = 0$ for even $m$ over any commutative ring. -/
@[simp, grind =]
theorem qInt_neg_one_of_even {R : Type*} [CommRing R] {m : ℕ} (hm : Even m) :
    qInt (-1 : R) m = 0 := by
  obtain ⟨k, rfl⟩ := hm
  have h2k : k + k = 2 * k := by ring
  rw [h2k, qInt_mul, qInt_succ, qInt_one_right]
  simp

/-- Specialization $[m]_{-1} = 1$ for odd $m$ over any commutative ring. -/
@[simp, grind =]
theorem qInt_neg_one_of_odd {R : Type*} [CommRing R] {m : ℕ} (hm : Odd m) :
    qInt (-1 : R) m = 1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [qInt_succ, qInt_neg_one_of_even (even_two_mul k), zero_add, (even_two_mul k).neg_one_pow]

end QAnalogue
