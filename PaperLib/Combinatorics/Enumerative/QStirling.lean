module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Carlitz $q$-Stirling Numbers of the Second Kind

This module develops the unshifted and shifted Carlitz $q$-Stirling numbers of the second kind
$\tilde{S}_q(n, k)$ and $S_q(n, k) = q^{\binom{k}{2}} \tilde{S}_q(n, k)$ over arbitrary semirings
and commutative rings, their universal polynomials in $R[X]$, Carlitz's falling $q$-factorial and
Gaussian $q$-binomial expansions, integer coefficient nonnegativity, and small-value evaluations.

## Main declarations

- `QAnalogue.tildeQStirlingSecond`, `QAnalogue.qStirlingSecond`: unshifted and shifted Carlitz
  $q$-Stirling numbers of the second kind over a semiring.
- `QAnalogue.polyTildeQStirlingSecond`, `QAnalogue.polyQStirlingSecond`: universal polynomials
  $\tilde{S}_X(n, k)$ and $S_X(n, k)$ in $R[X]$.
- `QAnalogue.qStirlingSecond_eq_pow_mul_tildeQStirlingSecond`: shift factorization
  $S_q(n, k) = q^{\binom{k}{2}} \tilde{S}_q(n, k)$.
- `QAnalogue.tildeQStirlingSecond_one_left`, `QAnalogue.qStirlingSecond_one_left`,
  `QAnalogue.tildeQStirlingSecond_zero_left`, `QAnalogue.qStirlingSecond_zero_left`:
  specializations at $q = 1$ and $q = 0$.
- `QAnalogue.pow_eq_sum_tildeQStirlingSecond`, `QAnalogue.qInt_pow_eq_sum_tildeQStirlingSecond`,
  `QAnalogue.qInt_pow_eq_sum_qStirlingSecond`, `QAnalogue.qBinom_eq_sum_tildeQStirlingSecond`,
  `QAnalogue.pow_mul_qBinom_eq_sum_qStirlingSecond`: Carlitz falling $q$-factorial and Gaussian
  $q$-binomial expansions.
- `QAnalogue.coeff_polyTildeQStirlingSecond_nonneg`, `QAnalogue.coeff_polyQStirlingSecond_nonneg`:
  coefficient nonnegativity of the universal integer $q$-Stirling polynomials.
-/

public section

namespace QAnalogue

section QStirlingSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The unshifted Carlitz $q$-Stirling number of the second kind $\tilde{S}_q(n, k)$ over a
semiring `A`, defined by $\tilde{S}_q(0, 0) = 1$, $\tilde{S}_q(0, k + 1) = 0$,
$\tilde{S}_q(n + 1, 0) = 0$, and
$\tilde{S}_q(n + 1, k + 1) = \tilde{S}_q(n, k) + [k + 1]_q \tilde{S}_q(n, k + 1)$. -/
@[expose] def tildeQStirlingSecond (q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => tildeQStirlingSecond q n k + qInt q (k + 1) * tildeQStirlingSecond q n (k + 1)

lemma tildeQStirlingSecond_def (q : A) (n k : ℕ) :
    tildeQStirlingSecond q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        tildeQStirlingSecond q n k + qInt q (k + 1) * tildeQStirlingSecond q n (k + 1) := by
  cases n <;> cases k <;> rfl

lemma tildeQStirlingSecond_zero_zero (q : A) : tildeQStirlingSecond q 0 0 = 1 := rfl

@[simp, grind =] lemma tildeQStirlingSecond_zero_succ (q : A) (k : ℕ) :
    tildeQStirlingSecond q 0 (k + 1) = 0 := rfl

@[simp, grind =] lemma tildeQStirlingSecond_succ_zero (q : A) (n : ℕ) :
    tildeQStirlingSecond q (n + 1) 0 = 0 := rfl

@[grind =] lemma tildeQStirlingSecond_succ_succ (q : A) (n k : ℕ) :
    tildeQStirlingSecond q (n + 1) (k + 1) =
      tildeQStirlingSecond q n k + qInt q (k + 1) * tildeQStirlingSecond q n (k + 1) := rfl

/-- Vanishing of $\tilde{S}_q(n, k)$ above the diagonal ($n < k$) in a semiring `A`. -/
lemma tildeQStirlingSecond_of_lt (q : A) {n k : ℕ} (h : n < k) :
    tildeQStirlingSecond q n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h); rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [tildeQStirlingSecond_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk), mul_zero, add_zero]

/-- Diagonal evaluation $\tilde{S}_q(n, n) = 1$ in a semiring `A`. -/
@[simp, grind =] lemma tildeQStirlingSecond_self (q : A) (n : ℕ) :
    tildeQStirlingSecond q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tildeQStirlingSecond_succ_succ, ih, tildeQStirlingSecond_of_lt q (Nat.lt_succ_self n),
      mul_zero, add_zero]

/-- First-column evaluation $\tilde{S}_q(n, 1) = 1$ for every $n \ge 1$ in a semiring `A`. -/
lemma tildeQStirlingSecond_one_right (q : A) {n : ℕ} (hn : 1 ≤ n) :
    tildeQStirlingSecond q n 1 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [tildeQStirlingSecond_succ_succ, tildeQStirlingSecond_succ_zero, zero_add, qInt_one_right,
      one_mul, ih]

/-- Every ring homomorphism between semirings preserves `QAnalogue.tildeQStirlingSecond`. -/
lemma map_tildeQStirlingSecond (f : A →+* B) (q : A) (n k : ℕ) :
    f (tildeQStirlingSecond q n k) = tildeQStirlingSecond (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [tildeQStirlingSecond_succ_succ, ih, map_qInt]

/-- Specialization $\tilde{S}_1(n, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$ at $q = 1$ in `A`. -/
@[simp, grind =] lemma tildeQStirlingSecond_one_left (n k : ℕ) :
    tildeQStirlingSecond (1 : A) n k = (Nat.stirlingSecond n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k <;> simp [tildeQStirlingSecond_succ_succ, ih, Nat.stirlingSecond_succ_succ, add_comm]

private lemma qInt_zero_left_succ (k : ℕ) : qInt (0 : A) (k + 1) = 1 := by
  rw [qInt_succ', zero_mul, add_zero]

@[simp, grind =] lemma tildeQStirlingSecond_zero_left_succ_succ (n k : ℕ) :
    tildeQStirlingSecond (0 : A) (n + 1) (k + 1) = (n.choose k : A) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [tildeQStirlingSecond_of_lt _ (by omega : 1 < k + 2), Nat.choose_zero_succ, Nat.cast_zero]
  | succ n ih =>
    cases k with
    | zero => simp [tildeQStirlingSecond_one_right]
    | succ k =>
      rw [tildeQStirlingSecond_succ_succ, qInt_zero_left_succ, one_mul, ih k, ih (k + 1),
        ← Nat.cast_add, ← Nat.choose_succ_succ]

/-- Complete specialization of $\tilde{S}_0(n, k)$ at $q = 0$ in a semiring `A`. -/
lemma tildeQStirlingSecond_zero_left (n k : ℕ) :
    tildeQStirlingSecond (0 : A) n k =
      if n = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then 0 else ((n - 1).choose (k - 1) : A) := by
  cases n <;> cases k <;> simp

/-- The shifted Carlitz $q$-Stirling number of the second kind $S_q(n, k)$ over a semiring `A`,
defined by $S_q(0, 0) = 1$, $S_q(0, k + 1) = 0$, $S_q(n + 1, 0) = 0$, and
$S_q(n + 1, k + 1) = q^k S_q(n, k) + [k + 1]_q S_q(n, k + 1)$. -/
@[expose] def qStirlingSecond (q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => q ^ k * qStirlingSecond q n k + qInt q (k + 1) * qStirlingSecond q n (k + 1)

lemma qStirlingSecond_def (q : A) (n k : ℕ) :
    qStirlingSecond q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        q ^ k * qStirlingSecond q n k + qInt q (k + 1) * qStirlingSecond q n (k + 1) := by
  cases n <;> cases k <;> rfl

lemma qStirlingSecond_zero_zero (q : A) : qStirlingSecond q 0 0 = 1 := rfl

@[simp, grind =] lemma qStirlingSecond_zero_succ (q : A) (k : ℕ) :
    qStirlingSecond q 0 (k + 1) = 0 := rfl

@[simp, grind =] lemma qStirlingSecond_succ_zero (q : A) (n : ℕ) :
    qStirlingSecond q (n + 1) 0 = 0 := rfl

@[grind =] lemma qStirlingSecond_succ_succ (q : A) (n k : ℕ) :
    qStirlingSecond q (n + 1) (k + 1) =
      q ^ k * qStirlingSecond q n k + qInt q (k + 1) * qStirlingSecond q n (k + 1) := rfl

private lemma qInt_mul_pow_comm_aux (q : A) (m r : ℕ) :
    qInt q m * q ^ r = q ^ r * qInt q m := by
  induction m with
  | zero => simp
  | succ m ih => rw [qInt_succ, add_mul, mul_add, ih, ← pow_add, ← pow_add, add_comm m r]

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

/-- Shift factorization $S_q(n, k) = q^{\binom{k}{2}} \tilde{S}_q(n, k)$ over any semiring `A`. -/
theorem qStirlingSecond_eq_pow_mul_tildeQStirlingSecond (q : A) (n k : ℕ) :
    qStirlingSecond q n k = q ^ (k.choose 2) * tildeQStirlingSecond q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [qStirlingSecond_zero_zero]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qStirlingSecond_succ_succ, ih k, ih (k + 1), tildeQStirlingSecond_succ_succ, mul_add,
        ← mul_assoc, ← pow_add, ← choose_two_succ, ← mul_assoc, qInt_mul_pow_comm_aux, mul_assoc]

/-- Vanishing of $S_q(n, k)$ above the diagonal ($n < k$) in a semiring `A`. -/
lemma qStirlingSecond_of_lt (q : A) {n k : ℕ} (h : n < k) : qStirlingSecond q n k = 0 := by
  rw [qStirlingSecond_eq_pow_mul_tildeQStirlingSecond, tildeQStirlingSecond_of_lt q h, mul_zero]

/-- Diagonal evaluation $S_q(n, n) = q^{\binom{n}{2}}$ in a semiring `A`. -/
@[simp, grind =] lemma qStirlingSecond_self (q : A) (n : ℕ) :
    qStirlingSecond q n n = q ^ (n.choose 2) := by
  rw [qStirlingSecond_eq_pow_mul_tildeQStirlingSecond, tildeQStirlingSecond_self, mul_one]

/-- First-column evaluation $S_q(n, 1) = 1$ for every $n \ge 1$ in a semiring `A`. -/
lemma qStirlingSecond_one_right (q : A) {n : ℕ} (hn : 1 ≤ n) : qStirlingSecond q n 1 = 1 := by
  rw [qStirlingSecond_eq_pow_mul_tildeQStirlingSecond, tildeQStirlingSecond_one_right q hn]; simp

/-- Every ring homomorphism between semirings preserves `QAnalogue.qStirlingSecond`. -/
lemma map_qStirlingSecond (f : A →+* B) (q : A) (n k : ℕ) :
    f (qStirlingSecond q n k) = qStirlingSecond (f q) n k := by
  rw [qStirlingSecond_eq_pow_mul_tildeQStirlingSecond,
    qStirlingSecond_eq_pow_mul_tildeQStirlingSecond, map_mul, map_pow, map_tildeQStirlingSecond]

/-- Specialization $S_1(n, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qStirlingSecond_one_left (n k : ℕ) :
    qStirlingSecond (1 : A) n k = (Nat.stirlingSecond n k : A) := by
  rw [qStirlingSecond_eq_pow_mul_tildeQStirlingSecond, one_pow, one_mul,
    tildeQStirlingSecond_one_left]

/-- Specialization of $S_0(n, k)$ at $q = 0$ in a semiring `A`. -/
lemma qStirlingSecond_zero_left (n k : ℕ) :
    qStirlingSecond (0 : A) n k = if (n = 0 ∧ k = 0) ∨ (1 ≤ n ∧ k = 1) then 1 else 0 := by
  rw [qStirlingSecond_eq_pow_mul_tildeQStirlingSecond]
  match k with
  | 0 => cases n <;> simp
  | 1 => cases n <;> simp [tildeQStirlingSecond_one_right]
  | k + 2 =>
    have hpos : 0 < (k + 2).choose 2 := by rw [choose_two_succ]; omega
    rw [zero_pow hpos.ne', zero_mul]; simp

end QStirlingSemiring

section PolyQStirling
open scoped Polynomial

/-- The universal polynomial unshifted Carlitz $q$-Stirling number $\tilde{S}_X(n, k) \in R[X]$. -/
@[expose] noncomputable def polyTildeQStirlingSecond (R : Type*) [Semiring R] (n k : ℕ) : R[X] :=
  tildeQStirlingSecond (Polynomial.X : R[X]) n k

lemma polyTildeQStirlingSecond_def (R : Type*) [Semiring R] (n k : ℕ) :
    polyTildeQStirlingSecond R n k = tildeQStirlingSecond (Polynomial.X : R[X]) n k := rfl

/-- The universal polynomial shifted Carlitz $q$-Stirling number $S_X(n, k) \in R[X]$. -/
@[expose] noncomputable def polyQStirlingSecond (R : Type*) [Semiring R] (n k : ℕ) : R[X] :=
  qStirlingSecond (Polynomial.X : R[X]) n k

lemma polyQStirlingSecond_def (R : Type*) [Semiring R] (n k : ℕ) :
    polyQStirlingSecond R n k = qStirlingSecond (Polynomial.X : R[X]) n k := rfl

/-- Polynomial shift factorization $S_X(n, k) = X^{\binom{k}{2}} \tilde{S}_X(n, k)$ in $R[X]$. -/
theorem polyQStirlingSecond_eq_X_pow_mul_polyTildeQStirlingSecond (R : Type*) [Semiring R]
    (n k : ℕ) :
    polyQStirlingSecond R n k = Polynomial.X ^ (k.choose 2) * polyTildeQStirlingSecond R n k :=
  qStirlingSecond_eq_pow_mul_tildeQStirlingSecond _ n k

/-- Evaluating `QAnalogue.polyTildeQStirlingSecond` at $q \in R$ recovers $\tilde{S}_q(n, k)$. -/
@[simp, grind =] lemma eval_polyTildeQStirlingSecond {R : Type*} [CommSemiring R] (q : R)
    (n k : ℕ) : (polyTildeQStirlingSecond R n k).eval q = tildeQStirlingSecond q n k := by
  simpa [polyTildeQStirlingSecond_def] using
    map_tildeQStirlingSecond (Polynomial.evalRingHom q) (Polynomial.X : R[X]) n k

@[simp, grind =] lemma map_polyTildeQStirlingSecond {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n k : ℕ) :
    (polyTildeQStirlingSecond R n k).map f = polyTildeQStirlingSecond S n k := by
  simpa [polyTildeQStirlingSecond_def] using
    map_tildeQStirlingSecond (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n k

/-- Evaluating `QAnalogue.polyQStirlingSecond` at $q \in R$ recovers $S_q(n, k)$. -/
@[simp, grind =] lemma eval_polyQStirlingSecond {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    (polyQStirlingSecond R n k).eval q = qStirlingSecond q n k := by
  simpa [polyQStirlingSecond_def] using
    map_qStirlingSecond (Polynomial.evalRingHom q) (Polynomial.X : R[X]) n k

@[simp, grind =] lemma map_polyQStirlingSecond {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n k : ℕ) :
    (polyQStirlingSecond R n k).map f = polyQStirlingSecond S n k := by
  simpa [polyQStirlingSecond_def] using
    map_qStirlingSecond (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n k

end PolyQStirling

section CarlitzIdentities

private lemma sum_range_shift_zero {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ)
    (h0 : f 0 = 0) (hlast : f (n + 1) = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.range (n + 1), f (k + 1) := by
  rw [Finset.sum_range_succ' f n, Finset.sum_range_succ (fun k ↦ f (k + 1)) n, h0, hlast]

private lemma qInt_mul_prod_qInt_sub {A : Type*} [CommSemiring A] (q : A) (x k : ℕ) :
    qInt q x * ∏ j ∈ Finset.range k, qInt q (x - j) =
      q ^ k * ∏ j ∈ Finset.range (k + 1), qInt q (x - j) +
        qInt q k * ∏ j ∈ Finset.range k, qInt q (x - j) := by
  by_cases hkx : k ≤ x
  · have hx : qInt q x = qInt q k + q ^ k * qInt q (x - k) := by
      have h := qInt_add q k (x - k); rwa [Nat.add_sub_of_le hkx] at h
    rw [Finset.prod_range_succ, hx, add_mul]; ring
  · have hzero : ∏ j ∈ Finset.range k, qInt q (x - j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_not_ge hkx)) (by simp)
    rw [Finset.prod_range_succ, hzero]; simp

/-- Carlitz falling $q$-factorial expansion for shifted $q$-Stirling numbers over any commutative
semiring `A`: $[x]_q^n = \sum_{k = 0}^n S_q(n, k) \prod_{j = 0}^{k - 1} [x - j]_q$. -/
theorem qInt_pow_eq_sum_qStirlingSecond {A : Type*} [CommSemiring A] (q : A) (x n : ℕ) :
    qInt q x ^ n = ∑ k ∈ Finset.range (n + 1),
      qStirlingSecond q n k * ∏ j ∈ Finset.range k, qInt q (x - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let F : ℕ → A := fun k ↦ ∏ j ∈ Finset.range k, qInt q (x - j)
    have hstep : qInt q x ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 1), qStirlingSecond q n k * (q ^ k * F (k + 1)) +
        ∑ k ∈ Finset.range (n + 1), qStirlingSecond q n k * (qInt q k * F k) := by
      rw [pow_succ', ih, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_left_comm, qInt_mul_prod_qInt_sub, mul_add]
    have h2 := sum_range_shift_zero (fun k ↦ qStirlingSecond q n k * (qInt q k * F k)) n
      (by simp) (by rw [qStirlingSecond_of_lt q (Nat.lt_succ_self n), zero_mul])
    rw [hstep, h2, ← Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun k ↦ qStirlingSecond q (n + 1) k * F k) (n + 1)]
    simp only [qStirlingSecond_succ_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [qStirlingSecond_succ_succ]; ring

section CommRingCarlitz

variable {A : Type*} [CommRing A]

/-- Carlitz polynomial falling-basis expansion over a commutative ring `A`: for every $q, y \in A$
and $n \in \mathbb{N}$,
$y^n = \sum_{k = 0}^n \tilde{S}_q(n, k) \prod_{j = 0}^{k - 1} (y - [j]_q)$. -/
theorem pow_eq_sum_tildeQStirlingSecond (q y : A) (n : ℕ) :
    y ^ n = ∑ k ∈ Finset.range (n + 1),
      tildeQStirlingSecond q n k * ∏ j ∈ Finset.range k, (y - qInt q j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let P : ℕ → A := fun k ↦ ∏ j ∈ Finset.range k, (y - qInt q j)
    have hstep : y ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 1), tildeQStirlingSecond q n k * P (k + 1) +
        ∑ k ∈ Finset.range (n + 1), tildeQStirlingSecond q n k * (qInt q k * P k) := by
      rw [pow_succ', ih, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show P (k + 1) = P k * (y - qInt q k) from Finset.prod_range_succ _ k]; ring
    have h2 := sum_range_shift_zero (fun k ↦ tildeQStirlingSecond q n k * (qInt q k * P k)) n
      (by simp) (by rw [tildeQStirlingSecond_of_lt q (Nat.lt_succ_self n), zero_mul])
    rw [hstep, h2, ← Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun k ↦ tildeQStirlingSecond q (n + 1) k * P k) (n + 1)]
    simp only [tildeQStirlingSecond_succ_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [tildeQStirlingSecond_succ_succ]; ring

/-- Carlitz falling $q$-factorial expansion for unshifted $q$-Stirling numbers at $y = [x]_q$:
$[x]_q^n = \sum_{k = 0}^n \tilde{S}_q(n, k) \prod_{j = 0}^{k - 1} ([x]_q - [j]_q)$. -/
theorem qInt_pow_eq_sum_tildeQStirlingSecond (q : A) (x n : ℕ) :
    qInt q x ^ n = ∑ k ∈ Finset.range (n + 1),
      tildeQStirlingSecond q n k * ∏ j ∈ Finset.range k, (qInt q x - qInt q j) :=
  pow_eq_sum_tildeQStirlingSecond q (qInt q x) n

/-- Factorization relating the two falling $q$-factorial products over a commutative ring `A`:
$\prod_{j = 0}^{k - 1} ([x]_q - [j]_q) = q^{\binom{k}{2}} \prod_{j = 0}^{k - 1} [x - j]_q$. -/
lemma prod_qInt_sub_eq_pow_mul_prod_qInt_sub (q : A) (x k : ℕ) :
    ∏ j ∈ Finset.range k, (qInt q x - qInt q j) =
      q ^ (k.choose 2) * ∏ j ∈ Finset.range k, qInt q (x - j) := by
  by_cases hkx : k ≤ x
  · calc
      ∏ j ∈ Finset.range k, (qInt q x - qInt q j)
        = ∏ j ∈ Finset.range k, (q ^ j * qInt q (x - j)) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjx : j ≤ x := le_trans (le_of_lt (Finset.mem_range.mp hj)) hkx
          have h := qInt_add q j (x - j); rw [Nat.add_sub_of_le hjx] at h
          rw [h, add_sub_cancel_left]
      _ = (∏ j ∈ Finset.range k, q ^ j) * ∏ j ∈ Finset.range k, qInt q (x - j) :=
          Finset.prod_mul_distrib
      _ = q ^ (k.choose 2) * ∏ j ∈ Finset.range k, qInt q (x - j) := by
          congr 1; clear hkx
          induction k with
          | zero => simp
          | succ k ih => rw [Finset.prod_range_succ, ih, ← pow_add, add_comm, ← choose_two_succ]
  · have hlt : x < k := Nat.lt_of_not_ge hkx
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _),
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by simp), mul_zero]

private lemma sum_Icc_shift_sub_one {f : ℕ → A} (m n : ℕ) :
    ∑ r ∈ Finset.Icc (m + 1) (n + 1), f (r - 1) = ∑ s ∈ Finset.Icc m n, f s := by
  refine Finset.sum_nbij (fun r ↦ r - 1) ?_ ?_ ?_ ?_
  · intro r hr; have := Finset.mem_Icc.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1
    dsimp only at heq; omega
  · intro s hs; have := Finset.mem_Icc.mp hs
    exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel s 1⟩
  · intro _ _; rfl

/-- Carlitz's expansion of Gaussian $q$-binomial coefficients in terms of unshifted $q$-Stirling
numbers over a commutative ring `A`:
$\binom{n}{m}_q = \sum_{r = m}^n (q - 1)^{r - m} \binom{n}{r} \tilde{S}_q(r, m)$. -/
theorem qBinom_eq_sum_tildeQStirlingSecond (q : A) (n m : ℕ) :
    qBinom q n m = ∑ r ∈ Finset.Icc m n,
      (q - 1) ^ (r - m) * (n.choose r : A) * tildeQStirlingSecond q r m := by
  induction n generalizing m with
  | zero => cases m <;> simp
  | succ n ih =>
    cases m with
    | zero =>
      rw [qBinom_zero_right, Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0; obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0; simp
      · intro h0; exact absurd (Finset.left_mem_Icc.mpr (Nat.zero_le _)) h0
    | succ m =>
      let T : ℕ → ℕ → ℕ → A := fun N M r ↦
        (q - 1) ^ (r - M) * (N.choose r : A) * tildeQStirlingSecond q r M
      have hsplit : ∑ r ∈ Finset.Icc (m + 1) (n + 1), T (n + 1) (m + 1) r =
          (∑ r ∈ Finset.Icc (m + 1) (n + 1), T n (m + 1) r) +
          ∑ s ∈ Finset.Icc m n,
            (q - 1) ^ (s - m) * (n.choose s : A) * tildeQStirlingSecond q (s + 1) (m + 1) := by
        rw [← sum_Icc_shift_sub_one m n, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrpos : 0 < r := Nat.lt_of_lt_of_le (Nat.succ_pos m) (Finset.mem_Icc.mp hr).1
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
        simp only [T, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
          Nat.cast_add]; ring
      have hfirst : ∑ r ∈ Finset.Icc (m + 1) (n + 1), T n (m + 1) r = qBinom q n (m + 1) := by
        rw [ih (m + 1)]
        by_cases hmn : m + 1 ≤ n + 1
        · rw [← Finset.insert_Icc_right_eq_Icc_add_one hmn, Finset.sum_insert (by simp)]
          simp [T, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
        · simp [Finset.Icc_eq_empty hmn, Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ n)]
      have hsecond :
          ∑ s ∈ Finset.Icc m n,
              (q - 1) ^ (s - m) * (n.choose s : A) * tildeQStirlingSecond q (s + 1) (m + 1) =
            qBinom q n m + (q ^ (m + 1) - 1) * qBinom q n (m + 1) := by
        rw [Finset.sum_congr rfl fun s _ ↦ by rw [tildeQStirlingSecond_succ_succ, mul_add],
          Finset.sum_add_distrib, ← ih m, ih (m + 1), Finset.mul_sum]
        congr 1
        by_cases hmn : m ≤ n
        · rw [← Finset.insert_Icc_add_one_left_eq_Icc hmn, Finset.sum_insert (by simp),
            tildeQStirlingSecond_of_lt q (Nat.lt_succ_self m), mul_zero, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hms : m + 1 ≤ s := (Finset.mem_Icc.mp hs).1
          rw [show s - m = (s - (m + 1)) + 1 by omega, pow_succ, ← qInt_mul_sub_one q (m + 1)]
          ring
        · simp [Finset.Icc_eq_empty hmn, Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ n)]
      change qBinom q (n + 1) (m + 1) = ∑ r ∈ Finset.Icc (m + 1) (n + 1), T (n + 1) (m + 1) r
      rw [hsplit, hfirst, hsecond, qBinom_succ_succ]; ring

/-- Shifted form of Carlitz's $q$-binomial expansion over a commutative ring `A`:
$q^{\binom{m}{2}} \binom{n}{m}_q = \sum_{r = m}^n (q - 1)^{r - m} \binom{n}{r} S_q(r, m)$. -/
theorem pow_mul_qBinom_eq_sum_qStirlingSecond (q : A) (n m : ℕ) :
    q ^ (m.choose 2) * qBinom q n m = ∑ r ∈ Finset.Icc m n,
      (q - 1) ^ (r - m) * (n.choose r : A) * qStirlingSecond q r m := by
  rw [qBinom_eq_sum_tildeQStirlingSecond, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [qStirlingSecond_eq_pow_mul_tildeQStirlingSecond]; ring

end CommRingCarlitz

end CarlitzIdentities

section PolynomialNonnegAndEvaluations
open scoped Polynomial

/-- Every coefficient of $\tilde{S}_X(n, k) \in \mathbb{Z}[X]$ is nonnegative. -/
theorem coeff_polyTildeQStirlingSecond_nonneg (n k d : ℕ) :
    0 ≤ (polyTildeQStirlingSecond ℤ n k).coeff d := by
  rw [← map_polyTildeQStirlingSecond (Nat.castRingHom ℤ) n k, Polynomial.coeff_map]
  exact Nat.cast_nonneg _

/-- Every coefficient of $S_X(n, k) \in \mathbb{Z}[X]$ is nonnegative. -/
theorem coeff_polyQStirlingSecond_nonneg (n k d : ℕ) :
    0 ≤ (polyQStirlingSecond ℤ n k).coeff d := by
  rw [← map_polyQStirlingSecond (Nat.castRingHom ℤ) n k, Polynomial.coeff_map]
  exact Nat.cast_nonneg _

section SmallEvaluations
variable {A : Type*} [CommSemiring A]

/-- Small-value evaluation $\tilde{S}_q(3, 2) = 2 + q$ in any commutative semiring `A`. -/
lemma tildeQStirlingSecond_three_two (q : A) : tildeQStirlingSecond q 3 2 = 2 + q := by
  rw [tildeQStirlingSecond_succ_succ, tildeQStirlingSecond_one_right q (by omega),
    tildeQStirlingSecond_self, qInt_succ, qInt_one_right, pow_one]; ring

/-- Small-value evaluation $S_q(3, 2) = 2 q + q^2$ in any commutative semiring `A`. -/
lemma qStirlingSecond_three_two (q : A) : qStirlingSecond q 3 2 = 2 * q + q ^ 2 := by
  rw [qStirlingSecond_eq_pow_mul_tildeQStirlingSecond, tildeQStirlingSecond_three_two,
    show Nat.choose 2 2 = 1 from rfl, pow_one]; ring

/-- Small-value evaluation $\tilde{S}_q(4, 2) = 3 + 3 q + q^2$ in any commutative semiring `A`. -/
lemma tildeQStirlingSecond_four_two (q : A) : tildeQStirlingSecond q 4 2 = 3 + 3 * q + q ^ 2 := by
  rw [tildeQStirlingSecond_succ_succ, tildeQStirlingSecond_one_right q (by omega),
    tildeQStirlingSecond_three_two, qInt_succ, qInt_one_right, pow_one]; ring

/-- Small-value evaluation $S_q(4, 2) = 3 q + 3 q^2 + q^3$ in any commutative semiring `A`. -/
lemma qStirlingSecond_four_two (q : A) : qStirlingSecond q 4 2 = 3 * q + 3 * q ^ 2 + q ^ 3 := by
  rw [qStirlingSecond_eq_pow_mul_tildeQStirlingSecond, tildeQStirlingSecond_four_two,
    show Nat.choose 2 2 = 1 from rfl, pow_one]; ring

/-- Small-value evaluation $\tilde{S}_q(4, 3) = 3 + 2 q + q^2$ in any commutative semiring `A`. -/
lemma tildeQStirlingSecond_four_three (q : A) : tildeQStirlingSecond q 4 3 = 3 + 2 * q + q ^ 2 := by
  rw [tildeQStirlingSecond_succ_succ, tildeQStirlingSecond_three_two, tildeQStirlingSecond_self,
    qInt_succ, qInt_succ, qInt_one_right, pow_one]; ring

/-- Small-value evaluation $S_q(4, 3) = 3 q^3 + 2 q^4 + q^5$ in any commutative semiring `A`. -/
lemma qStirlingSecond_four_three (q : A) :
    qStirlingSecond q 4 3 = 3 * q ^ 3 + 2 * q ^ 4 + q ^ 5 := by
  rw [qStirlingSecond_eq_pow_mul_tildeQStirlingSecond, tildeQStirlingSecond_four_three,
    show Nat.choose 3 2 = 3 from rfl]; ring

end SmallEvaluations

end PolynomialNonnegAndEvaluations

end QAnalogue
