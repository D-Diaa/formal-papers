module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!
# Parameters and Eigenvalues of the Hermitian Matrix Association Scheme

This module develops the pure algebraic intersection parameters $(a_i, b_i, c_i)$, valencies
$P_k(0)$, first-relation eigenvalues $P_1(j)$, and higher eigenvalues $P_k(j)$ of the Hermitian
matrix association scheme $H_n(\mathbb{F}_{q^2})$ over $\mathbb{Q}$, built on the Gaussian
$q$-binomial coefficients `qBinom` from
`PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial`.

Following Carlitz--Hodges--Stanton, Brouwer--Cohen--Neumaier (§9.5), and Gow--Lavrauw--Sheekey--
Vanhove (§4), the eigenvalues $P_k(q, n, j)$ are defined via the three-term recurrence determined
by $(a_i, b_i, c_i)$ and $P_1(q, n, j)$, and we establish:

1. **Scheme parameters and valencies**: `AssociationScheme.hermitianB`,
   `AssociationScheme.hermitianC`, `AssociationScheme.hermitianA`,
   `AssociationScheme.hermitianValency`, `AssociationScheme.hermitianP1`, positivity for $q \ge 2$,
   the factored product formula for the valency $P_k(0)$, and the valency step relation
   $P_{k+1}(0)\, c_{k+1} = P_k(0)\, b_k$.
2. **Three-term recurrence and valency evaluation**: `AssociationScheme.hermitianP`, the
   three-term recurrence `AssociationScheme.hermitianP1_mul_hermitianP`, and the column-zero
   evaluation $P_k(0)$ (`AssociationScheme.hermitianP_zero_right`).
3. **Full-rank eigenvalue formula**: the closed-form product for $P_k(n)$
   (`AssociationScheme.hermitianP_self`), nonvanishing for $k \le n$
   (`AssociationScheme.hermitianP_self_ne_zero`), the factored sign-and-product form
   (`AssociationScheme.hermitianP_self_factored`), and the valency-to-eigenvalue ratio
   $P_k(0) / P_k(n)$ (`AssociationScheme.hermitianValency_div_hermitianP_self`).
4. **Sign and ratio bounds**: negativity and Delsarte ratio bounds for odd $k$
   (`AssociationScheme.hermitianP1_neg_of_odd`,
   `AssociationScheme.one_sub_hermitianP1_div_eq_of_odd`,
   `AssociationScheme.one_sub_hermitianP1_div_lt_of_odd`), for $k \equiv 2 \pmod 4$
   (`AssociationScheme.hermitianP_self_neg_of_mod_four_eq_two`,
   `AssociationScheme.one_sub_hermitianValency_div_hermitianP_self_of_mod_four_eq_two`), for $k = 2$
   (`AssociationScheme.one_add_prod_two_eq`,
   `AssociationScheme.one_sub_hermitianValency_div_hermitianP_self_two`), and the two-distance
   identities and inequalities for odd $n \ge 3$
   (`AssociationScheme.hermitianP_self_one_div_valency`,
   `AssociationScheme.hermitianP_self_two_div_valency`,
   `AssociationScheme.hermitianP_self_one_div_lt_two_div`,
   `AssociationScheme.hermitianP_self_two_div_neg`,
   `AssociationScheme.one_sub_inv_hermitianP_self_two_div`,
   `AssociationScheme.hermitianP_self_two_sub_one_div_neg_two`).
5. **Concrete witnesses**: exact evaluations at $(q, n) = (2, 2)$ and $(2, 3)$.

## Main declarations

- `AssociationScheme.hermitianB`, `AssociationScheme.hermitianC`, `AssociationScheme.hermitianA`,
  `AssociationScheme.hermitianValency`, `AssociationScheme.hermitianP1`: algebraic intersection
  parameters, valencies, and first-relation eigenvalues of $H_n(\mathbb{F}_{q^2})$.
- `AssociationScheme.hermitianC_zero`, `AssociationScheme.hermitianC_one`,
  `AssociationScheme.hermitianC_eq_pow_mul`, `AssociationScheme.hermitianC_pos`,
  `AssociationScheme.hermitianValency_zero`, `AssociationScheme.hermitianValency_one`,
  `AssociationScheme.hermitianValency_eq_zero_of_lt`, `AssociationScheme.hermitianValency_pos`,
  `AssociationScheme.hermitianValency_eq_prod`,
  `AssociationScheme.hermitianValency_succ_mul_hermitianC`: base cases, positivity, product
  formula, and valency step relation.
- `AssociationScheme.hermitianP`, `AssociationScheme.hermitianP1_mul_hermitianP`,
  `AssociationScheme.hermitianP_zero_right`: three-term recurrence definition of $P_k(q, n, j)$,
  three-term recurrence theorem, and agreement with `hermitianValency` at $j = 0$.
- `AssociationScheme.hermitianP_self`, `AssociationScheme.hermitianP_self_ne_zero`,
  `AssociationScheme.hermitianP_self_factored`,
  `AssociationScheme.hermitianValency_div_hermitianP_self`: closed-form formula, nonvanishing,
  factored form, and valency ratio for $P_k(q, n, n)$.
- `AssociationScheme.hermitianP1_neg_of_odd`,
  `AssociationScheme.one_sub_hermitianP1_div_eq_of_odd`,
  `AssociationScheme.one_sub_hermitianP1_div_lt_of_odd`,
  `AssociationScheme.hermitianP_self_neg_of_mod_four_eq_two`,
  `AssociationScheme.one_sub_hermitianValency_div_hermitianP_self_of_mod_four_eq_two`,
  `AssociationScheme.one_add_prod_two_eq`,
  `AssociationScheme.one_sub_hermitianValency_div_hermitianP_self_two`,
  `AssociationScheme.hermitianP_self_one_div_valency`,
  `AssociationScheme.hermitianP_self_two_div_valency`,
  `AssociationScheme.hermitianP_self_one_div_lt_two_div`,
  `AssociationScheme.hermitianP_self_two_div_neg`,
  `AssociationScheme.one_sub_inv_hermitianP_self_two_div`,
  `AssociationScheme.hermitianP_self_two_sub_one_div_neg_two`: sign and ratio identities and
  inequalities for odd $k$, $k \equiv 2 \pmod 4$, $k = 2$, and odd $n \ge 3$.
- `AssociationScheme.hermitianValency_two_two_one`,
  `AssociationScheme.hermitianValency_two_two_two`,
  `AssociationScheme.hermitianP_two_two_two_two`,
  `AssociationScheme.hermitianP_two_three_two_three`: concrete evaluation witnesses.
-/

@[expose] public section

namespace AssociationScheme

section Helpers

private lemma two_le_natCast_pow {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) :
    (2 : ℚ) ≤ (q : ℚ) ^ i := by
  have h1 : (2 : ℕ) ≤ q ^ i :=
    le_trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hi)
      (Nat.pow_le_pow_left hq i)
  exact_mod_cast h1

private lemma natCast_pow_sub_neg_one_pow_pos {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) :
    (0 : ℚ) < (q : ℚ) ^ i - (-1 : ℚ) ^ i := by
  have hpow := two_le_natCast_pow hq hi
  rcases neg_one_pow_eq_or ℚ i with h | h <;> rw [h] <;> linarith

private lemma natCast_pow_add_neg_one_pow_pos {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) :
    (0 : ℚ) < (q : ℚ) ^ i + (-1 : ℚ) ^ i := by
  have hpow := two_le_natCast_pow hq hi
  rcases neg_one_pow_eq_or ℚ i with h | h <;> rw [h] <;> linarith

private lemma neg_natCast_pow_ne_one {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) :
    (-(q : ℚ)) ^ i ≠ 1 := by
  have hpow := two_le_natCast_pow hq hi
  rw [neg_eq_neg_one_mul (q : ℚ), mul_pow]
  rcases neg_one_pow_eq_or ℚ i with h | h <;> rw [h] <;> linarith

private lemma natCast_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) : (0 : ℚ) < (q : ℚ) := by
  have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  linarith

private lemma natCast_add_one_pos {q : ℕ} (hq : 2 ≤ q) : (0 : ℚ) < (q : ℚ) + 1 := by
  have h := natCast_pos_of_two_le hq
  linarith

private lemma neg_one_pow_mul_self (m : ℕ) : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨m, rfl⟩

private lemma neg_pow_add_one_eq (q : ℚ) (m : ℕ) :
    (-q) ^ m + 1 = (-1 : ℚ) ^ m * (q ^ m + (-1 : ℚ) ^ m) := by
  rw [neg_eq_neg_one_mul q, mul_pow, mul_add, neg_one_pow_mul_self]

private lemma qBinom_eq_prod_of_pow_ne_one {r : ℚ} {n k : ℕ} (hkn : k ≤ n)
    (hr : ∀ i ∈ Finset.Icc 1 k, r ^ i ≠ 1) :
    qBinom r n k = ∏ i ∈ Finset.Icc 1 k, (r ^ (n - i + 1) - 1) / (r ^ i - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := ih (Nat.le_of_succ_le hkn) fun i hi ↦
      hr i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hi).2⟩)
    have hne : r ^ (k + 1) - 1 ≠ 0 :=
      sub_ne_zero.mpr (hr (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩))
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ← hrec, (by omega : n - (k + 1) + 1 = n - k)]
    apply mul_right_cancel₀ hne
    rw [qBinom_mul_pow_sub_one_ring, mul_assoc, div_mul_cancel₀ _ hne]

private lemma sum_sub_one_Icc (k : ℕ) : ∑ i ∈ Finset.Icc 1 k, (i - 1) = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Nat.add_sub_cancel,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma odd_mul_add_choose_two_of_mod_four_eq_two (n : ℕ) {k : ℕ} (hk : k % 4 = 2) :
    Odd (n * k + k.choose 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 2 := ⟨k / 4, by omega⟩
  have hch : (4 * m + 2).choose 2 = (2 * m + 1) * (4 * m + 1) := by
    rw [Nat.choose_two_right, (by omega : 4 * m + 2 - 1 = 4 * m + 1),
      (by ring : (4 * m + 2) * (4 * m + 1) = 2 * ((2 * m + 1) * (4 * m + 1))),
      Nat.mul_div_right _ (by omega : 0 < 2)]
  exact ⟨n * (2 * m + 1) + 4 * m ^ 2 + 3 * m, by rw [hch]; ring⟩

private lemma diff_sq_pow_neg_one (q : ℚ) (m : ℕ) :
    (q ^ m - (-1 : ℚ) ^ m) * (q ^ m + (-1 : ℚ) ^ m) = q ^ (2 * m) - 1 := by
  have hone : ((-1 : ℚ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc (q ^ m - (-1 : ℚ) ^ m) * (q ^ m + (-1 : ℚ) ^ m)
      = (q ^ m) ^ 2 - ((-1 : ℚ) ^ m) ^ 2 := by ring
    _ = q ^ (2 * m) - 1 := by rw [← pow_mul, mul_comm m 2, hone]

end Helpers

section Parameters

/-- The upper intersection parameter $b_i = (q^{2n} - q^{2i}) / (q + 1)$ of the Hermitian matrix
association scheme $H_n(\mathbb{F}_{q^2})$. -/
def hermitianB (q : ℚ) (n i : ℕ) : ℚ := (q ^ (2 * n) - q ^ (2 * i)) / (q + 1)

/-- The lower intersection parameter $c_i = (-q)^{i-1}((-q)^i - 1) / (-q - 1)$ of the Hermitian
matrix association scheme $H_n(\mathbb{F}_{q^2})$. -/
def hermitianC (q : ℚ) (i : ℕ) : ℚ := (-q) ^ (i - 1) * ((-q) ^ i - 1) / (-q - 1)

/-- The diagonal intersection parameter $a_i = b_0 - b_i - c_i$ of the Hermitian matrix association
scheme $H_n(\mathbb{F}_{q^2})$. -/
def hermitianA (q : ℚ) (n i : ℕ) : ℚ :=
  hermitianB q n 0 - hermitianB q n i - hermitianC q i

/-- The valency $P_j(0) = \binom{n}{j}_{q^2} q^{j(j-1)/2} \prod_{i=1}^j (q^i + (-1)^i)$ of the
$j$-th relation in the Hermitian matrix association scheme $H_n(\mathbb{F}_{q^2})$, counting the
number of rank-$j$ Hermitian $n \times n$ matrices over $\mathbb{F}_{q^2}$. -/
def hermitianValency (q : ℚ) (n j : ℕ) : ℚ :=
  qBinom (q ^ 2) n j * q ^ (j * (j - 1) / 2) * ∏ i ∈ Finset.Icc 1 j, (q ^ i + (-1 : ℚ) ^ i)

/-- The first-relation eigenvalue $P_1(j) = ((-q)^{2n - j} - 1) / (q + 1)$ of the Hermitian matrix
association scheme $H_n(\mathbb{F}_{q^2})$. -/
def hermitianP1 (q : ℚ) (n j : ℕ) : ℚ := ((-q) ^ (2 * n - j) - 1) / (q + 1)

/-- Defining formula for `hermitianB`. -/
theorem hermitianB_def (q : ℚ) (n i : ℕ) :
    hermitianB q n i = (q ^ (2 * n) - q ^ (2 * i)) / (q + 1) := rfl

@[simp, grind =]
theorem hermitianB_self (q : ℚ) (n : ℕ) : hermitianB q n n = 0 := by simp [hermitianB]

/-- Evaluation of the upper intersection parameter at $i = 0$:
$b_0 = (q^{2n} - 1) / (q + 1)$. -/
theorem hermitianB_zero_right (q : ℚ) (n : ℕ) :
    hermitianB q n 0 = (q ^ (2 * n) - 1) / (q + 1) := by simp [hermitianB]

/-- Defining formula for `hermitianC`. -/
theorem hermitianC_def (q : ℚ) (i : ℕ) :
    hermitianC q i = (-q) ^ (i - 1) * ((-q) ^ i - 1) / (-q - 1) := rfl

@[simp, grind =]
theorem hermitianC_zero (q : ℚ) : hermitianC q 0 = 0 := by simp [hermitianC]

/-- For $q \ne -1$, the first lower intersection parameter satisfies $c_1 = 1$. -/
theorem hermitianC_one {q : ℚ} (hq : q ≠ -1) : hermitianC q 1 = 1 := by
  have hne : -q - 1 ≠ 0 := fun h ↦ hq (by linarith)
  simp [hermitianC, div_self hne]

/-- Sign-cleared formula for the lower intersection parameter: for every $q \in \mathbb{Q}$ and
$i \in \mathbb{N}$, $c_i = q^{i-1}(q^i - (-1)^i)/(q + 1)$. -/
theorem hermitianC_eq_pow_mul (q : ℚ) (i : ℕ) :
    hermitianC q i = q ^ (i - 1) * (q ^ i - (-1 : ℚ) ^ i) / (q + 1) := by
  cases i with
  | zero => simp [hermitianC]
  | succ i =>
    have hnum : (-q) ^ i * ((-q) ^ (i + 1) - 1) =
        -(q ^ i * (q ^ (i + 1) - (-1 : ℚ) ^ (i + 1))) := by
      have hsq : (-1 : ℚ) ^ i * (-1 : ℚ) ^ (i + 1) = -1 := by
        rw [← pow_add]
        exact Odd.neg_one_pow ⟨i, by omega⟩
      rw [neg_eq_neg_one_mul q, mul_pow, mul_pow]
      calc (-1 : ℚ) ^ i * q ^ i * ((-1 : ℚ) ^ (i + 1) * q ^ (i + 1) - 1)
          = ((-1 : ℚ) ^ i * (-1 : ℚ) ^ (i + 1)) * q ^ i * q ^ (i + 1) -
              (-1 : ℚ) ^ i * q ^ i := by ring
        _ = (-1) * q ^ i * q ^ (i + 1) - (-1 : ℚ) ^ i * q ^ i := by rw [hsq]
        _ = -(q ^ i * (q ^ (i + 1) - (-1 : ℚ) ^ (i + 1))) := by rw [pow_succ]; ring
    simp only [hermitianC, Nat.add_sub_cancel, hnum, (by ring : -q - 1 = -(q + 1)), neg_div_neg_eq]

/-- For every integer $q \ge 2$ and every $i \ge 1$, the lower intersection parameter $c_i$ is
strictly positive. -/
theorem hermitianC_pos {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) : 0 < hermitianC (q : ℚ) i := by
  rw [hermitianC_eq_pow_mul]
  exact div_pos (mul_pos (pow_pos (natCast_pos_of_two_le hq) _)
    (natCast_pow_sub_neg_one_pow_pos hq hi)) (natCast_add_one_pos hq)

/-- Defining formula for `hermitianA`. -/
theorem hermitianA_def (q : ℚ) (n i : ℕ) :
    hermitianA q n i = hermitianB q n 0 - hermitianB q n i - hermitianC q i := rfl

@[simp, grind =]
theorem hermitianA_zero (q : ℚ) (n : ℕ) : hermitianA q n 0 = 0 := by simp [hermitianA]

/-- Defining formula for `hermitianValency`. -/
theorem hermitianValency_def (q : ℚ) (n j : ℕ) :
    hermitianValency q n j =
      qBinom (q ^ 2) n j * q ^ (j * (j - 1) / 2) *
        ∏ i ∈ Finset.Icc 1 j, (q ^ i + (-1 : ℚ) ^ i) := rfl

@[simp, grind =]
theorem hermitianValency_zero (q : ℚ) (n : ℕ) : hermitianValency q n 0 = 1 := by
  simp [hermitianValency]

/-- For $q \ne -1$, the first valency equals $(q^{2n} - 1)/(q + 1)$. -/
theorem hermitianValency_one {q : ℚ} (hq : q ≠ -1) (n : ℕ) :
    hermitianValency q n 1 = (q ^ (2 * n) - 1) / (q + 1) := by
  have hq1 : q + 1 ≠ 0 := fun h ↦ hq (by linarith)
  have hgeom : qBinom (q ^ 2) n 1 * (q ^ 2 - 1) = q ^ (2 * n) - 1 := by
    have h := qBinom_mul_pow_sub_one_ring (q ^ 2) n 0
    simpa [pow_one, qBinom_zero_right, ← pow_mul] using h
  have hval : hermitianValency q n 1 = qBinom (q ^ 2) n 1 * (q - 1) := by
    simp [hermitianValency, sub_eq_add_neg]
  rw [hval, eq_div_iff hq1, mul_assoc, (by ring : (q - 1) * (q + 1) = q ^ 2 - 1), hgeom]

/-- The valency $P_j(0)$ vanishes whenever $j > n$. -/
theorem hermitianValency_eq_zero_of_lt (q : ℚ) {n j : ℕ} (h : n < j) :
    hermitianValency q n j = 0 := by
  simp [hermitianValency, qBinom_eq_zero_of_lt (q ^ 2) h]

/-- For every integer $q \ge 2$ and every $j \le n$, the valency $P_j(0)$ is strictly positive. -/
theorem hermitianValency_pos {q n j : ℕ} (hq : 2 ≤ q) (hjn : j ≤ n) :
    0 < hermitianValency (q : ℚ) n j := by
  rw [hermitianValency_def]
  have hqbin_eq : qBinom ((q : ℚ) ^ 2) n j = ((qBinom (q ^ 2) n j : ℕ) : ℚ) := by
    have hmap := RingHom.map_qBinom (Nat.castRingHom ℚ) (q ^ 2) n j
    simpa only [eq_natCast, Nat.cast_pow] using hmap.symm
  have hqbin : (0 : ℚ) < qBinom ((q : ℚ) ^ 2) n j := by
    rw [hqbin_eq]
    exact_mod_cast Nat.qBinom_pos (q ^ 2) hjn
  have hprod : 0 < ∏ i ∈ Finset.Icc 1 j, ((q : ℚ) ^ i + (-1 : ℚ) ^ i) :=
    Finset.prod_pos fun i hi ↦ natCast_pow_add_neg_one_pow_pos hq (Finset.mem_Icc.mp hi).1
  exact mul_pos (mul_pos hqbin (pow_pos (natCast_pos_of_two_le hq) _)) hprod

/-- Factored product formula for the valency of $H_n(\mathbb{F}_{q^2})$: for $q \ge 2$ and
$k \le n$, $P_k(0) = q^{\binom{k}{2}} \prod_{i=1}^k (q^{2(n-i+1)} - 1) / (q^i - (-1)^i)$. -/
theorem hermitianValency_eq_prod {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) :
    hermitianValency (q : ℚ) n k =
      (q : ℚ) ^ (k.choose 2) *
        ∏ i ∈ Finset.Icc 1 k,
          ((q : ℚ) ^ (2 * (n - i + 1)) - 1) / ((q : ℚ) ^ i - (-1 : ℚ) ^ i) := by
  rw [hermitianValency_def, ← Nat.choose_two_right]
  have hr : ∀ i ∈ Finset.Icc 1 k, ((q : ℚ) ^ 2) ^ i ≠ 1 := fun i hi ↦ by
    rw [← pow_mul]
    have hpow := two_le_natCast_pow hq (by have := (Finset.mem_Icc.mp hi).1; omega : 1 ≤ 2 * i)
    linarith
  rw [qBinom_eq_prod_of_pow_ne_one hkn hr, mul_right_comm, ← Finset.prod_mul_distrib, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hsub_ne : (q : ℚ) ^ i - (-1 : ℚ) ^ i ≠ 0 :=
    ne_of_gt (natCast_pow_sub_neg_one_pow_pos hq hi1)
  have hadd_ne : (q : ℚ) ^ i + (-1 : ℚ) ^ i ≠ 0 :=
    ne_of_gt (natCast_pow_add_neg_one_pow_pos hq hi1)
  rw [← pow_mul, ← pow_mul, ← diff_sq_pow_neg_one (q : ℚ) i]
  field_simp [hsub_ne, hadd_ne]

/-- Valency step relation in the Hermitian matrix association scheme: for $q \ge 2$ and $k < n$,
$P_{k+1}(0)\, c_{k+1} = P_k(0)\, b_k$. -/
theorem hermitianValency_succ_mul_hermitianC {q n k : ℕ} (hq : 2 ≤ q) (hkn : k < n) :
    hermitianValency (q : ℚ) n (k + 1) * hermitianC (q : ℚ) (k + 1) =
      hermitianValency (q : ℚ) n k * hermitianB (q : ℚ) n k := by
  rw [hermitianValency_eq_prod hq hkn, hermitianValency_eq_prod hq (Nat.le_of_lt hkn),
    Finset.prod_Icc_succ_top (Nat.succ_pos k), hermitianC_eq_pow_mul, hermitianB_def]
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hden : (q : ℚ) ^ (k + 1) - (-1 : ℚ) ^ (k + 1) ≠ 0 :=
    ne_of_gt (natCast_pow_sub_neg_one_pow_pos hq (Nat.succ_pos k))
  have hq1 : (q : ℚ) + 1 ≠ 0 := ne_of_gt (natCast_add_one_pos hq)
  have hlin : ((q : ℚ) ^ k) ^ 2 * ((q : ℚ) ^ (2 * (n - k)) - 1) =
      (q : ℚ) ^ (2 * n) - (q : ℚ) ^ (2 * k) := by
    rw [mul_sub, mul_one, ← pow_mul, ← pow_add, (by omega : k * 2 + 2 * (n - k) = 2 * n),
      (by omega : k * 2 = 2 * k)]
  rw [hch, pow_add, (by omega : n - (k + 1) + 1 = n - k), Nat.add_sub_cancel]
  field_simp [hden, hq1]
  rw [← hlin]
  ring

/-- Defining formula for `hermitianP1`. -/
theorem hermitianP1_def (q : ℚ) (n j : ℕ) :
    hermitianP1 q n j = ((-q) ^ (2 * n - j) - 1) / (q + 1) := rfl

/-- Evaluating $P_1$ at $j = 0$ gives $(q^{2n} - 1)/(q + 1) = b_0$. -/
theorem hermitianP1_zero (q : ℚ) (n : ℕ) :
    hermitianP1 q n 0 = (q ^ (2 * n) - 1) / (q + 1) := by
  rw [hermitianP1_def, Nat.sub_zero, Even.neg_pow (even_two_mul n)]

/-- For $q \ne -1$, the first-relation eigenvalue at $j = 0$ equals the first valency
$P_1(0) = \mathrm{valency}_1$. -/
theorem hermitianP1_zero_eq_hermitianValency_one {q : ℚ} (hq : q ≠ -1) (n : ℕ) :
    hermitianP1 q n 0 = hermitianValency q n 1 := by
  rw [hermitianP1_zero, hermitianValency_one hq]

end Parameters

section Recurrence

/-- The eigenvalue $P_k(q, n, j)$ of the Hermitian matrix association scheme
$H_n(\mathbb{F}_{q^2})$, defined by the three-term recurrence
$P_0(j) = 1$, $P_1(j) = ((-q)^{2n - j} - 1) / (q + 1)$, and
$c_{k+2} P_{k+2}(j) = (P_1(j) - a_{k+1}) P_{k+1}(j) - b_k P_k(j)$. -/
def hermitianP (q : ℚ) (n : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | 1, j => hermitianP1 q n j
  | k + 2, j =>
      (hermitianP1 q n j * hermitianP q n (k + 1) j -
        hermitianA q n (k + 1) * hermitianP q n (k + 1) j -
        hermitianB q n k * hermitianP q n k j) /
      hermitianC q (k + 2)

/-- Explicit pattern-matching characterization of `hermitianP`. -/
theorem hermitianP_def (q : ℚ) (n k j : ℕ) :
    hermitianP q n k j =
      match k with
      | 0 => 1
      | 1 => hermitianP1 q n j
      | m + 2 =>
          (hermitianP1 q n j * hermitianP q n (m + 1) j -
            hermitianA q n (m + 1) * hermitianP q n (m + 1) j -
            hermitianB q n m * hermitianP q n m j) /
          hermitianC q (m + 2) := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =]
theorem hermitianP_zero (q : ℚ) (n j : ℕ) : hermitianP q n 0 j = 1 := rfl

@[simp, grind =]
theorem hermitianP_one (q : ℚ) (n j : ℕ) : hermitianP q n 1 j = hermitianP1 q n j := rfl

/-- Defining recurrence step for `hermitianP` at index $k + 2$. -/
theorem hermitianP_add_two (q : ℚ) (n k j : ℕ) :
    hermitianP q n (k + 2) j =
      (hermitianP1 q n j * hermitianP q n (k + 1) j -
        hermitianA q n (k + 1) * hermitianP q n (k + 1) j -
        hermitianB q n k * hermitianP q n k j) /
      hermitianC q (k + 2) := rfl

/-- Three-term recurrence for the Hermitian scheme eigenvalues: for $q \ge 2$ and $k \ge 1$,
$P_1(j)\, P_k(j) = c_{k+1} P_{k+1}(j) + a_k P_k(j) + b_{k-1} P_{k-1}(j)$. -/
theorem hermitianP1_mul_hermitianP {q n k j : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    hermitianP1 (q : ℚ) n j * hermitianP (q : ℚ) n k j =
      hermitianC (q : ℚ) (k + 1) * hermitianP (q : ℚ) n (k + 1) j +
      hermitianA (q : ℚ) n k * hermitianP (q : ℚ) n k j +
      hermitianB (q : ℚ) n (k - 1) * hermitianP (q : ℚ) n (k - 1) j := by
  rcases k with _ | m
  · omega
  · have hc : hermitianC (q : ℚ) (m + 2) ≠ 0 := ne_of_gt (hermitianC_pos hq (by omega))
    change hermitianP1 (q : ℚ) n j * hermitianP (q : ℚ) n (m + 1) j =
      hermitianC (q : ℚ) (m + 2) * hermitianP (q : ℚ) n (m + 2) j +
      hermitianA (q : ℚ) n (m + 1) * hermitianP (q : ℚ) n (m + 1) j +
      hermitianB (q : ℚ) n m * hermitianP (q : ℚ) n m j
    rw [hermitianP_add_two, mul_div_cancel₀ _ hc]
    ring

/-- Evaluating $P_k(q, n, j)$ at $j = 0$ recovers the valency `hermitianValency` for all $q \ge 2$
and $k \le n$. -/
theorem hermitianP_zero_right {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) :
    hermitianP (q : ℚ) n k 0 = hermitianValency (q : ℚ) n k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [hermitianP_one, hermitianP1_zero_eq_hermitianValency_one
      (by linarith [natCast_pos_of_two_le hq])]
  | more k ih0 ih1 =>
    have hrec : hermitianP1 (q : ℚ) n 0 * hermitianP (q : ℚ) n (k + 1) 0 =
        hermitianC (q : ℚ) (k + 2) * hermitianP (q : ℚ) n (k + 2) 0 +
        hermitianA (q : ℚ) n (k + 1) * hermitianP (q : ℚ) n (k + 1) 0 +
        hermitianB (q : ℚ) n k * hermitianP (q : ℚ) n k 0 := by
      simpa using hermitianP1_mul_hermitianP (q := q) (n := n) (k := k + 1) (j := 0) hq (by omega)
    rw [ih1 (by omega), ih0 (by omega), hermitianP1_zero, ← hermitianB_zero_right,
      hermitianA_def] at hrec
    have hstep0 := hermitianValency_succ_mul_hermitianC hq (by omega : k < n)
    have hstep1 : hermitianValency (q : ℚ) n (k + 2) * hermitianC (q : ℚ) (k + 2) =
        hermitianValency (q : ℚ) n (k + 1) * hermitianB (q : ℚ) n (k + 1) :=
      hermitianValency_succ_mul_hermitianC hq (by omega : k + 1 < n)
    apply mul_left_cancel₀ (ne_of_gt (hermitianC_pos hq (by omega : 1 ≤ k + 2)))
    linarith

end Recurrence

section SpecialEigenvalue

private lemma hermitianP_self_step {q : ℕ} (hq : 2 ≤ q) (n k : ℕ) :
    (hermitianP1 (q : ℚ) n n - hermitianA (q : ℚ) n (k + 1)) *
        (((-(q : ℚ)) ^ k - (-(q : ℚ)) ^ n) / ((-(q : ℚ)) ^ (k + 1) - 1)) -
      hermitianB (q : ℚ) n k =
    hermitianC (q : ℚ) (k + 2) *
      (((-(q : ℚ)) ^ (k + 1) - (-(q : ℚ)) ^ n) / ((-(q : ℚ)) ^ (k + 2) - 1)) *
      (((-(q : ℚ)) ^ k - (-(q : ℚ)) ^ n) / ((-(q : ℚ)) ^ (k + 1) - 1)) := by
  set r : ℚ := -(q : ℚ) with hr_def
  set x : ℚ := r ^ k with hx_def
  set y : ℚ := r ^ n with hy_def
  have hqpos := natCast_pos_of_two_le hq
  have hr1 : r - 1 ≠ 0 := by rw [hr_def]; linarith
  have h1r : 1 - r ≠ 0 := by rw [hr_def]; linarith
  have hrx : r * x - 1 ≠ 0 := by
    simpa [hr_def, hx_def, pow_succ'] using
      sub_ne_zero.mpr (neg_natCast_pow_ne_one hq (Nat.succ_pos k))
  have hr2x : r ^ 2 * x - 1 ≠ 0 := by
    have hne := neg_natCast_pow_ne_one hq (by omega : 1 ≤ k + 2)
    rw [← hr_def, (by rw [hx_def, pow_add, mul_comm] : r ^ (k + 2) = r ^ 2 * x)] at hne
    exact sub_ne_zero.mpr hne
  have hq_eq : (q : ℚ) = -r := by rw [hr_def, neg_neg]
  have hq1_eq : (q : ℚ) + 1 = 1 - r := by rw [hq_eq]; ring
  have h2n : (q : ℚ) ^ (2 * n) = y ^ 2 := by
    rw [hq_eq, Even.neg_pow (even_two_mul n), mul_comm 2 n, pow_mul, hy_def]
  have h2k : (q : ℚ) ^ (2 * k) = x ^ 2 := by
    rw [hq_eq, Even.neg_pow (even_two_mul k), mul_comm 2 k, pow_mul, hx_def]
  have h2k1 : (q : ℚ) ^ (2 * (k + 1)) = r ^ 2 * x ^ 2 := by
    rw [hq_eq, Even.neg_pow (even_two_mul (k + 1)), mul_comm 2 (k + 1), pow_mul, pow_succ', hx_def]
    ring
  have hrk1 : r ^ (k + 1) = r * x := by rw [pow_succ', hx_def]
  have hrk2 : r ^ (k + 2) = r ^ 2 * x := by rw [pow_add, hx_def, mul_comm]
  simp only [hermitianP1_def, hermitianA_def, hermitianB_def, hermitianC_def,
    (by omega : 2 * n - n = n), (by omega : k + 2 - 1 = k + 1), Nat.add_sub_cancel, mul_zero,
    pow_zero, ← hr_def, hq1_eq, h2n, h2k, h2k1, hrk1, hrk2, ← hx_def, ← hy_def]
  field_simp [hr1, h1r, hrx, hr2x]
  ring

/-- Closed-form product formula for the full-rank eigenvalue $P_k(q, n, n)$ of the Hermitian matrix
association scheme $H_n(\mathbb{F}_{q^2})$: for every $q \ge 2$ and $n, k \in \mathbb{N}$,
$P_k(n) = \prod_{i=1}^k ((-q)^{i-1} - (-q)^n) / ((-q)^i - 1)$. -/
theorem hermitianP_self {q : ℕ} (hq : 2 ≤ q) (n k : ℕ) :
    hermitianP (q : ℚ) n k n =
      ∏ i ∈ Finset.Icc 1 k,
        ((-(q : ℚ)) ^ (i - 1) - (-(q : ℚ)) ^ n) / ((-(q : ℚ)) ^ i - 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hden1 : (q : ℚ) + 1 ≠ 0 := ne_of_gt (natCast_add_one_pos hq)
    have hden2 : -(q : ℚ) - 1 ≠ 0 := by linarith [natCast_pos_of_two_le hq]
    simp only [hermitianP_one, hermitianP1_def, (by omega : 2 * n - n = n), Finset.Icc_self,
      Finset.prod_singleton, Nat.sub_self, pow_zero, pow_one]
    field_simp [hden1, hden2]
    ring
  | more k ih0 ih1 =>
    have hrec : hermitianP1 (q : ℚ) n n * hermitianP (q : ℚ) n (k + 1) n =
        hermitianC (q : ℚ) (k + 2) * hermitianP (q : ℚ) n (k + 2) n +
        hermitianA (q : ℚ) n (k + 1) * hermitianP (q : ℚ) n (k + 1) n +
        hermitianB (q : ℚ) n k * hermitianP (q : ℚ) n k n := by
      simpa using hermitianP1_mul_hermitianP (q := q) (n := n) (k := k + 1) (j := n) hq (by omega)
    rw [ih1, ih0] at hrec
    set P : ℚ :=
      ∏ i ∈ Finset.Icc 1 k, ((-(q : ℚ)) ^ (i - 1) - (-(q : ℚ)) ^ n) / ((-(q : ℚ)) ^ i - 1)
    have hprod1 :
        ∏ i ∈ Finset.Icc 1 (k + 1),
          ((-(q : ℚ)) ^ (i - 1) - (-(q : ℚ)) ^ n) / ((-(q : ℚ)) ^ i - 1) =
        P * (((-(q : ℚ)) ^ k - (-(q : ℚ)) ^ n) / ((-(q : ℚ)) ^ (k + 1) - 1)) := by
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), Nat.add_sub_cancel]
    have hprod2 :
        ∏ i ∈ Finset.Icc 1 (k + 2),
          ((-(q : ℚ)) ^ (i - 1) - (-(q : ℚ)) ^ n) / ((-(q : ℚ)) ^ i - 1) =
        P * (((-(q : ℚ)) ^ k - (-(q : ℚ)) ^ n) / ((-(q : ℚ)) ^ (k + 1) - 1)) *
          (((-(q : ℚ)) ^ (k + 1) - (-(q : ℚ)) ^ n) / ((-(q : ℚ)) ^ (k + 2) - 1)) := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 2), Nat.add_sub_cancel, hprod1]
    apply mul_left_cancel₀ (ne_of_gt (hermitianC_pos hq (by omega : 1 ≤ k + 2)))
    rw [hprod2]
    rw [hprod1] at hrec
    linarith [hrec, congrArg (· * P) (hermitianP_self_step hq n k)]

/-- For every $q \ge 2$ and $k \le n$, the full-rank eigenvalue $P_k(q, n, n)$ is nonzero. -/
theorem hermitianP_self_ne_zero {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) :
    hermitianP (q : ℚ) n k n ≠ 0 := by
  rw [hermitianP_self hq n k, Finset.prod_ne_zero_iff]
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  refine div_ne_zero ?_ (sub_ne_zero.mpr (neg_natCast_pow_ne_one hq hi1))
  intro h
  have habs : |(-(q : ℚ)) ^ (i - 1)| = |(-(q : ℚ)) ^ n| := by rw [sub_eq_zero.mp h]
  have hqnn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  simp only [abs_pow, abs_neg, abs_of_nonneg hqnn] at habs
  have hq1 : (1 : ℚ) < (q : ℚ) := by linarith [two_le_natCast_pow hq (le_refl 1)]
  linarith [pow_lt_pow_right₀ hq1 (by omega : i - 1 < n)]

/-- Factored sign-and-product form of $P_k(q, n, n)$: for $q \ge 2$ and $k \le n$,
$P_k(n) = (-q)^{\binom{k}{2}} (-1)^{nk} \prod_{i=1}^k (q^{n-i+1} - (-1)^{n-i+1}) /
(q^i - (-1)^i)$. -/
theorem hermitianP_self_factored {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) :
    hermitianP (q : ℚ) n k n =
      (-(q : ℚ)) ^ (k.choose 2) * (-1 : ℚ) ^ (n * k) *
        ∏ i ∈ Finset.Icc 1 k,
          ((q : ℚ) ^ (n - i + 1) - (-1 : ℚ) ^ (n - i + 1)) /
            ((q : ℚ) ^ i - (-1 : ℚ) ^ i) := by
  rw [hermitianP_self hq n k]
  have hfactor : ∀ i ∈ Finset.Icc 1 k,
      ((-(q : ℚ)) ^ (i - 1) - (-(q : ℚ)) ^ n) / ((-(q : ℚ)) ^ i - 1) =
        ((-(q : ℚ)) ^ (i - 1) * (-1 : ℚ) ^ n) *
          (((q : ℚ) ^ (n - i + 1) - (-1 : ℚ) ^ (n - i + 1)) /
            ((q : ℚ) ^ i - (-1 : ℚ) ^ i)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hin : i ≤ n := le_trans (Finset.mem_Icc.mp hi).2 hkn
    have hden2 : (q : ℚ) ^ i - (-1 : ℚ) ^ i ≠ 0 :=
      ne_of_gt (natCast_pow_sub_neg_one_pow_pos hq hi1)
    have hden_eq : (-(q : ℚ)) ^ i - 1 = (-1 : ℚ) ^ i * ((q : ℚ) ^ i - (-1 : ℚ) ^ i) := by
      rw [neg_eq_neg_one_mul (q : ℚ), mul_pow, mul_sub, neg_one_pow_mul_self]
    have hnum_eq : (-(q : ℚ)) ^ (i - 1) - (-(q : ℚ)) ^ n =
        (-(q : ℚ)) ^ (i - 1) * (-1 : ℚ) ^ n * (-1 : ℚ) ^ i *
          ((q : ℚ) ^ (n - i + 1) - (-1 : ℚ) ^ (n - i + 1)) := by
      have hsplit : (-(q : ℚ)) ^ n = (-(q : ℚ)) ^ (i - 1) * (-(q : ℚ)) ^ (n - i + 1) := by
        rw [← pow_add, (by omega : i - 1 + (n - i + 1) = n)]
      have hsign1 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ i = -(-1 : ℚ) ^ (n - i + 1) := by
        have hodd : Odd (2 * i - 1) := ⟨i - 1, by omega⟩
        rw [← pow_add, (by omega : n + i = (n - i + 1) + (2 * i - 1)), pow_add, hodd.neg_one_pow]
        ring
      set a : ℚ := (-(q : ℚ)) ^ (i - 1)
      set s : ℚ := (-1 : ℚ) ^ (n - i + 1)
      rw [hsplit, mul_assoc a, hsign1, neg_eq_neg_one_mul (q : ℚ), mul_pow]
      calc a - a * (s * (q : ℚ) ^ (n - i + 1))
          = a * (s * s - s * (q : ℚ) ^ (n - i + 1)) := by
              rw [neg_one_pow_mul_self]; ring
        _ = a * -s * ((q : ℚ) ^ (n - i + 1) - s) := by ring
    rw [hnum_eq, hden_eq]
    field_simp [hden2, pow_ne_zero i (by norm_num : (-1 : ℚ) ≠ 0)]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, sum_sub_one_Icc, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, ← pow_mul]

/-- Ratio of the valency to the full-rank eigenvalue: for $q \ge 2$ and $k \le n$,
$P_k(0) / P_k(n) = (-1)^{nk + \binom{k}{2}} \prod_{i=1}^k (q^{n-i+1} + (-1)^{n-i+1})$. -/
theorem hermitianValency_div_hermitianP_self {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) :
    hermitianValency (q : ℚ) n k / hermitianP (q : ℚ) n k n =
      (-1 : ℚ) ^ (n * k + k.choose 2) *
        ∏ i ∈ Finset.Icc 1 k, ((q : ℚ) ^ (n - i + 1) + (-1 : ℚ) ^ (n - i + 1)) := by
  rw [hermitianValency_eq_prod hq hkn, hermitianP_self_factored hq hkn]
  set Psub : ℚ := ∏ i ∈ Finset.Icc 1 k,
    ((q : ℚ) ^ (n - i + 1) - (-1 : ℚ) ^ (n - i + 1)) / ((q : ℚ) ^ i - (-1 : ℚ) ^ i)
  set Padd : ℚ := ∏ i ∈ Finset.Icc 1 k, ((q : ℚ) ^ (n - i + 1) + (-1 : ℚ) ^ (n - i + 1))
  have hprod_eq :
      ∏ i ∈ Finset.Icc 1 k,
        ((q : ℚ) ^ (2 * (n - i + 1)) - 1) / ((q : ℚ) ^ i - (-1 : ℚ) ^ i) = Psub * Padd := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [div_mul_eq_mul_div, diff_sq_pow_neg_one (q : ℚ) (n - i + 1)]
  have hpne : Psub ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ div_ne_zero
    (ne_of_gt (natCast_pow_sub_neg_one_pow_pos hq (by have := (Finset.mem_Icc.mp hi).2; omega)))
    (ne_of_gt (natCast_pow_sub_neg_one_pow_pos hq (Finset.mem_Icc.mp hi).1))
  have hsign_sq :
      (-1 : ℚ) ^ (n * k + k.choose 2) * ((-1 : ℚ) ^ k.choose 2 * (-1 : ℚ) ^ (n * k)) = 1 := by
    rw [← pow_add, ← pow_add]
    exact Even.neg_one_pow ⟨n * k + k.choose 2, by omega⟩
  have hden : (-(q : ℚ)) ^ k.choose 2 * (-1 : ℚ) ^ (n * k) * Psub ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by linarith [natCast_pos_of_two_le hq]))
      (pow_ne_zero _ (by norm_num))) hpne
  rw [hprod_eq, div_eq_iff hden, neg_eq_neg_one_mul (q : ℚ), mul_pow]
  calc (q : ℚ) ^ k.choose 2 * (Psub * Padd)
      = ((-1 : ℚ) ^ (n * k + k.choose 2) * ((-1 : ℚ) ^ k.choose 2 * (-1 : ℚ) ^ (n * k))) *
          ((q : ℚ) ^ k.choose 2 * Psub * Padd) := by rw [hsign_sq]; ring
    _ = (-1 : ℚ) ^ (n * k + k.choose 2) * Padd *
          ((-1 : ℚ) ^ k.choose 2 * (q : ℚ) ^ k.choose 2 * (-1 : ℚ) ^ (n * k) * Psub) := by
        ring

end SpecialEigenvalue

section Bounds

/-- For $q \ge 2$, $k \le n$, and odd $k$, the first-relation eigenvalue $P_1(k)$ is strictly
negative. -/
theorem hermitianP1_neg_of_odd {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) (hk : Odd k) :
    hermitianP1 (q : ℚ) n k < 0 := by
  rw [hermitianP1_def]
  obtain ⟨m, rfl⟩ := hk
  rw [Odd.neg_pow ⟨n - m - 1, by omega⟩]
  exact div_neg_of_neg_of_pos
    (by linarith [pow_pos (natCast_pos_of_two_le hq) (2 * n - (2 * m + 1))])
    (natCast_add_one_pos hq)

/-- Exact algebraic form of the Delsarte ratio bound for odd $k \le n$ and $q \ge 2$:
$1 - P_1(0) / P_1(k) = (q^k + 1)(1 - 1 / (q^{2n - k} + 1))$. -/
theorem one_sub_hermitianP1_div_eq_of_odd {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n)
    (hk : Odd k) :
    1 - hermitianP1 (q : ℚ) n 0 / hermitianP1 (q : ℚ) n k =
      ((q : ℚ) ^ k + 1) * (1 - 1 / ((q : ℚ) ^ (2 * n - k) + 1)) := by
  rw [hermitianP1_zero, hermitianP1_def]
  have hodd : Odd (2 * n - k) := by obtain ⟨m, rfl⟩ := hk; exact ⟨n - m - 1, by omega⟩
  rw [hodd.neg_pow]
  have hpowpos := pow_pos (natCast_pos_of_two_le hq) (2 * n - k)
  have hsplit : (q : ℚ) ^ (2 * n) = (q : ℚ) ^ (2 * n - k) * (q : ℚ) ^ k := by
    rw [← pow_add, (by omega : 2 * n - k + k = 2 * n)]
  rw [hsplit]
  field_simp [ne_of_gt (natCast_add_one_pos hq), (by linarith : (q : ℚ) ^ (2 * n - k) + 1 ≠ 0),
    (by linarith : -((q : ℚ) ^ (2 * n - k)) - 1 ≠ 0)]
  ring

/-- Strict upper bound on the Delsarte ratio for odd $k \le n$ and $q \ge 2$:
$1 - P_1(0) / P_1(k) < q^k + 1$. -/
theorem one_sub_hermitianP1_div_lt_of_odd {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n)
    (hk : Odd k) :
    1 - hermitianP1 (q : ℚ) n 0 / hermitianP1 (q : ℚ) n k < (q : ℚ) ^ k + 1 := by
  rw [one_sub_hermitianP1_div_eq_of_odd hq hkn hk]
  have hqk : (0 : ℚ) < (q : ℚ) ^ k + 1 := by linarith [pow_pos (natCast_pos_of_two_le hq) k]
  have hfrac : (0 : ℚ) < 1 / ((q : ℚ) ^ (2 * n - k) + 1) :=
    div_pos one_pos (by linarith [pow_pos (natCast_pos_of_two_le hq) (2 * n - k)])
  nlinarith

/-- For $q \ge 2$, $k \le n$, and $k \equiv 2 \pmod 4$, the full-rank eigenvalue $P_k(q, n, n)$ is
strictly negative. -/
theorem hermitianP_self_neg_of_mod_four_eq_two {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n)
    (hk : k % 4 = 2) : hermitianP (q : ℚ) n k n < 0 := by
  have hrat := hermitianValency_div_hermitianP_self hq hkn
  rw [(odd_mul_add_choose_two_of_mod_four_eq_two n hk).neg_one_pow] at hrat
  have hprod : 0 < ∏ i ∈ Finset.Icc 1 k, ((q : ℚ) ^ (n - i + 1) + (-1 : ℚ) ^ (n - i + 1)) :=
    Finset.prod_pos fun i hi ↦
      natCast_pow_add_neg_one_pow_pos hq (by have := (Finset.mem_Icc.mp hi).2; omega)
  have hdiv_neg : hermitianValency (q : ℚ) n k / hermitianP (q : ℚ) n k n < 0 := by
    rw [hrat]; linarith
  by_contra hge
  push Not at hge
  have hpos : 0 < hermitianP (q : ℚ) n k n :=
    lt_of_le_of_ne hge (Ne.symm (hermitianP_self_ne_zero hq hkn))
  linarith [div_pos (hermitianValency_pos hq hkn) hpos]

/-- Delsarte ratio evaluation for $k \equiv 2 \pmod 4$, $k \le n$, and $q \ge 2$:
$1 - P_k(0) / P_k(n) = 1 + \prod_{i=1}^k (q^{n-i+1} + (-1)^{n-i+1})$. -/
theorem one_sub_hermitianValency_div_hermitianP_self_of_mod_four_eq_two {q n k : ℕ} (hq : 2 ≤ q)
    (hkn : k ≤ n) (hk : k % 4 = 2) :
    1 - hermitianValency (q : ℚ) n k / hermitianP (q : ℚ) n k n =
      1 + ∏ i ∈ Finset.Icc 1 k, ((q : ℚ) ^ (n - i + 1) + (-1 : ℚ) ^ (n - i + 1)) := by
  rw [hermitianValency_div_hermitianP_self hq hkn,
    (odd_mul_add_choose_two_of_mod_four_eq_two n hk).neg_one_pow]
  ring

/-- Expansion of the $k = 2$ product bound: for any $q \in \mathbb{Q}$ and $n \ge 2$,
$1 + \prod_{i=1}^2 (q^{n-i+1} + (-1)^{n-i+1}) = q^{2n-1} + (-1)^{n-1}(q^n - q^{n-1})$. -/
theorem one_add_prod_two_eq (q : ℚ) {n : ℕ} (hn : 2 ≤ n) :
    1 + ∏ i ∈ Finset.Icc 1 2, (q ^ (n - i + 1) + (-1 : ℚ) ^ (n - i + 1)) =
      q ^ (2 * n - 1) + (-1 : ℚ) ^ (n - 1) * (q ^ n - q ^ (n - 1)) := by
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton,
    (by omega : n - 1 + 1 = n), (by omega : n - 2 + 1 = n - 1)]
  have hpow : q ^ n * q ^ (n - 1) = q ^ (2 * n - 1) := by
    rw [← pow_add, (by omega : n + (n - 1) = 2 * n - 1)]
  have hsign1 : (-1 : ℚ) ^ n = -(-1 : ℚ) ^ (n - 1) := by
    conv_lhs => rw [(by omega : n = (n - 1) + 1), pow_succ]
    ring
  have hsign2 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - 1) = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨n - 1, by omega⟩
  calc 1 + (q ^ n + (-1 : ℚ) ^ n) * (q ^ (n - 1) + (-1 : ℚ) ^ (n - 1))
      = 1 + q ^ n * q ^ (n - 1) + (-1 : ℚ) ^ (n - 1) * q ^ n + (-1 : ℚ) ^ n * q ^ (n - 1) +
          (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - 1) := by ring
    _ = q ^ (2 * n - 1) + (-1 : ℚ) ^ (n - 1) * (q ^ n - q ^ (n - 1)) := by
        rw [hpow, hsign2, hsign1]; ring

/-- Specialized $k = 2$ Delsarte ratio identity: for $q \ge 2$ and $n \ge 2$,
$1 - P_2(0) / P_2(n) = q^{2n-1} + (-1)^{n-1}(q^n - q^{n-1})$. -/
theorem one_sub_hermitianValency_div_hermitianP_self_two {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    1 - hermitianValency (q : ℚ) n 2 / hermitianP (q : ℚ) n 2 n =
      (q : ℚ) ^ (2 * n - 1) + (-1 : ℚ) ^ (n - 1) * ((q : ℚ) ^ n - (q : ℚ) ^ (n - 1)) := by
  rw [one_sub_hermitianValency_div_hermitianP_self_of_mod_four_eq_two hq hn rfl,
    one_add_prod_two_eq (q : ℚ) hn]

/-- Normalized rank-$1$ full-rank eigenvalue: for $q \ge 2$ and $n \ge 1$,
$P_1(n) / P_1(0) = 1 / ((-q)^n + 1)$. -/
theorem hermitianP_self_one_div_valency {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    hermitianP (q : ℚ) n 1 n / hermitianValency (q : ℚ) n 1 = 1 / ((-(q : ℚ)) ^ n + 1) := by
  have hinv := hermitianValency_div_hermitianP_self (q := q) (n := n) (k := 1) hq hn
  rw [mul_one, (by decide : (1 : ℕ).choose 2 = 0), add_zero, Finset.Icc_self,
    Finset.prod_singleton, (by omega : n - 1 + 1 = n), ← neg_pow_add_one_eq (q : ℚ) n] at hinv
  rw [← inv_div, hinv, one_div]

/-- Normalized rank-$2$ full-rank eigenvalue: for $q \ge 2$ and $n \ge 2$,
$P_2(n) / P_2(0) = 1 / (((-q)^{n-1} + 1)((-q)^n + 1))$. -/
theorem hermitianP_self_two_div_valency {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2 =
      1 / (((-(q : ℚ)) ^ (n - 1) + 1) * ((-(q : ℚ)) ^ n + 1)) := by
  have hinv := hermitianValency_div_hermitianP_self (q := q) (n := n) (k := 2) hq hn
  have hprod :
      (-1 : ℚ) ^ (n * 2 + (2 : ℕ).choose 2) *
        ∏ i ∈ Finset.Icc 1 2, ((q : ℚ) ^ (n - i + 1) + (-1 : ℚ) ^ (n - i + 1)) =
      ((-(q : ℚ)) ^ (n - 1) + 1) * ((-(q : ℚ)) ^ n + 1) := by
    rw [(odd_mul_add_choose_two_of_mod_four_eq_two n rfl).neg_one_pow,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton,
      (by omega : n - 1 + 1 = n), (by omega : n - 2 + 1 = n - 1),
      neg_pow_add_one_eq (q : ℚ) (n - 1), neg_pow_add_one_eq (q : ℚ) n]
    have hs3 : (-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ n = -1 := by
      rw [← pow_add]
      exact Odd.neg_one_pow ⟨n - 1, by omega⟩
    set A : ℚ := (q : ℚ) ^ n + (-1 : ℚ) ^ n
    set B : ℚ := (q : ℚ) ^ (n - 1) + (-1 : ℚ) ^ (n - 1)
    calc (-1 : ℚ) * (A * B)
        = ((-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ n) * (A * B) := by rw [hs3]
      _ = _ := by ring
  rw [hprod] at hinv
  rw [← inv_div, hinv, one_div]

/-- For $q \ge 2$ and odd $n \ge 3$, the normalized rank-$1$ eigenvalue is strictly smaller than
the normalized rank-$2$ eigenvalue: $P_1(n) / P_1(0) < P_2(n) / P_2(0)$. -/
theorem hermitianP_self_one_div_lt_two_div {q n : ℕ} (hq : 2 ≤ q) (hn : Odd n) (hn3 : 3 ≤ n) :
    hermitianP (q : ℚ) n 1 n / hermitianValency (q : ℚ) n 1 <
      hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2 := by
  rw [hermitianP_self_one_div_valency hq (by omega), hermitianP_self_two_div_valency hq (by omega)]
  have hev : Even (n - 1) := by obtain ⟨m, rfl⟩ := hn; exact ⟨m, by omega⟩
  rw [hn.neg_pow, hev.neg_pow]
  have hu : -(q : ℚ) ^ n + 1 < 0 := by linarith [two_le_natCast_pow hq (by omega : 1 ≤ n)]
  have hpos : (0 : ℚ) < (q : ℚ) ^ (n - 1) := by
    linarith [two_le_natCast_pow hq (by omega : 1 ≤ n - 1)]
  have hprod_neg : ((q : ℚ) ^ (n - 1) + 1) * (-(q : ℚ) ^ n + 1) < 0 := by nlinarith
  have hdiff :
      1 / (((q : ℚ) ^ (n - 1) + 1) * (-(q : ℚ) ^ n + 1)) - 1 / (-(q : ℚ) ^ n + 1) =
        -((q : ℚ) ^ (n - 1)) / (((q : ℚ) ^ (n - 1) + 1) * (-(q : ℚ) ^ n + 1)) := by
    field_simp [ne_of_lt hprod_neg, ne_of_lt hu]
    ring
  have hgt : (0 : ℚ) <
      1 / (((q : ℚ) ^ (n - 1) + 1) * (-(q : ℚ) ^ n + 1)) - 1 / (-(q : ℚ) ^ n + 1) := by
    rw [hdiff]
    exact div_pos_of_neg_of_neg (by linarith) hprod_neg
  linarith

/-- For $q \ge 2$ and $n \ge 2$, the normalized rank-$2$ full-rank eigenvalue is strictly negative:
$P_2(n) / P_2(0) < 0$. -/
theorem hermitianP_self_two_div_neg {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2 < 0 :=
  div_neg_of_neg_of_pos (hermitianP_self_neg_of_mod_four_eq_two hq hn rfl)
    (hermitianValency_pos hq hn)

/-- For $q \ge 2$ and odd $n \ge 3$, the reciprocal two-distance bound simplifies to
$1 - (P_2(n) / P_2(0))^{-1} = q^{2n-1} + q^n - q^{n-1}$. -/
theorem one_sub_inv_hermitianP_self_two_div {q n : ℕ} (hq : 2 ≤ q) (hn : Odd n)
    (hn3 : 3 ≤ n) :
    1 - 1 / (hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2) =
      (q : ℚ) ^ (2 * n - 1) + (q : ℚ) ^ n - (q : ℚ) ^ (n - 1) := by
  rw [one_div_div, one_sub_hermitianValency_div_hermitianP_self_two hq (by omega)]
  have hev : Even (n - 1) := by obtain ⟨m, rfl⟩ := hn; exact ⟨m, by omega⟩
  rw [hev.neg_one_pow]
  ring

/-- For $q \ge 2$ and odd $n \ge 3$, the slack coefficient in the two-distance Delsarte bound
equals $(P_2(n)/P_2(0) - P_1(n)/P_1(0)) / (-(P_2(n)/P_2(0))) = q^{n-1}$. -/
theorem hermitianP_self_two_sub_one_div_neg_two {q n : ℕ} (hq : 2 ≤ q) (hn : Odd n)
    (hn3 : 3 ≤ n) :
    (hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2 -
        hermitianP (q : ℚ) n 1 n / hermitianValency (q : ℚ) n 1) /
      -(hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2) =
    (q : ℚ) ^ (n - 1) := by
  rw [hermitianP_self_one_div_valency hq (by omega), hermitianP_self_two_div_valency hq (by omega)]
  have hev : Even (n - 1) := by obtain ⟨m, rfl⟩ := hn; exact ⟨m, by omega⟩
  rw [hn.neg_pow, hev.neg_pow]
  have hu : -(q : ℚ) ^ n + 1 ≠ 0 := by linarith [two_le_natCast_pow hq (by omega : 1 ≤ n)]
  have hv : (q : ℚ) ^ (n - 1) + 1 ≠ 0 := by
    linarith [two_le_natCast_pow hq (by omega : 1 ≤ n - 1)]
  field_simp [hu, hv]
  ring

end Bounds

section Witnesses

/-- Concrete valency witness: in $H_2(\mathbb{F}_4)$, there are $5$ Hermitian matrices of
rank $1$. -/
theorem hermitianValency_two_two_one : hermitianValency 2 2 1 = 5 := by
  rw [hermitianValency_one (by norm_num)]
  norm_num

/-- Concrete valency witness: in $H_2(\mathbb{F}_4)$, there are $10$ Hermitian matrices of
rank $2$. -/
theorem hermitianValency_two_two_two : hermitianValency 2 2 2 = 10 := by
  rw [hermitianValency_def, qBinom_self, Finset.prod_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.prod_singleton]
  norm_num

/-- Concrete full-rank eigenvalue witness: $P_2(2, 2, 2) = -2$. -/
theorem hermitianP_two_two_two_two : hermitianP 2 2 2 2 = -2 := by
  have h := hermitianP_self (q := 2) (by omega) 2 2
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton] at h
  norm_num at h
  exact h

/-- Concrete full-rank eigenvalue witness: $P_2(2, 3, 3) = -6$. -/
theorem hermitianP_two_three_two_three : hermitianP 2 3 2 3 = -6 := by
  have h := hermitianP_self (q := 2) (by omega) 3 2
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton] at h
  norm_num at h
  exact h

end Witnesses

end AssociationScheme
