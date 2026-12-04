module

public import PaperLib.Combinatorics.Enumerative.PQAnalogue
public import PaperLib.Combinatorics.Enumerative.QStirling

import Mathlib.Algebra.Ring.Int.Defs

/-!
# Generalized $(p, q)$-Stirling Numbers and $(p, q)$-Cycle Numbers

Over arbitrary semirings and commutative rings, this module develops the generalized
$(p, q)$-Stirling numbers $\mathfrak{S}_{s; h}(n, k \mid p, q)$, the shifted and unshifted
$(p, q)$-Stirling numbers of the second kind $S_{p, q}(n, k)$ and $\tilde{S}_{p, q}(n, k)$, and
both the deformed $(p, q)$-cycle numbers $\hat{c}_{p, q}(n, k)$ and elementary-symmetric
$(p, q)$-cycle numbers $c_{p, q}(n, k)$. All constructions connect cleanly to
`PaperLib.PQAnalogue`, `QAnalogue.qStirlingSecond`, `QAnalogue.tildeQStirlingSecond`,
`Nat.stirlingFirst`, and `Nat.stirlingSecond` under standard Lean axioms.

## Main declarations

- `PaperLib.PQAnalogue.genPQStirling`: four-parameter generalized $(p, q)$-Stirling numbers
  $\mathfrak{S}_{s; h}(n, k \mid p, q)$ over any semiring, with boundary values, diagonal
  evaluation, first-column product, functoriality, $h$-factorization, and specialization to
  `QAnalogue.qStirlingSecond`.
- `PaperLib.PQAnalogue.pqStirlingSecond`, `PaperLib.PQAnalogue.pqTildeStirlingSecond`: shifted
  and unshifted $(p, q)$-Stirling numbers of the second kind over any semiring, with their
  Carlitz falling expansions `PaperLib.PQAnalogue.pqInt_pow_eq_sum_pqStirlingSecond` and
  `PaperLib.PQAnalogue.pow_eq_sum_pqTildeStirlingSecond`.
- `PaperLib.PQAnalogue.pqCycleHat`, `PaperLib.PQAnalogue.pqCycleStd`: deformed and
  elementary-symmetric $(p, q)$-cycle numbers over any semiring, with the polynomial product
  identities `PaperLib.PQAnalogue.prod_add_pqInt_eq_sum_pqCycleStd` and
  `PaperLib.PQAnalogue.prod_sub_pqInt_eq_sum_pqCycleStd` and orthogonality
  `PaperLib.PQAnalogue.sum_pqTildeStirlingSecond_mul_signed_pqCycleStd`.
-/

public section

namespace PaperLib.PQAnalogue

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

private lemma sum_range_shift_zero {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ)
    (h0 : f 0 = 0) (hlast : f (n + 1) = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.range (n + 1), f (k + 1) := by
  rw [Finset.sum_range_succ' f n, Finset.sum_range_succ (fun k ↦ f (k + 1)) n, h0, hlast]

section
open scoped Polynomial

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ih => simp [ha]

end

/-! ### Generalized $(p, q)$-Stirling numbers -/

section GenPQStirlingSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The generalized $(p, q)$-Stirling number $\mathfrak{S}_{s; h}(n, k \mid p, q)$ in a semiring
`A`, defined recursively by $\mathfrak{S}_{s; h}(0, 0 \mid p, q) = 1$,
$\mathfrak{S}_{s; h}(0, k + 1 \mid p, q) = \mathfrak{S}_{s; h}(n + 1, 0 \mid p, q) = 0$, and
$\mathfrak{S}_{s; h}(n + 1, k + 1 \mid p, q) = p^{n - k} q^{s (n - k) + k}
\mathfrak{S}_{s; h}(n, k \mid p, q) + h [s(n - (k + 1)) + (k + 1)]_{p, q}
\mathfrak{S}_{s; h}(n, k + 1 \mid p, q)$. -/
def genPQStirling (s : ℕ) (h p q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    p ^ (n - k) * q ^ (s * (n - k) + k) * genPQStirling s h p q n k +
      h * pqInt p q (s * (n - (k + 1)) + (k + 1)) * genPQStirling s h p q n (k + 1)

/-- Explicit structural unfolding of `PaperLib.PQAnalogue.genPQStirling` in a semiring `A`. -/
lemma genPQStirling_def (s : ℕ) (h p q : A) (n k : ℕ) :
    genPQStirling s h p q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        p ^ (n - k) * q ^ (s * (n - k) + k) * genPQStirling s h p q n k +
          h * pqInt p q (s * (n - (k + 1)) + (k + 1)) * genPQStirling s h p q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base case $\mathfrak{S}_{s; h}(0, 0 \mid p, q) = 1$ in a semiring `A`. -/
lemma genPQStirling_zero_zero (s : ℕ) (h p q : A) : genPQStirling s h p q 0 0 = 1 := by rfl

/-- Boundary vanishing $\mathfrak{S}_{s; h}(0, k + 1 \mid p, q) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma genPQStirling_zero_succ (s : ℕ) (h p q : A) (k : ℕ) :
    genPQStirling s h p q 0 (k + 1) = 0 := by rfl

/-- Boundary vanishing $\mathfrak{S}_{s; h}(n + 1, 0 \mid p, q) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma genPQStirling_succ_zero (s : ℕ) (h p q : A) (n : ℕ) :
    genPQStirling s h p q (n + 1) 0 = 0 := by rfl

/-- Triangular recurrence for `PaperLib.PQAnalogue.genPQStirling` in a semiring `A`. -/
@[grind =] lemma genPQStirling_succ_succ (s : ℕ) (h p q : A) (n k : ℕ) :
    genPQStirling s h p q (n + 1) (k + 1) =
      p ^ (n - k) * q ^ (s * (n - k) + k) * genPQStirling s h p q n k +
        h * pqInt p q (s * (n - (k + 1)) + (k + 1)) * genPQStirling s h p q n (k + 1) := by rfl

/-- Vanishing of $\mathfrak{S}_{s; h}(n, k \mid p, q)$ above the diagonal ($n < k$). -/
lemma genPQStirling_of_lt (s : ℕ) (h p q : A) {n k : ℕ} (hlt : n < k) :
    genPQStirling s h p q n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlt)
    exact genPQStirling_zero_succ s h p q k
  | succ n ih =>
    cases k with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ hlt
      rw [genPQStirling_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk), mul_zero, mul_zero,
        add_zero]

/-- Diagonal evaluation $\mathfrak{S}_{s; h}(n, n \mid p, q) = q^{\binom{n}{2}}$ in a semiring
`A`. -/
@[simp, grind =] lemma genPQStirling_self (s : ℕ) (h p q : A) (n : ℕ) :
    genPQStirling s h p q n n = q ^ (n.choose 2) := by
  induction n with
  | zero => simp [genPQStirling_zero_zero]
  | succ n ih =>
    rw [genPQStirling_succ_succ, Nat.sub_self, mul_zero, zero_add, pow_zero, one_mul, ih,
      genPQStirling_of_lt s h p q (Nat.lt_succ_self n), mul_zero, add_zero, ← pow_add,
      ← choose_two_succ]

/-- First-column step recurrence
$\mathfrak{S}_{s; h}(n + 2, 1 \mid p, q) =
h [s n + 1]_{p, q} \mathfrak{S}_{s; h}(n + 1, 1 \mid p, q)$ in any semiring `A`. -/
lemma genPQStirling_succ_succ_one (s : ℕ) (h p q : A) (n : ℕ) :
    genPQStirling s h p q (n + 2) 1 =
      h * pqInt p q (s * n + 1) * genPQStirling s h p q (n + 1) 1 := by
  rw [genPQStirling_succ_succ, genPQStirling_succ_zero, mul_zero, zero_add, Nat.add_sub_cancel]

/-- Every semiring homomorphism preserves `PaperLib.PQAnalogue.genPQStirling`. -/
lemma map_genPQStirling (f : A →+* B) (s : ℕ) (h p q : A) (n k : ℕ) :
    f (genPQStirling s h p q n k) = genPQStirling s (f h) (f p) (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [genPQStirling_succ_succ, ih, map_pqInt]

/-- Specialization $\mathfrak{S}_{0; 1}(n, k \mid 1, q) = S_q(n, k)$ to the shifted Carlitz
$q$-Stirling numbers of the second kind. -/
@[simp, grind =] lemma genPQStirling_one_left_zero (q : A) (n k : ℕ) :
    genPQStirling 0 1 1 q n k = QAnalogue.qStirlingSecond q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp [genPQStirling_succ_succ, ih, QAnalogue.qStirlingSecond_succ_succ]

end GenPQStirlingSemiring

section GenPQStirlingCommSemiring

variable {A : Type*} [CommSemiring A]

/-- First-column product formula
$\mathfrak{S}_{s; h}(n, 1 \mid p, q) = h^{n - 1} \prod_{i = 0}^{n - 2} [s i + 1]_{p, q}$ for
every $n \ge 1$ in a commutative semiring `A`. -/
lemma genPQStirling_one_right (s : ℕ) (h p q : A) {n : ℕ} (hn : 1 ≤ n) :
    genPQStirling s h p q n 1 =
      h ^ (n - 1) * ∏ i ∈ Finset.range (n - 1), pqInt p q (s * i + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_sub_cancel, genPQStirling_succ_succ_one, ih, Nat.add_sub_cancel,
      Finset.prod_range_succ, pow_succ]
    ring

/-- Factoring out the weight parameter $h$ over a commutative semiring `A`:
$\mathfrak{S}_{s; h}(n, k \mid p, q) = h^{n - k} \mathfrak{S}_{s; 1}(n, k \mid p, q)$. -/
theorem genPQStirling_factor_h (s : ℕ) (h p q : A) (n k : ℕ) :
    genPQStirling s h p q n k = h ^ (n - k) * genPQStirling s 1 p q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_or_ge n k with hnk | hkn
      · rw [genPQStirling_of_lt s h p q (Nat.succ_lt_succ hnk),
          genPQStirling_of_lt s 1 p q (Nat.succ_lt_succ hnk), mul_zero]
      · rw [genPQStirling_succ_succ, genPQStirling_succ_succ, ih k, ih (k + 1),
          Nat.succ_sub_succ_eq_sub, one_mul]
        rcases eq_or_lt_of_le hkn with rfl | hklt
        · rw [genPQStirling_of_lt s 1 p q (Nat.lt_succ_self _), mul_zero, mul_zero, mul_zero,
            add_zero]
          ring
        · have hexp : n - k = (n - (k + 1)) + 1 := by omega
          rw [hexp, pow_succ]
          ring

end GenPQStirlingCommSemiring

/-! ### $(p, q)$-Stirling numbers of the second kind -/

section PQStirlingSecondSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The shifted $(p, q)$-Stirling number of the second kind $S_{p, q}(n, k)$ over a semiring `A`,
defined by $S_{p, q}(0, 0) = 1$, $S_{p, q}(0, k + 1) = S_{p, q}(n + 1, 0) = 0$, and
$S_{p, q}(n + 1, k + 1) = p^{n - k} q^k S_{p, q}(n, k) + [k + 1]_{p, q} S_{p, q}(n, k + 1)$. -/
def pqStirlingSecond (p q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    p ^ (n - k) * q ^ k * pqStirlingSecond p q n k +
      pqInt p q (k + 1) * pqStirlingSecond p q n (k + 1)

/-- Explicit structural unfolding of `PaperLib.PQAnalogue.pqStirlingSecond` in a semiring `A`. -/
lemma pqStirlingSecond_def (p q : A) (n k : ℕ) :
    pqStirlingSecond p q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        p ^ (n - k) * q ^ k * pqStirlingSecond p q n k +
          pqInt p q (k + 1) * pqStirlingSecond p q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base case $S_{p, q}(0, 0) = 1$ in a semiring `A`. -/
lemma pqStirlingSecond_zero_zero (p q : A) : pqStirlingSecond p q 0 0 = 1 := by rfl

/-- Boundary vanishing $S_{p, q}(0, k + 1) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma pqStirlingSecond_zero_succ (p q : A) (k : ℕ) :
    pqStirlingSecond p q 0 (k + 1) = 0 := by rfl

/-- Boundary vanishing $S_{p, q}(n + 1, 0) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma pqStirlingSecond_succ_zero (p q : A) (n : ℕ) :
    pqStirlingSecond p q (n + 1) 0 = 0 := by rfl

/-- Triangular recurrence
$S_{p, q}(n + 1, k + 1) = p^{n - k} q^k S_{p, q}(n, k) + [k + 1]_{p, q} S_{p, q}(n, k + 1)$
in a semiring `A`. -/
@[grind =] lemma pqStirlingSecond_succ_succ (p q : A) (n k : ℕ) :
    pqStirlingSecond p q (n + 1) (k + 1) =
      p ^ (n - k) * q ^ k * pqStirlingSecond p q n k +
        pqInt p q (k + 1) * pqStirlingSecond p q n (k + 1) := by rfl

/-- Identification $S_{p, q}(n, k) = \mathfrak{S}_{0; 1}(n, k \mid p, q)$ in any semiring `A`. -/
theorem pqStirlingSecond_eq_genPQStirling (p q : A) (n k : ℕ) :
    pqStirlingSecond p q n k = genPQStirling 0 1 p q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [pqStirlingSecond_zero_zero]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [pqStirlingSecond_succ_succ, genPQStirling_succ_succ, ih]

/-- Vanishing of $S_{p, q}(n, k)$ above the diagonal ($n < k$) in a semiring `A`. -/
lemma pqStirlingSecond_of_lt (p q : A) {n k : ℕ} (hlt : n < k) :
    pqStirlingSecond p q n k = 0 := by
  rw [pqStirlingSecond_eq_genPQStirling]
  exact genPQStirling_of_lt 0 1 p q hlt

/-- Diagonal evaluation $S_{p, q}(n, n) = q^{\binom{n}{2}}$ in a semiring `A`. -/
@[simp, grind =] lemma pqStirlingSecond_self (p q : A) (n : ℕ) :
    pqStirlingSecond p q n n = q ^ (n.choose 2) := by
  rw [pqStirlingSecond_eq_genPQStirling, genPQStirling_self]

/-- First-column evaluation $S_{p, q}(n, 1) = 1$ for every $n \ge 1$ in a semiring `A`. -/
lemma pqStirlingSecond_one_right (p q : A) {n : ℕ} (hn : 1 ≤ n) :
    pqStirlingSecond p q n 1 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pqStirlingSecond_succ_succ, pqStirlingSecond_succ_zero, mul_zero, zero_add,
      pqInt_one_right, one_mul, ih]

/-- Every semiring homomorphism preserves `PaperLib.PQAnalogue.pqStirlingSecond`. -/
lemma map_pqStirlingSecond (f : A →+* B) (p q : A) (n k : ℕ) :
    f (pqStirlingSecond p q n k) = pqStirlingSecond (f p) (f q) n k := by
  simp only [pqStirlingSecond_eq_genPQStirling, map_genPQStirling, map_one]

/-- Specialization $S_{1, q}(n, k) = S_q(n, k)$ at $p = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqStirlingSecond_one_left (q : A) (n k : ℕ) :
    pqStirlingSecond 1 q n k = QAnalogue.qStirlingSecond q n k := by
  rw [pqStirlingSecond_eq_genPQStirling, genPQStirling_one_left_zero]

/-- Specialization $S_{1, 1}(n, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$ at $p = q = 1$ in `A`. -/
@[grind =] lemma pqStirlingSecond_one_one (n k : ℕ) :
    pqStirlingSecond (1 : A) 1 n k = (Nat.stirlingSecond n k : A) := by
  rw [pqStirlingSecond_one_left, QAnalogue.qStirlingSecond_one_left]

end PQStirlingSecondSemiring

section PQStirlingSecondCommSemiring

variable {A : Type*} [CommSemiring A]

private lemma pqInt_mul_prod_pqInt_sub (p q : A) (x k : ℕ) :
    pqInt p q x * ∏ j ∈ Finset.range k, pqInt p q (x - j) =
      q ^ k * ∏ j ∈ Finset.range (k + 1), pqInt p q (x - j) +
        p ^ (x - k) * pqInt p q k * ∏ j ∈ Finset.range k, pqInt p q (x - j) := by
  by_cases hkx : k ≤ x
  · have hx := pqInt_split p q hkx
    rw [Finset.prod_range_succ, hx, add_mul]
    ring
  · have hzero : ∏ j ∈ Finset.range k, pqInt p q (x - j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_not_ge hkx)) ?_
      simp
    rw [Finset.prod_range_succ, hzero]
    simp

/-- Wachs--White falling $(p, q)$-factorial expansion over any commutative semiring `A`:
$[x]_{p, q}^n = \sum_{k = 0}^n p^{(x - k)(n - k)} S_{p, q}(n, k)
\prod_{j = 0}^{k - 1} [x - j]_{p, q}$. -/
theorem pqInt_pow_eq_sum_pqStirlingSecond (p q : A) (x n : ℕ) :
    pqInt p q x ^ n = ∑ k ∈ Finset.range (n + 1),
      p ^ ((x - k) * (n - k)) * pqStirlingSecond p q n k *
        ∏ j ∈ Finset.range k, pqInt p q (x - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let F : ℕ → A := fun k ↦ ∏ j ∈ Finset.range k, pqInt p q (x - j)
    have hstep : pqInt p q x ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 1),
          p ^ ((x - k) * (n - k)) * pqStirlingSecond p q n k * (q ^ k * F (k + 1)) +
        ∑ k ∈ Finset.range (n + 1),
          p ^ ((x - k) * (n - k)) * pqStirlingSecond p q n k *
            (p ^ (x - k) * pqInt p q k * F k) := by
      rw [pow_succ', ih, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_left_comm, pqInt_mul_prod_pqInt_sub, mul_add]
    have hfirst :
        ∑ k ∈ Finset.range (n + 1),
            p ^ ((x - k) * (n - k)) * pqStirlingSecond p q n k * (q ^ k * F (k + 1)) =
          ∑ k ∈ Finset.range (n + 1),
            p ^ ((x - (k + 1)) * (n - k)) * (p ^ (n - k) * q ^ k * pqStirlingSecond p q n k) *
              F (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases lt_or_ge k x with hkx | hxk
      · have hexp : (x - (k + 1)) * (n - k) + (n - k) = (x - k) * (n - k) := by
          calc
            (x - (k + 1)) * (n - k) + (n - k)
              = ((x - (k + 1)) + 1) * (n - k) := by rw [add_mul, one_mul]
            _ = (x - k) * (n - k) := by rw [show x - (k + 1) + 1 = x - k by omega]
        calc
          p ^ ((x - k) * (n - k)) * pqStirlingSecond p q n k * (q ^ k * F (k + 1))
            = p ^ ((x - (k + 1)) * (n - k) + (n - k)) * q ^ k * pqStirlingSecond p q n k *
                F (k + 1) := by rw [hexp]; ring
          _ = p ^ ((x - (k + 1)) * (n - k)) * (p ^ (n - k) * q ^ k * pqStirlingSecond p q n k) *
                F (k + 1) := by rw [pow_add]; ring
      · have hzero : F (k + 1) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hxk)) ?_
          simp
        rw [hzero, mul_zero, mul_zero, mul_zero]
    have h2 := sum_range_shift_zero
      (fun k ↦ p ^ ((x - k) * (n - k)) * pqStirlingSecond p q n k *
        (p ^ (x - k) * pqInt p q k * F k)) n
      (by simp) (by rw [pqStirlingSecond_of_lt p q (Nat.lt_succ_self n), mul_zero, zero_mul])
    have hsecond :
        ∑ k ∈ Finset.range (n + 1),
            p ^ ((x - (k + 1)) * (n - (k + 1))) * pqStirlingSecond p q n (k + 1) *
              (p ^ (x - (k + 1)) * pqInt p q (k + 1) * F (k + 1)) =
          ∑ k ∈ Finset.range (n + 1),
            p ^ ((x - (k + 1)) * (n - k)) * (pqInt p q (k + 1) * pqStirlingSecond p q n (k + 1)) *
              F (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases lt_or_ge k n with hkn | hnk
      · have hexp : (x - (k + 1)) * (n - (k + 1)) + (x - (k + 1)) = (x - (k + 1)) * (n - k) := by
          calc
            (x - (k + 1)) * (n - (k + 1)) + (x - (k + 1))
              = (x - (k + 1)) * ((n - (k + 1)) + 1) := by rw [mul_add, mul_one]
            _ = (x - (k + 1)) * (n - k) := by rw [show n - (k + 1) + 1 = n - k by omega]
        calc
          p ^ ((x - (k + 1)) * (n - (k + 1))) * pqStirlingSecond p q n (k + 1) *
              (p ^ (x - (k + 1)) * pqInt p q (k + 1) * F (k + 1))
            = p ^ ((x - (k + 1)) * (n - (k + 1)) + (x - (k + 1))) *
                (pqInt p q (k + 1) * pqStirlingSecond p q n (k + 1)) * F (k + 1) := by
              rw [pow_add]; ring
          _ = p ^ ((x - (k + 1)) * (n - k)) *
                (pqInt p q (k + 1) * pqStirlingSecond p q n (k + 1)) * F (k + 1) := by rw [hexp]
      · have hlt : n < k + 1 := Nat.lt_succ_of_le hnk
        rw [pqStirlingSecond_of_lt p q hlt]
        simp
    rw [hstep, hfirst, h2, hsecond, ← Finset.sum_add_distrib,
      Finset.sum_range_succ'
        (fun k ↦ p ^ ((x - k) * (n + 1 - k)) * pqStirlingSecond p q (n + 1) k * F k) (n + 1)]
    simp only [pqStirlingSecond_succ_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, pqStirlingSecond_succ_succ]
    ring

end PQStirlingSecondCommSemiring

section PQTildeStirlingSecond

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The unshifted $(p, q)$-Stirling number of the second kind $\tilde{S}_{p, q}(n, k)$ over a
semiring `A`, defined by $\tilde{S}_{p, q}(0, 0) = 1$,
$\tilde{S}_{p, q}(0, k + 1) = \tilde{S}_{p, q}(n + 1, 0) = 0$, and
$\tilde{S}_{p, q}(n + 1, k + 1) = \tilde{S}_{p, q}(n, k) +
[k + 1]_{p, q} \tilde{S}_{p, q}(n, k + 1)$. -/
def pqTildeStirlingSecond (p q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    pqTildeStirlingSecond p q n k + pqInt p q (k + 1) * pqTildeStirlingSecond p q n (k + 1)

/-- Explicit structural unfolding of `PaperLib.PQAnalogue.pqTildeStirlingSecond` in a semiring
`A`. -/
lemma pqTildeStirlingSecond_def (p q : A) (n k : ℕ) :
    pqTildeStirlingSecond p q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        pqTildeStirlingSecond p q n k +
          pqInt p q (k + 1) * pqTildeStirlingSecond p q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base case $\tilde{S}_{p, q}(0, 0) = 1$ in a semiring `A`. -/
lemma pqTildeStirlingSecond_zero_zero (p q : A) : pqTildeStirlingSecond p q 0 0 = 1 := by rfl

/-- Boundary vanishing $\tilde{S}_{p, q}(0, k + 1) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma pqTildeStirlingSecond_zero_succ (p q : A) (k : ℕ) :
    pqTildeStirlingSecond p q 0 (k + 1) = 0 := by rfl

/-- Boundary vanishing $\tilde{S}_{p, q}(n + 1, 0) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma pqTildeStirlingSecond_succ_zero (p q : A) (n : ℕ) :
    pqTildeStirlingSecond p q (n + 1) 0 = 0 := by rfl

/-- Triangular recurrence
$\tilde{S}_{p, q}(n + 1, k + 1) = \tilde{S}_{p, q}(n, k) +
[k + 1]_{p, q} \tilde{S}_{p, q}(n, k + 1)$ in a semiring `A`. -/
@[grind =] lemma pqTildeStirlingSecond_succ_succ (p q : A) (n k : ℕ) :
    pqTildeStirlingSecond p q (n + 1) (k + 1) =
      pqTildeStirlingSecond p q n k +
        pqInt p q (k + 1) * pqTildeStirlingSecond p q n (k + 1) := by rfl

/-- Vanishing of $\tilde{S}_{p, q}(n, k)$ above the diagonal ($n < k$) in a semiring `A`. -/
lemma pqTildeStirlingSecond_of_lt (p q : A) {n k : ℕ} (hlt : n < k) :
    pqTildeStirlingSecond p q n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlt)
    exact pqTildeStirlingSecond_zero_succ p q k
  | succ n ih =>
    cases k with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ hlt
      rw [pqTildeStirlingSecond_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk), mul_zero,
        add_zero]

/-- Diagonal evaluation $\tilde{S}_{p, q}(n, n) = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqTildeStirlingSecond_self (p q : A) (n : ℕ) :
    pqTildeStirlingSecond p q n n = 1 := by
  induction n with
  | zero => exact pqTildeStirlingSecond_zero_zero p q
  | succ n ih =>
    rw [pqTildeStirlingSecond_succ_succ, ih,
      pqTildeStirlingSecond_of_lt p q (Nat.lt_succ_self n), mul_zero, add_zero]

/-- First-column evaluation $\tilde{S}_{p, q}(n, 1) = 1$ for every $n \ge 1$ in a semiring `A`.
-/
lemma pqTildeStirlingSecond_one_right (p q : A) {n : ℕ} (hn : 1 ≤ n) :
    pqTildeStirlingSecond p q n 1 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pqTildeStirlingSecond_succ_succ, pqTildeStirlingSecond_succ_zero, zero_add,
      pqInt_one_right, one_mul, ih]

/-- Every semiring homomorphism preserves `PaperLib.PQAnalogue.pqTildeStirlingSecond`. -/
lemma map_pqTildeStirlingSecond (f : A →+* B) (p q : A) (n k : ℕ) :
    f (pqTildeStirlingSecond p q n k) = pqTildeStirlingSecond (f p) (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [pqTildeStirlingSecond_succ_succ, ih, map_pqInt]

/-- Specialization $\tilde{S}_{1, q}(n, k) = \tilde{S}_q(n, k)$ at $p = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqTildeStirlingSecond_one_left (q : A) (n k : ℕ) :
    pqTildeStirlingSecond 1 q n k = QAnalogue.tildeQStirlingSecond q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [pqTildeStirlingSecond_succ_succ, ih, QAnalogue.tildeQStirlingSecond_succ_succ]

/-- Specialization $\tilde{S}_{p, 1}(n, k) = \tilde{S}_p(n, k)$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqTildeStirlingSecond_one_right_param (p : A) (n k : ℕ) :
    pqTildeStirlingSecond p 1 n k = QAnalogue.tildeQStirlingSecond p n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [pqTildeStirlingSecond_succ_succ, ih, QAnalogue.tildeQStirlingSecond_succ_succ]

/-- Specialization $\tilde{S}_{1, 1}(n, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$ at $p = q = 1$ in
`A`. -/
@[grind =] lemma pqTildeStirlingSecond_one_one (n k : ℕ) :
    pqTildeStirlingSecond (1 : A) 1 n k = (Nat.stirlingSecond n k : A) := by
  rw [pqTildeStirlingSecond_one_left, QAnalogue.tildeQStirlingSecond_one_left]

end PQTildeStirlingSecond

section PQTildeStirlingSecondComm

/-- Parameter symmetry $\tilde{S}_{p, q}(n, k) = \tilde{S}_{q, p}(n, k)$ in a commutative
semiring `A`. -/
lemma pqTildeStirlingSecond_comm {A : Type*} [CommSemiring A] (p q : A) (n k : ℕ) :
    pqTildeStirlingSecond p q n k = pqTildeStirlingSecond q p n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [pqTildeStirlingSecond_succ_succ, ih, pqInt_comm]

end PQTildeStirlingSecondComm

section PQTildeStirlingSecondCommRing

variable {A : Type*} [CommRing A]

/-- Polynomial falling-basis expansion over any commutative ring `A`:
$y^n = \sum_{k = 0}^n \tilde{S}_{p, q}(n, k) \prod_{j = 0}^{k - 1} (y - [j]_{p, q})$. -/
theorem pow_eq_sum_pqTildeStirlingSecond (p q y : A) (n : ℕ) :
    y ^ n = ∑ k ∈ Finset.range (n + 1),
      pqTildeStirlingSecond p q n k * ∏ j ∈ Finset.range k, (y - pqInt p q j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let P : ℕ → A := fun k ↦ ∏ j ∈ Finset.range k, (y - pqInt p q j)
    have hstep : y ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 1), pqTildeStirlingSecond p q n k * P (k + 1) +
        ∑ k ∈ Finset.range (n + 1), pqTildeStirlingSecond p q n k * (pqInt p q k * P k) := by
      rw [pow_succ', ih, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show P (k + 1) = P k * (y - pqInt p q k) from Finset.prod_range_succ _ k]
      ring
    have h2 := sum_range_shift_zero
      (fun k ↦ pqTildeStirlingSecond p q n k * (pqInt p q k * P k)) n
      (by simp) (by rw [pqTildeStirlingSecond_of_lt p q (Nat.lt_succ_self n), zero_mul])
    rw [hstep, h2, ← Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun k ↦ pqTildeStirlingSecond p q (n + 1) k * P k) (n + 1)]
    simp only [pqTildeStirlingSecond_succ_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pqTildeStirlingSecond_succ_succ]
    ring

/-- Unshifted falling $(p, q)$-factorial expansion at $y = [x]_{p, q}$ over a commutative ring `A`:
$[x]_{p, q}^n = \sum_{k = 0}^n \tilde{S}_{p, q}(n, k)
\prod_{j = 0}^{k - 1} ([x]_{p, q} - [j]_{p, q})$. -/
theorem pqInt_pow_eq_sum_pqTildeStirlingSecond (p q : A) (x n : ℕ) :
    pqInt p q x ^ n = ∑ k ∈ Finset.range (n + 1),
      pqTildeStirlingSecond p q n k * ∏ j ∈ Finset.range k, (pqInt p q x - pqInt p q j) :=
  pow_eq_sum_pqTildeStirlingSecond p q (pqInt p q x) n

end PQTildeStirlingSecondCommRing

/-! ### $(p, q)$-Cycle numbers -/

section PQCycleSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The deformed $(p, q)$-cycle number $\hat{c}_{p, q}(n, k)$ in a semiring `A`, defined
recursively by $\hat{c}_{p, q}(0, 0) = 1$,
$\hat{c}_{p, q}(0, k + 1) = \hat{c}_{p, q}(n + 1, 0) = 0$, and
$\hat{c}_{p, q}(n + 1, k + 1) = p^{n - k} q^n \hat{c}_{p, q}(n, k) +
[n]_{p, q} \hat{c}_{p, q}(n, k + 1)$. -/
def pqCycleHat (p q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    p ^ (n - k) * q ^ n * pqCycleHat p q n k + pqInt p q n * pqCycleHat p q n (k + 1)

/-- Explicit structural unfolding of `PaperLib.PQAnalogue.pqCycleHat` in a semiring `A`. -/
lemma pqCycleHat_def (p q : A) (n k : ℕ) :
    pqCycleHat p q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        p ^ (n - k) * q ^ n * pqCycleHat p q n k + pqInt p q n * pqCycleHat p q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base case $\hat{c}_{p, q}(0, 0) = 1$ in a semiring `A`. -/
lemma pqCycleHat_zero_zero (p q : A) : pqCycleHat p q 0 0 = 1 := by rfl

/-- Boundary vanishing $\hat{c}_{p, q}(0, k + 1) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma pqCycleHat_zero_succ (p q : A) (k : ℕ) :
    pqCycleHat p q 0 (k + 1) = 0 := by rfl

/-- Boundary vanishing $\hat{c}_{p, q}(n + 1, 0) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma pqCycleHat_succ_zero (p q : A) (n : ℕ) :
    pqCycleHat p q (n + 1) 0 = 0 := by rfl

/-- Triangular recurrence
$\hat{c}_{p, q}(n + 1, k + 1) = p^{n - k} q^n \hat{c}_{p, q}(n, k) +
[n]_{p, q} \hat{c}_{p, q}(n, k + 1)$ in a semiring `A`. -/
@[grind =] lemma pqCycleHat_succ_succ (p q : A) (n k : ℕ) :
    pqCycleHat p q (n + 1) (k + 1) =
      p ^ (n - k) * q ^ n * pqCycleHat p q n k + pqInt p q n * pqCycleHat p q n (k + 1) := by rfl

/-- Identification $\hat{c}_{p, q}(n, k) = \mathfrak{S}_{1; 1}(n, k \mid p, q)$ in any semiring
`A`. -/
theorem pqCycleHat_eq_genPQStirling (p q : A) (n k : ℕ) :
    pqCycleHat p q n k = genPQStirling 1 1 p q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [pqCycleHat_zero_zero]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pqCycleHat_succ_succ, genPQStirling_succ_succ, ih k, ih (k + 1)]
      simp only [one_mul]
      rcases le_or_gt k n with hkn | hnk
      · rw [show n - k + k = n by omega]
        rcases eq_or_lt_of_le hkn with rfl | hklt
        · rw [genPQStirling_of_lt 1 1 p q (Nat.lt_succ_self _), mul_zero, mul_zero]
        · rw [show n - (k + 1) + (k + 1) = n by omega]
      · rw [genPQStirling_of_lt 1 1 p q hnk,
          genPQStirling_of_lt 1 1 p q (Nat.lt_succ_of_lt hnk)]
        simp

/-- Vanishing of $\hat{c}_{p, q}(n, k)$ above the diagonal ($n < k$) in a semiring `A`. -/
lemma pqCycleHat_of_lt (p q : A) {n k : ℕ} (hlt : n < k) : pqCycleHat p q n k = 0 := by
  rw [pqCycleHat_eq_genPQStirling]
  exact genPQStirling_of_lt 1 1 p q hlt

/-- Diagonal evaluation $\hat{c}_{p, q}(n, n) = q^{\binom{n}{2}}$ in a semiring `A`. -/
@[simp, grind =] lemma pqCycleHat_self (p q : A) (n : ℕ) :
    pqCycleHat p q n n = q ^ (n.choose 2) := by
  rw [pqCycleHat_eq_genPQStirling, genPQStirling_self]

/-- Low-degree evaluation $\hat{c}_{p, q}(2, 2) = q$ in a semiring `A`. -/
lemma pqCycleHat_two_two (p q : A) : pqCycleHat p q 2 2 = q := by
  rw [pqCycleHat_self, show Nat.choose 2 2 = 1 from rfl, pow_one]

/-- First-column step recurrence
$\hat{c}_{p, q}(n + 2, 1) = [n + 1]_{p, q} \hat{c}_{p, q}(n + 1, 1)$ in any semiring `A`. -/
lemma pqCycleHat_succ_succ_one (p q : A) (n : ℕ) :
    pqCycleHat p q (n + 2) 1 = pqInt p q (n + 1) * pqCycleHat p q (n + 1) 1 := by
  rw [pqCycleHat_succ_succ, pqCycleHat_succ_zero, mul_zero, zero_add]

/-- Every semiring homomorphism preserves `PaperLib.PQAnalogue.pqCycleHat`. -/
lemma map_pqCycleHat (f : A →+* B) (p q : A) (n k : ℕ) :
    f (pqCycleHat p q n k) = pqCycleHat (f p) (f q) n k := by
  simp only [pqCycleHat_eq_genPQStirling, map_genPQStirling, map_one]

/-- Specialization $\hat{c}_{1, 1}(n, k) = \genfrac{[}{]}{0pt}{}{n}{k}$ at $p = q = 1$ in `A`. -/
@[grind =] lemma pqCycleHat_one_one (n k : ℕ) :
    pqCycleHat (1 : A) 1 n k = (Nat.stirlingFirst n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pqCycleHat_succ_succ, one_pow, one_pow, one_mul, one_mul, ih k, ih (k + 1),
        pqInt_one_one, Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, add_comm]

/-- The standard elementary-symmetric $(p, q)$-cycle number $c_{p, q}(n, k)$ in a semiring `A`,
defined recursively by $c_{p, q}(0, 0) = 1$,
$c_{p, q}(0, k + 1) = c_{p, q}(n + 1, 0) = 0$, and
$c_{p, q}(n + 1, k + 1) = c_{p, q}(n, k) + [n]_{p, q} c_{p, q}(n, k + 1)$. -/
def pqCycleStd (p q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => pqCycleStd p q n k + pqInt p q n * pqCycleStd p q n (k + 1)

/-- Explicit structural unfolding of `PaperLib.PQAnalogue.pqCycleStd` in a semiring `A`. -/
lemma pqCycleStd_def (p q : A) (n k : ℕ) :
    pqCycleStd p q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 => pqCycleStd p q n k + pqInt p q n * pqCycleStd p q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base case $c_{p, q}(0, 0) = 1$ in a semiring `A`. -/
lemma pqCycleStd_zero_zero (p q : A) : pqCycleStd p q 0 0 = 1 := by rfl

/-- Boundary vanishing $c_{p, q}(0, k + 1) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma pqCycleStd_zero_succ (p q : A) (k : ℕ) :
    pqCycleStd p q 0 (k + 1) = 0 := by rfl

/-- Boundary vanishing $c_{p, q}(n + 1, 0) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma pqCycleStd_succ_zero (p q : A) (n : ℕ) :
    pqCycleStd p q (n + 1) 0 = 0 := by rfl

/-- Triangular recurrence
$c_{p, q}(n + 1, k + 1) = c_{p, q}(n, k) + [n]_{p, q} c_{p, q}(n, k + 1)$ in a semiring `A`. -/
@[grind =] lemma pqCycleStd_succ_succ (p q : A) (n k : ℕ) :
    pqCycleStd p q (n + 1) (k + 1) =
      pqCycleStd p q n k + pqInt p q n * pqCycleStd p q n (k + 1) := by rfl

/-- Vanishing of $c_{p, q}(n, k)$ above the diagonal ($n < k$) in a semiring `A`. -/
lemma pqCycleStd_of_lt (p q : A) {n k : ℕ} (hlt : n < k) : pqCycleStd p q n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlt)
    exact pqCycleStd_zero_succ p q k
  | succ n ih =>
    cases k with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ hlt
      rw [pqCycleStd_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk), mul_zero, add_zero]

/-- Diagonal evaluation $c_{p, q}(n, n) = 1$ in a semiring `A`. -/
@[simp, grind =] lemma pqCycleStd_self (p q : A) (n : ℕ) : pqCycleStd p q n n = 1 := by
  induction n with
  | zero => exact pqCycleStd_zero_zero p q
  | succ n ih =>
    rw [pqCycleStd_succ_succ, ih, pqCycleStd_of_lt p q (Nat.lt_succ_self n), mul_zero, add_zero]

/-- Low-degree evaluation $c_{p, q}(2, 2) = 1$ in a semiring `A`. -/
lemma pqCycleStd_two_two (p q : A) : pqCycleStd p q 2 2 = 1 := pqCycleStd_self p q 2

/-- First-column step recurrence
$c_{p, q}(n + 2, 1) = [n + 1]_{p, q} c_{p, q}(n + 1, 1)$ in any semiring `A`. -/
lemma pqCycleStd_succ_succ_one (p q : A) (n : ℕ) :
    pqCycleStd p q (n + 2) 1 = pqInt p q (n + 1) * pqCycleStd p q (n + 1) 1 := by
  rw [pqCycleStd_succ_succ, pqCycleStd_succ_zero, zero_add]

/-- Every semiring homomorphism preserves `PaperLib.PQAnalogue.pqCycleStd`. -/
lemma map_pqCycleStd (f : A →+* B) (p q : A) (n k : ℕ) :
    f (pqCycleStd p q n k) = pqCycleStd (f p) (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [pqCycleStd_succ_succ, ih, map_pqInt]

/-- Specialization $c_{1, 1}(n, k) = \genfrac{[}{]}{0pt}{}{n}{k}$ at $p = q = 1$ in `A`. -/
@[grind =] lemma pqCycleStd_one_one (n k : ℕ) :
    pqCycleStd (1 : A) 1 n k = (Nat.stirlingFirst n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pqCycleStd_succ_succ, ih k, ih (k + 1), pqInt_one_one, Nat.stirlingFirst_succ_succ,
        Nat.cast_add, Nat.cast_mul, add_comm]

end PQCycleSemiring

section PQCycleCommSemiring

variable {A : Type*} [CommSemiring A]

/-- First-column evaluation $\hat{c}_{p, q}(n, 1) = [n - 1]_{p, q}!$ for $n \ge 1$ in a
commutative semiring `A`. -/
lemma pqCycleHat_one_right (p q : A) {n : ℕ} (hn : 1 ≤ n) :
    pqCycleHat p q n 1 = pqFactorial p q (n - 1) := by
  rw [pqCycleHat_eq_genPQStirling, genPQStirling_one_right 1 1 p q hn, one_pow, one_mul,
    pqFactorial_eq_prod_range]
  simp

/-- First-column evaluation $c_{p, q}(n, 1) = [n - 1]_{p, q}!$ for $n \ge 1$ in a commutative
semiring `A`. -/
lemma pqCycleStd_one_right (p q : A) {n : ℕ} (hn : 1 ≤ n) :
    pqCycleStd p q n 1 = pqFactorial p q (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_sub_cancel, pqCycleStd_succ_succ_one, ih, Nat.add_sub_cancel, pqFactorial_succ,
      mul_comm]

/-- Parameter symmetry $c_{p, q}(n, k) = c_{q, p}(n, k)$ in a commutative semiring `A`. -/
lemma pqCycleStd_comm (p q : A) (n k : ℕ) : pqCycleStd p q n k = pqCycleStd q p n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [pqCycleStd_succ_succ, ih, pqInt_comm]

/-- Polynomial product generating formula for elementary-symmetric $(p, q)$-cycle numbers over any
commutative semiring `A`:
$\prod_{i = 0}^{n - 1} (y + [i]_{p, q}) = \sum_{k = 0}^n c_{p, q}(n, k) y^k$. -/
theorem prod_add_pqInt_eq_sum_pqCycleStd (p q y : A) (n : ℕ) :
    ∏ i ∈ Finset.range n, (y + pqInt p q i) =
      ∑ k ∈ Finset.range (n + 1), pqCycleStd p q n k * y ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : pqInt p q n * pqCycleStd p q n 0 * y ^ 0 = 0 := by
      cases n <;> simp
    have h2 := sum_range_shift_zero (fun k ↦ pqInt p q n * pqCycleStd p q n k * y ^ k) n h0
      (by rw [pqCycleStd_of_lt p q (Nat.lt_succ_self n), mul_zero, zero_mul])
    rw [Finset.prod_range_succ, ih, Finset.sum_mul,
      Finset.sum_range_succ' (fun k ↦ pqCycleStd p q (n + 1) k * y ^ k) (n + 1)]
    simp only [pqCycleStd_succ_zero, zero_mul, add_zero]
    calc
      ∑ k ∈ Finset.range (n + 1), pqCycleStd p q n k * y ^ k * (y + pqInt p q n)
        = (∑ k ∈ Finset.range (n + 1), pqCycleStd p q n k * y ^ (k + 1)) +
            ∑ k ∈ Finset.range (n + 1), pqInt p q n * pqCycleStd p q n k * y ^ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ']
          ring
      _ = (∑ k ∈ Finset.range (n + 1), pqCycleStd p q n k * y ^ (k + 1)) +
            ∑ k ∈ Finset.range (n + 1), pqInt p q n * pqCycleStd p q n (k + 1) * y ^ (k + 1) := by
          rw [h2]
      _ = ∑ k ∈ Finset.range (n + 1), pqCycleStd p q (n + 1) (k + 1) * y ^ (k + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pqCycleStd_succ_succ]
          ring

end PQCycleCommSemiring

section PQCycleCommRing

variable {A : Type*} [CommRing A]

/-- Alternating falling product expansion for elementary-symmetric $(p, q)$-cycle numbers over any
commutative ring `A`:
$\prod_{i = 0}^{n - 1} (y - [i]_{p, q}) = \sum_{k = 0}^n (-1)^{n - k} c_{p, q}(n, k) y^k$. -/
theorem prod_sub_pqInt_eq_sum_pqCycleStd (p q y : A) (n : ℕ) :
    ∏ i ∈ Finset.range n, (y - pqInt p q i) =
      ∑ k ∈ Finset.range (n + 1), (-1 : A) ^ (n - k) * pqCycleStd p q n k * y ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : -(pqInt p q n * ((-1 : A) ^ (n - 0) * pqCycleStd p q n 0 * y ^ 0)) = 0 := by
      cases n <;> simp
    have h2 := sum_range_shift_zero
      (fun k ↦ -(pqInt p q n * ((-1 : A) ^ (n - k) * pqCycleStd p q n k * y ^ k))) n h0
      (by rw [pqCycleStd_of_lt p q (Nat.lt_succ_self n), mul_zero, zero_mul, mul_zero, neg_zero])
    have hneg :
        ∑ k ∈ Finset.range (n + 1),
            -(pqInt p q n * ((-1 : A) ^ (n - (k + 1)) * pqCycleStd p q n (k + 1) * y ^ (k + 1))) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : A) ^ (n - k) * (pqInt p q n * pqCycleStd p q n (k + 1)) * y ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases lt_or_ge k n with hkn | hnk
      · have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · rw [pqCycleStd_of_lt p q (Nat.lt_succ_of_le hnk)]
        simp
    rw [Finset.prod_range_succ, ih, Finset.sum_mul,
      Finset.sum_range_succ'
        (fun k ↦ (-1 : A) ^ (n + 1 - k) * pqCycleStd p q (n + 1) k * y ^ k) (n + 1)]
    simp only [pqCycleStd_succ_zero, mul_zero, zero_mul, add_zero]
    calc
      ∑ k ∈ Finset.range (n + 1),
          (-1 : A) ^ (n - k) * pqCycleStd p q n k * y ^ k * (y - pqInt p q n)
        = (∑ k ∈ Finset.range (n + 1),
            (-1 : A) ^ (n - k) * pqCycleStd p q n k * y ^ (k + 1)) +
          ∑ k ∈ Finset.range (n + 1),
            -(pqInt p q n * ((-1 : A) ^ (n - k) * pqCycleStd p q n k * y ^ k)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ']
          ring
      _ = (∑ k ∈ Finset.range (n + 1),
            (-1 : A) ^ (n - k) * pqCycleStd p q n k * y ^ (k + 1)) +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : A) ^ (n - k) * (pqInt p q n * pqCycleStd p q n (k + 1)) * y ^ (k + 1) := by
          rw [h2, hneg]
      _ = ∑ k ∈ Finset.range (n + 1),
            (-1 : A) ^ (n + 1 - (k + 1)) * pqCycleStd p q (n + 1) (k + 1) * y ^ (k + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.succ_sub_succ_eq_sub, pqCycleStd_succ_succ]
          ring

open scoped Polynomial in
/-- Orthogonality between unshifted $(p, q)$-Stirling numbers of the second kind and signed
elementary-symmetric $(p, q)$-cycle numbers over any commutative ring `A`. -/
theorem sum_pqTildeStirlingSecond_mul_signed_pqCycleStd (p q : A) (n m : ℕ) :
    ∑ k ∈ Finset.Icc m n,
      (-1 : A) ^ (k - m) * pqTildeStirlingSecond p q n k * pqCycleStd p q k m =
      if n = m then 1 else 0 := by
  have hpoly := pow_eq_sum_pqTildeStirlingSecond (Polynomial.C p) (Polynomial.C q) Polynomial.X n
  have hterm : ∀ k : ℕ,
      pqTildeStirlingSecond (Polynomial.C p) (Polynomial.C q) n k *
          ∏ j ∈ Finset.range k, (Polynomial.X - pqInt (Polynomial.C p) (Polynomial.C q) j) =
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C
            (pqTildeStirlingSecond p q n k * ((-1 : A) ^ (k - j) * pqCycleStd p q k j)) *
            Polynomial.X ^ j := by
    intro k
    have hprod :=
      prod_sub_pqInt_eq_sum_pqCycleStd (Polynomial.C p) (Polynomial.C q) Polynomial.X k
    have hC1 : pqTildeStirlingSecond (Polynomial.C p) (Polynomial.C q) n k =
        Polynomial.C (pqTildeStirlingSecond p q n k) :=
      (map_pqTildeStirlingSecond Polynomial.C p q n k).symm
    rw [hprod, hC1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hC2 : pqCycleStd (Polynomial.C p) (Polynomial.C q) k j =
        Polynomial.C (pqCycleStd p q k j) :=
      (map_pqCycleStd Polynomial.C p q k j).symm
    have hneg : (-1 : A[X]) ^ (k - j) = Polynomial.C ((-1 : A) ^ (k - j)) := by
      simp
    rw [hC2, hneg, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
  simp_rw [hterm] at hpoly
  have hcoeff := congrArg (fun f : A[X] ↦ f.coeff m) hpoly
  rw [Polynomial.coeff_X_pow, coeff_finset_sum] at hcoeff
  simp_rw [coeff_finset_sum, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff] at hcoeff
  rw [if_congr (eq_comm (a := m) (b := n)) rfl rfl] at hcoeff
  rw [hcoeff]
  by_cases hmn : m ≤ n
  · rw [← Finset.sum_filter (p := fun k ↦ m ≤ k)]
    have hfilt : (Finset.range (n + 1)).filter (fun k ↦ m ≤ k) = Finset.Icc m n := by
      ext k
      simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, and_comm]
    rw [hfilt]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · rw [Finset.Icc_eq_empty hmn, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

end PQCycleCommRing

/-! ### Low-degree evaluations and concrete witness -/

section ConcreteWitness

section CommSemiringEval

variable {A : Type*} [CommSemiring A]

/-- Evaluation $S_{p, q}(3, 2) = 2 p q + q^2$ in any commutative semiring `A`. -/
lemma pqStirlingSecond_three_two (p q : A) :
    pqStirlingSecond p q 3 2 = 2 * p * q + q ^ 2 := by
  rw [pqStirlingSecond_succ_succ, pqStirlingSecond_one_right p q (by omega),
    pqStirlingSecond_self, show Nat.choose 2 2 = 1 from rfl, pow_one, pqInt_two_right]
  ring

/-- Evaluation $\mathfrak{S}_{2; h}(3, 2 \mid p, q) = h (p q^3 + p q + q^2)$ in any commutative
semiring `A`. -/
lemma genPQStirling_two_three_two (h p q : A) :
    genPQStirling 2 h p q 3 2 = h * (p * q ^ 3 + p * q + q ^ 2) := by
  have h21 : genPQStirling 2 h p q 2 1 = h := by
    rw [genPQStirling_one_right 2 h p q (by omega)]
    simp
  rw [genPQStirling_succ_succ, h21, genPQStirling_self, show Nat.choose 2 2 = 1 from rfl,
    pow_one, pqInt_two_right]
  ring

/-- Evaluation $\hat{c}_{p, q}(3, 2) = p q^2 + p q + q^2$ in any commutative semiring `A`. -/
lemma pqCycleHat_three_two (p q : A) : pqCycleHat p q 3 2 = p * q ^ 2 + p * q + q ^ 2 := by
  have h21 : pqCycleHat p q 2 1 = 1 := by
    rw [pqCycleHat_one_right p q (by omega)]
    simp
  rw [pqCycleHat_succ_succ, h21, pqCycleHat_two_two, pqInt_two_right]
  ring

/-- Evaluation $c_{p, q}(3, 2) = 1 + p + q$ in any commutative semiring `A`. -/
lemma pqCycleStd_three_two (p q : A) : pqCycleStd p q 3 2 = 1 + p + q := by
  have h21 : pqCycleStd p q 2 1 = 1 := by
    rw [pqCycleStd_one_right p q (by omega)]
    simp
  rw [pqCycleStd_succ_succ, h21, pqCycleStd_two_two, pqInt_two_right]
  ring

end CommSemiringEval

-- Concrete non-vacuity and separation witness over `ℤ`.
example :
    pqStirlingSecond (2 : ℤ) 3 3 2 = 21 ∧
      genPQStirling 2 (1 : ℤ) 2 3 3 2 = 69 ∧
      pqCycleHat (2 : ℤ) 3 3 2 = 33 ∧
      pqCycleStd (2 : ℤ) 3 3 2 = 6 ∧
      pqCycleHat (1 : ℤ) 2 2 2 ≠ pqCycleStd (1 : ℤ) 2 2 2 ∧
      pqCycleHat (2 : ℤ) 3 3 2 ≠ pqCycleStd (2 : ℤ) 3 3 2 := by
  rw [pqStirlingSecond_three_two, genPQStirling_two_three_two, pqCycleHat_three_two,
    pqCycleStd_three_two, pqCycleHat_two_two, pqCycleStd_two_two]
  norm_num

end ConcreteWitness

end PaperLib.PQAnalogue
