/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.RingTheory.WeylAlgebra.Hypergeometric

import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Katriel Normal Ordering and Stirling Expansions of Euler Powers

This module establishes Katriel's normal-ordering formulas, unsigned Stirling expansions of
balanced anti-normal powers, the general Leibniz--rook normal-ordering expansion of $d_i^n x_i^m$,
and the inverse signed-Stirling expansion of balanced normal-ordered monomials $x_i^n d_i^n$ in
powers of the Euler element $x_i d_i$:

- Over any associative unital semiring $A$, the left and right Euler step identities on balanced
  normal-ordered monomials (`PaperLib.IsWeylPair.euler_mul_x_pow_mul_d_pow`,
  `PaperLib.IsWeylPair.x_pow_mul_d_pow_mul_euler`,
  `PaperLib.IsWeylPair.commute_euler_x_pow_mul_d_pow`), Katriel's Stirling-second expansions of
  $(x_i d_i)^n$ and $(d_i x_i)^n$ (`PaperLib.IsWeylPair.euler_pow_eq_sum_stirlingSecond_nsmul`,
  `PaperLib.IsWeylPair.euler_pow_eq_sum_stirlingSecond`,
  `PaperLib.IsWeylPair.d_mul_x_pow_eq_sum_stirlingSecond`), unsigned Stirling-first expansions of
  $d_i^n x_i^n$ in powers of $d_i x_i$ and $x_i d_i$
  (`PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_stirlingFirst`,
  `PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_stirlingFirst_euler`), and the binomial-factorial
  normal ordering of $d_i^n x_i^m$ (`PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_min_choose`,
  `PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_choose`).
- Over any associative unital ring $A$, the inverse expansion of $x_i^n d_i^n$ in Euler powers
  $(x_i d_i)^k$ via signed Stirling numbers of the first kind
  (`PaperLib.IsWeylPair.x_pow_mul_d_pow_eq_sum_signedStirlingFirst_zsmul`,
  `PaperLib.IsWeylPair.x_pow_mul_d_pow_eq_sum_signedStirlingFirst`).
- Canonical specializations to `WeylAlgebra k σ` and `WeylAlgebra R σ` together with private
  non-commutative verifications over `WeylAlgebra ℕ Unit` and `WeylAlgebra ℤ Unit`.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.IsWeylPair.euler_mul_x_pow_mul_d_pow`,
  `PaperLib.IsWeylPair.x_pow_mul_d_pow_mul_euler`,
  `PaperLib.IsWeylPair.commute_euler_x_pow_mul_d_pow`: Euler step and commutativity identities on
  balanced normal-ordered monomials $x_i^k d_i^k$ over `[Semiring A]`.
- `PaperLib.IsWeylPair.euler_pow_eq_sum_stirlingSecond_nsmul`,
  `PaperLib.IsWeylPair.euler_pow_eq_sum_stirlingSecond`,
  `PaperLib.IsWeylPair.d_mul_x_pow_eq_sum_stirlingSecond_nsmul`,
  `PaperLib.IsWeylPair.d_mul_x_pow_eq_sum_stirlingSecond`: Katriel normal-ordering expansions of
  $(x_i d_i)^n$ and $(d_i x_i)^n$ over `[Semiring A]`.
- `PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_stirlingFirst_nsmul`,
  `PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_stirlingFirst`,
  `PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_stirlingFirst_euler_nsmul`,
  `PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_stirlingFirst_euler`,
  `PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_min_choose`,
  `PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_choose`: unsigned Stirling-first and general
  binomial-factorial normal-ordering formulas for $d_i^n x_i^n$ and $d_i^n x_i^m$ over
  `[Semiring A]`.
- `PaperLib.IsWeylPair.x_pow_mul_d_pow_eq_sum_signedStirlingFirst_zsmul`,
  `PaperLib.IsWeylPair.x_pow_mul_d_pow_eq_sum_signedStirlingFirst`: inverse signed-Stirling
  expansion of $x_i^n d_i^n$ in Euler powers $(x_i d_i)^k$ over `[Ring A]`.
- `PaperLib.WeylAlgebra.eulerOp_mul_X_pow_mul_D_pow`,
  `PaperLib.WeylAlgebra.X_pow_mul_D_pow_mul_eulerOp`,
  `PaperLib.WeylAlgebra.commute_eulerOp_X_pow_mul_D_pow`,
  `PaperLib.WeylAlgebra.eulerOp_pow_eq_sum_stirlingSecond_nsmul`,
  `PaperLib.WeylAlgebra.eulerOp_pow_eq_sum_stirlingSecond`,
  `PaperLib.WeylAlgebra.D_mul_X_pow_eq_sum_stirlingSecond`,
  `PaperLib.WeylAlgebra.D_pow_mul_X_pow_eq_sum_stirlingFirst`,
  `PaperLib.WeylAlgebra.D_pow_mul_X_pow_eq_sum_stirlingFirst_eulerOp`,
  `PaperLib.WeylAlgebra.D_pow_mul_X_pow_eq_sum_min_choose`,
  `PaperLib.WeylAlgebra.D_pow_mul_X_pow_eq_sum_choose`,
  `PaperLib.WeylAlgebra.X_pow_mul_D_pow_eq_sum_signedStirlingFirst_zsmul`,
  `PaperLib.WeylAlgebra.X_pow_mul_D_pow_eq_sum_signedStirlingFirst`: universal `WeylAlgebra`
  specializations.

## References

- [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), 2nd ed., Cambridge
  Studies in Advanced Mathematics 49, Cambridge University Press, Ch. 1 (Sections 1.4 and 1.9),
  ISBN 978-1-107-60262-5.
- [D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*][knuth1997]
  (1997), 3rd ed., Addison-Wesley, Reading, MA, Section 1.2.6 (Binomial coefficients and Stirling
  numbers), ISBN 0-201-89683-4, Zbl 0895.68055.
- [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. II,
  Section 1, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

weyl algebra, normal ordering, katriel formula, stirling numbers, euler operator
-/

public section

open WeylAlgebra (X D eulerOp eulerOp_def isWeylPair_X_D
  X_smul_mvPolynomial_eq D_smul_mvPolynomial_eq eulerOp_smul_mvPolynomial)

namespace PaperLib

/-! ### Katriel normal ordering and unsigned Stirling expansions over semirings -/

section WeylPairSemiring

variable {A σ : Type*} [Semiring A]

private theorem sum_range_shift_of_eq_zero {M : Type*} [AddCommMonoid M]
    (n : ℕ) (a : ℕ → ℕ) (f : ℕ → M) (ha : a (n + 1) = 0) :
    ∑ k ∈ Finset.range (n + 1), a k • f k =
      a 0 • f 0 + ∑ k ∈ Finset.range (n + 1), a (k + 1) • f (k + 1) := by
  have htop : a (n + 1) • f (n + 1) = 0 := by rw [ha, zero_smul]
  rw [← add_zero (∑ k ∈ Finset.range (n + 1), a k • f k), ← htop,
    ← Finset.sum_range_succ (fun k ↦ a k • f k) (n + 1), Finset.sum_range_succ', add_comm]

private theorem sum_range_step_mul (n : ℕ) (c α : ℕ → ℕ) (f : ℕ → A) (b : A)
    (hstep : ∀ k, f k * b = f (k + 1) + α k • f k) (htop : c (n + 1) * α (n + 1) = 0) :
    (∑ k ∈ Finset.range (n + 1), c k • f k) * b =
      (c 0 * α 0) • f 0 +
        ∑ k ∈ Finset.range (n + 1), (α (k + 1) * c (k + 1) + c k) • f (k + 1) := by
  rw [Finset.sum_mul]
  simp_rw [smul_mul_assoc, hstep, smul_add, Finset.sum_add_distrib, smul_smul]
  rw [sum_range_shift_of_eq_zero n (fun k ↦ c k * α k) f htop, add_comm, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_smul, mul_comm (c (k + 1))]

namespace IsWeylPair

/-- Left Euler step on balanced normal-ordered monomials in any semiring `A`:
$(x_i d_i)(x_i^k d_i^k) = x_i^{k + 1} d_i^{k + 1} + k \cdot (x_i^k d_i^k)$. -/
theorem euler_mul_x_pow_mul_d_pow {x d : σ → A} (h : IsWeylPair x d) (i : σ) (k : ℕ) :
    (x i * d i) * (x i ^ k * d i ^ k) =
      x i ^ (k + 1) * d i ^ (k + 1) + k • (x i ^ k * d i ^ k) := by
  calc
    (x i * d i) * (x i ^ k * d i ^ k)
      = ((x i * d i) * x i ^ k) * d i ^ k := (mul_assoc _ _ _).symm
    _ = (x i ^ k * (x i * d i + (k : A))) * d i ^ k := by rw [h.euler_mul_x_pow i k]
    _ = x i ^ (k + 1) * d i ^ (k + 1) + k • (x i ^ k * d i ^ k) := by
          rw [mul_add, add_mul, mul_assoc (x i ^ k) (x i * d i) (d i ^ k),
            mul_assoc (x i) (d i) (d i ^ k), ← pow_succ' (d i) k,
            ← mul_assoc (x i ^ k) (x i) (d i ^ (k + 1)), ← pow_succ (x i) k,
            ← (Nat.cast_commute k (x i ^ k)).eq, mul_assoc (k : A) (x i ^ k) (d i ^ k),
            nsmul_eq_mul]

/-- Right Euler step on balanced normal-ordered monomials in any semiring `A`:
$(x_i^k d_i^k)(x_i d_i) = x_i^{k + 1} d_i^{k + 1} + k \cdot (x_i^k d_i^k)$. -/
theorem x_pow_mul_d_pow_mul_euler {x d : σ → A} (h : IsWeylPair x d) (i : σ) (k : ℕ) :
    (x i ^ k * d i ^ k) * (x i * d i) =
      x i ^ (k + 1) * d i ^ (k + 1) + k • (x i ^ k * d i ^ k) := by
  calc
    (x i ^ k * d i ^ k) * (x i * d i)
      = x i ^ k * (d i ^ k * (x i * d i)) := mul_assoc _ _ _
    _ = (x i ^ k * (x i * d i + (k : A))) * d i ^ k := by
          rw [h.d_pow_mul_euler i k, ← mul_assoc]
    _ = (x i * d i) * (x i ^ k * d i ^ k) := by
          rw [← h.euler_mul_x_pow i k, mul_assoc]
    _ = x i ^ (k + 1) * d i ^ (k + 1) + k • (x i ^ k * d i ^ k) :=
          euler_mul_x_pow_mul_d_pow h i k

/-- In any semiring `A`, the Euler element $x_i d_i$ commutes with every balanced normal-ordered
monomial $x_i^k d_i^k$. -/
theorem commute_euler_x_pow_mul_d_pow {x d : σ → A} (h : IsWeylPair x d) (i : σ) (k : ℕ) :
    Commute (x i * d i) (x i ^ k * d i ^ k) := by
  change (x i * d i) * (x i ^ k * d i ^ k) = (x i ^ k * d i ^ k) * (x i * d i)
  rw [euler_mul_x_pow_mul_d_pow h i k, x_pow_mul_d_pow_mul_euler h i k]

/-- **Katriel's normal-ordering formula** (`ℕ`-scalar form): in any semiring `A`,
$(x_i d_i)^n = \sum_{k = 0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} \cdot (x_i^k d_i^k)$. -/
theorem euler_pow_eq_sum_stirlingSecond_nsmul {x d : σ → A} (h : IsWeylPair x d) (i : σ)
    (n : ℕ) :
    (x i * d i) ^ n =
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k • (x i ^ k * d i ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htop : Nat.stirlingSecond n (n + 1) * (n + 1) = 0 := by
      rw [Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self, zero_mul]
    rw [pow_succ, ih, sum_range_step_mul n (Nat.stirlingSecond n) id _ (x i * d i)
      (x_pow_mul_d_pow_mul_euler h i) htop]
    simp only [id_eq, mul_zero, zero_smul, zero_add]
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.stirlingSecond_succ_zero, zero_smul, add_zero, Nat.stirlingSecond_succ_succ]

/-- **Katriel's normal-ordering formula**: in any semiring `A`,
$(x_i d_i)^n = \sum_{k = 0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} x_i^k d_i^k$. -/
theorem euler_pow_eq_sum_stirlingSecond {x d : σ → A} (h : IsWeylPair x d) (i : σ) (n : ℕ) :
    (x i * d i) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : A) * (x i ^ k * d i ^ k) := by
  simp_rw [← nsmul_eq_mul]
  exact euler_pow_eq_sum_stirlingSecond_nsmul h i n

/-- Normal-ordered Stirling expansion of $(d_i x_i)^n$ (`ℕ`-scalar form): in any semiring `A`,
$(d_i x_i)^n = \sum_{k = 0}^n \genfrac{\{}{\}}{0pt}{}{n + 1}{k + 1} \cdot (x_i^k d_i^k)$. -/
theorem d_mul_x_pow_eq_sum_stirlingSecond_nsmul {x d : σ → A} (h : IsWeylPair x d) (i : σ)
    (n : ℕ) :
    (d i * x i) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        Nat.stirlingSecond (n + 1) (k + 1) • (x i ^ k * d i ^ k) := by
  induction n with
  | zero => simp [Nat.stirlingSecond_self]
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        (x i ^ k * d i ^ k) * (d i * x i) =
          x i ^ (k + 1) * d i ^ (k + 1) + (k + 1) • (x i ^ k * d i ^ k) := by
      intro k
      rw [h.d_mul_x_self i, mul_add, mul_one, x_pow_mul_d_pow_mul_euler h i k, add_assoc,
        ← succ_nsmul]
    have htop : Nat.stirlingSecond (n + 1) (n + 2) * (n + 2) = 0 := by
      rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (n + 1)), zero_mul]
    rw [pow_succ, ih, sum_range_step_mul n (fun k ↦ Nat.stirlingSecond (n + 1) (k + 1))
      (fun k ↦ k + 1) (fun k ↦ x i ^ k * d i ^ k) (d i * x i) hstep htop,
      Finset.sum_range_succ' _ (n + 1), Nat.stirlingSecond_succ_succ (n + 1) 0,
      Nat.stirlingSecond_succ_zero, add_zero, zero_add, mul_one, one_mul, add_comm]
    simp only [Nat.stirlingSecond_succ_succ (n + 1)]

/-- Normal-ordered Stirling expansion of $(d_i x_i)^n$: in any semiring `A`,
$(d_i x_i)^n = \sum_{k = 0}^n \genfrac{\{}{\}}{0pt}{}{n + 1}{k + 1} x_i^k d_i^k$. -/
theorem d_mul_x_pow_eq_sum_stirlingSecond {x d : σ → A} (h : IsWeylPair x d) (i : σ) (n : ℕ) :
    (d i * x i) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond (n + 1) (k + 1) : A) * (x i ^ k * d i ^ k) := by
  simp_rw [← nsmul_eq_mul]
  exact d_mul_x_pow_eq_sum_stirlingSecond_nsmul h i n

private theorem d_pow_succ_mul_x_pow_succ_eq_mul_euler_add {x d : σ → A} (h : IsWeylPair x d)
    (i : σ) (n : ℕ) :
    d i ^ (n + 1) * x i ^ (n + 1) =
      (d i ^ n * x i ^ n) * (x i * d i + ((n + 1 : ℕ) : A)) := by
  calc
    d i ^ (n + 1) * x i ^ (n + 1)
      = d i ^ n * (d i * x i ^ (n + 1)) := by rw [pow_succ (d i) n, mul_assoc]
    _ = d i ^ n * (x i ^ (n + 1) * d i + (n + 1) • x i ^ n) := by
          rw [h.d_mul_x_pow_self i (n + 1), Nat.add_sub_cancel]
    _ = d i ^ n * (x i ^ n * (x i * d i + ((n + 1 : ℕ) : A))) := by
          rw [pow_succ (x i) n, mul_assoc (x i ^ n), nsmul_eq_mul,
            (Nat.cast_commute (n + 1) (x i ^ n)).eq, ← mul_add]
    _ = (d i ^ n * x i ^ n) * (x i * d i + ((n + 1 : ℕ) : A)) := (mul_assoc _ _ _).symm

private theorem d_pow_succ_mul_x_pow_succ_eq_mul_d_mul_x_add {x d : σ → A} (h : IsWeylPair x d)
    (i : σ) (n : ℕ) :
    d i ^ (n + 1) * x i ^ (n + 1) =
      (d i ^ n * x i ^ n) * (d i * x i + (n : A)) := by
  rw [d_pow_succ_mul_x_pow_succ_eq_mul_euler_add h i n, h.d_mul_x_self i, Nat.cast_succ,
    add_assoc, add_comm (1 : A) (n : A), ← add_assoc]

/-- Expansion of anti-normal balanced powers in powers of $d_i x_i$ via unsigned Stirling numbers
of the first kind (`ℕ`-scalar form): in any semiring `A`,
$d_i^n x_i^n = \sum_{k = 0}^n \genfrac{[}{]}{0pt}{}{n}{k} \cdot (d_i x_i)^k$. -/
theorem d_pow_mul_x_pow_eq_sum_stirlingFirst_nsmul {x d : σ → A} (h : IsWeylPair x d) (i : σ)
    (n : ℕ) :
    d i ^ n * x i ^ n =
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n k • (d i * x i) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        (d i * x i) ^ k * (d i * x i + (n : A)) =
          (d i * x i) ^ (k + 1) + n • (d i * x i) ^ k := by
      intro k
      rw [mul_add, ← pow_succ, ← (Nat.cast_commute n ((d i * x i) ^ k)).eq, nsmul_eq_mul]
    have htop : Nat.stirlingFirst n (n + 1) * n = 0 := by
      rw [Nat.stirlingFirst_eq_zero_of_lt n.lt_succ_self, zero_mul]
    have hbot : Nat.stirlingFirst n 0 * n = 0 := by cases n <;> simp
    rw [d_pow_succ_mul_x_pow_succ_eq_mul_d_mul_x_add h i n, ih,
      sum_range_step_mul n (Nat.stirlingFirst n) (fun _ ↦ n) (fun k ↦ (d i * x i) ^ k)
        (d i * x i + (n : A)) hstep htop,
      hbot, zero_smul, zero_add, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.stirlingFirst_succ_zero, zero_smul, add_zero, Nat.stirlingFirst_succ_succ]

/-- Expansion of anti-normal balanced powers in powers of $d_i x_i$ via unsigned Stirling numbers
of the first kind: in any semiring `A`,
$d_i^n x_i^n = \sum_{k = 0}^n \genfrac{[}{]}{0pt}{}{n}{k} (d_i x_i)^k$. -/
theorem d_pow_mul_x_pow_eq_sum_stirlingFirst {x d : σ → A} (h : IsWeylPair x d) (i : σ)
    (n : ℕ) :
    d i ^ n * x i ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : A) * (d i * x i) ^ k := by
  simp_rw [← nsmul_eq_mul]
  exact d_pow_mul_x_pow_eq_sum_stirlingFirst_nsmul h i n

/-- Expansion of anti-normal balanced powers in Euler powers $(x_i d_i)^k$ via shifted unsigned
Stirling numbers of the first kind (`ℕ`-scalar form): in any semiring `A`,
$d_i^n x_i^n = \sum_{k = 0}^n \genfrac{[}{]}{0pt}{}{n + 1}{k + 1} \cdot (x_i d_i)^k$. -/
theorem d_pow_mul_x_pow_eq_sum_stirlingFirst_euler_nsmul {x d : σ → A} (h : IsWeylPair x d)
    (i : σ) (n : ℕ) :
    d i ^ n * x i ^ n =
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst (n + 1) (k + 1) • (x i * d i) ^ k := by
  induction n with
  | zero => simp [Nat.stirlingFirst_self]
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        (x i * d i) ^ k * (x i * d i + ((n + 1 : ℕ) : A)) =
          (x i * d i) ^ (k + 1) + (n + 1) • (x i * d i) ^ k := by
      intro k
      rw [mul_add, ← pow_succ, ← (Nat.cast_commute (n + 1) ((x i * d i) ^ k)).eq, nsmul_eq_mul]
    have htop : Nat.stirlingFirst (n + 1) (n + 2) * (n + 1) = 0 := by
      rw [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self (n + 1)), zero_mul]
    rw [d_pow_succ_mul_x_pow_succ_eq_mul_euler_add h i n, ih,
      sum_range_step_mul n (fun k ↦ Nat.stirlingFirst (n + 1) (k + 1)) (fun _ ↦ n + 1)
        (fun k ↦ (x i * d i) ^ k) (x i * d i + ((n + 1 : ℕ) : A)) hstep htop,
      Finset.sum_range_succ' _ (n + 1), Nat.stirlingFirst_succ_succ (n + 1) 0,
      Nat.stirlingFirst_succ_zero, mul_comm, add_zero, add_comm]
    simp only [Nat.stirlingFirst_succ_succ]

/-- Expansion of anti-normal balanced powers in Euler powers $(x_i d_i)^k$ via shifted unsigned
Stirling numbers of the first kind: in any semiring `A`,
$d_i^n x_i^n = \sum_{k = 0}^n \genfrac{[}{]}{0pt}{}{n + 1}{k + 1} (x_i d_i)^k$. -/
theorem d_pow_mul_x_pow_eq_sum_stirlingFirst_euler {x d : σ → A} (h : IsWeylPair x d) (i : σ)
    (n : ℕ) :
    d i ^ n * x i ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst (n + 1) (k + 1) : A) * (x i * d i) ^ k := by
  simp_rw [← nsmul_eq_mul]
  exact d_pow_mul_x_pow_eq_sum_stirlingFirst_euler_nsmul h i n

private theorem d_pow_mul_x_pow_eq_sum_descFactorial_nsmul {x d : σ → A} (h : IsWeylPair x d)
    (i : σ) (n m : ℕ) :
    d i ^ n * x i ^ m =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k * m.descFactorial k) • (x i ^ (m - k) * d i ^ (n - k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Step 1: Left-multiply each normal-ordered term by `d i` via power commutation.
    have hterm : ∀ k ∈ Finset.range (n + 1),
        d i * ((n.choose k * m.descFactorial k) • (x i ^ (m - k) * d i ^ (n - k))) =
          (n.choose k * m.descFactorial k) • (x i ^ (m - k) * d i ^ (n + 1 - k)) +
            (n.choose k * m.descFactorial (k + 1)) •
              (x i ^ (m - (k + 1)) * d i ^ (n + 1 - (k + 1))) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n - k + 1 = n + 1 - k := by omega
      rw [mul_smul_comm, ← mul_assoc (d i), h.d_mul_x_pow_self i (m - k), add_mul,
        mul_assoc (x i ^ (m - k)), ← pow_succ' (d i) (n - k), hsub, smul_mul_assoc,
        Nat.sub_sub m k 1, ← Nat.succ_sub_succ_eq_sub n k, smul_add, smul_smul,
        mul_assoc (n.choose k), mul_comm (m.descFactorial k), ← Nat.descFactorial_succ m k]
    -- Step 2: Shift the first sum and combine coefficients using Pascal's identity.
    have htop : n.choose (n + 1) * m.descFactorial (n + 1) = 0 := by
      rw [Nat.choose_succ_self, zero_mul]
    rw [pow_succ' (d i) n, mul_assoc, ih, Finset.mul_sum, Finset.sum_congr rfl hterm,
      Finset.sum_add_distrib,
      sum_range_shift_of_eq_zero n (fun k ↦ n.choose k * m.descFactorial k)
        (fun k ↦ x i ^ (m - k) * d i ^ (n + 1 - k)) htop,
      Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_zero_right, Nat.choose_succ_succ, add_mul, add_smul,
      Finset.sum_add_distrib]
    abel

/-- General Leibniz--rook normal-ordering formula for $d_i^n x_i^m$ summed over $0 \le k \le n$:
in any semiring `A`,
$d_i^n x_i^m = \sum_{k = 0}^n k! \binom{n}{k} \binom{m}{k} x_i^{m - k} d_i^{n - k}$. -/
theorem d_pow_mul_x_pow_eq_sum_choose {x d : σ → A} (h : IsWeylPair x d) (i : σ) (n m : ℕ) :
    d i ^ n * x i ^ m =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial * n.choose k * m.choose k : A) * (x i ^ (m - k) * d i ^ (n - k)) := by
  rw [d_pow_mul_x_pow_eq_sum_descFactorial_nsmul h i n m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc, mul_comm (n.choose k), nsmul_eq_mul]
  push_cast
  rfl

/-- General Leibniz--rook normal-ordering formula for $d_i^n x_i^m$ summed up to $\min(n, m)$: in
any semiring `A`,
$d_i^n x_i^m = \sum_{k = 0}^{\min(n, m)} k! \binom{n}{k} \binom{m}{k} x_i^{m - k} d_i^{n - k}$. -/
theorem d_pow_mul_x_pow_eq_sum_min_choose {x d : σ → A} (h : IsWeylPair x d) (i : σ) (n m : ℕ) :
    d i ^ n * x i ^ m =
      ∑ k ∈ Finset.range (min n m + 1),
        (k.factorial * n.choose k * m.choose k : A) * (x i ^ (m - k) * d i ^ (n - k)) := by
  rw [d_pow_mul_x_pow_eq_sum_choose h i n m]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left n m)))
    fun k hk hnot ↦ ?_
  have hmk : m < k := by
    simp only [Finset.mem_range, not_lt] at hk hnot
    omega
  rw [Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, mul_zero, zero_mul]

end IsWeylPair

end WeylPairSemiring

/-! ### Inverse signed-Stirling expansion over rings -/

section WeylPairRing

variable {A σ : Type*} [Ring A]

namespace IsWeylPair

/-- Inverse Stirling expansion of balanced normal-ordered monomials in Euler powers (`ℤ`-scalar
form): in any ring `A`, $x_i^n d_i^n = \sum_{k = 0}^n s(n, k) \cdot (x_i d_i)^k$. -/
theorem x_pow_mul_d_pow_eq_sum_signedStirlingFirst_zsmul {x d : σ → A} (h : IsWeylPair x d)
    (i : σ) (n : ℕ) :
    x i ^ n * d i ^ n =
      ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • (x i * d i) ^ k :=
  (Nat.stirling_inversion_iff (fun k ↦ x i ^ k * d i ^ k) (fun k ↦ (x i * d i) ^ k)).mp
    (euler_pow_eq_sum_stirlingSecond_nsmul h i) n

/-- Inverse Stirling expansion of balanced normal-ordered monomials in Euler powers: in any ring
`A`, $x_i^n d_i^n = \sum_{k = 0}^n s(n, k) (x_i d_i)^k$. -/
theorem x_pow_mul_d_pow_eq_sum_signedStirlingFirst {x d : σ → A} (h : IsWeylPair x d) (i : σ)
    (n : ℕ) :
    x i ^ n * d i ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : A) * (x i * d i) ^ k := by
  simp_rw [← zsmul_eq_mul]
  exact x_pow_mul_d_pow_eq_sum_signedStirlingFirst_zsmul h i n

end IsWeylPair

end WeylPairRing

/-! ### Specializations in `WeylAlgebra` and non-commutative witnesses -/

namespace WeylAlgebra

section NormalOrderingSemiring

variable {k σ : Type*} [CommSemiring k]

/-- Over `[CommSemiring k]`, $\theta_i (X_i^m D_i^m) = X_i^{m + 1} D_i^{m + 1} + m \cdot X_i^m
D_i^m$ in `WeylAlgebra k σ`. -/
theorem eulerOp_mul_X_pow_mul_D_pow (i : σ) (m : ℕ) :
    eulerOp k i * (X k i ^ m * D k i ^ m) =
      X k i ^ (m + 1) * D k i ^ (m + 1) + m • (X k i ^ m * D k i ^ m) :=
  PaperLib.IsWeylPair.euler_mul_x_pow_mul_d_pow (isWeylPair_X_D k σ) i m

/-- Over `[CommSemiring k]`, $(X_i^m D_i^m) \theta_i = X_i^{m + 1} D_i^{m + 1} + m \cdot X_i^m
D_i^m$ in `WeylAlgebra k σ`. -/
theorem X_pow_mul_D_pow_mul_eulerOp (i : σ) (m : ℕ) :
    (X k i ^ m * D k i ^ m) * eulerOp k i =
      X k i ^ (m + 1) * D k i ^ (m + 1) + m • (X k i ^ m * D k i ^ m) :=
  PaperLib.IsWeylPair.x_pow_mul_d_pow_mul_euler (isWeylPair_X_D k σ) i m

/-- Over `[CommSemiring k]`, `eulerOp k i` commutes with $X_i^m D_i^m$ in `WeylAlgebra k σ`. -/
theorem commute_eulerOp_X_pow_mul_D_pow (i : σ) (m : ℕ) :
    Commute (eulerOp k i) (X k i ^ m * D k i ^ m) :=
  PaperLib.IsWeylPair.commute_euler_x_pow_mul_d_pow (isWeylPair_X_D k σ) i m

/-- Over `[CommSemiring k]`, Katriel's normal-ordering formula (`ℕ`-scalar form) for Euler powers
in `WeylAlgebra k σ`:
$\theta_i^n = \sum_{j = 0}^n \genfrac{\{}{\}}{0pt}{}{n}{j} \cdot (X_i^j D_i^j)$. -/
theorem eulerOp_pow_eq_sum_stirlingSecond_nsmul (i : σ) (n : ℕ) :
    eulerOp k i ^ n =
      ∑ j ∈ Finset.range (n + 1), Nat.stirlingSecond n j • (X k i ^ j * D k i ^ j) :=
  PaperLib.IsWeylPair.euler_pow_eq_sum_stirlingSecond_nsmul (isWeylPair_X_D k σ) i n

/-- Over `[CommSemiring k]`, Katriel's normal-ordering formula for Euler powers in
`WeylAlgebra k σ`:
$\theta_i^n = \sum_{j = 0}^n \genfrac{\{}{\}}{0pt}{}{n}{j} X_i^j D_i^j$. -/
theorem eulerOp_pow_eq_sum_stirlingSecond (i : σ) (n : ℕ) :
    eulerOp k i ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n j : WeylAlgebra k σ) * (X k i ^ j * D k i ^ j) :=
  PaperLib.IsWeylPair.euler_pow_eq_sum_stirlingSecond (isWeylPair_X_D k σ) i n

/-- Over `[CommSemiring k]`, normal-ordered Stirling expansion of $(D_i X_i)^n$ in
`WeylAlgebra k σ`:
$(D_i X_i)^n = \sum_{j = 0}^n \genfrac{\{}{\}}{0pt}{}{n + 1}{j + 1} X_i^j D_i^j$. -/
theorem D_mul_X_pow_eq_sum_stirlingSecond (i : σ) (n : ℕ) :
    (D k i * X k i) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond (n + 1) (j + 1) : WeylAlgebra k σ) * (X k i ^ j * D k i ^ j) :=
  PaperLib.IsWeylPair.d_mul_x_pow_eq_sum_stirlingSecond (isWeylPair_X_D k σ) i n

/-- Over `[CommSemiring k]`, unsigned Stirling-first expansion of $D_i^n X_i^n$ in powers of
$D_i X_i$ in `WeylAlgebra k σ`:
$D_i^n X_i^n = \sum_{j = 0}^n \genfrac{[}{]}{0pt}{}{n}{j} (D_i X_i)^j$. -/
theorem D_pow_mul_X_pow_eq_sum_stirlingFirst (i : σ) (n : ℕ) :
    D k i ^ n * X k i ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingFirst n j : WeylAlgebra k σ) * (D k i * X k i) ^ j :=
  PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_stirlingFirst (isWeylPair_X_D k σ) i n

/-- Over `[CommSemiring k]`, shifted unsigned Stirling-first expansion of $D_i^n X_i^n$ in powers
of `eulerOp k i` in `WeylAlgebra k σ`:
$D_i^n X_i^n = \sum_{j = 0}^n \genfrac{[}{]}{0pt}{}{n + 1}{j + 1} \theta_i^j$. -/
theorem D_pow_mul_X_pow_eq_sum_stirlingFirst_eulerOp (i : σ) (n : ℕ) :
    D k i ^ n * X k i ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingFirst (n + 1) (j + 1) : WeylAlgebra k σ) * eulerOp k i ^ j :=
  PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_stirlingFirst_euler (isWeylPair_X_D k σ) i n

/-- Over `[CommSemiring k]`, normal-ordering formula for $D_i^n X_i^m$ summed up to $\min(n, m)$ in
`WeylAlgebra k σ`:
$D_i^n X_i^m = \sum_{j = 0}^{\min(n, m)} j! \binom{n}{j} \binom{m}{j} X_i^{m - j} D_i^{n - j}$. -/
theorem D_pow_mul_X_pow_eq_sum_min_choose (i : σ) (n m : ℕ) :
    D k i ^ n * X k i ^ m =
      ∑ j ∈ Finset.range (min n m + 1),
        (j.factorial * n.choose j * m.choose j : WeylAlgebra k σ) *
          (X k i ^ (m - j) * D k i ^ (n - j)) :=
  PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_min_choose (isWeylPair_X_D k σ) i n m

/-- Over `[CommSemiring k]`, normal-ordering formula for $D_i^n X_i^m$ summed over $0 \le j \le n$
in `WeylAlgebra k σ`:
$D_i^n X_i^m = \sum_{j = 0}^n j! \binom{n}{j} \binom{m}{j} X_i^{m - j} D_i^{n - j}$. -/
theorem D_pow_mul_X_pow_eq_sum_choose (i : σ) (n m : ℕ) :
    D k i ^ n * X k i ^ m =
      ∑ j ∈ Finset.range (n + 1),
        (j.factorial * n.choose j * m.choose j : WeylAlgebra k σ) *
          (X k i ^ (m - j) * D k i ^ (n - j)) :=
  PaperLib.IsWeylPair.d_pow_mul_x_pow_eq_sum_choose (isWeylPair_X_D k σ) i n m

end NormalOrderingSemiring

section NormalOrderingRing

variable {R σ : Type*} [CommRing R]

/-- Over `[CommRing R]`, inverse signed-Stirling expansion (`ℤ`-scalar form) of $X_i^n D_i^n$ in
powers of `eulerOp R i` in `WeylAlgebra R σ`:
$X_i^n D_i^n = \sum_{k = 0}^n s(n, k) \cdot \theta_i^k$. -/
theorem X_pow_mul_D_pow_eq_sum_signedStirlingFirst_zsmul (i : σ) (n : ℕ) :
    X R i ^ n * D R i ^ n =
      ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • eulerOp R i ^ k :=
  PaperLib.IsWeylPair.x_pow_mul_d_pow_eq_sum_signedStirlingFirst_zsmul (isWeylPair_X_D R σ) i n

/-- Over `[CommRing R]`, inverse signed-Stirling expansion of $X_i^n D_i^n$ in powers of
`eulerOp R i` in `WeylAlgebra R σ`:
$X_i^n D_i^n = \sum_{k = 0}^n s(n, k) \theta_i^k$. -/
theorem X_pow_mul_D_pow_eq_sum_signedStirlingFirst (i : σ) (n : ℕ) :
    X R i ^ n * D R i ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n k : WeylAlgebra R σ) * eulerOp R i ^ k :=
  PaperLib.IsWeylPair.x_pow_mul_d_pow_eq_sum_signedStirlingFirst (isWeylPair_X_D R σ) i n

end NormalOrderingRing

section Witnesses

private theorem D_mul_X_ne_X_mul_D_unit (k : Type*) [CommSemiring k] [Nontrivial k] :
    D k () * X k () ≠ X k () * D k () := by
  intro h
  have heval := congrArg
    (fun w : WeylAlgebra k Unit ↦ MvPolynomial.eval (fun _ ↦ (1 : k))
      (w • (1 : MvPolynomial Unit k))) h
  simp only [mul_smul, X_smul_mvPolynomial_eq, D_smul_mvPolynomial_eq, mul_one,
    MvPolynomial.pderiv_X_self, Derivation.map_one_eq_zero, mul_zero, map_one, map_zero] at heval
  exact one_ne_zero heval

private theorem eulerOp_sq_ne_X_sq_mul_D_sq_unit (k : Type*) [CommSemiring k] [Nontrivial k] :
    (X k () * D k ()) ^ 2 ≠ X k () ^ 2 * D k () ^ 2 := by
  intro h
  let p : MvPolynomial Unit k := MvPolynomial.X ()
  have heval := congrArg
    (fun w : WeylAlgebra k Unit ↦ MvPolynomial.eval (fun _ ↦ (1 : k)) (w • p)) h
  have hlhs : ((X k () * D k ()) ^ 2) • p = p := by
    rw [← eulerOp_def, sq, mul_smul]
    simp only [p, eulerOp_smul_mvPolynomial, MvPolynomial.pderiv_X_self, mul_one]
  have hrhs : (X k () ^ 2 * D k () ^ 2) • p = 0 := by
    simp only [p, sq, mul_smul, D_smul_mvPolynomial_eq, X_smul_mvPolynomial_eq,
      MvPolynomial.pderiv_X_self, Derivation.map_one_eq_zero, mul_zero]
  rw [hlhs, hrhs] at heval
  simp only [p, MvPolynomial.eval_X, map_zero] at heval
  exact one_ne_zero heval

private theorem D_sq_mul_X_sq_ne_X_sq_mul_D_sq_unit (k : Type*) [CommSemiring k] [CharZero k] :
    D k () ^ 2 * X k () ^ 2 ≠ X k () ^ 2 * D k () ^ 2 := by
  intro h
  have heval := congrArg
    (fun w : WeylAlgebra k Unit ↦ MvPolynomial.eval (fun _ ↦ (1 : k))
      (w • (1 : MvPolynomial Unit k))) h
  have hlhs : (D k () ^ 2 * X k () ^ 2) • (1 : MvPolynomial Unit k) = 2 := by
    simp only [sq, mul_smul, X_smul_mvPolynomial_eq, D_smul_mvPolynomial_eq, mul_one,
      Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul, map_add, one_add_one_eq_two]
  have hrhs : (X k () ^ 2 * D k () ^ 2) • (1 : MvPolynomial Unit k) = 0 := by
    simp only [sq, mul_smul, D_smul_mvPolynomial_eq, X_smul_mvPolynomial_eq,
      Derivation.map_one_eq_zero, map_zero, mul_zero]
  rw [hlhs, hrhs, map_ofNat, map_zero] at heval
  exact (OfNat.ofNat_ne_zero 2) heval

private theorem exists_normalOrdering_semiring_noncomm_witness :
    ∃ x d : Unit → WeylAlgebra ℕ Unit,
      IsWeylPair x d ∧
      d () * x () ≠ x () * d () ∧
      (x () * d ()) ^ 2 ≠ x () ^ 2 * d () ^ 2 ∧
      d () ^ 2 * x () ^ 2 ≠ x () ^ 2 * d () ^ 2 :=
  ⟨X ℕ, D ℕ, isWeylPair_X_D ℕ Unit, D_mul_X_ne_X_mul_D_unit ℕ,
    eulerOp_sq_ne_X_sq_mul_D_sq_unit ℕ, D_sq_mul_X_sq_ne_X_sq_mul_D_sq_unit ℕ⟩

private theorem exists_normalOrdering_noncomm_witness :
    ∃ x d : Unit → WeylAlgebra ℤ Unit,
      IsWeylPair x d ∧
      d () * x () ≠ x () * d () ∧
      (x () * d ()) ^ 2 ≠ x () ^ 2 * d () ^ 2 ∧
      d () ^ 2 * x () ^ 2 ≠ x () ^ 2 * d () ^ 2 ∧
      x () ^ 3 * d () ^ 3 ≠ (x () * d ()) ^ 3 := by
  refine ⟨X ℤ, D ℤ, isWeylPair_X_D ℤ Unit, D_mul_X_ne_X_mul_D_unit ℤ,
    eulerOp_sq_ne_X_sq_mul_D_sq_unit ℤ, D_sq_mul_X_sq_ne_X_sq_mul_D_sq_unit ℤ, fun h ↦ ?_⟩
  let p : MvPolynomial Unit ℤ := MvPolynomial.X ()
  have heval := congrArg
    (fun w : WeylAlgebra ℤ Unit ↦ MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (w • p)) h
  have hlhs : (X ℤ () ^ 3 * D ℤ () ^ 3) • p = 0 := by
    rw [mul_smul, pow_succ (D ℤ ()) 2, sq, mul_smul, mul_smul]
    simp only [p, D_smul_mvPolynomial_eq, MvPolynomial.pderiv_X_self,
      Derivation.map_one_eq_zero, smul_zero]
  have hrhs : ((X ℤ () * D ℤ ()) ^ 3) • p = p := by
    rw [← eulerOp_def, pow_succ _ 2, sq, mul_smul, mul_smul]
    simp only [p, eulerOp_smul_mvPolynomial, MvPolynomial.pderiv_X_self, mul_one]
  rw [hlhs, hrhs] at heval
  simp only [p, MvPolynomial.eval_X, map_zero] at heval
  exact one_ne_zero heval.symm

end Witnesses

end WeylAlgebra

end PaperLib
