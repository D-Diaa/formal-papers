/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Triangular Double Products and Sums over Order Intervals and Linear Orders

This module develops Fubini-type triangular index-interchange identities for finite double products
and sums over locally finite preorders, natural-number ranges and half-open intervals, and finite
subsets of linear orders, together with the trichotomy square decomposition into lower-triangular,
diagonal, and upper-triangular factors. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

All order-interval and natural-range double-product and double-sum swaps are proved via Mathlib's
sigma-set reindexing `Finset.prod_comm'` without requiring `DecidableEq` on the underlying order.

## Main results

* `PaperLib.Finset.prod_Icc_Icc_comm`, `PaperLib.Finset.sum_Icc_Icc_comm`: triangular interchange
  over `x ∈ Icc a b` and `y ∈ Icc x b` (`a ≤ x ≤ y ≤ b`).
* `PaperLib.Finset.prod_Ico_Icc_comm`, `PaperLib.Finset.sum_Ico_Icc_comm`: triangular interchange
  over `x ∈ Ico a b` and `y ∈ Ico x b` (`a ≤ x ≤ y < b`).
* `PaperLib.Finset.prod_Ioc_Ioc_comm`, `PaperLib.Finset.sum_Ioc_Ioc_comm`: triangular interchange
  over `x ∈ Ioc a b` and `y ∈ Icc x b` (`a < x ≤ y ≤ b`).
* `PaperLib.Finset.prod_Icc_Ioc_comm`, `PaperLib.Finset.sum_Icc_Ioc_comm`: strict triangular
  interchange over `x ∈ Icc a b` and `y ∈ Ioc x b` (`a ≤ x < y ≤ b`).
* `PaperLib.Finset.prod_Ico_Ioo_comm`, `PaperLib.Finset.sum_Ico_Ioo_comm`: strict triangular
  interchange over `x ∈ Ico a b` and `y ∈ Ioo x b` (`a ≤ x < y < b`).
* `PaperLib.Finset.prod_Ioo_Ioo_comm`, `PaperLib.Finset.sum_Ioo_Ioo_comm`: strict open triangular
  interchange over `x ∈ Ioo a b` and `y ∈ Ioo x b` (`a < x < y < b`).
* `PaperLib.Finset.prod_range_prod_range_succ_comm`,
  `PaperLib.Finset.sum_range_sum_range_succ_comm`: natural-number triangular interchange between
  `k ∈ range n, j ∈ range (k + 1)` and `j ∈ range n, k ∈ Ico j n`.
* `PaperLib.Finset.prod_range_prod_range_comm`, `PaperLib.Finset.sum_range_sum_range_comm`: strict
  natural-number triangular interchange between `k ∈ range n, j ∈ range k` and
  `j ∈ range n, k ∈ Ico (j + 1) n`.
* `PaperLib.Finset.prod_Ico_Ico_comm`, `PaperLib.Finset.prod_Ico_Ico_comm'`: multiplicative
  companions to `Finset.sum_Ico_Ico_comm` and `Finset.sum_Ico_Ico_comm'` on `ℕ`.
* `PaperLib.Finset.prod_prod_eq_mul_diag_mul_lt`,
  `PaperLib.Finset.sum_sum_eq_add_diag_add_lt`: trichotomy decomposition of a double product or
  sum over `s × s` in a linear order into `j < i`, diagonal, and `i < j` parts.
* `PaperLib.Finset.prod_filter_lt_comm`, `PaperLib.Finset.sum_filter_lt_comm`: reindexing between
  lower-triangular (`j < i`) and upper-triangular (`i < j`) filtered double products and sums.
* `PaperLib.Finset.prod_erase_eq_prod_lt_mul_swap`,
  `PaperLib.Finset.sum_erase_eq_sum_lt_add_swap`: folding an off-diagonal product or sum over
  `j ∈ s.erase i` onto strict upper-triangular pairs `i < j`.
* `PaperLib.Finset.prod_prod_of_symm`, `PaperLib.Finset.sum_sum_of_symm`: reduction of a
  symmetric double product or sum on a linear order to the diagonal and twice the strict upper
  triangle.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, 3rd ed., Springer, New York, 2002,
  doi:10.1007/978-1-4613-0041-0.
* P. M. Cohn, *Basic Algebra*, Springer, London, 2003, doi:10.1007/978-0-85729-428-9.
* D. S. Mitrinović, *Analytic Inequalities*, Springer-Verlag, Berlin, 1970,
  doi:10.1007/978-3-642-99970-3.

## Tags

big operators, finite sums, finite products, order intervals, triangular sum, linear order
-/

public section

namespace PaperLib

namespace Finset

open _root_.Finset

/-! ### Order-interval triangular double-product and double-sum interchange -/

section LocallyFinitePreorder

variable {α M : Type*} [Preorder α] [LocallyFiniteOrder α] [CommMonoid M]

/-- In a locally finite preorder, interchanging the order of a finite double product over pairs
`(x, y)` satisfying `a ≤ x ≤ y ≤ b` rewrites `∏ x ∈ Icc a b, ∏ y ∈ Icc x b` as
`∏ y ∈ Icc a b, ∏ x ∈ Icc a y`. -/
@[to_additive /-- In a locally finite preorder, interchanging the order of a finite double sum
over pairs `(x, y)` satisfying `a ≤ x ≤ y ≤ b` rewrites `∑ x ∈ Icc a b, ∑ y ∈ Icc x b` as
`∑ y ∈ Icc a b, ∑ x ∈ Icc a y`. -/]
theorem prod_Icc_Icc_comm (a b : α) (f : α → α → M) :
    (∏ x ∈ Icc a b, ∏ y ∈ Icc x b, f x y) = ∏ y ∈ Icc a b, ∏ x ∈ Icc a y, f x y :=
  prod_comm' fun _ _ ↦ by
    simp only [mem_Icc]
    exact ⟨fun ⟨⟨hax, _⟩, ⟨hxy, hyb⟩⟩ ↦ ⟨⟨hax, hxy⟩, ⟨hax.trans hxy, hyb⟩⟩,
      fun ⟨⟨hax, hxy⟩, ⟨_, hyb⟩⟩ ↦ ⟨⟨hax, hxy.trans hyb⟩, ⟨hxy, hyb⟩⟩⟩

/-- In a locally finite preorder, interchanging the order of a finite double product over pairs
`(x, y)` satisfying `a ≤ x ≤ y < b` rewrites `∏ x ∈ Ico a b, ∏ y ∈ Ico x b` as
`∏ y ∈ Ico a b, ∏ x ∈ Icc a y`. -/
@[to_additive /-- In a locally finite preorder, interchanging the order of a finite double sum
over pairs `(x, y)` satisfying `a ≤ x ≤ y < b` rewrites `∑ x ∈ Ico a b, ∑ y ∈ Ico x b` as
`∑ y ∈ Ico a b, ∑ x ∈ Icc a y`. -/]
theorem prod_Ico_Icc_comm (a b : α) (f : α → α → M) :
    (∏ x ∈ Ico a b, ∏ y ∈ Ico x b, f x y) = ∏ y ∈ Ico a b, ∏ x ∈ Icc a y, f x y :=
  prod_comm' fun _ _ ↦ by
    simp only [mem_Ico, mem_Icc]
    exact ⟨fun ⟨⟨hax, _⟩, ⟨hxy, hyb⟩⟩ ↦ ⟨⟨hax, hxy⟩, ⟨hax.trans hxy, hyb⟩⟩,
      fun ⟨⟨hax, hxy⟩, ⟨_, hyb⟩⟩ ↦ ⟨⟨hax, hxy.trans_lt hyb⟩, ⟨hxy, hyb⟩⟩⟩

/-- In a locally finite preorder, interchanging the order of a finite double product over pairs
`(x, y)` satisfying `a < x ≤ y ≤ b` rewrites `∏ x ∈ Ioc a b, ∏ y ∈ Icc x b` as
`∏ y ∈ Ioc a b, ∏ x ∈ Ioc a y`. -/
@[to_additive /-- In a locally finite preorder, interchanging the order of a finite double sum
over pairs `(x, y)` satisfying `a < x ≤ y ≤ b` rewrites `∑ x ∈ Ioc a b, ∑ y ∈ Icc x b` as
`∑ y ∈ Ioc a b, ∑ x ∈ Ioc a y`. -/]
theorem prod_Ioc_Ioc_comm (a b : α) (f : α → α → M) :
    (∏ x ∈ Ioc a b, ∏ y ∈ Icc x b, f x y) = ∏ y ∈ Ioc a b, ∏ x ∈ Ioc a y, f x y :=
  prod_comm' fun _ _ ↦ by
    simp only [mem_Ioc, mem_Icc]
    exact ⟨fun ⟨⟨hax, _⟩, ⟨hxy, hyb⟩⟩ ↦ ⟨⟨hax, hxy⟩, ⟨hax.trans_le hxy, hyb⟩⟩,
      fun ⟨⟨hax, hxy⟩, ⟨_, hyb⟩⟩ ↦ ⟨⟨hax, hxy.trans hyb⟩, ⟨hxy, hyb⟩⟩⟩

/-- In a locally finite preorder, interchanging the order of a finite double product over pairs
`(x, y)` satisfying `a ≤ x < y ≤ b` rewrites `∏ x ∈ Icc a b, ∏ y ∈ Ioc x b` as
`∏ y ∈ Icc a b, ∏ x ∈ Ico a y`. -/
@[to_additive /-- In a locally finite preorder, interchanging the order of a finite double sum
over pairs `(x, y)` satisfying `a ≤ x < y ≤ b` rewrites `∑ x ∈ Icc a b, ∑ y ∈ Ioc x b` as
`∑ y ∈ Icc a b, ∑ x ∈ Ico a y`. -/]
theorem prod_Icc_Ioc_comm (a b : α) (f : α → α → M) :
    (∏ x ∈ Icc a b, ∏ y ∈ Ioc x b, f x y) = ∏ y ∈ Icc a b, ∏ x ∈ Ico a y, f x y :=
  prod_comm' fun _ _ ↦ by
    simp only [mem_Icc, mem_Ioc, mem_Ico]
    exact ⟨fun ⟨⟨hax, _⟩, ⟨hxy, hyb⟩⟩ ↦ ⟨⟨hax, hxy⟩, ⟨hax.trans hxy.le, hyb⟩⟩,
      fun ⟨⟨hax, hxy⟩, ⟨_, hyb⟩⟩ ↦ ⟨⟨hax, hxy.le.trans hyb⟩, ⟨hxy, hyb⟩⟩⟩

/-- In a locally finite preorder, interchanging the order of a finite double product over pairs
`(x, y)` satisfying `a ≤ x < y < b` rewrites `∏ x ∈ Ico a b, ∏ y ∈ Ioo x b` as
`∏ y ∈ Ico a b, ∏ x ∈ Ico a y`. -/
@[to_additive /-- In a locally finite preorder, interchanging the order of a finite double sum
over pairs `(x, y)` satisfying `a ≤ x < y < b` rewrites `∑ x ∈ Ico a b, ∑ y ∈ Ioo x b` as
`∑ y ∈ Ico a b, ∑ x ∈ Ico a y`. -/]
theorem prod_Ico_Ioo_comm (a b : α) (f : α → α → M) :
    (∏ x ∈ Ico a b, ∏ y ∈ Ioo x b, f x y) = ∏ y ∈ Ico a b, ∏ x ∈ Ico a y, f x y :=
  prod_comm' fun _ _ ↦ by
    simp only [mem_Ico, mem_Ioo]
    exact ⟨fun ⟨⟨hax, _⟩, ⟨hxy, hyb⟩⟩ ↦ ⟨⟨hax, hxy⟩, ⟨hax.trans hxy.le, hyb⟩⟩,
      fun ⟨⟨hax, hxy⟩, ⟨_, hyb⟩⟩ ↦ ⟨⟨hax, hxy.trans hyb⟩, ⟨hxy, hyb⟩⟩⟩

/-- In a locally finite preorder, interchanging the order of a finite double product over pairs
`(x, y)` satisfying `a < x < y < b` rewrites `∏ x ∈ Ioo a b, ∏ y ∈ Ioo x b` as
`∏ y ∈ Ioo a b, ∏ x ∈ Ioo a y`. -/
@[to_additive /-- In a locally finite preorder, interchanging the order of a finite double sum
over pairs `(x, y)` satisfying `a < x < y < b` rewrites `∑ x ∈ Ioo a b, ∑ y ∈ Ioo x b` as
`∑ y ∈ Ioo a b, ∑ x ∈ Ioo a y`. -/]
theorem prod_Ioo_Ioo_comm (a b : α) (f : α → α → M) :
    (∏ x ∈ Ioo a b, ∏ y ∈ Ioo x b, f x y) = ∏ y ∈ Ioo a b, ∏ x ∈ Ioo a y, f x y :=
  prod_comm' fun _ _ ↦ by
    simp only [mem_Ioo]
    exact ⟨fun ⟨⟨hax, _⟩, ⟨hxy, hyb⟩⟩ ↦ ⟨⟨hax, hxy⟩, ⟨hax.trans hxy, hyb⟩⟩,
      fun ⟨⟨hax, hxy⟩, ⟨_, hyb⟩⟩ ↦ ⟨⟨hax, hxy.trans hyb⟩, ⟨hxy, hyb⟩⟩⟩

end LocallyFinitePreorder

/-! ### Natural-number range and half-open interval triangular swaps -/

section NatTriangular

variable {M : Type*} [CommMonoid M]

/-- Interchanging the order of a triangular double product over `0 ≤ j ≤ k < n` rewrites
`∏ k ∈ range n, ∏ j ∈ range (k + 1), g k j` as `∏ j ∈ range n, ∏ k ∈ Ico j n, g k j`. -/
@[to_additive /-- Interchanging the order of a triangular double sum over `0 ≤ j ≤ k < n` rewrites
`∑ k ∈ range n, ∑ j ∈ range (k + 1), g k j` as `∑ j ∈ range n, ∑ k ∈ Ico j n, g k j`. -/]
theorem prod_range_prod_range_succ_comm (n : ℕ) (g : ℕ → ℕ → M) :
    (∏ k ∈ range n, ∏ j ∈ range (k + 1), g k j) = ∏ j ∈ range n, ∏ k ∈ Ico j n, g k j :=
  prod_comm' fun _ _ ↦ by
    simp only [mem_range, mem_Ico]
    omega

/-- Interchanging the order of a strict triangular double product over `0 ≤ j < k < n` rewrites
`∏ k ∈ range n, ∏ j ∈ range k, g k j` as `∏ j ∈ range n, ∏ k ∈ Ico (j + 1) n, g k j`. -/
@[to_additive /-- Interchanging the order of a strict triangular double sum over `0 ≤ j < k < n`
rewrites `∑ k ∈ range n, ∑ j ∈ range k, g k j` as `∑ j ∈ range n, ∑ k ∈ Ico (j + 1) n, g k j`. -/]
theorem prod_range_prod_range_comm (n : ℕ) (g : ℕ → ℕ → M) :
    (∏ k ∈ range n, ∏ j ∈ range k, g k j) = ∏ j ∈ range n, ∏ k ∈ Ico (j + 1) n, g k j :=
  prod_comm' fun _ _ ↦ by
    simp only [mem_range, mem_Ico]
    omega

/-- Multiplicative version of `Finset.sum_Ico_Ico_comm`: the two ways of taking a finite product
over natural-number pairs `(i, j)` in the range `a ≤ i ≤ j < b` are equal. -/
theorem prod_Ico_Ico_comm (a b : ℕ) (f : ℕ → ℕ → M) :
    (∏ i ∈ Ico a b, ∏ j ∈ Ico i b, f i j) = ∏ j ∈ Ico a b, ∏ i ∈ Ico a (j + 1), f i j :=
  prod_comm' fun _ _ ↦ by
    simp only [mem_Ico]
    omega

/-- Multiplicative version of `Finset.sum_Ico_Ico_comm'`: the two ways of taking a finite product
over natural-number pairs `(i, j)` in the strict range `a ≤ i < j < b` are equal. -/
theorem prod_Ico_Ico_comm' (a b : ℕ) (f : ℕ → ℕ → M) :
    (∏ i ∈ Ico a b, ∏ j ∈ Ico (i + 1) b, f i j) = ∏ j ∈ Ico a b, ∏ i ∈ Ico a j, f i j :=
  prod_comm' fun _ _ ↦ by
    simp only [mem_Ico]
    omega

end NatTriangular

/-! ### Square trichotomy decomposition on finite subsets of a linear order -/

section LinearOrderSquare

variable {α M : Type*} [LinearOrder α] [CommMonoid M]

/-- On a finite subset `s` of a linear order, the double product over `s × s` decomposes by order
trichotomy into the lower triangle (`j < i`), the diagonal (`j = i`), and the upper triangle
(`i < j`). -/
@[to_additive /-- On a finite subset `s` of a linear order, the double sum over `s × s` decomposes
by order trichotomy into the lower triangle (`j < i`), the diagonal (`j = i`), and the upper
triangle (`i < j`). -/]
theorem prod_prod_eq_mul_diag_mul_lt (s : Finset α) (f : α → α → M) :
    (∏ i ∈ s, ∏ j ∈ s, f i j) =
      (∏ i ∈ s, ∏ j ∈ s with j < i, f i j) * (∏ i ∈ s, f i i) *
        (∏ i ∈ s, ∏ j ∈ s with i < j, f i j) := by
  have hrow : ∀ i ∈ s, ∏ j ∈ s, f i j =
      (∏ j ∈ s with j < i, f i j) * f i i * (∏ j ∈ s with i < j, f i j) := by
    intro i hi
    rw [← prod_filter_mul_prod_filter_not s (· < i) (f i)]
    have hge : {j ∈ s | ¬j < i} = insert i {j ∈ s | i < j} := by
      ext j
      simp only [mem_filter, not_lt, mem_insert]
      exact ⟨fun ⟨hjs, hij⟩ ↦ hij.eq_or_lt.imp Eq.symm fun hlt ↦ ⟨hjs, hlt⟩,
        by rintro (rfl | ⟨hjs, hij⟩) <;> [exact ⟨hi, le_rfl⟩; exact ⟨hjs, hij.le⟩]⟩
    have hmem : i ∉ {j ∈ s | i < j} := by simp
    rw [hge, prod_insert hmem, mul_assoc]
  rw [prod_congr rfl hrow, prod_mul_distrib, prod_mul_distrib]

/-- Reindexing `(i, j) ↦ (j, i)` identifies the lower-triangular product over `j < i` in `s` with
the upper-triangular product over `i < j` of the transposed factors `f j i`. -/
@[to_additive /-- Reindexing `(i, j) ↦ (j, i)` identifies the lower-triangular sum over `j < i` in
`s` with the upper-triangular sum over `i < j` of the transposed summands `f j i`. -/]
theorem prod_filter_lt_comm (s : Finset α) (f : α → α → M) :
    (∏ i ∈ s, ∏ j ∈ s with j < i, f i j) = ∏ i ∈ s, ∏ j ∈ s with i < j, f j i :=
  prod_comm' fun _ _ ↦ by
    simp only [mem_filter]
    tauto

/-- On a finite subset `s` of a linear order, the off-diagonal double product over `j ∈ s.erase i`
folds onto the strict upper-triangular pairs `i < j` with paired factors `f i j * f j i`. -/
@[to_additive /-- On a finite subset `s` of a linear order, the off-diagonal double sum over
`j ∈ s.erase i` folds onto the strict upper-triangular pairs `i < j` with paired summands
`f i j + f j i`. -/]
theorem prod_erase_eq_prod_lt_mul_swap (s : Finset α) (f : α → α → M) :
    (∏ i ∈ s, ∏ j ∈ s.erase i, f i j) = ∏ i ∈ s, ∏ j ∈ s with i < j, (f i j * f j i) := by
  have herase : ∀ i ∈ s, ∏ j ∈ s.erase i, f i j =
      (∏ j ∈ s with j < i, f i j) * ∏ j ∈ s with i < j, f i j := by
    intro i _
    rw [← prod_filter_mul_prod_filter_not (s.erase i) (· < i) (f i)]
    have hlt : {j ∈ s.erase i | j < i} = {j ∈ s | j < i} := by
      ext j
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, hjs⟩, hji⟩ ↦ ⟨hjs, hji⟩, fun ⟨hjs, hji⟩ ↦ ⟨⟨hji.ne, hjs⟩, hji⟩⟩
    have hgt : {j ∈ s.erase i | ¬j < i} = {j ∈ s | i < j} := by
      ext j
      simp only [mem_filter, mem_erase, not_lt]
      exact ⟨fun ⟨⟨hne, hjs⟩, hij⟩ ↦ ⟨hjs, hij.lt_of_ne' hne⟩,
        fun ⟨hjs, hij⟩ ↦ ⟨⟨hij.ne', hjs⟩, hij.le⟩⟩
    rw [hlt, hgt]
  rw [prod_congr rfl herase, prod_mul_distrib, prod_filter_lt_comm, mul_comm, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ ↦ prod_mul_distrib.symm

/-- If `f : α → α → M` is symmetric on a finite subset `s` of a linear order, then the double
product over `s × s` equals the diagonal product times the square of the strict upper-triangular
product. -/
@[to_additive /-- If `f : α → α → M` is symmetric on a finite subset `s` of a linear order, then
the double sum over `s × s` equals the diagonal sum plus twice the strict upper-triangular sum. -/]
theorem prod_prod_of_symm (s : Finset α) {f : α → α → M}
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i j = f j i) :
    (∏ i ∈ s, ∏ j ∈ s, f i j) = (∏ i ∈ s, f i i) * (∏ i ∈ s, ∏ j ∈ s with i < j, f i j) ^ 2 := by
  rw [prod_prod_eq_mul_diag_mul_lt, prod_filter_lt_comm]
  have hsymm : (∏ i ∈ s, ∏ j ∈ s with i < j, f j i) = ∏ i ∈ s, ∏ j ∈ s with i < j, f i j :=
    prod_congr rfl fun i hi ↦ prod_congr rfl fun j hj ↦ hf j (mem_of_mem_filter j hj) i hi
  rw [hsymm, mul_comm _ (∏ i ∈ s, f i i), mul_assoc, ← sq]

end LinearOrderSquare

/- Concrete `[Nontrivial]` witness on `ℤ` evaluating both sides of the asymmetric integer double
sum `∑ k ∈ range 3, ∑ j ∈ range (k + 1), (2 * k - j + 1)` to `18`. -/
private theorem sum_range_sum_range_succ_int_witness :
    (∑ k ∈ range 3, ∑ j ∈ range (k + 1), (2 * (k : ℤ) - (j : ℤ) + 1)) = 18 ∧
      (∑ j ∈ range 3, ∑ k ∈ Ico j 3, (2 * (k : ℤ) - (j : ℤ) + 1)) = 18 := by
  have h : (∑ k ∈ range 3, ∑ j ∈ range (k + 1), (2 * (k : ℤ) - (j : ℤ) + 1)) = 18 := by decide
  exact ⟨h, (sum_range_sum_range_succ_comm 3 _).symm.trans h⟩

end Finset

end PaperLib
