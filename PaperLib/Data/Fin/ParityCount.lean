/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
# Parity Subsets, Order Embeddings, and Counts in Finite Initial Intervals

This module formalizes the subsets `PaperLib.Fin.evenSubFinset` and `PaperLib.Fin.oddSubFinset`
of even-valued and odd-valued indices in $\mathrm{Fin}\,n$, the strictly increasing order
embeddings `PaperLib.Fin.evenIndexEmb` and `PaperLib.Fin.oddIndexEmb`, parity product and sum
decompositions over arbitrary commutative monoids, and exact cardinality formulas together with
specializations to $2m$, $2m + 1$, and $2m - 2$ ($1 \le m$). All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Fin.evenSubFinset`, `PaperLib.Fin.oddSubFinset`: finsets of even-valued
  ($j \bmod 2 = 0$) and odd-valued ($j \bmod 2 = 1$) elements of $\mathrm{Fin}\,n$.
* `PaperLib.Fin.evenIndexEmb`, `PaperLib.Fin.oddIndexEmb`: strictly increasing order embeddings
  $\mathrm{Fin}\,\lfloor (n + 1) / 2 \rfloor \hookrightarrow \mathrm{Fin}\,n$ ($i \mapsto 2i$) and
  $\mathrm{Fin}\,\lfloor n / 2 \rfloor \hookrightarrow \mathrm{Fin}\,n$ ($i \mapsto 2i + 1$).

## Main results

* `PaperLib.Fin.mem_evenSubFinset`, `PaperLib.Fin.mem_oddSubFinset`,
  `PaperLib.Fin.mem_evenSubFinset_iff_even`, `PaperLib.Fin.mem_oddSubFinset_iff_odd`,
  `PaperLib.Fin.evenSubFinset_eq_filter_mod_two_eq_zero`,
  `PaperLib.Fin.oddSubFinset_eq_filter_mod_two_eq_one`,
  `PaperLib.Fin.evenSubFinset_eq_filter_mod_two_ne_one`,
  `PaperLib.Fin.evenSubFinset_eq_filter_even`, `PaperLib.Fin.oddSubFinset_eq_filter_odd`:
  membership and filter characterizations of `PaperLib.Fin.evenSubFinset` and
  `PaperLib.Fin.oddSubFinset`.
* `PaperLib.Fin.evenSubFinset_disjoint_oddSubFinset`,
  `PaperLib.Fin.evenSubFinset_union_oddSubFinset`, `PaperLib.Fin.compl_evenSubFinset`,
  `PaperLib.Fin.compl_oddSubFinset`, `PaperLib.Fin.map_evenIndexEmb_univ`,
  `PaperLib.Fin.map_oddIndexEmb_univ`, `PaperLib.Fin.evenSubFinset_eq_empty_iff`,
  `PaperLib.Fin.oddSubFinset_eq_empty_iff`: disjointness, union partition, complement duality,
  order-embedding images, and empty/nonempty characterizations.
* `PaperLib.Fin.prod_univ_eq_prod_evenSubFinset_mul_prod_oddSubFinset`,
  `PaperLib.Fin.sum_univ_eq_sum_evenSubFinset_add_sum_oddSubFinset`,
  `PaperLib.Fin.prod_evenSubFinset_eq_prod_fin`, `PaperLib.Fin.sum_evenSubFinset_eq_sum_fin`,
  `PaperLib.Fin.prod_oddSubFinset_eq_prod_fin`, `PaperLib.Fin.sum_oddSubFinset_eq_sum_fin`,
  `PaperLib.Fin.prod_univ_eq_prod_evenIndexEmb_mul_prod_oddIndexEmb`,
  `PaperLib.Fin.sum_univ_eq_sum_evenIndexEmb_add_sum_oddIndexEmb`: parity splitting and
  order-embedding reindexing of products and sums over $\mathrm{Fin}\,n$.
* `PaperLib.Fin.card_oddSubFinset`, `PaperLib.Fin.card_evenSubFinset`,
  `PaperLib.Fin.card_evenSubFinset_two_mul`, `PaperLib.Fin.card_oddSubFinset_two_mul`,
  `PaperLib.Fin.card_evenSubFinset_two_mul_add_one`,
  `PaperLib.Fin.card_oddSubFinset_two_mul_add_one`,
  `PaperLib.Fin.card_evenSubFinset_two_mul_sub_two`,
  `PaperLib.Fin.card_oddSubFinset_two_mul_sub_two`: exact parity cardinalities
  $\lfloor n / 2 \rfloor$ and $\lfloor (n + 1) / 2 \rfloor$ and specializations at $2m$,
  $2m + 1$, and $2m - 2$.
* `PaperLib.Fin.card_filter_mod_two_eq_one`, `PaperLib.Fin.card_filter_mod_two_eq_zero`,
  `PaperLib.Fin.card_filter_not_mod_two_eq_one`, `PaperLib.Fin.card_filter_odd`,
  `PaperLib.Fin.card_filter_even`, `PaperLib.Fin.card_filter_mod_two_eq_one_two_mul_add_one`,
  `PaperLib.Fin.card_filter_mod_two_eq_zero_two_mul_add_one`,
  `PaperLib.Fin.card_filter_not_mod_two_eq_one_two_mul_add_one`: filter cardinality formulas on
  $\mathrm{Fin}\,n$ and $\mathrm{Fin}\,(2m + 1)$.

## References

* [D. E. Knuth, *The Art of Computer Programming. Vol. 1: Fundamental Algorithms*][knuth1997]
  (1997), Addison-Wesley, Reading, MA, Sections 1.2.3 & 1.2.4, ISBN 0-201-89683-4, Zbl 0895.68055.
* [N. Bourbaki, *Algebra. I. Chapters 1-3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. I,
  Sections 1-2, ISBN 3-540-64243-9, Zbl 0904.00001.

## Tags

Fin, parity, even, odd, order embedding, big operators, cardinality
-/

public section

namespace PaperLib.Fin

section SubFinsetsAndEmbeddings

/-- The finset of even-valued indices $j \in \mathrm{Fin}\,n$ (satisfying $j \bmod 2 = 0$). -/
def evenSubFinset (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j.val % 2 = 0

/-- The finset of odd-valued indices $j \in \mathrm{Fin}\,n$ (satisfying $j \bmod 2 = 1$). -/
def oddSubFinset (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j.val % 2 = 1

/-- Membership in `PaperLib.Fin.evenSubFinset n` holds if and only if $j \bmod 2 = 0$. -/
@[simp, grind =]
lemma mem_evenSubFinset {n : ℕ} {j : Fin n} :
    j ∈ evenSubFinset n ↔ j.val % 2 = 0 := by
  simp [evenSubFinset]

/-- Membership in `PaperLib.Fin.oddSubFinset n` holds if and only if $j \bmod 2 = 1$. -/
@[simp, grind =]
lemma mem_oddSubFinset {n : ℕ} {j : Fin n} :
    j ∈ oddSubFinset n ↔ j.val % 2 = 1 := by
  simp [oddSubFinset]

/-- Membership in `PaperLib.Fin.evenSubFinset n` holds if and only if `Even` holds on $j$. -/
lemma mem_evenSubFinset_iff_even {n : ℕ} {j : Fin n} :
    j ∈ evenSubFinset n ↔ Even j.val := by
  rw [mem_evenSubFinset, Nat.even_iff]

/-- Membership in `PaperLib.Fin.oddSubFinset n` holds if and only if `Odd` holds on $j$. -/
lemma mem_oddSubFinset_iff_odd {n : ℕ} {j : Fin n} :
    j ∈ oddSubFinset n ↔ Odd j.val := by
  rw [mem_oddSubFinset, Nat.odd_iff]

/-- In $\mathrm{Fin}\,n$, `PaperLib.Fin.evenSubFinset n` equals the filter of elements satisfying
$j \bmod 2 = 0$. -/
lemma evenSubFinset_eq_filter_mod_two_eq_zero (n : ℕ) :
    evenSubFinset n = Finset.univ.filter fun j ↦ j.val % 2 = 0 := by
  rfl

/-- In $\mathrm{Fin}\,n$, `PaperLib.Fin.oddSubFinset n` equals the filter of elements satisfying
$j \bmod 2 = 1$. -/
lemma oddSubFinset_eq_filter_mod_two_eq_one (n : ℕ) :
    oddSubFinset n = Finset.univ.filter fun j ↦ j.val % 2 = 1 := by
  rfl

/-- In $\mathrm{Fin}\,n$, `PaperLib.Fin.evenSubFinset n` coincides with the filter of elements
satisfying $j \bmod 2 \ne 1$. -/
lemma evenSubFinset_eq_filter_mod_two_ne_one (n : ℕ) :
    evenSubFinset n = Finset.univ.filter fun j ↦ j.val % 2 ≠ 1 := by
  ext j
  simp only [mem_evenSubFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- In $\mathrm{Fin}\,n$, `PaperLib.Fin.evenSubFinset n` coincides with the filter of elements
satisfying `Even`. -/
lemma evenSubFinset_eq_filter_even (n : ℕ) :
    evenSubFinset n = Finset.univ.filter fun j ↦ Even j.val := by
  ext j
  simp only [mem_evenSubFinset_iff_even, Finset.mem_filter, Finset.mem_univ, true_and]

/-- In $\mathrm{Fin}\,n$, `PaperLib.Fin.oddSubFinset n` coincides with the filter of elements
satisfying `Odd`. -/
lemma oddSubFinset_eq_filter_odd (n : ℕ) :
    oddSubFinset n = Finset.univ.filter fun j ↦ Odd j.val := by
  ext j
  simp only [mem_oddSubFinset_iff_odd, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The strictly increasing order embedding $\mathrm{Fin}\,\lfloor (n + 1) / 2 \rfloor
\hookrightarrow \mathrm{Fin}\,n$ sending $i \mapsto 2i$. -/
def evenIndexEmb (n : ℕ) : Fin ((n + 1) / 2) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨2 * i.val, by omega⟩)
    (fun _ _ hij ↦ by simp only [_root_.Fin.lt_def] at hij ⊢; omega)

/-- The underlying natural number of `PaperLib.Fin.evenIndexEmb n i` is $2i$. -/
@[simp, grind =]
lemma val_evenIndexEmb (n : ℕ) (i : Fin ((n + 1) / 2)) :
    (evenIndexEmb n i).val = 2 * i.val := by
  rfl

/-- The strictly increasing order embedding $\mathrm{Fin}\,\lfloor n / 2 \rfloor \hookrightarrow
\mathrm{Fin}\,n$ sending $i \mapsto 2i + 1$. -/
def oddIndexEmb (n : ℕ) : Fin (n / 2) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨2 * i.val + 1, by omega⟩)
    (fun _ _ hij ↦ by simp only [_root_.Fin.lt_def] at hij ⊢; omega)

/-- The underlying natural number of `PaperLib.Fin.oddIndexEmb n i` is $2i + 1$. -/
@[simp, grind =]
lemma val_oddIndexEmb (n : ℕ) (i : Fin (n / 2)) :
    (oddIndexEmb n i).val = 2 * i.val + 1 := by
  rfl

/-- The even and odd index subsets of $\mathrm{Fin}\,n$ are disjoint. -/
lemma evenSubFinset_disjoint_oddSubFinset (n : ℕ) :
    Disjoint (evenSubFinset n) (oddSubFinset n) := by
  rw [Finset.disjoint_left]
  intro j hje hjo
  rw [mem_evenSubFinset] at hje
  rw [mem_oddSubFinset] at hjo
  omega

/-- The even and odd index subsets partition `Finset.univ` on $\mathrm{Fin}\,n$. -/
@[simp, grind =]
lemma evenSubFinset_union_oddSubFinset (n : ℕ) :
    evenSubFinset n ∪ oddSubFinset n = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_evenSubFinset, mem_oddSubFinset, Finset.mem_univ, iff_true]
  omega

/-- In $\mathrm{Fin}\,n$, the complement of `PaperLib.Fin.evenSubFinset n` is
`PaperLib.Fin.oddSubFinset n`. -/
@[simp, grind =]
lemma compl_evenSubFinset (n : ℕ) : (evenSubFinset n)ᶜ = oddSubFinset n := by
  ext j
  simp only [Finset.mem_compl, mem_evenSubFinset, mem_oddSubFinset]
  omega

/-- In $\mathrm{Fin}\,n$, the complement of `PaperLib.Fin.oddSubFinset n` is
`PaperLib.Fin.evenSubFinset n`. -/
@[simp, grind =]
lemma compl_oddSubFinset (n : ℕ) : (oddSubFinset n)ᶜ = evenSubFinset n := by
  rw [← compl_evenSubFinset, compl_compl]

/-- Every image point of `PaperLib.Fin.evenIndexEmb n` lies in `PaperLib.Fin.evenSubFinset n`. -/
lemma evenIndexEmb_mem_evenSubFinset (n : ℕ) (i : Fin ((n + 1) / 2)) :
    evenIndexEmb n i ∈ evenSubFinset n := by
  simp

/-- Every image point of `PaperLib.Fin.oddIndexEmb n` lies in `PaperLib.Fin.oddSubFinset n`. -/
lemma oddIndexEmb_mem_oddSubFinset (n : ℕ) (i : Fin (n / 2)) :
    oddIndexEmb n i ∈ oddSubFinset n := by
  simp

/-- No image point of `PaperLib.Fin.evenIndexEmb n` lies in `PaperLib.Fin.oddSubFinset n`. -/
lemma evenIndexEmb_notMem_oddSubFinset (n : ℕ) (i : Fin ((n + 1) / 2)) :
    evenIndexEmb n i ∉ oddSubFinset n := by
  simp

/-- No image point of `PaperLib.Fin.oddIndexEmb n` lies in `PaperLib.Fin.evenSubFinset n`. -/
lemma oddIndexEmb_notMem_evenSubFinset (n : ℕ) (i : Fin (n / 2)) :
    oddIndexEmb n i ∉ evenSubFinset n := by
  simp

/-- Mapping `Finset.univ` along `PaperLib.Fin.evenIndexEmb n` yields
`PaperLib.Fin.evenSubFinset n`. -/
lemma map_evenIndexEmb_univ (n : ℕ) :
    Finset.univ.map (evenIndexEmb n).toEmbedding = evenSubFinset n := by
  ext j
  simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and,
    mem_evenSubFinset]
  refine ⟨?_, fun hj ↦ ⟨⟨j.val / 2, by omega⟩, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    simp
  · refine _root_.Fin.ext ?_
    rw [val_evenIndexEmb]
    dsimp
    omega

/-- Mapping `Finset.univ` along `PaperLib.Fin.oddIndexEmb n` yields
`PaperLib.Fin.oddSubFinset n`. -/
lemma map_oddIndexEmb_univ (n : ℕ) :
    Finset.univ.map (oddIndexEmb n).toEmbedding = oddSubFinset n := by
  ext j
  simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and,
    mem_oddSubFinset]
  refine ⟨?_, fun hj ↦ ⟨⟨j.val / 2, by omega⟩, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    simp
  · refine _root_.Fin.ext ?_
    rw [val_oddIndexEmb]
    dsimp
    omega

/-- On $\mathrm{Fin}\,0$, `PaperLib.Fin.evenSubFinset 0` is empty. -/
@[simp, grind =]
lemma evenSubFinset_zero : evenSubFinset 0 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun j ↦ j.elim0

/-- On $\mathrm{Fin}\,0$, `PaperLib.Fin.oddSubFinset 0` is empty. -/
@[simp, grind =]
lemma oddSubFinset_zero : oddSubFinset 0 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun j ↦ j.elim0

/-- On $\mathrm{Fin}\,1$, `PaperLib.Fin.oddSubFinset 1` is empty. -/
@[simp, grind =]
lemma oddSubFinset_one : oddSubFinset 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [mem_oddSubFinset] at hj
  omega

/-- For $n > 0$ (`[NeZero n]`), $0 \in \mathrm{Fin}\,n$ lies in `PaperLib.Fin.evenSubFinset n`. -/
lemma zero_mem_evenSubFinset (n : ℕ) [NeZero n] : (0 : Fin n) ∈ evenSubFinset n := by
  simp

end SubFinsetsAndEmbeddings

section ParityBigOperators

variable {M : Type*} [CommMonoid M]

/-- Over any commutative monoid, a product over $\mathrm{Fin}\,n$ splits into the product over
even-valued indices times the product over odd-valued indices. -/
@[to_additive
/-- Over any additive commutative monoid, a sum over $\mathrm{Fin}\,n$ splits into the sum over
even-valued indices plus the sum over odd-valued indices. -/]
theorem prod_univ_eq_prod_evenSubFinset_mul_prod_oddSubFinset {n : ℕ} (f : Fin n → M) :
    ∏ j : Fin n, f j = (∏ j ∈ evenSubFinset n, f j) * ∏ j ∈ oddSubFinset n, f j := by
  rw [← Finset.prod_union (evenSubFinset_disjoint_oddSubFinset n),
    evenSubFinset_union_oddSubFinset]

/-- Over any commutative monoid, a product over `PaperLib.Fin.evenSubFinset n` reindexes along
`PaperLib.Fin.evenIndexEmb n` to a product over $\mathrm{Fin}\,\lfloor (n + 1) / 2 \rfloor$. -/
@[to_additive
/-- Over any additive commutative monoid, a sum over `PaperLib.Fin.evenSubFinset n` reindexes
along `PaperLib.Fin.evenIndexEmb n` to a sum over $\mathrm{Fin}\,\lfloor (n + 1) / 2 \rfloor$. -/]
theorem prod_evenSubFinset_eq_prod_fin {n : ℕ} (f : Fin n → M) :
    ∏ j ∈ evenSubFinset n, f j = ∏ i : Fin ((n + 1) / 2), f (evenIndexEmb n i) := by
  rw [← map_evenIndexEmb_univ, Finset.prod_map]
  rfl

/-- Over any commutative monoid, a product over `PaperLib.Fin.oddSubFinset n` reindexes along
`PaperLib.Fin.oddIndexEmb n` to a product over $\mathrm{Fin}\,\lfloor n / 2 \rfloor$. -/
@[to_additive
/-- Over any additive commutative monoid, a sum over `PaperLib.Fin.oddSubFinset n` reindexes
along `PaperLib.Fin.oddIndexEmb n` to a sum over $\mathrm{Fin}\,\lfloor n / 2 \rfloor$. -/]
theorem prod_oddSubFinset_eq_prod_fin {n : ℕ} (f : Fin n → M) :
    ∏ j ∈ oddSubFinset n, f j = ∏ i : Fin (n / 2), f (oddIndexEmb n i) := by
  rw [← map_oddIndexEmb_univ, Finset.prod_map]
  rfl

/-- Over any commutative monoid, a product over $\mathrm{Fin}\,n$ splits directly along
`PaperLib.Fin.evenIndexEmb n` and `PaperLib.Fin.oddIndexEmb n`. -/
@[to_additive
/-- Over any additive commutative monoid, a sum over $\mathrm{Fin}\,n$ splits directly along
`PaperLib.Fin.evenIndexEmb n` and `PaperLib.Fin.oddIndexEmb n`. -/]
theorem prod_univ_eq_prod_evenIndexEmb_mul_prod_oddIndexEmb {n : ℕ} (f : Fin n → M) :
    ∏ j : Fin n, f j =
      (∏ i : Fin ((n + 1) / 2), f (evenIndexEmb n i)) *
        ∏ i : Fin (n / 2), f (oddIndexEmb n i) := by
  rw [prod_univ_eq_prod_evenSubFinset_mul_prod_oddSubFinset, prod_evenSubFinset_eq_prod_fin,
    prod_oddSubFinset_eq_prod_fin]

end ParityBigOperators

section Cardinalities

/-- In $\mathrm{Fin}\,n$, there are $\lfloor n / 2 \rfloor$ odd-valued indices ($j \bmod 2 = 1$). -/
@[simp, grind =]
lemma card_oddSubFinset (n : ℕ) : (oddSubFinset n).card = n / 2 := by
  rw [← map_oddIndexEmb_univ, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- In $\mathrm{Fin}\,n$, there are $\lfloor (n + 1) / 2 \rfloor$ even-valued indices
($j \bmod 2 = 0$). -/
@[simp, grind =]
lemma card_evenSubFinset (n : ℕ) : (evenSubFinset n).card = (n + 1) / 2 := by
  rw [← map_evenIndexEmb_univ, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `PaperLib.Fin.evenSubFinset n` is empty if and only if $n = 0$. -/
lemma evenSubFinset_eq_empty_iff (n : ℕ) : evenSubFinset n = ∅ ↔ n = 0 := by
  rw [← Finset.card_eq_zero, card_evenSubFinset]
  omega

/-- `PaperLib.Fin.oddSubFinset n` is empty if and only if $n \le 1$. -/
lemma oddSubFinset_eq_empty_iff (n : ℕ) : oddSubFinset n = ∅ ↔ n ≤ 1 := by
  rw [← Finset.card_eq_zero, card_oddSubFinset]
  omega

/-- `PaperLib.Fin.evenSubFinset n` is nonempty if and only if $0 < n$. -/
lemma evenSubFinset_nonempty_iff (n : ℕ) : (evenSubFinset n).Nonempty ↔ 0 < n := by
  rw [← Finset.card_pos, card_evenSubFinset]
  omega

/-- `PaperLib.Fin.oddSubFinset n` is nonempty if and only if $1 < n$. -/
lemma oddSubFinset_nonempty_iff (n : ℕ) : (oddSubFinset n).Nonempty ↔ 1 < n := by
  rw [← Finset.card_pos, card_oddSubFinset]
  omega

/-- In $\mathrm{Fin}\,(2m)$, there are $m$ even-valued indices. -/
lemma card_evenSubFinset_two_mul (m : ℕ) : (evenSubFinset (2 * m)).card = m := by
  rw [card_evenSubFinset]
  omega

/-- In $\mathrm{Fin}\,(2m)$, there are $m$ odd-valued indices. -/
lemma card_oddSubFinset_two_mul (m : ℕ) : (oddSubFinset (2 * m)).card = m := by
  rw [card_oddSubFinset]
  omega

/-- In $\mathrm{Fin}\,(2m + 1)$, there are $m + 1$ even-valued indices. -/
lemma card_evenSubFinset_two_mul_add_one (m : ℕ) :
    (evenSubFinset (2 * m + 1)).card = m + 1 := by
  rw [card_evenSubFinset]
  omega

/-- In $\mathrm{Fin}\,(2m + 1)$, there are $m$ odd-valued indices. -/
lemma card_oddSubFinset_two_mul_add_one (m : ℕ) :
    (oddSubFinset (2 * m + 1)).card = m := by
  rw [card_oddSubFinset]
  omega

/-- For $1 \le m$, in $\mathrm{Fin}\,(2m - 2)$, there are $m - 1$ even-valued indices. -/
lemma card_evenSubFinset_two_mul_sub_two {m : ℕ} (hm : 1 ≤ m) :
    (evenSubFinset (2 * m - 2)).card = m - 1 := by
  rw [card_evenSubFinset]
  omega

/-- For $1 \le m$, in $\mathrm{Fin}\,(2m - 2)$, there are $m - 1$ odd-valued indices. -/
lemma card_oddSubFinset_two_mul_sub_two {m : ℕ} (hm : 1 ≤ m) :
    (oddSubFinset (2 * m - 2)).card = m - 1 := by
  rw [card_oddSubFinset]
  omega

/-- In $\mathrm{Fin}\,n$, filtering `Finset.univ` by $j \bmod 2 = 1$ has cardinality
$\lfloor n / 2 \rfloor$. -/
lemma card_filter_mod_two_eq_one (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val % 2 = 1).card = n / 2 :=
  card_oddSubFinset n

/-- In $\mathrm{Fin}\,n$, filtering `Finset.univ` by $j \bmod 2 = 0$ has cardinality
$\lfloor (n + 1) / 2 \rfloor$. -/
lemma card_filter_mod_two_eq_zero (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun j ↦ j.val % 2 = 0).card = (n + 1) / 2 :=
  card_evenSubFinset n

/-- In $\mathrm{Fin}\,n$, filtering `Finset.univ` by $j \bmod 2 \ne 1$ has cardinality
$\lfloor (n + 1) / 2 \rfloor$. -/
lemma card_filter_not_mod_two_eq_one (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun j ↦ ¬j.val % 2 = 1).card = (n + 1) / 2 := by
  simp only [Nat.mod_two_ne_one, card_filter_mod_two_eq_zero]

/-- In $\mathrm{Fin}\,n$, filtering `Finset.univ` by `Odd` has cardinality
$\lfloor n / 2 \rfloor$. -/
lemma card_filter_odd (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun j ↦ Odd j.val).card = n / 2 := by
  simp only [Nat.odd_iff]
  exact card_oddSubFinset n

/-- In $\mathrm{Fin}\,n$, filtering `Finset.univ` by `Even` has cardinality
$\lfloor (n + 1) / 2 \rfloor$. -/
lemma card_filter_even (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun j ↦ Even j.val).card = (n + 1) / 2 := by
  simp only [Nat.even_iff]
  exact card_evenSubFinset n

/-- In $\mathrm{Fin}\,(2m + 1)$, filtering `Finset.univ` by $j \bmod 2 = 1$ has cardinality $m$. -/
lemma card_filter_mod_two_eq_one_two_mul_add_one (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m + 1))).filter fun j ↦ j.val % 2 = 1).card = m :=
  card_oddSubFinset_two_mul_add_one m

/-- In $\mathrm{Fin}\,(2m + 1)$, filtering `Finset.univ` by $j \bmod 2 = 0$ has cardinality
$m + 1$. -/
lemma card_filter_mod_two_eq_zero_two_mul_add_one (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m + 1))).filter fun j ↦ j.val % 2 = 0).card = m + 1 :=
  card_evenSubFinset_two_mul_add_one m

/-- In $\mathrm{Fin}\,(2m + 1)$, filtering `Finset.univ` by $j \bmod 2 \ne 1$ has cardinality
$m + 1$. -/
lemma card_filter_not_mod_two_eq_one_two_mul_add_one (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m + 1))).filter fun j ↦ ¬j.val % 2 = 1).card = m + 1 := by
  simp only [Nat.mod_two_ne_one, card_filter_mod_two_eq_zero_two_mul_add_one]

end Cardinalities

end PaperLib.Fin
