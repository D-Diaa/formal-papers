module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Weierstrass Product Inequalities and Equality Rigidity

This module develops division-free additive (Bernoulli) and subtractive Weierstrass finite product
inequalities in unit (`1 ± a i`) and scaled (`t ± a i`) form, their single-support equality
rigidity criteria over strict ordered commutative semirings and strict linearly ordered commutative
rings, complementary multiplicative upper bounds, addition-only natural-number specializations, and
concrete `[Nontrivial]` integer witnesses.

## Main declarations

* `Finset.subsingleton_pos_iff_forall_ne_eq_zero`: equivalence between subsingleton positive
  support `{i ∈ s | 0 < a i}` and pairwise vanishing `a i = 0 ∨ a j = 0` for nonnegative `a`.
* `Finset.prod_add_eq_pow_add_pow_mul_sum_of_forall_ne`,
  `Finset.prod_add_eq_pow_add_pow_mul_sum_of_subsingleton`,
  `Finset.prod_one_add_eq_one_add_sum_of_subsingleton`,
  `Finset.prod_sub_eq_pow_sub_pow_mul_sum_of_forall_ne`,
  `Finset.prod_sub_eq_pow_sub_pow_mul_sum_of_subsingleton`,
  `Finset.prod_one_sub_eq_one_sub_sum_of_subsingleton`: unconditional linearization of
  `∏ i ∈ s, (t ± a i)` and `∏ i ∈ s, (1 ± a i)` when at most one summand is nonzero or positive.
* `Finset.pow_add_pow_mul_sum_le_prod_add`, `Finset.one_add_sum_le_prod_one_add`,
  `Finset.pow_add_pow_mul_sum_lt_prod_add_of_pos`, `Finset.one_add_sum_lt_prod_one_add_of_pos`:
  non-strict and strict additive Bernoulli–Weierstrass finite product lower bounds.
* `Finset.prod_add_eq_pow_add_pow_mul_sum_iff`,
  `Finset.prod_add_eq_pow_add_pow_mul_sum_iff_subsingleton`,
  `Finset.prod_one_add_eq_one_add_sum_iff`,
  `Finset.prod_one_add_eq_one_add_sum_iff_subsingleton`: equality rigidity for scaled (`0 < t`)
  and unit additive finite products over a strict ordered commutative semiring.
* `Finset.pow_sub_pow_mul_sum_le_prod_sub`, `Finset.one_sub_sum_le_prod_one_sub`,
  `Finset.pow_sub_pow_mul_sum_lt_prod_sub_of_pos`, `Finset.one_sub_sum_lt_prod_one_sub_of_pos`:
  non-strict and strict subtractive Weierstrass finite product lower bounds.
* `Finset.prod_sub_eq_pow_sub_pow_mul_sum_iff`,
  `Finset.prod_sub_eq_pow_sub_pow_mul_sum_iff_subsingleton`,
  `Finset.prod_one_sub_eq_one_sub_sum_iff`,
  `Finset.prod_one_sub_eq_one_sub_sum_iff_subsingleton`: unconditional equality rigidity for scaled
  (`0 ≤ a i ≤ t`) and unit (`0 ≤ a i ≤ 1`) subtractive Weierstrass products.
* `Finset.one_add_sum_mul_prod_one_sub_le_one`, `Finset.one_sub_sum_mul_prod_one_add_le_one`:
  division-free complementary Weierstrass upper bounds over an ordered commutative ring.
* `Finset.pow_le_prod_sub_add_pow_mul_sum_nat`,
  `Finset.prod_sub_add_pow_mul_sum_eq_pow_nat_iff`: addition-only `ℕ` specialization and rigidity.
* `Finset.prod_add_eq_zero_threshold_witness`, `Finset.prod_sub_eq_int_pos_witness`,
  `Finset.pow_sub_lt_prod_sub_le_sum_int_witness`,
  `Finset.pow_sub_lt_prod_sub_gt_sum_int_witness`: `[Nontrivial]` integer witnesses on `Fin 2 → ℤ`
  and `Fin 3 → ℤ`.
-/

public section

namespace Finset

/-! ### Subsingleton positive support and unconditional single-term product linearization -/

section SubsingletonSupport

/-- For `a : ι → R` nonnegative on `s` in a partially ordered type with zero, `{i ∈ s | 0 < a i}`
is a subsingleton if and only if `a i = 0 ∨ a j = 0` for all distinct `i, j ∈ s`. -/
theorem subsingleton_pos_iff_forall_ne_eq_zero {ι R : Type*} [Zero R] [PartialOrder R]
    {s : Finset ι} {a : ι → R} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ({i ∈ s | 0 < a i} : Set ι).Subsingleton ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = 0 ∨ a j = 0 := by
  refine ⟨fun hsub i hi j hj hij ↦ ?_, fun h i hi j hj ↦ ?_⟩
  · rcases (ha i hi).eq_or_lt with hai | hai
    · exact Or.inl hai.symm
    · rcases (ha j hj).eq_or_lt with haj | haj
      · exact Or.inr haj.symm
      · exact (hij (hsub ⟨hi, hai⟩ ⟨hj, haj⟩)).elim
  · by_contra hij
    exact (h i hi.1 j hj.1 hij).elim hi.2.ne' hj.2.ne'

/-- Over a commutative semiring `R`, if `a i = 0 ∨ a j = 0` for all distinct `i, j ∈ s`, then
`∏ i ∈ s, (t + a i) = t ^ #s + t ^ (#s - 1) * ∑ i ∈ s, a i` for every `t : R`. -/
theorem prod_add_eq_pow_add_pow_mul_sum_of_forall_ne {ι R : Type*} [CommSemiring R]
    {s : Finset ι} {t : R} {a : ι → R} (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = 0 ∨ a j = 0) :
    ∏ i ∈ s, (t + a i) = t ^ #s + t ^ (#s - 1) * ∑ i ∈ s, a i := by
  classical
  by_cases hall : ∀ i ∈ s, a i = 0
  · rw [prod_congr rfl fun i hi ↦ by rw [hall i hi, add_zero], prod_const, sum_eq_zero hall,
      mul_zero, add_zero]
  · push Not at hall
    rcases hall with ⟨i₀, hi₀, hai₀⟩
    have hzero : ∀ j ∈ s.erase i₀, a j = 0 := fun j hj ↦
      (h i₀ hi₀ j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm).resolve_left hai₀
    have hprod_er : ∏ j ∈ s.erase i₀, (t + a j) = t ^ (#s - 1) := by
      rw [prod_congr rfl fun j hj ↦ by rw [hzero j hj, add_zero], prod_const,
        card_erase_of_mem hi₀]
    have hpow : t * t ^ (#s - 1) = t ^ #s := by
      rw [← pow_succ', Nat.sub_add_cancel (card_pos.mpr ⟨i₀, hi₀⟩)]
    rw [← mul_prod_erase s (fun i ↦ t + a i) hi₀, hprod_er, ← add_sum_erase s a hi₀,
      sum_eq_zero hzero, add_zero, add_mul, hpow, mul_comm (a i₀)]

/-- Over a partially ordered commutative semiring `R`, if `0 ≤ a i` on `s` and `{i ∈ s | 0 < a i}`
is a subsingleton, then `∏ i ∈ s, (t + a i) = t ^ #s + t ^ (#s - 1) * ∑ i ∈ s, a i`. -/
theorem prod_add_eq_pow_add_pow_mul_sum_of_subsingleton {ι R : Type*} [CommSemiring R]
    [PartialOrder R] {s : Finset ι} {t : R} {a : ι → R} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hsub : ({i ∈ s | 0 < a i} : Set ι).Subsingleton) :
    ∏ i ∈ s, (t + a i) = t ^ #s + t ^ (#s - 1) * ∑ i ∈ s, a i :=
  prod_add_eq_pow_add_pow_mul_sum_of_forall_ne
    ((subsingleton_pos_iff_forall_ne_eq_zero ha).mp hsub)

/-- Over a partially ordered commutative semiring `R`, if `0 ≤ a i` on `s` and `{i ∈ s | 0 < a i}`
is a subsingleton, then `∏ i ∈ s, (1 + a i) = 1 + ∑ i ∈ s, a i`. -/
theorem prod_one_add_eq_one_add_sum_of_subsingleton {ι R : Type*} [CommSemiring R] [PartialOrder R]
    {s : Finset ι} {a : ι → R} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hsub : ({i ∈ s | 0 < a i} : Set ι).Subsingleton) :
    ∏ i ∈ s, (1 + a i) = 1 + ∑ i ∈ s, a i := by
  simpa using prod_add_eq_pow_add_pow_mul_sum_of_subsingleton (t := (1 : R)) ha hsub

/-- Over a commutative ring `R`, if `a i = 0 ∨ a j = 0` for all distinct `i, j ∈ s`, then
`∏ i ∈ s, (t - a i) = t ^ #s - t ^ (#s - 1) * ∑ i ∈ s, a i` for every `t : R`. -/
theorem prod_sub_eq_pow_sub_pow_mul_sum_of_forall_ne {ι R : Type*} [CommRing R]
    {s : Finset ι} {t : R} {a : ι → R} (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = 0 ∨ a j = 0) :
    ∏ i ∈ s, (t - a i) = t ^ #s - t ^ (#s - 1) * ∑ i ∈ s, a i := by
  have hneg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → -a i = 0 ∨ -a j = 0 := fun i hi j hj hij ↦ by
    simpa only [neg_eq_zero] using h i hi j hj hij
  simpa only [sub_eq_add_neg, sum_neg_distrib, mul_neg] using
    prod_add_eq_pow_add_pow_mul_sum_of_forall_ne (t := t) hneg

/-- Over a partially ordered commutative ring `R`, if `0 ≤ a i` on `s` and `{i ∈ s | 0 < a i}` is a
subsingleton, then `∏ i ∈ s, (t - a i) = t ^ #s - t ^ (#s - 1) * ∑ i ∈ s, a i`. -/
theorem prod_sub_eq_pow_sub_pow_mul_sum_of_subsingleton {ι R : Type*} [CommRing R] [PartialOrder R]
    {s : Finset ι} {t : R} {a : ι → R} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hsub : ({i ∈ s | 0 < a i} : Set ι).Subsingleton) :
    ∏ i ∈ s, (t - a i) = t ^ #s - t ^ (#s - 1) * ∑ i ∈ s, a i :=
  prod_sub_eq_pow_sub_pow_mul_sum_of_forall_ne
    ((subsingleton_pos_iff_forall_ne_eq_zero ha).mp hsub)

/-- Over a partially ordered commutative ring `R`, if `0 ≤ a i` on `s` and `{i ∈ s | 0 < a i}` is a
subsingleton, then `∏ i ∈ s, (1 - a i) = 1 - ∑ i ∈ s, a i`. -/
theorem prod_one_sub_eq_one_sub_sum_of_subsingleton {ι R : Type*} [CommRing R] [PartialOrder R]
    {s : Finset ι} {a : ι → R} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hsub : ({i ∈ s | 0 < a i} : Set ι).Subsingleton) :
    ∏ i ∈ s, (1 - a i) = 1 - ∑ i ∈ s, a i := by
  simpa using prod_sub_eq_pow_sub_pow_mul_sum_of_subsingleton (t := (1 : R)) ha hsub

end SubsingletonSupport

/-! ### Additive and scaled Bernoulli–Weierstrass product lower bounds and equality rigidity -/

section OrderedCommSemiring

variable {ι R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- **Scaled additive Bernoulli–Weierstrass inequality** over an ordered commutative semiring `R`:
for `0 ≤ t` and `0 ≤ a i` on `s`, `t ^ #s + t ^ (#s - 1) * ∑ i ∈ s, a i ≤ ∏ i ∈ s, (t + a i)`. -/
theorem pow_add_pow_mul_sum_le_prod_add {s : Finset ι} {t : R} {a : ι → R} (ht : 0 ≤ t)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    t ^ #s + t ^ (#s - 1) * ∑ i ∈ s, a i ≤ ∏ i ∈ s, (t + a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x u hxu ih =>
    rcases u.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hu : ∀ i ∈ u, 0 ≤ a i := fun i hi ↦ ha i (mem_insert_of_mem hi)
      have hax : 0 ≤ a x := ha x (mem_insert_self x u)
      have hu_pos : 1 ≤ #u := card_pos.mpr hne
      have hcard : #(insert x u) = (#u - 1) + 2 := by rw [card_insert_of_notMem hxu]; omega
      have hcard_sub : #(insert x u) - 1 = (#u - 1) + 1 := by omega
      have ih' := ih hu
      rw [show t ^ #u = t ^ ((#u - 1) + 1) by rw [Nat.sub_add_cancel hu_pos]] at ih'
      rw [hcard_sub, hcard, prod_insert hxu, sum_insert hxu]
      have hexp : (t + a x) * (t ^ ((#u - 1) + 1) + t ^ (#u - 1) * ∑ i ∈ u, a i) =
          (t ^ ((#u - 1) + 2) + t ^ ((#u - 1) + 1) * (a x + ∑ i ∈ u, a i)) +
            a x * (t ^ (#u - 1) * ∑ i ∈ u, a i) := by ring
      have hrem : 0 ≤ a x * (t ^ (#u - 1) * ∑ i ∈ u, a i) :=
        mul_nonneg hax (mul_nonneg (pow_nonneg ht _) (sum_nonneg hu))
      exact (le_add_of_nonneg_right hrem).trans
        (hexp ▸ mul_le_mul_of_nonneg_left ih' (add_nonneg ht hax))

/-- **Additive Bernoulli–Weierstrass product inequality** over an ordered commutative semiring `R`:
if `0 ≤ a i` for every `i ∈ s`, then `1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i)`. -/
theorem one_add_sum_le_prod_one_add {s : Finset ι} {a : ι → R} (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  simpa using pow_add_pow_mul_sum_le_prod_add (t := (1 : R)) zero_le_one ha

end OrderedCommSemiring

section StrictOrderedCommSemiring

variable {ι R : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- **Strict scaled additive Bernoulli–Weierstrass inequality** over a strict ordered commutative
semiring `R`: when `0 < t`, `0 ≤ a k` on `s`, and distinct `i, j ∈ s` satisfy `0 < a i` and
`0 < a j`, `t ^ #s + t ^ (#s - 1) * ∑ k ∈ s, a k < ∏ k ∈ s, (t + a k)`. -/
theorem pow_add_pow_mul_sum_lt_prod_add_of_pos {s : Finset ι} {t : R} {a : ι → R} (ht : 0 < t)
    (ha : ∀ k ∈ s, 0 ≤ a k) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hai : 0 < a i) (haj : 0 < a j) :
    t ^ #s + t ^ (#s - 1) * ∑ k ∈ s, a k < ∏ k ∈ s, (t + a k) := by
  classical
  let u := (s.erase i).erase j
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have hprod : ∏ k ∈ s, (t + a k) = (t + a i) * (t + a j) * ∏ k ∈ u, (t + a k) := by
    rw [← mul_prod_erase s (fun k ↦ t + a k) hi, ← mul_prod_erase (s.erase i) _ hj', mul_assoc]
  have hsum : ∑ k ∈ s, a k = a i + a j + ∑ k ∈ u, a k := by
    rw [← add_sum_erase s a hi, ← add_sum_erase (s.erase i) a hj', add_assoc]
  have hc1 := card_erase_add_one hi
  have hc2 : #u + 1 = #(s.erase i) := card_erase_add_one hj'
  have haij : 0 < a i * a j := mul_pos hai haj
  rcases u.eq_empty_or_nonempty with hu_emp | hu_ne
  · have hs_card : #s = 2 := by have := card_eq_zero.mpr hu_emp; omega
    rw [hprod, hsum, hu_emp, prod_empty, mul_one, sum_empty, add_zero, hs_card]
    have hexp : (t + a i) * (t + a j) = (t ^ 2 + t ^ (2 - 1) * (a i + a j)) + a i * a j := by ring
    exact hexp ▸ lt_add_of_pos_right _ haij
  · have hu_pos : 1 ≤ #u := card_pos.mpr hu_ne
    have hs_card : #s = (#u - 1) + 3 := by omega
    have hs_sub : #s - 1 = (#u - 1) + 2 := by omega
    have hu_nn : ∀ k ∈ u, 0 ≤ a k := fun k hk ↦ ha k (mem_of_mem_erase (mem_of_mem_erase hk))
    have hle_u := pow_add_pow_mul_sum_le_prod_add ht.le hu_nn
    rw [show t ^ #u = t ^ ((#u - 1) + 1) by rw [Nat.sub_add_cancel hu_pos]] at hle_u
    have hmul := mul_le_mul_of_nonneg_left hle_u
      (mul_nonneg (add_nonneg ht.le hai.le) (add_nonneg ht.le haj.le))
    have hexp : (t + a i) * (t + a j) * (t ^ ((#u - 1) + 1) + t ^ (#u - 1) * ∑ k ∈ u, a k) =
        (t ^ ((#u - 1) + 3) + t ^ ((#u - 1) + 2) * (a i + a j + ∑ k ∈ u, a k)) +
          (t ^ ((#u - 1) + 1) * (a i * a j) +
            (t * (a i + a j) + a i * a j) * (t ^ (#u - 1) * ∑ k ∈ u, a k)) := by ring
    have hrem_pos : 0 < t ^ ((#u - 1) + 1) * (a i * a j) +
        (t * (a i + a j) + a i * a j) * (t ^ (#u - 1) * ∑ k ∈ u, a k) :=
      add_pos_of_pos_of_nonneg (mul_pos (pow_pos ht _) haij)
        (mul_nonneg (add_nonneg (mul_nonneg ht.le (add_nonneg hai.le haj.le)) haij.le)
          (mul_nonneg (pow_nonneg ht.le _) (sum_nonneg hu_nn)))
    rw [hprod, hsum, hs_sub, hs_card]
    exact (lt_add_of_pos_right _ hrem_pos).trans_le (hexp ▸ hmul)

/-- **Strict additive Bernoulli–Weierstrass inequality** over a strict ordered commutative semiring
`R`: when `0 ≤ a k` on `s` and distinct `i, j ∈ s` satisfy `0 < a i` and `0 < a j`,
`1 + ∑ k ∈ s, a k < ∏ k ∈ s, (1 + a k)`. -/
theorem one_add_sum_lt_prod_one_add_of_pos {s : Finset ι} {a : ι → R} (ha : ∀ k ∈ s, 0 ≤ a k)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hai : 0 < a i) (haj : 0 < a j) :
    1 + ∑ k ∈ s, a k < ∏ k ∈ s, (1 + a k) := by
  simpa using pow_add_pow_mul_sum_lt_prod_add_of_pos zero_lt_one ha hi hj hij hai haj

/-- **Equality rigidity for scaled additive Bernoulli–Weierstrass products** over a strict ordered
commutative semiring `R`: under `0 < t` and `0 ≤ a i` on `s`, equality holds if and only if
`a i = 0 ∨ a j = 0` for all distinct `i, j ∈ s`. -/
theorem prod_add_eq_pow_add_pow_mul_sum_iff {s : Finset ι} {t : R} {a : ι → R} (ht : 0 < t)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (t + a i) = t ^ #s + t ^ (#s - 1) * ∑ i ∈ s, a i ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = 0 ∨ a j = 0 := by
  refine ⟨fun heq i hi j hj hij ↦ ?_, prod_add_eq_pow_add_pow_mul_sum_of_forall_ne⟩
  by_contra hnot
  push Not at hnot
  exact (pow_add_pow_mul_sum_lt_prod_add_of_pos ht ha hi hj hij
    ((ha i hi).lt_of_ne' hnot.1) ((ha j hj).lt_of_ne' hnot.2)).ne' heq

/-- Subsingleton-support form of `Finset.prod_add_eq_pow_add_pow_mul_sum_iff`. -/
theorem prod_add_eq_pow_add_pow_mul_sum_iff_subsingleton {s : Finset ι} {t : R} {a : ι → R}
    (ht : 0 < t) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (t + a i) = t ^ #s + t ^ (#s - 1) * ∑ i ∈ s, a i ↔
      ({i ∈ s | 0 < a i} : Set ι).Subsingleton := by
  rw [prod_add_eq_pow_add_pow_mul_sum_iff ht ha, subsingleton_pos_iff_forall_ne_eq_zero ha]

/-- **Equality rigidity for unit additive Bernoulli–Weierstrass products** over a strict ordered
commutative semiring `R`: under `0 ≤ a i` on `s`, `∏ i ∈ s, (1 + a i) = 1 + ∑ i ∈ s, a i` holds if
and only if `a i = 0 ∨ a j = 0` for all distinct `i, j ∈ s`. -/
theorem prod_one_add_eq_one_add_sum_iff {s : Finset ι} {a : ι → R} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (1 + a i) = 1 + ∑ i ∈ s, a i ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = 0 ∨ a j = 0 := by
  simpa using prod_add_eq_pow_add_pow_mul_sum_iff (t := (1 : R)) zero_lt_one ha

/-- Subsingleton-support form of `Finset.prod_one_add_eq_one_add_sum_iff`. -/
theorem prod_one_add_eq_one_add_sum_iff_subsingleton {s : Finset ι} {a : ι → R}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (1 + a i) = 1 + ∑ i ∈ s, a i ↔ ({i ∈ s | 0 < a i} : Set ι).Subsingleton := by
  rw [prod_one_add_eq_one_add_sum_iff ha, subsingleton_pos_iff_forall_ne_eq_zero ha]

end StrictOrderedCommSemiring

/-! ### Subtractive Weierstrass product inequalities, complementary upper bounds, and rigidity -/

section OrderedCommRing

variable {ι R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- **Scaled subtractive Weierstrass product inequality** over an ordered commutative ring `R`: if
`0 ≤ a i ≤ t` on `s`, then `t ^ #s - t ^ (#s - 1) * ∑ i ∈ s, a i ≤ ∏ i ∈ s, (t - a i)`. -/
theorem pow_sub_pow_mul_sum_le_prod_sub {s : Finset ι} {t : R} {a : ι → R}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (hat : ∀ i ∈ s, a i ≤ t) :
    t ^ #s - t ^ (#s - 1) * ∑ i ∈ s, a i ≤ ∏ i ∈ s, (t - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x u hxu ih =>
    rcases u.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    · have ht : 0 ≤ t := (ha0 y (mem_insert_of_mem hy)).trans (hat y (mem_insert_of_mem hy))
      have hu0 : ∀ i ∈ u, 0 ≤ a i := fun i hi ↦ ha0 i (mem_insert_of_mem hi)
      have hut : ∀ i ∈ u, a i ≤ t := fun i hi ↦ hat i (mem_insert_of_mem hi)
      have hax0 : 0 ≤ a x := ha0 x (mem_insert_self x u)
      have haxt : 0 ≤ t - a x := sub_nonneg.mpr (hat x (mem_insert_self x u))
      have hu_pos : 1 ≤ #u := card_pos.mpr ⟨y, hy⟩
      have hcard : #(insert x u) = (#u - 1) + 2 := by rw [card_insert_of_notMem hxu]; omega
      have hcard_sub : #(insert x u) - 1 = (#u - 1) + 1 := by omega
      have ih' := ih hu0 hut
      rw [show t ^ #u = t ^ ((#u - 1) + 1) by rw [Nat.sub_add_cancel hu_pos]] at ih'
      rw [hcard_sub, hcard, prod_insert hxu, sum_insert hxu]
      have hexp : (t - a x) * (t ^ ((#u - 1) + 1) - t ^ (#u - 1) * ∑ i ∈ u, a i) =
          (t ^ ((#u - 1) + 2) - t ^ ((#u - 1) + 1) * (a x + ∑ i ∈ u, a i)) +
            a x * (t ^ (#u - 1) * ∑ i ∈ u, a i) := by ring
      have hrem : 0 ≤ a x * (t ^ (#u - 1) * ∑ i ∈ u, a i) :=
        mul_nonneg hax0 (mul_nonneg (pow_nonneg ht _) (sum_nonneg hu0))
      exact (le_add_of_nonneg_right hrem).trans (hexp ▸ mul_le_mul_of_nonneg_left ih' haxt)

/-- **Unit subtractive Weierstrass product inequality** over an ordered commutative ring `R`: if
`0 ≤ a i ≤ 1` for every `i ∈ s`, then `1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)`. -/
theorem one_sub_sum_le_prod_one_sub {s : Finset ι} {a : ι → R}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  simpa using pow_sub_pow_mul_sum_le_prod_sub (t := (1 : R)) ha0 ha1

/-- **Complementary Weierstrass upper bound for `(1 - a i)`** over an ordered commutative ring `R`:
if `0 ≤ a i ≤ 1` on `s`, then `(1 + ∑ i ∈ s, a i) * ∏ i ∈ s, (1 - a i) ≤ 1`. -/
theorem one_add_sum_mul_prod_one_sub_le_one {s : Finset ι} {a : ι → R}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    (1 + ∑ i ∈ s, a i) * ∏ i ∈ s, (1 - a i) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x u hxu ih =>
    have hu0 : ∀ i ∈ u, 0 ≤ a i := fun i hi ↦ ha0 i (mem_insert_of_mem hi)
    have hu1 : ∀ i ∈ u, a i ≤ 1 := fun i hi ↦ ha1 i (mem_insert_of_mem hi)
    have hax0 : 0 ≤ a x := ha0 x (mem_insert_self x u)
    have hprod_nn : 0 ≤ ∏ i ∈ u, (1 - a i) := prod_nonneg fun i hi ↦ sub_nonneg.mpr (hu1 i hi)
    have hstep : (1 + (a x + ∑ i ∈ u, a i)) * (1 - a x) ≤ 1 + ∑ i ∈ u, a i := by
      have hexp : (1 + (a x + ∑ i ∈ u, a i)) * (1 - a x) =
          (1 + ∑ i ∈ u, a i) - a x * (a x + ∑ i ∈ u, a i) := by ring
      exact hexp ▸ sub_le_self _ (mul_nonneg hax0 (add_nonneg hax0 (sum_nonneg hu0)))
    rw [sum_insert hxu, prod_insert hxu, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hstep hprod_nn).trans (ih hu0 hu1)

/-- **Complementary Weierstrass upper bound for `(1 + a i)`** over an ordered commutative ring `R`:
if `0 ≤ a i` on `s` and `∑ i ∈ s, a i ≤ 1`, then `(1 - ∑ i ∈ s, a i) * ∏ i ∈ s, (1 + a i) ≤ 1`. -/
theorem one_sub_sum_mul_prod_one_add_le_one {s : Finset ι} {a : ι → R}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ≤ 1) :
    (1 - ∑ i ∈ s, a i) * ∏ i ∈ s, (1 + a i) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x u hxu ih =>
    have hu0 : ∀ i ∈ u, 0 ≤ a i := fun i hi ↦ ha0 i (mem_insert_of_mem hi)
    have hax0 : 0 ≤ a x := ha0 x (mem_insert_self x u)
    rw [sum_insert hxu] at hsum ⊢
    have hsum_u : ∑ i ∈ u, a i ≤ 1 := (le_add_of_nonneg_left hax0).trans hsum
    have hprod_nn : 0 ≤ ∏ i ∈ u, (1 + a i) :=
      prod_nonneg fun i hi ↦ add_nonneg zero_le_one (hu0 i hi)
    have hstep : (1 - (a x + ∑ i ∈ u, a i)) * (1 + a x) ≤ 1 - ∑ i ∈ u, a i := by
      have hexp : (1 - (a x + ∑ i ∈ u, a i)) * (1 + a x) =
          (1 - ∑ i ∈ u, a i) - a x * (a x + ∑ i ∈ u, a i) := by ring
      exact hexp ▸ sub_le_self _ (mul_nonneg hax0 (add_nonneg hax0 (sum_nonneg hu0)))
    rw [prod_insert hxu, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hstep hprod_nn).trans (ih hu0 hsum_u)

end OrderedCommRing

section StrictOrderedCommRing

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Strict scaled subtractive Weierstrass inequality** over a strict linearly ordered commutative
ring `R`: if `0 ≤ a k ≤ t` on `s` and distinct `i, j ∈ s` satisfy `0 < a i` and `0 < a j`, then
`t ^ #s - t ^ (#s - 1) * ∑ k ∈ s, a k < ∏ k ∈ s, (t - a k)`. -/
theorem pow_sub_pow_mul_sum_lt_prod_sub_of_pos {s : Finset ι} {t : R} {a : ι → R}
    (ha0 : ∀ k ∈ s, 0 ≤ a k) (hat : ∀ k ∈ s, a k ≤ t) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) (hai : 0 < a i) (haj : 0 < a j) :
    t ^ #s - t ^ (#s - 1) * ∑ k ∈ s, a k < ∏ k ∈ s, (t - a k) := by
  classical
  have ht : 0 < t := hai.trans_le (hat i hi)
  let u := (s.erase i).erase j
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have hc1 := card_erase_add_one hi
  have hc2 : #u + 1 = #(s.erase i) := card_erase_add_one hj'
  rcases lt_or_ge t (∑ k ∈ s, a k) with hgt | hle
  · have hs_pos : 1 ≤ #s := by omega
    have hlhs_neg : t ^ #s - t ^ (#s - 1) * ∑ k ∈ s, a k < 0 := by
      rw [show t ^ #s = t ^ (#s - 1) * t by rw [← pow_succ, Nat.sub_add_cancel hs_pos], ← mul_sub]
      exact mul_neg_of_pos_of_neg (pow_pos ht _) (sub_neg.mpr hgt)
    exact hlhs_neg.trans_le (prod_nonneg fun k hk ↦ sub_nonneg.mpr (hat k hk))
  · have hprod : ∏ k ∈ s, (t - a k) = (t - a i) * (t - a j) * ∏ k ∈ u, (t - a k) := by
      rw [← mul_prod_erase s (fun k ↦ t - a k) hi, ← mul_prod_erase (s.erase i) _ hj', mul_assoc]
    have hsum : ∑ k ∈ s, a k = a i + a j + ∑ k ∈ u, a k := by
      rw [← add_sum_erase s a hi, ← add_sum_erase (s.erase i) a hj', add_assoc]
    have hu0 : ∀ k ∈ u, 0 ≤ a k := fun k hk ↦ ha0 k (mem_of_mem_erase (mem_of_mem_erase hk))
    have hut : ∀ k ∈ u, a k ≤ t := fun k hk ↦ hat k (mem_of_mem_erase (mem_of_mem_erase hk))
    have hpu_pos : 0 < ∏ k ∈ u, (t - a k) := by
      refine prod_pos fun k hk ↦ sub_pos.mpr ?_
      have hai_ak : a i + a k ≤ ∑ m ∈ s, a m := by
        rw [hsum]
        exact (add_right_comm (a i) (a j) (a k) ▸ le_add_of_nonneg_right haj.le).trans
          (add_le_add le_rfl (single_le_sum hu0 hk))
      exact (lt_add_of_pos_left (a k) hai).trans_le (hai_ak.trans hle)
    have htwo : t * (t - (a i + a j)) < (t - a i) * (t - a j) := by
      have hexp : (t - a i) * (t - a j) = t * (t - (a i + a j)) + a i * a j := by ring
      exact hexp ▸ lt_add_of_pos_right _ (mul_pos hai haj)
    have hstrict : t * (t - (a i + a j)) * ∏ k ∈ u, (t - a k) < ∏ k ∈ s, (t - a k) :=
      hprod ▸ mul_lt_mul_of_pos_right htwo hpu_pos
    rcases u.eq_empty_or_nonempty with hu_emp | hu_ne
    · have hs_card : #s = 2 := by have := card_eq_zero.mpr hu_emp; omega
      rw [hsum, hu_emp, sum_empty, add_zero, hs_card]
      rw [hu_emp, prod_empty, mul_one] at hstrict
      exact (by ring : t ^ 2 - t ^ (2 - 1) * (a i + a j) = t * (t - (a i + a j))).trans_lt hstrict
    · have hu_pos : 1 ≤ #u := card_pos.mpr hu_ne
      have hs_card : #s = (#u - 1) + 3 := by omega
      have hs_sub : #s - 1 = (#u - 1) + 2 := by omega
      have hle_u := pow_sub_pow_mul_sum_le_prod_sub hu0 hut
      rw [show t ^ #u = t ^ ((#u - 1) + 1) by rw [Nat.sub_add_cancel hu_pos]] at hle_u
      have haij_le_t : a i + a j ≤ t :=
        (le_add_of_nonneg_right (sum_nonneg hu0)).trans (hsum ▸ hle)
      have hmul := mul_le_mul_of_nonneg_left hle_u (mul_nonneg ht.le (sub_nonneg.mpr haij_le_t))
      have hexp : t * (t - (a i + a j)) * (t ^ ((#u - 1) + 1) - t ^ (#u - 1) * ∑ k ∈ u, a k) =
          (t ^ ((#u - 1) + 3) - t ^ ((#u - 1) + 2) * (a i + a j + ∑ k ∈ u, a k)) +
            t ^ ((#u - 1) + 1) * (a i + a j) * ∑ k ∈ u, a k := by ring
      have hrem_nn : 0 ≤ t ^ ((#u - 1) + 1) * (a i + a j) * ∑ k ∈ u, a k :=
        mul_nonneg (mul_nonneg (pow_nonneg ht.le _) (add_nonneg hai.le haj.le)) (sum_nonneg hu0)
      rw [hsum, hs_sub, hs_card]
      exact ((le_add_of_nonneg_right hrem_nn).trans (hexp ▸ hmul)).trans_lt hstrict

/-- **Strict unit subtractive Weierstrass inequality** over a strict linearly ordered commutative
ring `R`: if `0 ≤ a k ≤ 1` on `s` and distinct `i, j ∈ s` satisfy `0 < a i` and `0 < a j`, then
`1 - ∑ k ∈ s, a k < ∏ k ∈ s, (1 - a k)`. -/
theorem one_sub_sum_lt_prod_one_sub_of_pos {s : Finset ι} {a : ι → R}
    (ha0 : ∀ k ∈ s, 0 ≤ a k) (ha1 : ∀ k ∈ s, a k ≤ 1) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) (hai : 0 < a i) (haj : 0 < a j) :
    1 - ∑ k ∈ s, a k < ∏ k ∈ s, (1 - a k) := by
  simpa using pow_sub_pow_mul_sum_lt_prod_sub_of_pos ha0 ha1 hi hj hij hai haj

/-- **Equality rigidity for scaled subtractive Weierstrass products** over a strict linearly ordered
commutative ring `R`: under `0 ≤ a i ≤ t` on `s`, equality holds if and only if
`a i = 0 ∨ a j = 0` for all distinct `i, j ∈ s`. -/
theorem prod_sub_eq_pow_sub_pow_mul_sum_iff {s : Finset ι} {t : R} {a : ι → R}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (hat : ∀ i ∈ s, a i ≤ t) :
    ∏ i ∈ s, (t - a i) = t ^ #s - t ^ (#s - 1) * ∑ i ∈ s, a i ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = 0 ∨ a j = 0 := by
  refine ⟨fun heq i hi j hj hij ↦ ?_, prod_sub_eq_pow_sub_pow_mul_sum_of_forall_ne⟩
  by_contra hnot
  push Not at hnot
  exact (pow_sub_pow_mul_sum_lt_prod_sub_of_pos ha0 hat hi hj hij
    ((ha0 i hi).lt_of_ne' hnot.1) ((ha0 j hj).lt_of_ne' hnot.2)).ne' heq

/-- Subsingleton-support form of `Finset.prod_sub_eq_pow_sub_pow_mul_sum_iff`. -/
theorem prod_sub_eq_pow_sub_pow_mul_sum_iff_subsingleton {s : Finset ι} {t : R} {a : ι → R}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (hat : ∀ i ∈ s, a i ≤ t) :
    ∏ i ∈ s, (t - a i) = t ^ #s - t ^ (#s - 1) * ∑ i ∈ s, a i ↔
      ({i ∈ s | 0 < a i} : Set ι).Subsingleton := by
  rw [prod_sub_eq_pow_sub_pow_mul_sum_iff ha0 hat, subsingleton_pos_iff_forall_ne_eq_zero ha0]

/-- **Equality rigidity for unit subtractive Weierstrass products** over a strict linearly ordered
commutative ring `R`: under `0 ≤ a i ≤ 1` on `s`, `∏ i ∈ s, (1 - a i) = 1 - ∑ i ∈ s, a i` holds if
and only if `a i = 0 ∨ a j = 0` for all distinct `i, j ∈ s`. -/
theorem prod_one_sub_eq_one_sub_sum_iff {s : Finset ι} {a : ι → R}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    ∏ i ∈ s, (1 - a i) = 1 - ∑ i ∈ s, a i ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = 0 ∨ a j = 0 := by
  simpa using prod_sub_eq_pow_sub_pow_mul_sum_iff (t := (1 : R)) ha0 ha1

/-- Subsingleton-support form of `Finset.prod_one_sub_eq_one_sub_sum_iff`. -/
theorem prod_one_sub_eq_one_sub_sum_iff_subsingleton {s : Finset ι} {a : ι → R}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    ∏ i ∈ s, (1 - a i) = 1 - ∑ i ∈ s, a i ↔ ({i ∈ s | 0 < a i} : Set ι).Subsingleton := by
  rw [prod_one_sub_eq_one_sub_sum_iff ha0 ha1, subsingleton_pos_iff_forall_ne_eq_zero ha0]

end StrictOrderedCommRing

/-! ### Addition-only natural-number specialization -/

section NatSpecialization

/-- **Scaled Weierstrass product inequality on `ℕ`** in subtraction-clamping-free additive form: if
`a i ≤ t` on `s`, then `t ^ #s ≤ (∏ i ∈ s, (t - a i)) + t ^ (#s - 1) * ∑ i ∈ s, a i`. -/
theorem pow_le_prod_sub_add_pow_mul_sum_nat {ι : Type*} {s : Finset ι} {t : ℕ} {a : ι → ℕ}
    (hat : ∀ i ∈ s, a i ≤ t) :
    t ^ #s ≤ (∏ i ∈ s, (t - a i)) + t ^ (#s - 1) * ∑ i ∈ s, a i := by
  have hz := pow_sub_pow_mul_sum_le_prod_sub (s := s) (t := (t : ℤ)) (a := fun i ↦ (a i : ℤ))
    (fun i _ ↦ Int.natCast_nonneg _) (fun i hi ↦ Nat.cast_le.mpr (hat i hi))
  have hcast : ∏ i ∈ s, ((t : ℤ) - (a i : ℤ)) = ((∏ i ∈ s, (t - a i) : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun i hi ↦ (Nat.cast_sub (hat i hi)).symm
  rw [hcast, sub_le_iff_le_add] at hz
  exact_mod_cast hz

/-- **Equality rigidity for the scaled Weierstrass inequality on `ℕ`**: under `a i ≤ t` on `s`,
`(∏ i ∈ s, (t - a i)) + t ^ (#s - 1) * ∑ i ∈ s, a i = t ^ #s` holds if and only if
`a i = 0 ∨ a j = 0` for all distinct `i, j ∈ s`. -/
theorem prod_sub_add_pow_mul_sum_eq_pow_nat_iff {ι : Type*} {s : Finset ι} {t : ℕ} {a : ι → ℕ}
    (hat : ∀ i ∈ s, a i ≤ t) :
    (∏ i ∈ s, (t - a i)) + t ^ (#s - 1) * ∑ i ∈ s, a i = t ^ #s ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = 0 ∨ a j = 0 := by
  have hcast : ((∏ i ∈ s, (t - a i) : ℕ) : ℤ) = ∏ i ∈ s, ((t : ℤ) - (a i : ℤ)) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun i hi ↦ Nat.cast_sub (hat i hi)
  calc (∏ i ∈ s, (t - a i)) + t ^ (#s - 1) * ∑ i ∈ s, a i = t ^ #s
      ↔ (((∏ i ∈ s, (t - a i)) + t ^ (#s - 1) * ∑ i ∈ s, a i : ℕ) : ℤ) = ((t ^ #s : ℕ) : ℤ) :=
        Nat.cast_inj.symm
    _ ↔ ∏ i ∈ s, ((t : ℤ) - (a i : ℤ)) =
          (t : ℤ) ^ #s - (t : ℤ) ^ (#s - 1) * ∑ i ∈ s, (a i : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sum, hcast,
          ← eq_sub_iff_add_eq]
    _ ↔ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (a i : ℤ) = 0 ∨ (a j : ℤ) = 0 :=
        prod_sub_eq_pow_sub_pow_mul_sum_iff (fun i _ ↦ Int.natCast_nonneg _)
          (fun i hi ↦ Nat.cast_le.mpr (hat i hi))
    _ ↔ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = 0 ∨ a j = 0 := by simp only [Nat.cast_eq_zero]

end NatSpecialization

/-! ### `[Nontrivial]` integer witnesses -/

section Witnesses

/-- Threshold sharpness witness on `Fin 3 → ℤ`: at `t = 0`, `a = ![1, 1, 0]` has two positive
entries yet satisfies `∏ i, (0 + a i) = 0 ^ 3 + 0 ^ 2 * ∑ i, a i`, showing `0 < t` is essential in
`Finset.prod_add_eq_pow_add_pow_mul_sum_iff`. -/
theorem prod_add_eq_zero_threshold_witness :
    ∃ a : Fin 3 → ℤ, (∀ i, 0 ≤ a i) ∧ 0 < a 0 ∧ 0 < a 1 ∧
      ∏ i ∈ (univ : Finset (Fin 3)), ((0 : ℤ) + a i) =
        (0 : ℤ) ^ #(univ : Finset (Fin 3)) +
          (0 : ℤ) ^ (#(univ : Finset (Fin 3)) - 1) * ∑ i ∈ (univ : Finset (Fin 3)), a i :=
  ⟨![1, 1, 0], by decide, by decide, by decide, by decide⟩

/-- Positive `[Nontrivial]` equality witness on `Fin 3 → ℤ`: for `t = 5` and `a = ![0, 3, 0]`,
`0 ≤ a i ≤ t`, `0 < a 1`, and `∏ i, (5 - a i) = 50 = 5 ^ 3 - 5 ^ 2 * ∑ i, a i`. -/
theorem prod_sub_eq_int_pos_witness :
    ∃ (t : ℤ) (a : Fin 3 → ℤ), 0 < a 1 ∧ (∀ i, 0 ≤ a i ∧ a i ≤ t) ∧
      ∏ i ∈ (univ : Finset (Fin 3)), (t - a i) =
        t ^ #(univ : Finset (Fin 3)) -
          t ^ (#(univ : Finset (Fin 3)) - 1) * ∑ i ∈ (univ : Finset (Fin 3)), a i :=
  ⟨5, ![0, 3, 0], by decide, by decide, prod_sub_eq_pow_sub_pow_mul_sum_of_forall_ne (by decide)⟩

/-- Negative `[Nontrivial]` sub-threshold (`∑ a i ≤ t`) witness on `Fin 3 → ℤ`: for `t = 5` and
`a = ![1, 2, 0]`, `∑ i, a i = 3 ≤ 5`, two entries are positive, and `50 < 60`. -/
theorem pow_sub_lt_prod_sub_le_sum_int_witness :
    ∃ (t : ℤ) (a : Fin 3 → ℤ), (∀ i, 0 ≤ a i ∧ a i ≤ t) ∧
      ∑ i ∈ (univ : Finset (Fin 3)), a i ≤ t ∧ 0 < a 0 ∧ 0 < a 1 ∧
      t ^ #(univ : Finset (Fin 3)) -
          t ^ (#(univ : Finset (Fin 3)) - 1) * ∑ i ∈ (univ : Finset (Fin 3)), a i <
        ∏ i ∈ (univ : Finset (Fin 3)), (t - a i) :=
  ⟨5, ![1, 2, 0], by decide, by decide, by decide, by decide,
    pow_sub_pow_mul_sum_lt_prod_sub_of_pos (by decide) (by decide)
      (mem_univ (0 : Fin 3)) (mem_univ (1 : Fin 3)) (by decide) (by decide) (by decide)⟩

/-- Negative `[Nontrivial]` super-threshold (`t < ∑ a i`) witness on `Fin 2 → ℤ`: for `t = 3` and
`a = ![2, 2]`, `0 ≤ a i ≤ 3`, `3 < 4 = ∑ i, a i`, and `-3 < 1`. -/
theorem pow_sub_lt_prod_sub_gt_sum_int_witness :
    ∃ (t : ℤ) (a : Fin 2 → ℤ), (∀ i, 0 ≤ a i ∧ a i ≤ t) ∧
      t < ∑ i ∈ (univ : Finset (Fin 2)), a i ∧ 0 < a 0 ∧ 0 < a 1 ∧
      t ^ #(univ : Finset (Fin 2)) -
          t ^ (#(univ : Finset (Fin 2)) - 1) * ∑ i ∈ (univ : Finset (Fin 2)), a i <
        ∏ i ∈ (univ : Finset (Fin 2)), (t - a i) :=
  ⟨3, ![2, 2], by decide, by decide, by decide, by decide,
    pow_sub_pow_mul_sum_lt_prod_sub_of_pos (by decide) (by decide)
      (mem_univ (0 : Fin 2)) (mem_univ (1 : Fin 2)) (by decide) (by decide) (by decide)⟩

end Witnesses

end Finset
