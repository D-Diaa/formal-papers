/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Lucas
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

/-!
# Binary Lucas Identities, Nilpotent-Sum Powers, and Cross-Cup Nonvanishing

This module develops the combinatorial, commutative-algebraic, and cohomological machinery behind
Hopf-type non-embedding and cup-length obstructions in mod-`2` singular cohomology, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Binary bit-disjointness and Lucas's theorem mod `2`**: characterizations of when the binomial
   coefficient `((m + q).choose m : ZMod 2)` equals `1` or `0` in terms of bitwise disjointness
   `m &&& q = 0` (`Nat.testBit` disjointness), together with closure of pairwise bit-disjointness
   under binary and finite sums.
2. **Nilpotent-sum power identities**: for elements `x, y` with `x ^ (m + 1) = 0` and
   `y ^ (q + 1) = 0` in a commutative semiring `A`, `(x + y) ^ (m + q + 1) = 0` and
   `(x + y) ^ (m + q) = ((m + q).choose m : A) * (x ^ m * y ^ q)`. Over characteristic `2`
   (`[CharP A 2]`), pairwise bit-disjointness collapses the binomial factor to `1` for binary,
   ternary, and arbitrary finite sums (`Finset.sum_pow_sum_eq_prod_of_pairwise_land_eq_zero`).
3. **Cross-cup product nonvanishing**: over any field `k`, the Kronecker pairing detects nonzero
   classes via universal coefficients (`TopCat.singularCohomologyDualEquiv`), so the cup product
   of pullbacks of nonzero classes along the two projections of a product space is nonzero
   (`TopCat.singularCup_fst_snd_ne_zero`). Specializing to `ZMod 2` yields binary and ternary
   nonvanishing theorems in `TopCat.ModTwoCohomologyRing` together with concrete witnesses on
   binomial coefficients and `TopCat.sphere 1 × TopCat.sphere 1`.

## Main results

- `Nat.land_eq_zero_iff_testBit`, `Nat.add_eq_lor_of_land_eq_zero`,
  `Nat.land_add_eq_zero_of_pairwise`, `Nat.land_finset_sum_eq_zero_of_pairwise`: binary
  bit-disjointness characterizations, carryless addition, and closure under binary and finite sums.
- `Nat.choose_add_zmod_two_eq_one_iff`, `Nat.choose_add_zmod_two_eq_one_iff_testBit`,
  `Nat.choose_add_zmod_two_eq_zero_iff`, `Nat.choose_add_zmod_two_four_three`,
  `Nat.choose_add_zmod_two_two_three`: Lucas's theorem mod `2` in bitwise and `testBit` form and
  explicit parity witnesses.
- `CommSemiring.add_pow_add_succ_eq_zero`, `CommSemiring.add_pow_add_eq_choose_mul`,
  `CommSemiring.add_pow_add_eq_mul_of_land_eq_zero`,
  `CommSemiring.add_add_pow_eq_mul_of_land_eq_zero`, `Finset.sum_pow_sum_succ_eq_zero`,
  `Finset.sum_pow_sum_eq_prod_of_pairwise_land_eq_zero`: nilpotent-sum power identities in
  commutative semirings and in characteristic `2`.
- `TopCat.exists_singularKronecker_ne_zero_of_ne_zero`, `TopCat.singularCup_fst_snd_ne_zero`,
  `TopCat.singularCohomologyRingMap_fst_mul_snd_ne_zero`,
  `TopCat.singularCup_fst_snd_modTwo_ne_zero`,
  `TopCat.modTwoCohomologyRingMap_fst_mul_snd_ne_zero`,
  `TopCat.modTwoCohomologyRingMap_triple_mul_ne_zero`,
  `TopCat.modTwoCohomologyRingMap_fst_mul_snd_sphere_one_ne_zero`: nonvanishing of cross-cup
  products over fields and in `TopCat.ModTwoCohomologyRing` with a `S¹ × S¹` witness.

## References

* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), Addison-Wesley, Chapter 5 (Binomial Coefficients), ISBN 978-0-201-55802-9.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Elements of Mathematics, Ch. I,
  §8, ISBN 3-540-64243-9, Zbl 0904.00001.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Chapter 3, Sections 3.1–3.2, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

Lucas theorem, binary bit-disjointness, nilpotent elements, singular cohomology, cup product
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology

/-! ### Binary bit-disjointness and Lucas's theorem mod 2 -/

namespace Nat

/-- Two natural numbers have zero bitwise AND if and only if they share no `1`-bit in their binary
expansions. -/
theorem land_eq_zero_iff_testBit (m q : ℕ) :
    m &&& q = 0 ↔ ∀ i, ¬ (m.testBit i = true ∧ q.testBit i = true) := by
  constructor
  · intro h i ⟨hm, hq⟩
    have hbit := congrArg (·.testBit i) h
    rw [Nat.testBit_and, hm, hq, Nat.zero_testBit] at hbit
    exact Bool.noConfusion hbit
  · intro h
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hm : m.testBit i <;> cases hq : q.testBit i
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨hm, hq⟩ (h i)

private lemma land_eq_zero_iff_mod_and_div (m q : ℕ) :
    m &&& q = 0 ↔ ¬ (m % 2 = 1 ∧ q % 2 = 1) ∧ (m / 2) &&& (q / 2) = 0 := by
  rw [land_eq_zero_iff_testBit, land_eq_zero_iff_testBit]
  constructor
  · intro h
    refine ⟨?_, fun i ↦ ?_⟩
    · rintro ⟨hm, hq⟩
      exact h 0 ⟨by rw [Nat.testBit_zero, hm]; rfl, by rw [Nat.testBit_zero, hq]; rfl⟩
    · simpa [Nat.testBit_div_two] using h (i + 1)
  · rintro ⟨h0, hdiv⟩ i
    cases i with
    | zero =>
      rintro ⟨hm, hq⟩
      rw [Nat.testBit_zero, decide_eq_true_eq] at hm hq
      exact h0 ⟨hm, hq⟩
    | succ i =>
      simpa [Nat.testBit_succ] using hdiv i

/-- If `a` and `b` are bit-disjoint (`a &&& b = 0`), then their sum equals their bitwise OR
`a ||| b` (no binary carries occur). -/
theorem add_eq_lor_of_land_eq_zero {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit x a' ih =>
    obtain ⟨y, b', rfl⟩ : ∃ y b', b = Nat.bit y b' := ⟨b.bodd, b.div2, (Nat.bit_bodd_div2 b).symm⟩
    have hx : (x && y) = false := by
      simpa [Nat.testBit_and, Nat.testBit_bit_zero] using congrArg (·.testBit 0) h
    have ha' : a' &&& b' = 0 := Nat.eq_of_testBit_eq fun i ↦ by
      simpa [Nat.testBit_and, Nat.testBit_bit_succ] using congrArg (·.testBit (i + 1)) h
    have hsum : Nat.bit x a' + Nat.bit y b' = Nat.bit (x || y) (a' ||| b') := by
      have hadd_ih : a' + b' = a' ||| b' := ih ha'
      have hbits : (x || y).toNat = x.toNat + y.toNat := by cases x <;> cases y <;> simp_all
      rw [Nat.bit_val, Nat.bit_val, Nat.bit_val]
      omega
    refine hsum.trans (Nat.eq_of_testBit_eq fun i ↦ ?_)
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_or, Nat.testBit_bit_succ]

/-- Pairwise bit-disjointness is preserved by summing two operands: if `a &&& b = 0`,
`a &&& c = 0`, and `b &&& c = 0`, then `(a + b) &&& c = 0`. -/
theorem land_add_eq_zero_of_pairwise {a b c : ℕ}
    (hab : a &&& b = 0) (hac : a &&& c = 0) (hbc : b &&& c = 0) :
    (a + b) &&& c = 0 := by
  rw [add_eq_lor_of_land_eq_zero hab, land_eq_zero_iff_testBit]
  rw [land_eq_zero_iff_testBit] at hac hbc
  intro i ⟨hab_i, hc_i⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hab_i
  rcases hab_i with ha_i | hb_i
  · exact hac i ⟨ha_i, hc_i⟩
  · exact hbc i ⟨hb_i, hc_i⟩

/-- If a finite family `m : ι → ℕ` is pairwise bit-disjoint on `s` and every `m j` (`j ∈ s`) is
bit-disjoint from `a`, then `a` is bit-disjoint from `∑ j ∈ s, m j`. -/
theorem land_finset_sum_eq_zero_of_pairwise {ι : Type*} {s : Finset ι} {m : ι → ℕ} {a : ℕ}
    (hpair : (s : Set ι).Pairwise fun i j ↦ m i &&& m j = 0)
    (ha : ∀ j ∈ s, a &&& m j = 0) :
    a &&& (∑ j ∈ s, m j) = 0 := by
  classical
  induction s using Finset.induction generalizing a with
  | empty => simp
  | insert b s hbs ih =>
    rw [Finset.sum_insert hbs]
    have hpair_s : (s : Set ι).Pairwise fun i j ↦ m i &&& m j = 0 :=
      hpair.mono fun _ hx ↦ Finset.mem_insert_of_mem hx
    have hbm_s : ∀ j ∈ s, m b &&& m j = 0 := fun j hj ↦
      hpair (Finset.mem_insert_self b s) (Finset.mem_insert_of_mem hj) (fun h ↦ hbs (h ▸ hj))
    have hmb_sum : m b &&& (∑ j ∈ s, m j) = 0 := ih hpair_s hbm_s
    have hab : m b &&& a = 0 := by
      rw [Nat.and_comm]
      exact ha b (Finset.mem_insert_self b s)
    have hsum_a : (∑ j ∈ s, m j) &&& a = 0 := by
      rw [Nat.and_comm]
      exact ih hpair_s fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    rw [Nat.and_comm]
    exact land_add_eq_zero_of_pairwise hmb_sum hab hsum_a

/-- **Lucas's theorem mod `2`**: the binomial coefficient `((m + q).choose m : ZMod 2)` equals `1`
if and only if `m` and `q` have disjoint binary representations (`m &&& q = 0`). -/
theorem choose_add_zmod_two_eq_one_iff (m q : ℕ) :
    ((m + q).choose m : ZMod 2) = 1 ↔ m &&& q = 0 := by
  induction m using Nat.strongRecOn generalizing q with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hlt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide)
      have hlucas :
          ((m + q).choose m : ZMod 2) =
            (((m + q) % 2).choose (m % 2) : ZMod 2) *
              (((m + q) / 2).choose (m / 2) : ZMod 2) := by
        have hmod :=
          Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := m + q) (k := m)
        rw [← ZMod.natCast_eq_natCast_iff] at hmod
        simpa [Nat.cast_mul] using hmod
      rw [hlucas, land_eq_zero_iff_mod_and_div]
      rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;>
        rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
      · rw [show (m + q) % 2 = 0 by omega, hm2, show (m + q) / 2 = m / 2 + q / 2 by omega]
        simp [ih (m / 2) hlt (q / 2)]
      · rw [show (m + q) % 2 = 1 by omega, hm2, show (m + q) / 2 = m / 2 + q / 2 by omega]
        simp [ih (m / 2) hlt (q / 2)]
      · rw [show (m + q) % 2 = 1 by omega, hm2, show (m + q) / 2 = m / 2 + q / 2 by omega]
        simp [hq2, ih (m / 2) hlt (q / 2)]
      · rw [show (m + q) % 2 = 0 by omega, hm2]
        simp [hq2]

/-- **Lucas's theorem mod `2` (`testBit` form)**: `((m + q).choose m : ZMod 2) = 1` if and only if
no bit position `i` is set in both `m` and `q`. -/
theorem choose_add_zmod_two_eq_one_iff_testBit (m q : ℕ) :
    ((m + q).choose m : ZMod 2) = 1 ↔ ∀ i, ¬ (m.testBit i ∧ q.testBit i) :=
  (choose_add_zmod_two_eq_one_iff m q).trans (land_eq_zero_iff_testBit m q)

/-- **Lucas's theorem mod `2` (vanishing criterion)**: `((m + q).choose m : ZMod 2) = 0` if and
only if `m` and `q` share at least one `1`-bit (`m &&& q ≠ 0`). -/
theorem choose_add_zmod_two_eq_zero_iff (m q : ℕ) :
    ((m + q).choose m : ZMod 2) = 0 ↔ m &&& q ≠ 0 := by
  have hz : ∀ z : ZMod 2, z = 0 ↔ z ≠ 1 := by decide
  rw [hz, ne_eq, choose_add_zmod_two_eq_one_iff]

/-- Concrete witness: `4 = 0b100` and `3 = 0b011` are bit-disjoint, so
`((4 + 3).choose 4 : ZMod 2) = 1`. -/
theorem choose_add_zmod_two_four_three : ((4 + 3).choose 4 : ZMod 2) = 1 :=
  (choose_add_zmod_two_eq_one_iff 4 3).mpr (by decide)

/-- Concrete witness: `2 = 0b010` and `3 = 0b011` share bit `1`, so
`((2 + 3).choose 2 : ZMod 2) = 0`. -/
theorem choose_add_zmod_two_two_three : ((2 + 3).choose 2 : ZMod 2) = 0 :=
  (choose_add_zmod_two_eq_zero_iff 2 3).mpr (by decide)

end Nat

/-! ### Algebraic nilpotent-sum power identities -/

section NilpotentSum

namespace CommSemiring

variable {A : Type*} [CommSemiring A]

private lemma nilpotent_pow_eq_zero_of_le {x : A} {k n : ℕ} (hk : x ^ k = 0) (hkn : k ≤ n) :
    x ^ n = 0 := by
  rw [← Nat.add_sub_of_le hkn, pow_add, hk, zero_mul]

/-- If `x ^ (m + 1) = 0` and `y ^ (q + 1) = 0` in a commutative semiring `A`, then
`(x + y) ^ (m + q + 1) = 0`. -/
theorem add_pow_add_succ_eq_zero {x y : A} {m q : ℕ}
    (hx : x ^ (m + 1) = 0) (hy : y ^ (q + 1) = 0) :
    (x + y) ^ (m + q + 1) = 0 := by
  have h := (Commute.all x y).add_pow_add_eq_zero_of_pow_eq_zero hx hy
  rwa [show m + 1 + (q + 1) - 1 = m + q + 1 by omega] at h

/-- If `x ^ (m + 1) = 0` and `y ^ (q + 1) = 0` in a commutative semiring `A`, then all terms in
the binomial expansion of `(x + y) ^ (m + q)` vanish except `k = m`, leaving
`((m + q).choose m : A) * (x ^ m * y ^ q)`. -/
theorem add_pow_add_eq_choose_mul {x y : A} {m q : ℕ}
    (hx : x ^ (m + 1) = 0) (hy : y ^ (q + 1) = 0) :
    (x + y) ^ (m + q) = ((m + q).choose m : A) * (x ^ m * y ^ q) := by
  rw [add_pow, Finset.sum_eq_single m]
  · rw [Nat.add_sub_cancel_left, mul_comm]
  · intro k _ hkm
    by_cases hlt : m < k
    · rw [nilpotent_pow_eq_zero_of_le hx (Nat.succ_le_of_lt hlt), zero_mul, zero_mul]
    · have hqk : q + 1 ≤ m + q - k := by omega
      rw [nilpotent_pow_eq_zero_of_le hy hqk, mul_zero, zero_mul]
  · intro hm
    exact absurd (Finset.mem_range.mpr (by omega)) hm

private lemma natCast_choose_add_eq_one_of_charP_two [CharP A 2] {m q : ℕ} (hmq : m &&& q = 0) :
    ((m + q).choose m : A) = 1 := by
  have hz : ((m + q).choose m : ZMod 2) = 1 :=
    (Nat.choose_add_zmod_two_eq_one_iff m q).mpr hmq
  have hmod : (m + q).choose m % 2 = 1 :=
    (ZMod.natCast_eq_natCast_iff ((m + q).choose m) 1 2).mp (by simpa using hz)
  rw [CharP.cast_eq_mod A 2, hmod, Nat.cast_one]

/-- Over a commutative semiring `A` of characteristic `2`, if `x ^ (m + 1) = 0`, `y ^ (q + 1) = 0`,
and `m &&& q = 0`, then `(x + y) ^ (m + q) = x ^ m * y ^ q`. -/
theorem add_pow_add_eq_mul_of_land_eq_zero [CharP A 2] {x y : A} {m q : ℕ}
    (hx : x ^ (m + 1) = 0) (hy : y ^ (q + 1) = 0) (hmq : m &&& q = 0) :
    (x + y) ^ (m + q) = x ^ m * y ^ q := by
  rw [add_pow_add_eq_choose_mul hx hy, natCast_choose_add_eq_one_of_charP_two hmq, one_mul]

/-- Ternary nilpotent-sum power identity in characteristic `2`: if `x ^ (m₁ + 1) = 0`,
`y ^ (m₂ + 1) = 0`, `z ^ (m₃ + 1) = 0`, and `m₁, m₂, m₃` are pairwise bit-disjoint, then
`(x + y + z) ^ (m₁ + m₂ + m₃) = x ^ m₁ * y ^ m₂ * z ^ m₃`. -/
theorem add_add_pow_eq_mul_of_land_eq_zero [CharP A 2] {x y z : A} {m₁ m₂ m₃ : ℕ}
    (hx : x ^ (m₁ + 1) = 0) (hy : y ^ (m₂ + 1) = 0) (hz : z ^ (m₃ + 1) = 0)
    (h12 : m₁ &&& m₂ = 0) (h13 : m₁ &&& m₃ = 0) (h23 : m₂ &&& m₃ = 0) :
    (x + y + z) ^ (m₁ + m₂ + m₃) = x ^ m₁ * y ^ m₂ * z ^ m₃ := by
  have hxy : (x + y) ^ (m₁ + m₂ + 1) = 0 := add_pow_add_succ_eq_zero hx hy
  have h123 : (m₁ + m₂) &&& m₃ = 0 := Nat.land_add_eq_zero_of_pairwise h12 h13 h23
  rw [add_pow_add_eq_mul_of_land_eq_zero hxy hz h123,
    add_pow_add_eq_mul_of_land_eq_zero hx hy h12]

end CommSemiring

variable {A : Type*} [CommSemiring A]

/-- Finite-sum nilpotency bound: if `x i ^ (m i + 1) = 0` for all `i ∈ s` in a commutative
semiring `A`, then `(∑ i ∈ s, x i) ^ ((∑ i ∈ s, m i) + 1) = 0`. -/
theorem Finset.sum_pow_sum_succ_eq_zero {ι : Type*} (s : Finset ι) (x : ι → A) (m : ι → ℕ)
    (hx : ∀ i ∈ s, x i ^ (m i + 1) = 0) :
    (∑ i ∈ s, x i) ^ ((∑ i ∈ s, m i) + 1) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact CommSemiring.add_pow_add_succ_eq_zero (hx a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))

/-- **Finite-sum nilpotent power identity in characteristic `2`**: if `x i ^ (m i + 1) = 0` for
every `i ∈ s` in a commutative semiring `A` with `[CharP A 2]` and the exponents `m i` are pairwise
bit-disjoint on `s`, then `(∑ i ∈ s, x i) ^ (∑ i ∈ s, m i) = ∏ i ∈ s, x i ^ m i`. -/
theorem Finset.sum_pow_sum_eq_prod_of_pairwise_land_eq_zero [CharP A 2] {ι : Type*}
    (s : Finset ι) (x : ι → A) (m : ι → ℕ)
    (hx : ∀ i ∈ s, x i ^ (m i + 1) = 0)
    (hpair : (s : Set ι).Pairwise fun i j ↦ m i &&& m j = 0) :
    (∑ i ∈ s, x i) ^ (∑ i ∈ s, m i) = ∏ i ∈ s, x i ^ m i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Finset.prod_insert has]
    have hx_s : ∀ i ∈ s, x i ^ (m i + 1) = 0 := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hpair_s : (s : Set ι).Pairwise fun i j ↦ m i &&& m j = 0 :=
      hpair.mono fun _ ↦ Finset.mem_insert_of_mem
    have ha_s : ∀ j ∈ s, m a &&& m j = 0 := fun j hj ↦
      hpair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) (fun h ↦ has (h ▸ hj))
    have hland : m a &&& (∑ j ∈ s, m j) = 0 :=
      Nat.land_finset_sum_eq_zero_of_pairwise hpair_s ha_s
    rw [CommSemiring.add_pow_add_eq_mul_of_land_eq_zero (hx a (Finset.mem_insert_self a s))
      (Finset.sum_pow_sum_succ_eq_zero s x m hx_s) hland, ih hx_s hpair_s]

end NilpotentSum

/-! ### Nonvanishing of cross-cup products in field and mod-2 cohomology -/

noncomputable section

namespace TopCat

section FieldCrossCup

universe w

/-- Over any field `k`, every nonzero singular cohomology class `a ∈ Hᵖ(X; k)` has a nonzero
Kronecker pairing with some singular homology class `x ∈ Hₚ(X; k)`. -/
theorem exists_singularKronecker_ne_zero_of_ne_zero {k : Type w} [Field k]
    {X : TopCat.{w}} {p : ℕ}
    {a : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p} (ha : a ≠ 0) :
    ∃ x : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (ModuleCat.of k k)).obj X,
      X.singularKronecker k p a x ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : X.singularCohomologyDualEquiv p a = 0 := by
    ext x
    rw [singularCohomologyDualEquiv_apply]
    exact h x
  exact ha ((X.singularCohomologyDualEquiv p).injective (hzero.trans (map_zero _).symm))

/-- Over any field `k`, if `a ∈ Hᵖ(X; k)` and `b ∈ H^q(Y; k)` are nonzero, then the cup product
`fst^* a ⌣ snd^* b ∈ Hⁿ(X ⊗ Y; k)` (`p + q = n`) is nonzero. -/
theorem singularCup_fst_snd_ne_zero {k : Type w} [Field k]
    (X Y : TopCat.{w}) {p q n : ℕ} (h : p + q = n)
    {a : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p}
    {b : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (X ⊗ Y).singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom
      p q n h
      (TopCat.singularCohomologyMap (fst X Y) p a)
      (TopCat.singularCohomologyMap (snd X Y) q b) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_singularKronecker_ne_zero_of_ne_zero ha
  obtain ⟨y, hy⟩ := exists_singularKronecker_ne_zero_of_ne_zero hb
  obtain ⟨z, hz⟩ := exists_singularKronecker_singularCup_fst_snd_eq_mul X Y h a b x y
  intro hzero
  rw [hzero, map_zero] at hz
  exact mul_ne_zero hx hy hz.symm

/-- Universe-polymorphic graded-ring cross-cup nonvanishing over any field `k`: if
`a ∈ Hᵖ(X; k)` and `b ∈ H^q(Y; k)` are nonzero, then `fst^* a * snd^* b ≠ 0` in
`TopCat.SingularCohomologyRing (X ⊗ Y) k`. -/
theorem singularCohomologyRingMap_fst_mul_snd_ne_zero {k : Type w} [Field k]
    (X Y : TopCat.{w}) {p q : ℕ}
    {a : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p}
    {b : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    TopCat.singularCohomologyRingMap k (fst X Y)
        (DirectSum.of (fun n ↦
          (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n : Type w)) p a) *
      TopCat.singularCohomologyRingMap k (snd X Y)
        (DirectSum.of (fun n ↦
          (Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n : Type w)) q b) ≠ 0 := by
  rw [singularCohomologyRingMap_of, singularCohomologyRingMap_of, singularCohomologyRing_of_mul_of]
  intro hzero
  exact singularCup_fst_snd_ne_zero X Y rfl ha hb
    (DirectSum.of_injective (p + q) (hzero.trans (map_zero _).symm))

end FieldCrossCup

section ModTwoCrossCup

private def tensorToProd (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TopCat.of X ⊗ TopCat.of Y ⟶ TopCat.of (X × Y) :=
  (TopCat.prodBinaryFanIsLimit (TopCat.of X) (TopCat.of Y)).lift
    (BinaryFan.mk (fst (TopCat.of X) (TopCat.of Y)) (snd (TopCat.of X) (TopCat.of Y)))

private lemma tensorToProd_fst (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    tensorToProd X Y ≫
        (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ : TopCat.of (X × Y) ⟶ TopCat.of X) =
      fst (TopCat.of X) (TopCat.of Y) :=
  (TopCat.prodBinaryFanIsLimit (TopCat.of X) (TopCat.of Y)).fac
    (BinaryFan.mk (fst (TopCat.of X) (TopCat.of Y)) (snd (TopCat.of X) (TopCat.of Y)))
    ⟨WalkingPair.left⟩

private lemma tensorToProd_snd (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    tensorToProd X Y ≫
        (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ : TopCat.of (X × Y) ⟶ TopCat.of Y) =
      snd (TopCat.of X) (TopCat.of Y) :=
  (TopCat.prodBinaryFanIsLimit (TopCat.of X) (TopCat.of Y)).fac
    (BinaryFan.mk (fst (TopCat.of X) (TopCat.of Y)) (snd (TopCat.of X) (TopCat.of Y)))
    ⟨WalkingPair.right⟩

private lemma singularCohomologyMap_tensorToProd_fst
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : ℕ}
    (a : (TopCat.of X).modTwoCohomology p) :
    TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (tensorToProd X Y) p
        (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
          (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
          (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ : TopCat.of (X × Y) ⟶ TopCat.of X) p a) =
      TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (fst (TopCat.of X) (TopCat.of Y)) p a := by
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, tensorToProd_fst]

private lemma singularCohomologyMap_tensorToProd_snd
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : ℕ}
    (b : (TopCat.of Y).modTwoCohomology q) :
    TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (tensorToProd X Y) q
        (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
          (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
          (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ : TopCat.of (X × Y) ⟶ TopCat.of Y) q b) =
      TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (snd (TopCat.of X) (TopCat.of Y)) q b := by
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, tensorToProd_snd]

/-- Homogeneous cross-cup nonvanishing in mod-`2` singular cohomology: if `a ∈ Hᵖ(X; ℤ/2ℤ)` and
`b ∈ H^q(Y; ℤ/2ℤ)` are nonzero, then `fst^* a ⌣ snd^* b ∈ H^{p+q}(X × Y; ℤ/2ℤ)` is nonzero. -/
theorem singularCup_fst_snd_modTwo_ne_zero
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : ℕ} {a : (TopCat.of X).modTwoCohomology p} {b : (TopCat.of Y).modTwoCohomology q}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (TopCat.of (X × Y)).singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (p + q) rfl
      (TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ :
        TopCat.of (X × Y) ⟶ TopCat.of X) p a)
      (TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ :
        TopCat.of (X × Y) ⟶ TopCat.of Y) q b) ≠ 0 := by
  have hne := singularCup_fst_snd_ne_zero (k := ZMod 2) (TopCat.of X) (TopCat.of Y) rfl ha hb
  intro hzero
  apply hne
  have hcup := TopCat.singularCup_naturality (C := ModuleCat.{0} (ZMod 2))
    (tensorToProd X Y) (ZMod 2)
    (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
    p q (p + q) rfl
    (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
      (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ : TopCat.of (X × Y) ⟶ TopCat.of X) p a)
    (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
      (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ : TopCat.of (X × Y) ⟶ TopCat.of Y) q b)
  refine Eq.trans ?_ (hcup.trans (by rw [hzero, map_zero]))
  rw [singularCohomologyMap_tensorToProd_fst (Y := Y) a,
    singularCohomologyMap_tensorToProd_snd (X := X) b]

/-- Nonvanishing of binary cross-cup products in `TopCat.ModTwoCohomologyRing`: if
`a ∈ Hᵖ(X; ℤ/2ℤ)` and `b ∈ H^q(Y; ℤ/2ℤ)` are nonzero, then `fst^* a * snd^* b ≠ 0` in
`H^*(X × Y; ℤ/2ℤ)`. -/
theorem modTwoCohomologyRingMap_fst_mul_snd_ne_zero
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : ℕ} {a : (TopCat.of X).modTwoCohomology p} {b : (TopCat.of Y).modTwoCohomology q}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    TopCat.modTwoCohomologyRingMap (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ :
        TopCat.of (X × Y) ⟶ TopCat.of X) (DirectSum.of (TopCat.of X).modTwoCohomology p a) *
      TopCat.modTwoCohomologyRingMap (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ :
        TopCat.of (X × Y) ⟶ TopCat.of Y) (DirectSum.of (TopCat.of Y).modTwoCohomology q b) ≠ 0 := by
  rw [modTwoCohomologyRingMap_of, modTwoCohomologyRingMap_of, modTwoCohomologyRing_of_mul_of]
  intro hzero
  exact singularCup_fst_snd_modTwo_ne_zero ha hb
    (DirectSum.of_injective (p + q) (hzero.trans (map_zero _).symm))

/-- Nonvanishing of ternary cross-cup products in `TopCat.ModTwoCohomologyRing`: if
`a ∈ Hᵖ(X; ℤ/2ℤ)`, `b ∈ H^q(Y; ℤ/2ℤ)`, and `c ∈ Hʳ(Z; ℤ/2ℤ)` are all nonzero, then
`pr₁^* a * pr₂^* b * pr₃^* c ≠ 0` in `H^*(X × Y × Z; ℤ/2ℤ)`. -/
theorem modTwoCohomologyRingMap_triple_mul_ne_zero
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p q r : ℕ}
    {a : (TopCat.of X).modTwoCohomology p}
    {b : (TopCat.of Y).modTwoCohomology q}
    {c : (TopCat.of Z).modTwoCohomology r}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    TopCat.modTwoCohomologyRingMap (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ :
        TopCat.of (X × Y × Z) ⟶ TopCat.of X)
        (DirectSum.of (TopCat.of X).modTwoCohomology p a) *
      TopCat.modTwoCohomologyRingMap
        (TopCat.ofHom ⟨Prod.fst ∘ Prod.snd, continuous_fst.comp continuous_snd⟩ :
          TopCat.of (X × Y × Z) ⟶ TopCat.of Y)
        (DirectSum.of (TopCat.of Y).modTwoCohomology q b) *
      TopCat.modTwoCohomologyRingMap
        (TopCat.ofHom ⟨Prod.snd ∘ Prod.snd, continuous_snd.comp continuous_snd⟩ :
          TopCat.of (X × Y × Z) ⟶ TopCat.of Z)
        (DirectSum.of (TopCat.of Z).modTwoCohomology r c) ≠ 0 := by
  let bc : (TopCat.of (Y × Z)).modTwoCohomology (q + r) :=
    (TopCat.of (Y × Z)).singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom q r (q + r) rfl
      (TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ :
        TopCat.of (Y × Z) ⟶ TopCat.of Y) q b)
      (TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ :
        TopCat.of (Y × Z) ⟶ TopCat.of Z) r c)
  have hbc : bc ≠ 0 := singularCup_fst_snd_modTwo_ne_zero hb hc
  have hprod := modTwoCohomologyRingMap_fst_mul_snd_ne_zero (X := X) (Y := Y × Z) ha hbc
  have hbc_of :
      DirectSum.of (TopCat.of (Y × Z)).modTwoCohomology (q + r) bc =
        TopCat.modTwoCohomologyRingMap (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ :
            TopCat.of (Y × Z) ⟶ TopCat.of Y)
          (DirectSum.of (TopCat.of Y).modTwoCohomology q b) *
        TopCat.modTwoCohomologyRingMap (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ :
            TopCat.of (Y × Z) ⟶ TopCat.of Z)
          (DirectSum.of (TopCat.of Z).modTwoCohomology r c) := by
    rw [modTwoCohomologyRingMap_of, modTwoCohomologyRingMap_of, modTwoCohomologyRing_of_mul_of]
    rfl
  have hpr2 :
      (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ : TopCat.of (X × Y × Z) ⟶ TopCat.of (Y × Z)) ≫
        (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ : TopCat.of (Y × Z) ⟶ TopCat.of Y) =
      (TopCat.ofHom ⟨Prod.fst ∘ Prod.snd, continuous_fst.comp continuous_snd⟩ :
        TopCat.of (X × Y × Z) ⟶ TopCat.of Y) := rfl
  have hpr3 :
      (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ : TopCat.of (X × Y × Z) ⟶ TopCat.of (Y × Z)) ≫
        (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ : TopCat.of (Y × Z) ⟶ TopCat.of Z) =
      (TopCat.ofHom ⟨Prod.snd ∘ Prod.snd, continuous_snd.comp continuous_snd⟩ :
        TopCat.of (X × Y × Z) ⟶ TopCat.of Z) := rfl
  rw [hbc_of, map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← modTwoCohomologyRingMap_comp, ← modTwoCohomologyRingMap_comp,
    hpr2, hpr3, ← mul_assoc] at hprod
  exact hprod

/-- Concrete nonvanishing witness on the `2`-torus `TopCat.sphere 1 × TopCat.sphere 1`: pulling
back the canonical mod-`2` circle generator along both projections yields a nonzero product in
`H^*(S¹ × S¹; ℤ/2ℤ)`. -/
theorem modTwoCohomologyRingMap_fst_mul_snd_sphere_one_ne_zero :
    TopCat.modTwoCohomologyRingMap
        (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ :
          TopCat.of (TopCat.sphere.{0} 1 × TopCat.sphere.{0} 1) ⟶ TopCat.sphere.{0} 1)
        (DirectSum.of (TopCat.sphere.{0} 1).modTwoCohomology 1
          (TauCeti.singularCohomologyTopCatSphereGenerator (ZMod 2) 0)) *
      TopCat.modTwoCohomologyRingMap
        (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ :
          TopCat.of (TopCat.sphere.{0} 1 × TopCat.sphere.{0} 1) ⟶ TopCat.sphere.{0} 1)
        (DirectSum.of (TopCat.sphere.{0} 1).modTwoCohomology 1
          (TauCeti.singularCohomologyTopCatSphereGenerator (ZMod 2) 0)) ≠ 0 := by
  have hgen : TauCeti.singularCohomologyTopCatSphereGenerator (ZMod 2) 0 ≠ 0 := by
    intro h0
    have hval := TauCeti.singularKronecker_singularCohomologyTopCatSphereGenerator (ZMod 2) 0
    rw [h0, map_zero] at hval
    have h01 : (0 : ZMod 2) = 1 := by
      simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using hval
    exact absurd h01 (by decide)
  exact modTwoCohomologyRingMap_fst_mul_snd_ne_zero
    (X := TopCat.sphere.{0} 1) (Y := TopCat.sphere.{0} 1) hgen hgen

end ModTwoCrossCup

end TopCat

end
