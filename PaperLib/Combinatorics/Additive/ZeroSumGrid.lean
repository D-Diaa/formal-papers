/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Data.Int.Interval

import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Zero-Sum Grid Combinatorial Nullstellensatz

This module develops Bogdan Nica's zero-sum grid refinement of Alon's Combinatorial
Nullstellensatz over an arbitrary integral domain `R` and finite variable set `σ`. When each
coordinate grid `S i : Finset R` is a zero-sum subset (`∑ r ∈ S i, r = 0`), Vieta's formula shows
that the subleading coefficient of `∏ r ∈ S i, (X i - C r)` at exponent `single i (#(S i) - 1)`
vanishes, extending Alon's nonvanishing criterion from `f.totalDegree = t.degree` to
`f.totalDegree ≤ 1 + t.degree` (and in particular `f.totalDegree = 1 + t.degree`).

## Main declarations

* **Zero-sum finite subsets**: `PaperLib.MvPolynomial.IsZeroSumSubset`,
  `PaperLib.MvPolynomial.isZeroSumSubset_iff`, `PaperLib.MvPolynomial.isZeroSumSubset_empty`,
  `PaperLib.MvPolynomial.isZeroSumSubset_singleton`, `PaperLib.MvPolynomial.isZeroSumSubset_map`.
* **Symmetric integer intervals**: `PaperLib.MvPolynomial.sum_Icc_neg_self`,
  `PaperLib.MvPolynomial.card_Icc_neg_self`, `PaperLib.MvPolynomial.isZeroSumSubset_Icc_neg`,
  `PaperLib.MvPolynomial.isZeroSumSubset_map_intCast_Icc`,
  `PaperLib.MvPolynomial.card_map_intCast_Icc`,
  `PaperLib.MvPolynomial.two_mul_sum_image_intCast_Icc`,
  `PaperLib.MvPolynomial.isZeroSumSubset_image_intCast_Icc_of_isLeftRegular`,
  `PaperLib.MvPolynomial.isZeroSumSubset_image_intCast_Icc`,
  `PaperLib.MvPolynomial.card_image_intCast_Icc`.
* **Subleading grid-polynomial coefficient (Vieta)**:
  `PaperLib.MvPolynomial.prod_X_sub_C_coeff_pred`,
  `PaperLib.MvPolynomial.prod_X_sub_C_coeff_pred_eq_zero`.
* **Zero-sum grid Combinatorial Nullstellensatz**:
  `PaperLib.MvPolynomial.combinatorial_nullstellensatz_zeroSum_le`,
  `PaperLib.MvPolynomial.combinatorial_nullstellensatz_zeroSum`,
  `PaperLib.MvPolynomial.coeff_eq_zero_of_eval_zero_zeroSum`,
  `PaperLib.MvPolynomial.combinatorial_nullstellensatz_Icc_neg_le`,
  `PaperLib.MvPolynomial.coeff_eq_zero_of_eval_zero_Icc_neg`.
* **Non-vacuity, separation, and sharpness witnesses over `ℤ`**:
  `PaperLib.MvPolynomial.exists_eval_ne_zero_zeroSum_strict_totalDegree`,
  `PaperLib.MvPolynomial.exists_eval_zero_not_isZeroSumSubset`,
  `PaperLib.MvPolynomial.exists_eval_zero_totalDegree_add_two`.
-/

public section

open scoped Finset

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Zero-Sum Finite Subsets and Symmetric Integer Intervals -/

section ZeroSumSubset

/-- A finite subset `S` of an additive commutative monoid is a *zero-sum subset* if the sum of
its elements equals `0`. -/
@[expose] def IsZeroSumSubset {R : Type*} [AddCommMonoid R] (S : Finset R) : Prop :=
  ∑ r ∈ S, r = 0

/-- Characterization of `PaperLib.MvPolynomial.IsZeroSumSubset`. -/
@[simp, grind =]
theorem isZeroSumSubset_iff {R : Type*} [AddCommMonoid R] (S : Finset R) :
    IsZeroSumSubset S ↔ ∑ r ∈ S, r = 0 :=
  Iff.rfl

/-- The empty finset is a zero-sum subset. -/
theorem isZeroSumSubset_empty {R : Type*} [AddCommMonoid R] :
    IsZeroSumSubset (∅ : Finset R) := by
  simp

/-- A singleton `{r}` is a zero-sum subset if and only if `r = 0`. -/
theorem isZeroSumSubset_singleton {R : Type*} [AddCommMonoid R] (r : R) :
    IsZeroSumSubset ({r} : Finset R) ↔ r = 0 := by
  simp

/-- An injective additive monoid homomorphism preserves zero-sum subsets via `Finset.map`. -/
theorem isZeroSumSubset_map {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    {A : Finset R} (f : R →+ S) (hf : Function.Injective f) (hA : IsZeroSumSubset A) :
    IsZeroSumSubset (A.map ⟨f, hf⟩) := by
  rw [isZeroSumSubset_iff, Finset.sum_map]
  change ∑ r ∈ A, f r = 0
  rw [← map_sum f, (isZeroSumSubset_iff A).mp hA, map_zero]

/-- The sum of the symmetric integer interval `Finset.Icc (-(m : ℤ)) m` is `0`. -/
theorem sum_Icc_neg_self (m : ℕ) : ∑ k ∈ Finset.Icc (-(m : ℤ)) m, k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, show -((m : ℤ) + 1) = -(m + 1 : ℤ) by ring, Finset.Icc_succ_succ]
    have hdisj : Disjoint (Finset.Icc (-m : ℤ) m) {(-(m + 1) : ℤ), (m + 1 : ℤ)} := by
      simp only [Finset.disjoint_right, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (rfl | rfl) <;> omega
    rw [Finset.sum_union hdisj, ih, zero_add,
      Finset.sum_pair (by omega : (-(m + 1) : ℤ) ≠ m + 1)]
    ring

/-- The cardinality of the symmetric integer interval `Finset.Icc (-(m : ℤ)) m` is `2 * m + 1`. -/
theorem card_Icc_neg_self (m : ℕ) : #(Finset.Icc (-(m : ℤ)) m) = 2 * m + 1 := by
  rw [Int.card_Icc]
  omega

/-- Every symmetric integer interval `Finset.Icc (-(m : ℤ)) m` is a zero-sum subset. -/
theorem isZeroSumSubset_Icc_neg (m : ℕ) : IsZeroSumSubset (Finset.Icc (-(m : ℤ)) m) :=
  sum_Icc_neg_self m

/-- In a ring of characteristic `0`, the mapped symmetric interval
`(Finset.Icc (-(m : ℤ)) m).map ⟨Int.cast, Int.cast_injective⟩` is a zero-sum subset. -/
theorem isZeroSumSubset_map_intCast_Icc {R : Type*} [Ring R] [CharZero R] (m : ℕ) :
    IsZeroSumSubset ((Finset.Icc (-(m : ℤ)) m).map ⟨(Int.cast : ℤ → R), Int.cast_injective⟩) :=
  isZeroSumSubset_map (Int.castAddHom R) Int.cast_injective (isZeroSumSubset_Icc_neg m)

/-- In a ring of characteristic `0`, the mapped symmetric interval has cardinality `2 * m + 1`. -/
theorem card_map_intCast_Icc {R : Type*} [Ring R] [CharZero R] (m : ℕ) :
    #((Finset.Icc (-(m : ℤ)) m).map ⟨(Int.cast : ℤ → R), Int.cast_injective⟩) = 2 * m + 1 := by
  rw [Finset.card_map, card_Icc_neg_self]

/-- In any ring `R`, twice the sum of the image `(Finset.Icc (-(m : ℤ)) m).image Int.cast`
vanishes (equality to `0` itself can fail in characteristic `2`, e.g. on `{-1, 0, 1}` in
`ZMod 2`). -/
theorem two_mul_sum_image_intCast_Icc {R : Type*} [Ring R] [DecidableEq R] (m : ℕ) :
    2 * ∑ r ∈ (Finset.Icc (-(m : ℤ)) m).image (Int.cast : ℤ → R), r = 0 := by
  set S : Finset R := (Finset.Icc (-(m : ℤ)) m).image (Int.cast : ℤ → R)
  have hneg_mem : ∀ r ∈ S, -r ∈ S := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    refine Finset.mem_image.mpr ⟨-k, ?_, Int.cast_neg k⟩
    rw [Finset.mem_Icc] at hk ⊢
    omega
  have hsum_neg : ∑ r ∈ S, r = ∑ r ∈ S, -r := by
    symm
    refine Finset.sum_equiv (Equiv.neg R) ?_ (fun _ _ ↦ rfl)
    intro r
    exact ⟨fun hr ↦ hneg_mem r hr, fun hr ↦ by simpa using hneg_mem (-r) hr⟩
  calc
    2 * ∑ r ∈ S, r = ∑ r ∈ S, r + ∑ r ∈ S, r := two_mul _
    _ = ∑ r ∈ S, r + ∑ r ∈ S, -r := congrArg (∑ r ∈ S, r + ·) hsum_neg
    _ = ∑ r ∈ S, (r + -r) := (Finset.sum_add_distrib).symm
    _ = 0 := by simp

/-- In any ring `R` where `2` is left-regular, `(Finset.Icc (-(m : ℤ)) m).image Int.cast` is a
zero-sum subset. -/
theorem isZeroSumSubset_image_intCast_Icc_of_isLeftRegular {R : Type*} [Ring R] [DecidableEq R]
    (h2 : IsLeftRegular (2 : R)) (m : ℕ) :
    IsZeroSumSubset ((Finset.Icc (-(m : ℤ)) m).image (Int.cast : ℤ → R)) := by
  rw [isZeroSumSubset_iff]
  exact h2 (by simpa using two_mul_sum_image_intCast_Icc m)

/-- In a ring of characteristic `0`, `(Finset.Icc (-(m : ℤ)) m).image Int.cast` is a zero-sum
subset. -/
theorem isZeroSumSubset_image_intCast_Icc {R : Type*} [Ring R] [CharZero R] [DecidableEq R]
    (m : ℕ) :
    IsZeroSumSubset ((Finset.Icc (-(m : ℤ)) m).image (Int.cast : ℤ → R)) := by
  have hmap :
      (Finset.Icc (-(m : ℤ)) m).map ⟨(Int.cast : ℤ → R), Int.cast_injective⟩ =
        (Finset.Icc (-(m : ℤ)) m).image (Int.cast : ℤ → R) :=
    Finset.map_eq_image _ _
  rw [← hmap]
  exact isZeroSumSubset_map_intCast_Icc m

/-- In a ring of characteristic `0`, the image `(Finset.Icc (-(m : ℤ)) m).image Int.cast` has
cardinality `2 * m + 1`. -/
theorem card_image_intCast_Icc {R : Type*} [Ring R] [CharZero R] [DecidableEq R] (m : ℕ) :
    #((Finset.Icc (-(m : ℤ)) m).image (Int.cast : ℤ → R)) = 2 * m + 1 := by
  rw [Finset.card_image_of_injective _ Int.cast_injective, card_Icc_neg_self]

end ZeroSumSubset

/-! ### 2. Subleading Coefficient of Grid Polynomials via Vieta's Formula -/

section VietaSubleading

private lemma prod_X_sub_C_eq_polynomial_eval₂ {σ R : Type*} [CommRing R]
    (S : Finset R) (i : σ) :
    (∏ r ∈ S, (X i - C r : MvPolynomial σ R)) =
      (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).eval₂ C (X i) := by
  symm
  rw [← Polynomial.coe_eval₂RingHom C (X i), map_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp

private lemma coeff_single_polynomial_eval₂ {σ R : Type*} [CommSemiring R]
    (i : σ) (p : Polynomial R) (n : ℕ) :
    (p.eval₂ C (X i : MvPolynomial σ R)).coeff (Finsupp.single i n) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.eval₂_add, hp, hq]
  | monomial k a =>
    classical
    rw [Polynomial.eval₂_monomial, C_mul_X_pow_eq_monomial, coeff_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply,
      if_congr (Finsupp.single_injective i).eq_iff rfl rfl]

private lemma coeff_eq_zero_of_ne_single_polynomial_eval₂ {σ R : Type*} [CommSemiring R]
    (i : σ) (p : Polynomial R) {q : σ →₀ ℕ} (hq : q ≠ Finsupp.single i (q i)) :
    (p.eval₂ C (X i : MvPolynomial σ R)).coeff q = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q' hp hq' =>
    simp [Polynomial.eval₂_add, hp, hq']
  | monomial k a =>
    classical
    rw [Polynomial.eval₂_monomial, C_mul_X_pow_eq_monomial, coeff_monomial, ite_eq_right]
    intro h
    exfalso
    apply hq
    have hqi : q i = k := by rw [← h, Finsupp.single_eq_same]
    rw [hqi, h]

private lemma of_mem_prod_X_sub_C_support {σ R : Type*} [CommRing R]
    (S : Finset R) (i : σ) {q : σ →₀ ℕ}
    (hq : q ∈ (∏ r ∈ S, (X i - C r : MvPolynomial σ R)).support) :
    ∃ e ≤ #S, q = Finsupp.single i e := by
  rw [prod_X_sub_C_eq_polynomial_eval₂] at hq
  have hq_single : q = Finsupp.single i (q i) := by
    by_contra hne
    exact (mem_support_iff.mp hq) (coeff_eq_zero_of_ne_single_polynomial_eval₂ i _ hne)
  refine ⟨q i, ?_, hq_single⟩
  have hsupp : q i ∈ (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).support := by
    rw [Polynomial.mem_support_iff, ← coeff_single_polynomial_eval₂ i _ (q i), ← hq_single]
    exact mem_support_iff.mp hq
  refine (Polynomial.le_natDegree_of_mem_supp _ hsupp).trans ?_
  refine (Polynomial.natDegree_prod_le S (fun r ↦ Polynomial.X - Polynomial.C r)).trans ?_
  have hdeg : ∀ r ∈ S, (Polynomial.X - Polynomial.C r).natDegree ≤ 1 := fun r _ ↦
    (Polynomial.natDegree_sub_le Polynomial.X (Polynomial.C r)).trans
      (max_le Polynomial.natDegree_X_le (by simp))
  exact (Finset.sum_le_sum hdeg).trans (by simp)

/-- Vieta's subleading coefficient for a univariate grid factor: if `S : Finset R` is nonempty,
the coefficient of `X i ^ (#S - 1)` in `∏ r ∈ S, (X i - C r)` is `- ∑ r ∈ S, r`. -/
theorem prod_X_sub_C_coeff_pred {σ R : Type*} [CommRing R] (S : Finset R) (hS : S.Nonempty)
    (i : σ) :
    (∏ r ∈ S, (X i - C r : MvPolynomial σ R)).coeff (Finsupp.single i (#S - 1)) =
      - ∑ r ∈ S, r := by
  rw [prod_X_sub_C_eq_polynomial_eval₂, coeff_single_polynomial_eval₂, Finset.prod_eq_multiset_prod]
  have hk : #S - 1 ≤ Multiset.card S.val := by
    rw [← Finset.card_def]
    exact Nat.sub_le #S 1
  rw [Multiset.prod_X_sub_C_coeff S.val hk]
  have hcard : Multiset.card S.val - (#S - 1) = 1 := by
    rw [← Finset.card_def]
    have hpos : 0 < #S := Finset.card_pos.mpr hS
    omega
  rw [hcard, pow_one, neg_one_mul]
  congr 1
  simp only [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map, Function.comp_def,
    Multiset.prod_singleton]
  rfl

/-- When `S : Finset R` is nonempty and a zero-sum subset, the subleading coefficient of
`∏ r ∈ S, (X i - C r)` at `Finsupp.single i (#S - 1)` vanishes. -/
theorem prod_X_sub_C_coeff_pred_eq_zero {σ R : Type*} [CommRing R] {S : Finset R}
    (hS : S.Nonempty) (hS0 : IsZeroSumSubset S) (i : σ) :
    (∏ r ∈ S, (X i - C r : MvPolynomial σ R)).coeff (Finsupp.single i (#S - 1)) = 0 := by
  rw [prod_X_sub_C_coeff_pred S hS i, (isZeroSumSubset_iff S).mp hS0, neg_zero]

end VietaSubleading

/-! ### 3. Zero-Sum Grid Combinatorial Nullstellensatz -/

section ZeroSumNullstellensatz

/-- **Zero-Sum Grid Combinatorial Nullstellensatz (inequality form)** (Nica): over an integral
domain `R` and finite variable type `σ`, if `f` has nonzero coefficient at `t`,
`f.totalDegree ≤ 1 + t.degree`, and each `S i` is a zero-sum subset with `t i < #(S i)`, then `f`
does not vanish identically on `∏ i, S i`. -/
theorem combinatorial_nullstellensatz_zeroSum_le {σ R : Type*} [CommRing R] [IsDomain R]
    [Finite σ] (f : MvPolynomial σ R) (t : σ →₀ ℕ) (ht : f.coeff t ≠ 0)
    (ht' : f.totalDegree ≤ 1 + t.degree) (S : σ → Finset R) (htS : ∀ i, t i < #(S i))
    (hS : ∀ i, IsZeroSumSubset (S i)) :
    ∃ s : σ → R, (∀ i, s i ∈ S i) ∧ eval s f ≠ 0 := by
  classical
  let _ : LinearOrder σ := WellOrderingRel.isWellOrder.linearOrder
  by_contra! Heval
  apply ht
  have Sne : ∀ i, (S i).Nonempty := fun i ↦ Finset.card_pos.mp (Nat.zero_lt_of_lt (htS i))
  obtain ⟨h, hh, hf⟩ := combinatorial_nullstellensatz_exists_linearCombination S Sne f Heval
  rw [hf, Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : h i = 0
  · simp [hi]
  let P : MvPolynomial σ R := ∏ r ∈ S i, (X i - C r)
  have hP_monic : MonomialOrder.degLex.Monic P :=
    MonomialOrder.Monic.prod fun r _ ↦ MonomialOrder.degLex.monic_X_sub_C i r
  have hP_deg : MonomialOrder.degLex.degree P = Finsupp.single i #(S i) := by
    simp only [P]
    rw [MonomialOrder.degree_prod_of_regular]
    · simp [Finset.sum_congr rfl fun r _ ↦ MonomialOrder.degLex.degree_X_sub_C i r]
    · intro r _
      rw [MonomialOrder.degLex.monic_X_sub_C]
      exact isRegular_one
  have hdeg_bound : (h i).totalDegree + #(S i) ≤ 1 + t.degree := by
    have hmul_deg : (P * h i).totalDegree ≤ f.totalDegree := hh i
    rw [← degree_degLexDegree, mul_comm,
      MonomialOrder.degree_mul_of_isRegular_right hi
        (by rw [hP_monic.leadingCoeff_eq_one]; exact isRegular_one),
      hP_deg, map_add, degree_degLexDegree, Finsupp.degree_single] at hmul_deg
    exact hmul_deg.trans ht'
  rw [smul_eq_mul, coeff_mul]
  refine Finset.sum_eq_zero fun ⟨p, q⟩ hpq ↦ ?_
  simp only [Finset.mem_antidiagonal] at hpq
  by_cases hp0 : (h i).coeff p = 0
  · simp [hp0]
  by_cases hq0 : P.coeff q = 0
  · simp [P] at hq0
    simp [hq0]
  exfalso
  obtain ⟨e, -, rfl⟩ := of_mem_prod_X_sub_C_support (S i) i (mem_support_iff.mpr hq0)
  have hp_deg : p.degree ≤ (h i).totalDegree := le_totalDegree (mem_support_iff.mpr hp0)
  have he_lt : e < #(S i) := by
    calc
      e = (Finsupp.single i e) i := (Finsupp.single_eq_same).symm
      _ ≤ p i + (Finsupp.single i e) i := Nat.le_add_left _ _
      _ = t i := by rw [← hpq, Finsupp.add_apply]
      _ < #(S i) := htS i
  have h_le_succ : #(S i) ≤ 1 + e := by
    have ht_deg : t.degree = p.degree + e := by
      rw [← hpq, map_add, Finsupp.degree_single]
    omega
  have he_eq : e = #(S i) - 1 := by omega
  subst he_eq
  exact hq0 (prod_X_sub_C_coeff_pred_eq_zero (Sne i) (hS i) i)

/-- **Zero-Sum Grid Combinatorial Nullstellensatz (subleading equality form)** (Nica): over an
integral domain `R` and finite variable type `σ`, if `f.coeff t ≠ 0`,
`f.totalDegree = 1 + t.degree`, and each `S i` is a zero-sum subset with `t i < #(S i)`, then
there exists `s : σ → R` with `s i ∈ S i` and `eval s f ≠ 0`. -/
theorem combinatorial_nullstellensatz_zeroSum {σ R : Type*} [CommRing R] [IsDomain R]
    [Finite σ] (f : MvPolynomial σ R) (t : σ →₀ ℕ) (ht : f.coeff t ≠ 0)
    (ht' : f.totalDegree = 1 + t.degree) (S : σ → Finset R) (htS : ∀ i, t i < #(S i))
    (hS : ∀ i, IsZeroSumSubset (S i)) :
    ∃ s : σ → R, (∀ i, s i ∈ S i) ∧ eval s f ≠ 0 :=
  combinatorial_nullstellensatz_zeroSum_le f t ht ht'.le S htS hS

/-- Contrapositive form of `combinatorial_nullstellensatz_zeroSum_le`: if `f` vanishes on the
zero-sum product grid `∏ i, S i` with `f.totalDegree ≤ 1 + t.degree` and `t i < #(S i)` for all
`i`, then `f.coeff t = 0`. -/
theorem coeff_eq_zero_of_eval_zero_zeroSum {σ R : Type*} [CommRing R] [IsDomain R] [Finite σ]
    (f : MvPolynomial σ R) (t : σ →₀ ℕ) (ht' : f.totalDegree ≤ 1 + t.degree)
    (S : σ → Finset R) (htS : ∀ i, t i < #(S i)) (hS : ∀ i, IsZeroSumSubset (S i))
    (Heval : ∀ s : σ → R, (∀ i, s i ∈ S i) → eval s f = 0) :
    f.coeff t = 0 := by
  by_contra ht
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_zeroSum_le f t ht ht' S htS hS
  exact hne (Heval s hs)

/-- **Symmetric Integer Interval Combinatorial Nullstellensatz (nonvanishing form)**: over an
integral domain `R` of characteristic `0` and finite `σ`, if `f.coeff t ≠ 0`,
`f.totalDegree ≤ 1 + t.degree`, and `t i ≤ 2 * m i` for all `i`, then `f` does not vanish
identically on `∏ i, Finset.Icc (-(m i : ℤ)) (m i)` (evaluated via `Int.cast`). -/
theorem combinatorial_nullstellensatz_Icc_neg_le {σ R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Finite σ] (f : MvPolynomial σ R) (t : σ →₀ ℕ) (ht : f.coeff t ≠ 0)
    (ht' : f.totalDegree ≤ 1 + t.degree) (m : σ → ℕ) (htm : ∀ i, t i ≤ 2 * m i) :
    ∃ s : σ → ℤ, (∀ i, s i ∈ Finset.Icc (-(m i : ℤ)) (m i)) ∧
      eval (fun i ↦ (s i : R)) f ≠ 0 := by
  let S : σ → Finset R :=
    fun i ↦ (Finset.Icc (-(m i : ℤ)) (m i)).map ⟨(Int.cast : ℤ → R), Int.cast_injective⟩
  have htS : ∀ i, t i < #(S i) := by
    intro i
    change t i <
      #((Finset.Icc (-(m i : ℤ)) (m i)).map ⟨(Int.cast : ℤ → R), Int.cast_injective⟩)
    rw [Finset.card_map, card_Icc_neg_self]
    exact Nat.lt_succ_of_le (htm i)
  have hS : ∀ i, IsZeroSumSubset (S i) := fun i ↦ isZeroSumSubset_map_intCast_Icc (m i)
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_zeroSum_le f t ht ht' S htS hS
  have hmem : ∀ i, ∃ k ∈ Finset.Icc (-(m i : ℤ)) (m i), (k : R) = s i := by
    intro i
    simpa [S] using hs i
  choose k hk hkeq using hmem
  refine ⟨k, hk, ?_⟩
  have hfun : (fun i ↦ (k i : R)) = s := funext hkeq
  rwa [hfun]

/-- **Symmetric Integer Interval Combinatorial Nullstellensatz (vanishing coefficient form)**: over
an integral domain `R` of characteristic `0` and finite `σ`, if `f` vanishes on all integer points
`s` with `s i ∈ Finset.Icc (-(m i : ℤ)) (m i)` (evaluated via `Int.cast`),
`f.totalDegree ≤ 1 + t.degree`, and `t i ≤ 2 * m i` for all `i`, then `f.coeff t = 0`. -/
theorem coeff_eq_zero_of_eval_zero_Icc_neg {σ R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Finite σ] (f : MvPolynomial σ R) (t : σ →₀ ℕ)
    (ht' : f.totalDegree ≤ 1 + t.degree) (m : σ → ℕ) (htm : ∀ i, t i ≤ 2 * m i)
    (Heval : ∀ s : σ → ℤ, (∀ i, s i ∈ Finset.Icc (-(m i : ℤ)) (m i)) →
      eval (fun i ↦ (s i : R)) f = 0) :
    f.coeff t = 0 := by
  by_contra ht
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_Icc_neg_le f t ht ht' m htm
  exact hne (Heval s hs)

end ZeroSumNullstellensatz

/-! ### 4. Non-Vacuity, Separation from Alon's Criterion, and Sharpness Witnesses -/

section Witnesses

/-- Positive bivariate non-vacuity and separation witness over `ℤ`:
`f = X 0 ^ 3 + X 1 ^ 3 + X 0 * X 1` on `S 0 = S 1 = {-1, 0, 1}` with `t = single 0 1 + single 1 1`
satisfies all hypotheses of `combinatorial_nullstellensatz_zeroSum`
(`f.totalDegree = 1 + t.degree`), every top-degree monomial of `f` violates Alon's coordinate-size
bound `u i < #(S i)`, and `f` takes a nonzero value on `S 0 × S 1`. -/
theorem exists_eval_ne_zero_zeroSum_strict_totalDegree :
    ∃ (f : MvPolynomial (Fin 2) ℤ) (t : Fin 2 →₀ ℕ) (S : Fin 2 → Finset ℤ),
      f.coeff t ≠ 0 ∧
        f.totalDegree = 1 + t.degree ∧
        (∀ i, t i < #(S i)) ∧
        (∀ i, IsZeroSumSubset (S i)) ∧
        (∀ u ∈ f.support, u.degree = f.totalDegree → ¬ ∀ i, u i < #(S i)) ∧
        (∃ s : Fin 2 → ℤ, (∀ i, s i ∈ S i) ∧ eval s f ≠ 0) := by
  let f : MvPolynomial (Fin 2) ℤ := X 0 ^ 3 + X 1 ^ 3 + X 0 * X 1
  let t : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let S : Fin 2 → Finset ℤ := fun _ ↦ Finset.Icc (-1 : ℤ) 1
  have hX01 : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = monomial t 1 := by
    simp [t, X, monomial_mul_monomial]
  have ht_coeff : f.coeff t = 1 := by
    have h0 : Finsupp.single (0 : Fin 2) 3 ≠ t := by
      intro h
      have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
      simp [t] at this
    have h1 : Finsupp.single (1 : Fin 2) 3 ≠ t := by
      intro h
      have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
      simp [t] at this
    simp [f, hX01, X_pow_eq_monomial, coeff_monomial, h0, h1]
  have ht_deg : t.degree = 2 := by
    simp [t, map_add, Finsupp.degree_single]
  have hf_deg : f.totalDegree = 3 := by
    refine le_antisymm ?_ ?_
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · simp
        · simp
      · exact (totalDegree_mul _ _).trans (by simp)
    · have hm : Finsupp.single (0 : Fin 2) 3 ∈ f.support := by
        have h01 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single (0 : Fin 2) 3 := by
          intro h
          have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
          simp at this
        have h0t : t ≠ Finsupp.single (0 : Fin 2) 3 := by
          intro h
          have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
          simp [t] at this
        rw [mem_support_iff]
        simp [f, hX01, X_pow_eq_monomial, coeff_monomial, h01, h0t]
      simpa using le_totalDegree hm
  have htS : ∀ i, t i < #(S i) := by
    intro i
    have hc : #(Finset.Icc (-1 : ℤ) 1) = 3 := card_Icc_neg_self 1
    fin_cases i <;> simp [t, S, hc]
  have hS0 : ∀ i, IsZeroSumSubset (S i) := fun _ ↦ isZeroSumSubset_Icc_neg 1
  have halon_fail : ∀ u ∈ f.support, u.degree = f.totalDegree → ¬ ∀ i, u i < #(S i) := by
    intro u hu hudeg hlt
    rw [mem_support_iff] at hu
    have hu_mem : u = Finsupp.single 0 3 ∨ u = Finsupp.single 1 3 ∨ u = t := by
      by_contra hnone
      push Not at hnone
      apply hu
      simp [f, hX01, X_pow_eq_monomial, coeff_monomial, hnone.1.symm, hnone.2.1.symm,
        hnone.2.2.symm]
    rcases hu_mem with rfl | rfl | rfl
    · have h0 := hlt 0
      have hc : #(S 0) = 3 := card_Icc_neg_self 1
      simp [hc] at h0
    · have h1 := hlt 1
      have hc : #(S 1) = 3 := card_Icc_neg_self 1
      simp [hc] at h1
    · omega
  refine ⟨f, t, S, by simp [ht_coeff], by omega, htS, hS0, halon_fail, ?_⟩
  exact combinatorial_nullstellensatz_zeroSum f t (by simp [ht_coeff]) (by omega) S htS hS0

/-- Sharpness witness showing the zero-sum hypothesis `IsZeroSumSubset` cannot be dropped:
`f = X 0 * (X 0 - C 1)` on `S = {0, 1}` with `t = single 0 1` satisfies `f.coeff t ≠ 0`,
`f.totalDegree = 1 + t.degree`, and `t 0 < #(S 0)`, yet `f` vanishes identically on `{0, 1}`. -/
theorem exists_eval_zero_not_isZeroSumSubset :
    ∃ (f : MvPolynomial (Fin 1) ℤ) (t : Fin 1 →₀ ℕ) (S : Fin 1 → Finset ℤ),
      f.coeff t ≠ 0 ∧
        f.totalDegree = 1 + t.degree ∧
        (∀ i, t i < #(S i)) ∧
        (¬ ∀ i, IsZeroSumSubset (S i)) ∧
        (∀ s : Fin 1 → ℤ, (∀ i, s i ∈ S i) → eval s f = 0) := by
  let f : MvPolynomial (Fin 1) ℤ := X 0 * (X 0 - C 1)
  let t : Fin 1 →₀ ℕ := Finsupp.single 0 1
  let S : Fin 1 → Finset ℤ := fun _ ↦ ({0, 1} : Finset ℤ)
  have hf_eq : f = monomial (Finsupp.single 0 2) 1 - monomial t 1 := by
    have hmul : (X 0 * X 0 : MvPolynomial (Fin 1) ℤ) = monomial (Finsupp.single 0 2) 1 := by
      rw [← pow_two, X_pow_eq_monomial]
    calc
      f = X 0 * X 0 - X 0 * C 1 := mul_sub _ _ _
      _ = monomial (Finsupp.single 0 2) 1 - monomial t 1 := by
        rw [hmul, mul_comm, C_mul_X_eq_monomial]
  have ht_coeff : f.coeff t = -1 := by
    have h2t : Finsupp.single (0 : Fin 1) 2 ≠ t := by
      intro h
      have := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) h
      simp [t] at this
    rw [hf_eq, coeff_sub, coeff_monomial, coeff_monomial,
      ite_eq_right_iff.mpr (fun h ↦ (h2t h).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    norm_num
  have hf_deg : f.totalDegree = 2 := by
    refine le_antisymm ?_ ?_
    · refine (totalDegree_mul _ _).trans ?_
      have hsub : (X 0 - C 1 : MvPolynomial (Fin 1) ℤ).totalDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (totalDegree_add _ _).trans (by simp)
      simpa using Nat.add_le_add_left hsub 1
    · have hm : Finsupp.single (0 : Fin 1) 2 ∈ f.support := by
        have h2t : Finsupp.single (0 : Fin 1) 2 ≠ t := by
          intro h
          have := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) h
          simp [t] at this
        rw [mem_support_iff, hf_eq, coeff_sub, coeff_monomial, coeff_monomial,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2t h.symm).elim)]
        norm_num
      simpa using le_totalDegree hm
  have ht_deg : t.degree = 1 := by simp [t, Finsupp.degree_single]
  have htS : ∀ i, t i < #(S i) := by
    intro i
    fin_cases i
    simp [t, S]
  have hnot0 : ¬ ∀ i, IsZeroSumSubset (S i) := by
    intro h
    have h0 := (isZeroSumSubset_iff (S 0)).mp (h 0)
    simp [S] at h0
  have heval : ∀ s : Fin 1 → ℤ, (∀ i, s i ∈ S i) → eval s f = 0 := by
    intro s hs
    have hs0 : s 0 = 0 ∨ s 0 = 1 := by simpa [S] using hs 0
    rcases hs0 with h0 | h1
    · simp [f, h0]
    · simp [f, h1]
  exact ⟨f, t, S, by simp [ht_coeff], by omega, htS, hnot0, heval⟩

/-- Sharpness witness showing the degree bound `f.totalDegree ≤ 1 + t.degree` cannot be relaxed
to `2 + t.degree`: `f = X 0 * (X 0 ^ 2 - C 1)` on `S = {-1, 0, 1}` with `t = single 0 1` satisfies
`f.coeff t ≠ 0`, `t 0 < #(S 0)`, `IsZeroSumSubset (S 0)`, and `f.totalDegree = 2 + t.degree`,
yet `f` vanishes identically on `{-1, 0, 1}`. -/
theorem exists_eval_zero_totalDegree_add_two :
    ∃ (f : MvPolynomial (Fin 1) ℤ) (t : Fin 1 →₀ ℕ) (S : Fin 1 → Finset ℤ),
      f.coeff t ≠ 0 ∧
        f.totalDegree = 2 + t.degree ∧
        (∀ i, t i < #(S i)) ∧
        (∀ i, IsZeroSumSubset (S i)) ∧
        (∀ s : Fin 1 → ℤ, (∀ i, s i ∈ S i) → eval s f = 0) := by
  let f : MvPolynomial (Fin 1) ℤ := X 0 * (X 0 ^ 2 - C 1)
  let t : Fin 1 →₀ ℕ := Finsupp.single 0 1
  let S : Fin 1 → Finset ℤ := fun _ ↦ Finset.Icc (-1 : ℤ) 1
  have hf_eq : f = monomial (Finsupp.single 0 3) 1 - monomial t 1 := by
    have hmul : (X 0 * X 0 ^ 2 : MvPolynomial (Fin 1) ℤ) = monomial (Finsupp.single 0 3) 1 := by
      rw [← pow_succ', X_pow_eq_monomial]
    calc
      f = X 0 * X 0 ^ 2 - X 0 * C 1 := mul_sub _ _ _
      _ = monomial (Finsupp.single 0 3) 1 - monomial t 1 := by
        rw [hmul, mul_comm, C_mul_X_eq_monomial]
  have ht_coeff : f.coeff t = -1 := by
    have h3t : Finsupp.single (0 : Fin 1) 3 ≠ t := by
      intro h
      have := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) h
      simp [t] at this
    rw [hf_eq, coeff_sub, coeff_monomial, coeff_monomial,
      ite_eq_right_iff.mpr (fun h ↦ (h3t h).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    norm_num
  have hf_deg : f.totalDegree = 3 := by
    refine le_antisymm ?_ ?_
    · refine (totalDegree_mul _ _).trans ?_
      have hsub : (X 0 ^ 2 - C 1 : MvPolynomial (Fin 1) ℤ).totalDegree ≤ 2 := by
        rw [sub_eq_add_neg]
        exact (totalDegree_add _ _).trans (by simp)
      simpa using Nat.add_le_add_left hsub 1
    · have hm : Finsupp.single (0 : Fin 1) 3 ∈ f.support := by
        have h3t : Finsupp.single (0 : Fin 1) 3 ≠ t := by
          intro h
          have := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) h
          simp [t] at this
        rw [mem_support_iff, hf_eq, coeff_sub, coeff_monomial, coeff_monomial,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h3t h.symm).elim)]
        norm_num
      simpa using le_totalDegree hm
  have ht_deg : t.degree = 1 := by simp [t, Finsupp.degree_single]
  have htS : ∀ i, t i < #(S i) := by
    intro i
    have hc : #(Finset.Icc (-1 : ℤ) 1) = 3 := card_Icc_neg_self 1
    fin_cases i
    simp [t, S, hc]
  have hS0 : ∀ i, IsZeroSumSubset (S i) := fun _ ↦ isZeroSumSubset_Icc_neg 1
  have heval : ∀ s : Fin 1 → ℤ, (∀ i, s i ∈ S i) → eval s f = 0 := by
    intro s hs
    have hs0 : s 0 ∈ Finset.Icc (-1 : ℤ) 1 := hs 0
    rw [Finset.mem_Icc] at hs0
    have hcases : s 0 = -1 ∨ s 0 = 0 ∨ s 0 = 1 := by omega
    rcases hcases with hneg | h0 | h1
    · simp [f, hneg]
    · simp [f, h0]
    · simp [f, h1]
  exact ⟨f, t, S, by simp [ht_coeff], by omega, htS, hS0, heval⟩

end Witnesses

end PaperLib.MvPolynomial
