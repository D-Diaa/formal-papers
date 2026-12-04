/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import PaperLib.Algebra.Tropical.Valuation
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# $q$-adic Polynomial Expansions, Weighted Minima, and Weight Valuations

This module develops the algebra of $q$-adic expansions in univariate polynomial rings and the
associated weighted minimum, truncation, and weight valuation constructions for additive valuations
under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.expansionDeg`, `PaperLib.Polynomial.expansionCoeff`: top $q$-adic expansion
  degree and $q$-adic digits in `R[X]` obtained by repeated monic Euclidean division.
* `PaperLib.Polynomial.weightedMin`: weighted minimum `inf_i (v (expansionCoeff q f i) + i • γ)`.
* `PaperLib.AddValuation.truncation`: $q$-truncation `weightedMin v q (v q)`.
* `PaperLib.AddValuation.IsQAdicWeight`, `PaperLib.AddValuation.ofQAdicWeight`: predicate and
  constructor upgrading a multiplicative $q$-adic weighted minimum to an `AddValuation R[X] Γ₀`.
* `PaperLib.AddValuation.linearExtension`: `(X - C b)`-adic linear extension of an additive
  valuation on `R` to `R[X]`.

## Main results

* `PaperLib.Polynomial.degree_expansionCoeff_lt`,
  `PaperLib.Polynomial.expansionCoeff_eq_zero_of_expansionDeg_lt`,
  `PaperLib.Polynomial.expansionCoeff_expansionDeg_ne_zero`,
  `PaperLib.Polynomial.sum_range_expansionDeg_succ`,
  `PaperLib.Polynomial.expansionCoeff_eq_of_sum_eq`,
  `PaperLib.Polynomial.expansionCoeff_X_sub_C`,
  `PaperLib.Polynomial.expansionCoeff_zero_eq_zero_iff_dvd`,
  `PaperLib.Polynomial.exists_qExpansion_of_natDegree_pos`,
  `PaperLib.Polynomial.qExpansion_unique_of_natDegree_pos`: existence, uniqueness, linearity,
  divisibility, and Taylor shifts of $q$-adic expansions.
* `PaperLib.Polynomial.weightedMin_mul_pow`, `PaperLib.Polynomial.weightedMin_le_val`,
  `PaperLib.Polynomial.weightedMin_eq_val_of_expansion_sum`,
  `PaperLib.Polynomial.weightedMin_prod`, `PaperLib.AddValuation.truncation_le`,
  `PaperLib.AddValuation.truncation_congr`: basic properties of weighted minima and truncations.
* `PaperLib.AddValuation.ofQAdicWeight_supp_of_eq_top`,
  `PaperLib.AddValuation.isQAdicWeight_of_mod_div`, `PaperLib.AddValuation.isQAdicWeight_X_sub_C`,
  `PaperLib.AddValuation.isQAdicWeight_X`, `PaperLib.AddValuation.isQAdicWeight_X_sub_C_of_field`,
  `PaperLib.AddValuation.linearExtension_eq_inf_coeff`: multiplicativity criterion and linear
  extensions.

## References

* S. Mac Lane, *A construction for absolute values in polynomial rings*, Trans. Amer. Math. Soc.
  40 (1936), 363–395, doi:10.1090/s0002-9947-1936-1501879-8.
* M. Vaquié, *Extension d'une valuation*, Trans. Amer. Math. Soc. 359 (2007), 3439–3481,
  doi:10.1090/s0002-9947-07-04184-0.
* J.-P. Tignol, A. R. Wadsworth, *Value Functions on Simple Algebras, and Associated Graded Rings*,
  Springer, 2015, doi:10.1007/978-3-319-16360-4.
* J. Novacoski, M. Spivakovsky, *Key polynomials and pseudo-convergent sequences*, J. Algebra 495
  (2018), 199–219, doi:10.1016/j.jalgebra.2017.11.006.

## Tags

key polynomial, q-adic expansion, valuation truncation, Mac Lane valuation, linear extension
-/

public section

open scoped Polynomial

/-! ### $q$-adic Polynomial Expansions -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section ExpansionDeg

variable {R : Type*} [Semiring R]

/-- The top $q$-adic expansion degree `⌊deg(f) / deg(q)⌋` of `f` with respect to `q`. -/
@[expose] noncomputable def expansionDeg (q f : R[X]) : ℕ :=
  f.natDegree / q.natDegree

/-- Definitional unfolding of `PaperLib.Polynomial.expansionDeg`. -/
theorem expansionDeg_def (q f : R[X]) : expansionDeg q f = f.natDegree / q.natDegree := rfl

@[simp]
theorem expansionDeg_zero (q : R[X]) : expansionDeg q 0 = 0 := by simp [expansionDeg_def]

@[simp]
theorem expansionDeg_one (q : R[X]) : expansionDeg q 1 = 0 := by simp [expansionDeg_def]

@[simp]
theorem expansionDeg_C (q : R[X]) (c : R) : expansionDeg q (C c) = 0 := by simp [expansionDeg_def]

theorem expansionDeg_self {q : R[X]} (hd : 0 < q.natDegree) : expansionDeg q q = 1 := by
  rw [expansionDeg_def, Nat.div_self hd]

theorem expansionDeg_of_degree_lt {q f : R[X]} (hf : f.degree < q.degree) :
    expansionDeg q f = 0 := by
  rw [expansionDeg_def]
  by_cases hf0 : f = 0
  · simp [hf0]
  · exact Nat.div_eq_of_lt (natDegree_lt_natDegree hf0 hf)

end ExpansionDeg

section ExpansionDegRing

variable {R : Type*} [Ring R]

@[simp]
theorem expansionDeg_neg (q f : R[X]) : expansionDeg q (-f) = expansionDeg q f := by
  simp [expansionDeg_def]

end ExpansionDegRing

section ExpansionCoeff

variable {R : Type*} [CommRing R]

private lemma nontrivial_of_natDegree_pos {q : R[X]} (hd : 0 < q.natDegree) : Nontrivial R := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hq0 : q = 0 := Subsingleton.elim q 0
  simp [hq0] at hd

private lemma ne_zero_of_natDegree_pos {q : R[X]} (hd : 0 < q.natDegree) : q ≠ 0 :=
  fun h0 ↦ by simp [h0] at hd

/-- The `i`-th coefficient (digit) in the $q$-adic expansion of `f : R[X]` with respect to `q`,
defined by `expansionCoeff q f 0 = f %ₘ q` and
`expansionCoeff q f (i + 1) = expansionCoeff q (f /ₘ q) i`. -/
@[expose] noncomputable def expansionCoeff (q f : R[X]) : ℕ → R[X]
  | 0 => f %ₘ q
  | i + 1 => expansionCoeff q (f /ₘ q) i

@[simp]
theorem expansionCoeff_zero (q f : R[X]) : expansionCoeff q f 0 = f %ₘ q := rfl

@[simp]
theorem expansionCoeff_succ (q f : R[X]) (i : ℕ) :
    expansionCoeff q f (i + 1) = expansionCoeff q (f /ₘ q) i := rfl

@[simp]
theorem expansionCoeff_zero_poly (q : R[X]) (i : ℕ) : expansionCoeff q 0 i = 0 := by
  induction i with
  | zero => exact zero_modByMonic q
  | succ i ih => rw [expansionCoeff_succ, zero_divByMonic, ih]

/-- For monic `q` of positive degree, every $q$-adic digit has degree `< q.degree`. -/
theorem degree_expansionCoeff_lt {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (f : R[X]) (i : ℕ) : (expansionCoeff q f i).degree < q.degree := by
  have : Nontrivial R := nontrivial_of_natDegree_pos hd
  induction i generalizing f with
  | zero => exact degree_modByMonic_lt f hq
  | succ _ ih => exact ih (f /ₘ q)

/-- For monic `q` of positive degree, every $q$-adic digit has `natDegree < q.natDegree`. -/
theorem natDegree_expansionCoeff_lt {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (f : R[X]) (i : ℕ) : (expansionCoeff q f i).natDegree < q.natDegree := by
  by_cases h0 : expansionCoeff q f i = 0
  · simp [h0, hd]
  · exact natDegree_lt_natDegree h0 (degree_expansionCoeff_lt hq hd f i)

theorem expansionCoeff_of_degree_lt {q f : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (hf : f.degree < q.degree) : expansionCoeff q f 0 = f := by
  have : Nontrivial R := nontrivial_of_natDegree_pos hd
  exact (modByMonic_eq_self_iff hq).mpr hf

theorem expansionCoeff_succ_of_degree_lt {q f : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (hf : f.degree < q.degree) (i : ℕ) : expansionCoeff q f (i + 1) = 0 := by
  have : Nontrivial R := nontrivial_of_natDegree_pos hd
  rw [expansionCoeff_succ, (divByMonic_eq_zero_iff hq).mpr hf, expansionCoeff_zero_poly]

theorem expansionCoeff_self_zero {q : R[X]} (hq : q.Monic) : expansionCoeff q q 0 = 0 :=
  modByMonic_self hq

theorem expansionCoeff_self_one {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree) :
    expansionCoeff q q 1 = 1 := by
  have : Nontrivial R := nontrivial_of_natDegree_pos hd
  have hdiv : q /ₘ q = 1 := by simpa [mul_one] using mul_divByMonic_cancel_left (1 : R[X]) hq
  have hdeg : (1 : R[X]).degree < q.degree := by
    rw [degree_one, degree_eq_natDegree (ne_zero_of_natDegree_pos hd)]
    exact_mod_cast hd
  rw [expansionCoeff_succ, hdiv, expansionCoeff_of_degree_lt hq hd hdeg]

theorem expansionCoeff_self {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree) (i : ℕ) :
    expansionCoeff q q i = if i = 1 then 1 else 0 := by
  have : Nontrivial R := nontrivial_of_natDegree_pos hd
  have hdiv : q /ₘ q = 1 := by simpa [mul_one] using mul_divByMonic_cancel_left (1 : R[X]) hq
  have hdeg : (1 : R[X]).degree < q.degree := by
    rw [degree_one, degree_eq_natDegree (ne_zero_of_natDegree_pos hd)]
    exact_mod_cast hd
  match i with
  | 0 => simp [expansionCoeff_self_zero hq]
  | 1 => simp only [↓reduceIte]; exact expansionCoeff_self_one hq hd
  | i + 2 =>
    split_ifs with h
    · omega
    · rw [expansionCoeff_succ, hdiv]
      exact expansionCoeff_succ_of_degree_lt hq hd hdeg i

theorem expansionCoeff_add (q f g : R[X]) (i : ℕ) :
    expansionCoeff q (f + g) i = expansionCoeff q f i + expansionCoeff q g i := by
  induction i generalizing f g with
  | zero => exact add_modByMonic f g
  | succ i ih => rw [expansionCoeff_succ, add_divByMonic, ih]; rfl

theorem expansionCoeff_neg (q f : R[X]) (i : ℕ) :
    expansionCoeff q (-f) i = -expansionCoeff q f i := by
  induction i generalizing f with
  | zero => exact neg_modByMonic f q
  | succ i ih => rw [expansionCoeff_succ, neg_divByMonic, ih]; rfl

theorem expansionCoeff_sub (q f g : R[X]) (i : ℕ) :
    expansionCoeff q (f - g) i = expansionCoeff q f i - expansionCoeff q g i := by
  rw [sub_eq_add_neg, expansionCoeff_add, expansionCoeff_neg, sub_eq_add_neg]

theorem expansionCoeff_sum {ι : Type*} (q : R[X]) (s : Finset ι) (g : ι → R[X]) (i : ℕ) :
    expansionCoeff q (∑ j ∈ s, g j) i = ∑ j ∈ s, expansionCoeff q (g j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, expansionCoeff_add, ih, Finset.sum_insert ha]

private lemma C_mul_divModByMonic (c : R) (f q : R[X]) :
    (C c * f) /ₘ q = C c * (f /ₘ q) ∧ (C c * f) %ₘ q = C c * (f %ₘ q) := by
  by_cases hq : q.Monic
  · rcases subsingleton_or_nontrivial R with _ | _
    · simp [eq_iff_true_of_subsingleton]
    · refine div_modByMonic_unique (C c * (f /ₘ q)) (C c * (f %ₘ q)) hq ⟨?_, ?_⟩
      · calc C c * (f %ₘ q) + q * (C c * (f /ₘ q))
            = C c * (f %ₘ q + q * (f /ₘ q)) := by ring
          _ = C c * f := by rw [modByMonic_add_div]
      · calc (C c * (f %ₘ q)).degree ≤ (C c).degree + (f %ₘ q).degree := degree_mul_le _ _
          _ ≤ 0 + (f %ₘ q).degree := add_le_add degree_C_le le_rfl
          _ < q.degree := by simpa using degree_modByMonic_lt f hq
  · simp [divByMonic_eq_of_not_monic _ hq, modByMonic_eq_of_not_monic _ hq]

theorem expansionCoeff_C_mul (q : R[X]) (c : R) (f : R[X]) (i : ℕ) :
    expansionCoeff q (C c * f) i = C c * expansionCoeff q f i := by
  induction i generalizing f with
  | zero => exact (C_mul_divModByMonic c f q).2
  | succ i ih => rw [expansionCoeff_succ, (C_mul_divModByMonic c f q).1, ih, expansionCoeff_succ]

theorem expansionCoeff_mul_self_zero {q : R[X]} (hq : q.Monic) (f : R[X]) :
    expansionCoeff q (f * q) 0 = 0 :=
  mul_self_modByMonic hq

theorem expansionCoeff_mul_self_succ {q : R[X]} (hq : q.Monic) (f : R[X]) (i : ℕ) :
    expansionCoeff q (f * q) (i + 1) = expansionCoeff q f i := by
  rw [expansionCoeff_succ, mul_comm f q, mul_divByMonic_cancel_left f hq]

theorem expansionCoeff_mul_self {q : R[X]} (hq : q.Monic) (f : R[X]) (i : ℕ) :
    expansionCoeff q (f * q) i = if i = 0 then 0 else expansionCoeff q f (i - 1) := by
  cases i with
  | zero => simp [expansionCoeff_mul_self_zero hq]
  | succ i =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact expansionCoeff_mul_self_succ hq f i

theorem expansionCoeff_mul_pow {q : R[X]} (hq : q.Monic) (f : R[X]) (k i : ℕ) :
    expansionCoeff q (f * q ^ k) i = if k ≤ i then expansionCoeff q f (i - k) else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, expansionCoeff_mul_self hq]
    cases i with
    | zero => simp
    | succ i => simp [ih i]

private lemma expansionCoeff_mul_pow_of_degree_lt {q a : R[X]} (hq : q.Monic)
    (hd : 0 < q.natDegree) (ha : a.degree < q.degree) (k i : ℕ) :
    expansionCoeff q (a * q ^ k) i = if i = k then a else 0 := by
  rw [expansionCoeff_mul_pow hq]
  by_cases hik : i = k
  · subst hik; simp [expansionCoeff_of_degree_lt hq hd ha]
  · simp only [hik, ↓reduceIte]
    split_ifs with hle
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Ne.symm hik))).ne'
      rw [hm, expansionCoeff_succ_of_degree_lt hq hd ha m]
    · rfl

theorem expansionCoeff_eq_zero_of_natDegree_lt {q f : R[X]} (hq : q.Monic)
    (hd : 0 < q.natDegree) {i : ℕ} (hi : f.natDegree < i * q.natDegree) :
    expansionCoeff q f i = 0 := by
  induction i generalizing f with
  | zero => simp at hi
  | succ i ih =>
    by_cases hlt : f.degree < q.degree
    · exact expansionCoeff_succ_of_degree_lt hq hd hlt i
    · rw [expansionCoeff_succ]
      apply ih
      rw [natDegree_divByMonic f hq]
      have hmul : (i + 1) * q.natDegree = q.natDegree + i * q.natDegree := by ring
      rw [hmul] at hi
      exact (tsub_lt_iff_left (le_of_not_gt fun h ↦ hlt (by
        have hq0 : q ≠ 0 := ne_zero_of_natDegree_pos hd
        by_cases hf0 : f = 0
        · subst hf0; simp [degree_eq_natDegree hq0]
        · rw [degree_eq_natDegree hf0, degree_eq_natDegree hq0, Nat.cast_lt]; exact h))).mpr hi

/-- All $q$-adic digits of `f` strictly above `expansionDeg q f` vanish. -/
theorem expansionCoeff_eq_zero_of_expansionDeg_lt {q f : R[X]} (hq : q.Monic)
    (hd : 0 < q.natDegree) {i : ℕ} (hi : expansionDeg q f < i) :
    expansionCoeff q f i = 0 := by
  refine expansionCoeff_eq_zero_of_natDegree_lt hq hd ?_
  have h1 : (expansionDeg q f + 1) * q.natDegree ≤ i * q.natDegree := Nat.mul_le_mul_right _ hi
  have h2 : f.natDegree < (expansionDeg q f + 1) * q.natDegree := by
    rw [expansionDeg_def, Nat.add_one_mul]; exact Nat.lt_div_mul_add hd
  exact lt_of_lt_of_le h2 h1

private lemma sum_expansionCoeff_mul_pow_add_div {q : R[X]} (f : R[X]) (n : ℕ) :
    (∑ i ∈ Finset.range n, expansionCoeff q f i * q ^ i) +
      Nat.iterate (· /ₘ q) n f * q ^ n = f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero, mul_one, expansionCoeff_zero]
    have hstep := ih (f /ₘ q)
    have h1 : ∑ i ∈ Finset.range n, expansionCoeff q (f /ₘ q) i * q ^ (i + 1) =
        (∑ i ∈ Finset.range n, expansionCoeff q (f /ₘ q) i * q ^ i) * q := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ, mul_assoc]
    have hmul : (∑ i ∈ Finset.range n, expansionCoeff q (f /ₘ q) i * q ^ (i + 1)) +
        Nat.iterate (· /ₘ q) n (f /ₘ q) * q ^ (n + 1) = (f /ₘ q) * q := by
      rw [h1, pow_succ, ← mul_assoc, ← add_mul, hstep]
    rw [Function.iterate_succ_apply (· /ₘ q) n f]
    have hcongr : ∑ i ∈ Finset.range n, expansionCoeff q f (i + 1) * q ^ (i + 1) =
        ∑ i ∈ Finset.range n, expansionCoeff q (f /ₘ q) i * q ^ (i + 1) := rfl
    rw [hcongr]
    calc (∑ i ∈ Finset.range n, expansionCoeff q (f /ₘ q) i * q ^ (i + 1)) + f %ₘ q +
          Nat.iterate (· /ₘ q) n (f /ₘ q) * q ^ (n + 1)
        = f %ₘ q + ((∑ i ∈ Finset.range n, expansionCoeff q (f /ₘ q) i * q ^ (i + 1)) +
          Nat.iterate (· /ₘ q) n (f /ₘ q) * q ^ (n + 1)) := by ring
      _ = f %ₘ q + (f /ₘ q) * q := by rw [hmul]
      _ = f %ₘ q + q * (f /ₘ q) := by rw [mul_comm]
      _ = f := modByMonic_add_div f q

private lemma iterate_divByMonic_eq_zero {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (f : R[X]) {n : ℕ} (hn : f.natDegree < n * q.natDegree) :
    Nat.iterate (· /ₘ q) n f = 0 := by
  have : Nontrivial R := nontrivial_of_natDegree_pos hd
  induction n generalizing f with
  | zero => simp at hn
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases hlt : f.degree < q.degree
    · rw [(divByMonic_eq_zero_iff hq).mpr hlt]
      clear ih hn hlt
      induction n with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, zero_divByMonic]
    · apply ih
      rw [natDegree_divByMonic f hq]
      have hmul : (n + 1) * q.natDegree = q.natDegree + n * q.natDegree := by ring
      rw [hmul] at hn
      exact (tsub_lt_iff_left (le_of_not_gt fun h ↦ hlt (by
        have hq0 : q ≠ 0 := ne_zero_of_natDegree_pos hd
        by_cases hf0 : f = 0
        · subst hf0; simp [degree_eq_natDegree hq0]
        · rw [degree_eq_natDegree hf0, degree_eq_natDegree hq0, Nat.cast_lt]; exact h))).mpr hn

/-- Reconstruction of `f` from its $q$-adic expansion up to any `n ≥ expansionDeg q f + 1`. -/
theorem sum_range_expansionCoeff_mul_pow {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (f : R[X]) {n : ℕ} (hn : expansionDeg q f + 1 ≤ n) :
    ∑ i ∈ Finset.range n, expansionCoeff q f i * q ^ i = f := by
  have hdeg : f.natDegree < n * q.natDegree := by
    have h1 : (expansionDeg q f + 1) * q.natDegree ≤ n * q.natDegree := Nat.mul_le_mul_right _ hn
    have h2 : f.natDegree < (expansionDeg q f + 1) * q.natDegree := by
      rw [expansionDeg_def, Nat.add_one_mul]; exact Nat.lt_div_mul_add hd
    exact lt_of_lt_of_le h2 h1
  have hrec := sum_expansionCoeff_mul_pow_add_div (q := q) f n
  rwa [iterate_divByMonic_eq_zero hq hd f hdeg, zero_mul, add_zero] at hrec

/-- Canonical $q$-adic expansion reconstruction summing up to `expansionDeg q f + 1`. -/
theorem sum_range_expansionDeg_succ {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (f : R[X]) :
    ∑ i ∈ Finset.range (expansionDeg q f + 1), expansionCoeff q f i * q ^ i = f :=
  sum_range_expansionCoeff_mul_pow hq hd f le_rfl

private lemma degree_mul_monic_pow {q a : R[X]} (hq : q.Monic) (ha : a ≠ 0) (i : ℕ) :
    (a * q ^ i).degree = ((a.natDegree + i * q.natDegree : ℕ) : WithBot ℕ) := by
  have hqi : (q ^ i).Monic := hq.pow i
  have hlc : a.leadingCoeff * (q ^ i).leadingCoeff ≠ 0 := by
    rw [hqi.leadingCoeff, mul_one]; exact leadingCoeff_ne_zero.mpr ha
  have hqi0 : q ^ i ≠ 0 := by
    have : Nontrivial R := Nontrivial.of_polynomial_ne ha
    exact hqi.ne_zero
  rw [degree_mul' hlc, degree_eq_natDegree ha, degree_eq_natDegree hqi0, hq.natDegree_pow i,
    ← Nat.cast_add]

private lemma degree_sum_range_lt_mul_natDegree {q : R[X]} (hq : q.Monic)
    (hd : 0 < q.natDegree) (f : R[X]) (r : ℕ) :
    (∑ i ∈ Finset.range r, expansionCoeff q f i * q ^ i).degree <
      ((r * q.natDegree : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_sum_le (Finset.range r) _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i hi ↦ ?_
  have hir : i < r := Finset.mem_range.mp hi
  by_cases hci : expansionCoeff q f i = 0
  · rw [hci, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
  · rw [degree_mul_monic_pow hq hci i, Nat.cast_lt]
    calc (expansionCoeff q f i).natDegree + i * q.natDegree
        < q.natDegree + i * q.natDegree :=
          Nat.add_lt_add_right (natDegree_expansionCoeff_lt hq hd f i) _
      _ = (i + 1) * q.natDegree := by ring
      _ ≤ r * q.natDegree := Nat.mul_le_mul_right _ hir

/-- Over any commutative ring `R`, for monic `q` of positive degree and any nonzero `f : R[X]`,
the leading $q$-adic digit `expansionCoeff q f (expansionDeg q f)` is nonzero. -/
theorem expansionCoeff_expansionDeg_ne_zero {q f : R[X]} (hq : q.Monic)
    (hd : 0 < q.natDegree) (hf : f ≠ 0) :
    expansionCoeff q f (expansionDeg q f) ≠ 0 := by
  intro hc0
  have hsum := sum_range_expansionDeg_succ hq hd f
  set r := expansionDeg q f
  rw [Finset.sum_range_succ, hc0, zero_mul, add_zero] at hsum
  rcases Nat.eq_zero_or_pos r with hr0 | _
  · rw [hr0, Finset.range_zero, Finset.sum_empty] at hsum
    exact hf hsum.symm
  · have hdeg_lt := degree_sum_range_lt_mul_natDegree hq hd f r
    rw [hsum, degree_eq_natDegree hf, Nat.cast_lt] at hdeg_lt
    exact not_le_of_gt hdeg_lt (Nat.div_mul_le_self f.natDegree q.natDegree)

/-- Exact degree identity `f.natDegree = (expansionCoeff q f r).natDegree + r * q.natDegree` for
any nonzero `f : R[X]` where `r = expansionDeg q f`. -/
theorem natDegree_eq_add_mul_expansionDeg {q f : R[X]} (hq : q.Monic)
    (hd : 0 < q.natDegree) (hf : f ≠ 0) :
    f.natDegree =
      (expansionCoeff q f (expansionDeg q f)).natDegree + expansionDeg q f * q.natDegree := by
  have hsum := (sum_range_expansionDeg_succ hq hd f).symm
  set r := expansionDeg q f
  have hcr_ne : expansionCoeff q f r ≠ 0 := expansionCoeff_expansionDeg_ne_zero hq hd hf
  rw [Finset.sum_range_succ, add_comm] at hsum
  have htop_deg : (expansionCoeff q f r * q ^ r).degree =
      (((expansionCoeff q f r).natDegree + r * q.natDegree : ℕ) : WithBot ℕ) :=
    degree_mul_monic_pow hq hcr_ne r
  have hlow_lt : (∑ i ∈ Finset.range r, expansionCoeff q f i * q ^ i).degree <
      (expansionCoeff q f r * q ^ r).degree := by
    rw [htop_deg]
    exact lt_of_lt_of_le (degree_sum_range_lt_mul_natDegree hq hd f r)
      (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have hf_deg : f.degree = (expansionCoeff q f r * q ^ r).degree := by
    conv_lhs => rw [hsum]
    exact degree_add_eq_left_of_degree_lt hlow_lt
  rw [degree_eq_natDegree hf, htop_deg, Nat.cast_inj] at hf_deg
  exact hf_deg

/-- **Uniqueness of $q$-adic expansion**: if `f = ∑ i ∈ range n, a i * q ^ i` with
`(a i).degree < q.degree` for all `i < n`, then `expansionCoeff q f i = a i` for `i < n` and
`expansionCoeff q f i = 0` for `i ≥ n`. -/
theorem expansionCoeff_eq_of_sum_eq {q f : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    {n : ℕ} {a : ℕ → R[X]} (hdeg : ∀ i < n, (a i).degree < q.degree)
    (hf : f = ∑ i ∈ Finset.range n, a i * q ^ i) :
    (∀ i < n, expansionCoeff q f i = a i) ∧ (∀ i ≥ n, expansionCoeff q f i = 0) := by
  have hcalc : ∀ i, expansionCoeff q f i =
      ∑ j ∈ Finset.range n, if i = j then a j else 0 := by
    intro i
    rw [hf, expansionCoeff_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact expansionCoeff_mul_pow_of_degree_lt hq hd (hdeg j (Finset.mem_range.mp hj)) j i
  constructor
  · intro i hi
    rw [hcalc i, Finset.sum_ite_eq (Finset.range n)]
    simp [hi]
  · intro i hi
    rw [hcalc i]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    simp [show i ≠ j by omega]

/-- The $0$-th $(X - C b)$-adic digit of `f` is `C (f.eval b)`. -/
theorem expansionCoeff_X_sub_C_zero (b : R) (f : R[X]) :
    expansionCoeff (X - C b) f 0 = C (f.eval b) :=
  modByMonic_X_sub_C_eq_C_eval f b

/-- **Taylor shift expansion**: the `i`-th `(X - C b)`-adic digit of `f` is
`C ((f.comp (X + C b)).coeff i)`. -/
theorem expansionCoeff_X_sub_C (b : R) (f : R[X]) (i : ℕ) :
    expansionCoeff (X - C b) f i = C ((f.comp (X + C b)).coeff i) := by
  nontriviality R
  let g : R[X] := f.comp (X + C b)
  have hqm : (X - C b : R[X]).Monic := monic_X_sub_C b
  have hqd : 0 < (X - C b : R[X]).natDegree := by simp
  have hf_sum : f = ∑ j ∈ Finset.range (g.natDegree + 1), C (g.coeff j) * (X - C b) ^ j := by
    have hcomp : g.comp (X - C b) = f := by
      dsimp only [g]
      rw [comp_assoc]
      have hx : (X + C b).comp (X - C b) = X := by simp [add_comp, X_comp, C_comp]
      rw [hx, comp_X]
    conv_lhs => rw [← hcomp, g.as_sum_range]
    simp only [sum_comp, monomial_comp]
  have hdeg : ∀ j < g.natDegree + 1, (C (g.coeff j)).degree < (X - C b).degree := fun j _ ↦
    degree_C_le.trans_lt (by rw [degree_X_sub_C]; exact zero_lt_one)
  have huniq := expansionCoeff_eq_of_sum_eq hqm hqd hdeg hf_sum
  by_cases hi : i < g.natDegree + 1
  · exact huniq.1 i hi
  · have hge : i ≥ g.natDegree + 1 := Nat.le_of_not_lt hi
    rw [huniq.2 i hge, coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hge), map_zero]

/-- The $0$-th $q$-adic digit vanishes if and only if `q ∣ f`. -/
theorem expansionCoeff_zero_eq_zero_iff_dvd {q : R[X]} (hq : q.Monic) (f : R[X]) :
    expansionCoeff q f 0 = 0 ↔ q ∣ f :=
  modByMonic_eq_zero_iff_dvd hq

end ExpansionCoeff

section FieldNonMonic

variable {K : Type*} [Field K]

private lemma monic_C_inv_leadingCoeff_mul {q : K[X]} (hd : 0 < q.natDegree) :
    (C q.leadingCoeff⁻¹ * q).Monic := by
  have hq0 : q ≠ 0 := ne_zero_of_natDegree_pos hd
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq0)]

private lemma natDegree_C_inv_leadingCoeff_mul {q : K[X]} (hd : 0 < q.natDegree) :
    (C q.leadingCoeff⁻¹ * q).natDegree = q.natDegree := by
  have hq0 : q ≠ 0 := ne_zero_of_natDegree_pos hd
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  rw [natDegree_mul (C_ne_zero.mpr (inv_ne_zero hlc)) hq0, natDegree_C, zero_add]

private lemma degree_C_inv_leadingCoeff_mul {q : K[X]} (hd : 0 < q.natDegree) :
    (C q.leadingCoeff⁻¹ * q).degree = q.degree := by
  have hq0 : q ≠ 0 := ne_zero_of_natDegree_pos hd
  rw [degree_eq_natDegree (monic_C_inv_leadingCoeff_mul hd).ne_zero,
    degree_eq_natDegree hq0, natDegree_C_inv_leadingCoeff_mul hd]

private lemma degree_C_mul_lt (c : K) {p q : K[X]} (hp : p.degree < q.degree) :
    (C c * p).degree < q.degree :=
  calc (C c * p).degree ≤ (C c).degree + p.degree := degree_mul_le _ _
    _ ≤ 0 + p.degree := add_le_add degree_C_le le_rfl
    _ < q.degree := by rwa [zero_add]

/-- **Existence of the $q$-adic expansion for arbitrary non-constant `q` over a field `K`**:
for any `q : K[X]` with `0 < q.natDegree` and any `f : K[X]`, there exist `a i` of degree
`< q.degree` with `∑ i ∈ range (expansionDeg q f + 1), a i * q ^ i = f`. -/
theorem exists_qExpansion_of_natDegree_pos {q : K[X]} (hd : 0 < q.natDegree) (f : K[X]) :
    ∃ a : ℕ → K[X],
      (∀ i ≤ expansionDeg q f, (a i).degree < q.degree) ∧
      ∑ i ∈ Finset.range (expansionDeg q f + 1), a i * q ^ i = f := by
  let q₀ : K[X] := C q.leadingCoeff⁻¹ * q
  have hq₀m : q₀.Monic := monic_C_inv_leadingCoeff_mul hd
  have hq₀nd : q₀.natDegree = q.natDegree := natDegree_C_inv_leadingCoeff_mul hd
  have hq₀d : 0 < q₀.natDegree := hq₀nd ▸ hd
  have hexp : expansionDeg q₀ f = expansionDeg q f := by
    rw [expansionDeg_def, expansionDeg_def, hq₀nd]
  refine ⟨fun i ↦ C (q.leadingCoeff⁻¹ ^ i) * expansionCoeff q₀ f i,
    fun i _ ↦ degree_C_mul_lt _
      (degree_C_inv_leadingCoeff_mul hd ▸ degree_expansionCoeff_lt hq₀m hq₀d f i), ?_⟩
  conv_rhs => rw [← sum_range_expansionDeg_succ hq₀m hq₀d f]
  rw [← hexp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [q₀]
  rw [mul_pow, ← map_pow]
  ring

/-- **Uniqueness of the $q$-adic expansion for arbitrary non-constant `q` over a field `K`**:
if `∑ i ∈ range n, a i * q ^ i = ∑ i ∈ range n, b i * q ^ i` with `(a i).degree < q.degree` and
`(b i).degree < q.degree` for all `i < n`, then `a i = b i` for all `i < n`. -/
theorem qExpansion_unique_of_natDegree_pos {q : K[X]} (hd : 0 < q.natDegree) {n : ℕ}
    {a b : ℕ → K[X]} (ha : ∀ i < n, (a i).degree < q.degree)
    (hb : ∀ i < n, (b i).degree < q.degree)
    (heq : ∑ i ∈ Finset.range n, a i * q ^ i = ∑ i ∈ Finset.range n, b i * q ^ i) :
    ∀ i < n, a i = b i := by
  have hq0 : q ≠ 0 := ne_zero_of_natDegree_pos hd
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  let q₀ : K[X] := C q.leadingCoeff⁻¹ * q
  have hq₀m : q₀.Monic := monic_C_inv_leadingCoeff_mul hd
  have hq₀d : 0 < q₀.natDegree := (natDegree_C_inv_leadingCoeff_mul hd).symm ▸ hd
  have hq_eq : q = C q.leadingCoeff * q₀ := by
    dsimp only [q₀]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, one_mul]
  let a' : ℕ → K[X] := fun i ↦ C (q.leadingCoeff ^ i) * a i
  let b' : ℕ → K[X] := fun i ↦ C (q.leadingCoeff ^ i) * b i
  have hrew : ∀ (c : ℕ → K[X]),
      ∑ i ∈ Finset.range n, c i * q ^ i =
        ∑ i ∈ Finset.range n, (C (q.leadingCoeff ^ i) * c i) * q₀ ^ i := by
    intro c
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hq_eq, mul_pow, ← map_pow]
    ring
  have ha' : ∀ i < n, (a' i).degree < q₀.degree := fun i hi ↦ by
    rw [degree_C_inv_leadingCoeff_mul hd]; exact degree_C_mul_lt _ (ha i hi)
  have hb' : ∀ i < n, (b' i).degree < q₀.degree := fun i hi ↦ by
    rw [degree_C_inv_leadingCoeff_mul hd]; exact degree_C_mul_lt _ (hb i hi)
  set F := ∑ i ∈ Finset.range n, a' i * q₀ ^ i
  have hF_b : F = ∑ i ∈ Finset.range n, b' i * q₀ ^ i := by
    dsimp only [F, a', b']; rw [← hrew a, ← hrew b, heq]
  have hua := (expansionCoeff_eq_of_sum_eq hq₀m hq₀d ha' rfl).1
  have hub := (expansionCoeff_eq_of_sum_eq hq₀m hq₀d hb' hF_b).1
  intro i hi
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero i hlc)) ((hua i hi).symm.trans (hub i hi))

end FieldNonMonic

/-! ### Weighted Minimum along $q$-adic Expansions -/

section WeightedMin

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- The $q$-adic weighted minimum of `f : R[X]` with respect to `v : AddValuation R[X] Γ₀` and
weight `γ : Γ₀`: `inf_{i ≤ expansionDeg q f} (v (expansionCoeff q f i) + i • γ)`. -/
@[expose] noncomputable def weightedMin (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀)
    (f : R[X]) : Γ₀ :=
  (Finset.range (expansionDeg q f + 1)).inf (fun i ↦ v (expansionCoeff q f i) + i • γ)

/-- Definitional unfolding of `PaperLib.Polynomial.weightedMin`. -/
theorem weightedMin_def (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀) (f : R[X]) :
    weightedMin v q γ f =
      (Finset.range (expansionDeg q f + 1)).inf (fun i ↦ v (expansionCoeff q f i) + i • γ) := rfl

/-- Representation of `weightedMin v q γ f` as a `Finset.inf'`. -/
theorem weightedMin_eq_inf_range_expansionDeg_succ (v : AddValuation R[X] Γ₀) (q : R[X])
    (γ : Γ₀) (f : R[X]) :
    weightedMin v q γ f =
      (Finset.range (expansionDeg q f + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ v (expansionCoeff q f i) + i • γ) := by
  rw [weightedMin_def, Finset.inf'_eq_inf]

/-- There always exists an index `i ≤ expansionDeg q f` attaining `weightedMin v q γ f`. -/
theorem exists_weightedMin_eq (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀) (f : R[X]) :
    ∃ i ≤ expansionDeg q f, weightedMin v q γ f = v (expansionCoeff q f i) + i • γ := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
    (fun i ↦ v (expansionCoeff q f i) + i • γ)
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi),
    (weightedMin_eq_inf_range_expansionDeg_succ v q γ f).trans heq⟩

@[simp]
theorem weightedMin_zero (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀) :
    weightedMin v q γ 0 = ⊤ := by simp [weightedMin_def]

/-- Bounded lower-bound characterization of `weightedMin v q γ f`. -/
theorem le_weightedMin_iff (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀) (f : R[X]) (a : Γ₀) :
    a ≤ weightedMin v q γ f ↔ ∀ i ≤ expansionDeg q f, a ≤ v (expansionCoeff q f i) + i • γ := by
  rw [weightedMin_def, Finset.le_inf_iff]
  exact ⟨fun h i hi ↦ h i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)),
    fun h i hi ↦ h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩

/-- Any index `i ≤ expansionDeg q f` yields an upper bound on `weightedMin`. -/
theorem weightedMin_le_of_le_expansionDeg (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀)
    (f : R[X]) {i : ℕ} (hi : i ≤ expansionDeg q f) :
    weightedMin v q γ f ≤ v (expansionCoeff q f i) + i • γ :=
  Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- For monic `q` of positive degree, `weightedMin v q γ f` is bounded above by the `i`-th weighted
term for EVERY `i : ℕ`. -/
theorem weightedMin_le {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (γ : Γ₀) (f : R[X]) (i : ℕ) :
    weightedMin v q γ f ≤ v (expansionCoeff q f i) + i • γ := by
  by_cases hi : i ≤ expansionDeg q f
  · exact weightedMin_le_of_le_expansionDeg v q γ f hi
  · rw [expansionCoeff_eq_zero_of_expansionDeg_lt hq hd (Nat.lt_of_not_ge hi), v.map_zero, top_add]
    exact le_top

/-- Unbounded lower-bound characterization of `weightedMin v q γ f`. -/
theorem le_weightedMin_iff_forall {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (γ : Γ₀) (f : R[X]) (a : Γ₀) :
    a ≤ weightedMin v q γ f ↔ ∀ i : ℕ, a ≤ v (expansionCoeff q f i) + i • γ :=
  ⟨fun h i ↦ h.trans (weightedMin_le hq hd v γ f i),
    fun h ↦ (le_weightedMin_iff v q γ f a).mpr fun i _ ↦ h i⟩

/-- Computing `weightedMin` over any larger range `n ≥ expansionDeg q f + 1` gives the same value.
-/
theorem weightedMin_eq_inf_range_of_ge {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (γ : Γ₀) (f : R[X]) {n : ℕ} (hn : expansionDeg q f + 1 ≤ n) :
    weightedMin v q γ f =
      (Finset.range n).inf (fun i ↦ v (expansionCoeff q f i) + i • γ) := by
  apply le_antisymm
  · rw [Finset.le_inf_iff]; exact fun i _ ↦ weightedMin_le hq hd v γ f i
  · rw [le_weightedMin_iff]
    exact fun i hi ↦ Finset.inf_le (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le hi) hn))

/-- For `γ = ⊤`, `weightedMin v q ⊤ f` collapses to `v (f %ₘ q)`. -/
theorem weightedMin_top (v : AddValuation R[X] Γ₀) (q : R[X]) (f : R[X]) :
    weightedMin v q ⊤ f = v (f %ₘ q) := by
  apply le_antisymm
  · simpa using weightedMin_le_of_le_expansionDeg v q ⊤ f (Nat.zero_le _)
  · rw [le_weightedMin_iff]
    intro i _
    cases i with
    | zero => simp
    | succ i => rw [succ_nsmul, add_top, add_top]; exact le_top

theorem weightedMin_of_degree_lt {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (γ : Γ₀) {f : R[X]} (hf : f.degree < q.degree) :
    weightedMin v q γ f = v f := by
  rw [weightedMin_def, expansionDeg_of_degree_lt hf]
  simp [expansionCoeff_of_degree_lt hq hd hf]

theorem weightedMin_one {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (γ : Γ₀) : weightedMin v q γ 1 = 0 := by
  have : Nontrivial R := nontrivial_of_natDegree_pos hd
  have h1 : (1 : R[X]).degree < q.degree := by
    rw [degree_one, degree_eq_natDegree (ne_zero_of_natDegree_pos hd)]; exact_mod_cast hd
  rw [weightedMin_of_degree_lt hq hd v γ h1, v.map_one]

theorem weightedMin_C {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (γ : Γ₀) (c : R) : weightedMin v q γ (C c) = v (C c) := by
  have : Nontrivial R := nontrivial_of_natDegree_pos hd
  have hc : (C c : R[X]).degree < q.degree := by
    refine degree_C_le.trans_lt ?_
    rw [degree_eq_natDegree (ne_zero_of_natDegree_pos hd)]; exact_mod_cast hd
  exact weightedMin_of_degree_lt hq hd v γ hc

theorem weightedMin_self {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (γ : Γ₀) : weightedMin v q γ q = γ := by
  rw [weightedMin_def, expansionDeg_self hd, Finset.range_add_one]
  simp only [Finset.inf_insert, Finset.range_one, Finset.inf_singleton, zero_smul, add_zero,
    one_smul, expansionCoeff_self_zero hq, v.map_zero]
  rw [expansionCoeff_self_one hq hd, v.map_one, zero_add, min_eq_left le_top]

theorem weightedMin_neg (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀) (f : R[X]) :
    weightedMin v q γ (-f) = weightedMin v q γ f := by
  simp only [weightedMin_def, expansionDeg_neg, expansionCoeff_neg, v.map_neg]

/-- Non-Archimedean triangle inequality for `weightedMin`. -/
theorem weightedMin_add_ge_min {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (γ : Γ₀) (f g : R[X]) :
    min (weightedMin v q γ f) (weightedMin v q γ g) ≤ weightedMin v q γ (f + g) := by
  rw [le_weightedMin_iff_forall hq hd]
  intro i
  rw [expansionCoeff_add]
  rcases v.map_add' (expansionCoeff q f i) (expansionCoeff q g i) with h | h
  · exact (min_le_left _ _).trans
      ((weightedMin_le hq hd v γ f i).trans (add_le_add_left h (i • γ)))
  · exact (min_le_right _ _).trans
      ((weightedMin_le hq hd v γ g i).trans (add_le_add_left h (i • γ)))

/-- Monotonicity of `weightedMin` in the weight parameter `γ`. -/
theorem weightedMin_mono (v : AddValuation R[X] Γ₀) (q : R[X]) {γ₁ γ₂ : Γ₀}
    (hγ : γ₁ ≤ γ₂) (f : R[X]) : weightedMin v q γ₁ f ≤ weightedMin v q γ₂ f := by
  rw [le_weightedMin_iff]
  intro i hi
  exact (weightedMin_le_of_le_expansionDeg v q γ₁ f hi).trans
    (add_le_add_right (nsmul_le_nsmul_right hγ i) _)

/-- Monotonicity of `weightedMin` in the valuation `v` on polynomials of degree `< q.degree`. -/
theorem weightedMin_mono_val {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    {v w : AddValuation R[X] Γ₀} (hvw : ∀ p : R[X], p.degree < q.degree → v p ≤ w p)
    (γ : Γ₀) (f : R[X]) : weightedMin v q γ f ≤ weightedMin w q γ f := by
  rw [le_weightedMin_iff]
  intro i hi
  exact (weightedMin_le_of_le_expansionDeg v q γ f hi).trans
    (add_le_add_left (hvw _ (degree_expansionCoeff_lt hq hd f i)) _)

/-- Congruence of `weightedMin`: if `v` and `w` agree on polynomials of degree `< q.degree`, then
`weightedMin v q γ = weightedMin w q γ`. -/
theorem weightedMin_congr {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    {v w : AddValuation R[X] Γ₀} (hvw : ∀ p : R[X], p.degree < q.degree → v p = w p)
    (γ : Γ₀) (f : R[X]) : weightedMin v q γ f = weightedMin w q γ f :=
  le_antisymm
    (weightedMin_mono_val hq hd (fun p hp ↦ (hvw p hp).le) γ f)
    (weightedMin_mono_val hq hd (fun p hp ↦ (hvw p hp).ge) γ f)

/-- **Shift homogeneity of `weightedMin`**: multiplying `f` by `q ^ k` shifts `weightedMin` by
`k • γ`. -/
theorem weightedMin_mul_pow {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (γ : Γ₀) (f : R[X]) (k : ℕ) :
    weightedMin v q γ (f * q ^ k) = weightedMin v q γ f + k • γ := by
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := exists_weightedMin_eq v q γ f
    calc weightedMin v q γ (f * q ^ k)
        ≤ v (expansionCoeff q (f * q ^ k) (i + k)) + (i + k) • γ :=
          weightedMin_le hq hd v γ (f * q ^ k) (i + k)
      _ = v (expansionCoeff q f i) + i • γ + k • γ := by
          rw [expansionCoeff_mul_pow hq]; simp [add_nsmul, add_assoc]
      _ = weightedMin v q γ f + k • γ := by rw [← hi]
  · rw [le_weightedMin_iff_forall hq hd]
    intro j
    rw [expansionCoeff_mul_pow hq]
    split_ifs with hkj
    · have hadd : j • γ = (j - k) • γ + k • γ := by rw [← add_nsmul, Nat.sub_add_cancel hkj]
      rw [hadd, ← add_assoc]
      exact add_le_add_left (weightedMin_le hq hd v γ f (j - k)) (k • γ)
    · rw [v.map_zero, top_add]; exact le_top

/-- The weighted minimum at `γ = v q` never exceeds the valuation `v f`. -/
theorem weightedMin_le_val {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (f : R[X]) : weightedMin v q (v q) f ≤ v f := by
  conv_rhs => rw [← sum_range_expansionDeg_succ hq hd f]
  refine v.map_le_sum fun i hi ↦ ?_
  rw [v.map_mul, v.map_pow]
  exact weightedMin_le_of_le_expansionDeg v q (v q) f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Computing `weightedMin` from any valid $q$-adic expansion sum. -/
theorem weightedMin_eq_inf_of_sum_eq {q f : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (γ : Γ₀) {n : ℕ} {a : ℕ → R[X]}
    (hdeg : ∀ i < n, (a i).degree < q.degree)
    (hf : f = ∑ i ∈ Finset.range n, a i * q ^ i) :
    weightedMin v q γ f = (Finset.range n).inf (fun i ↦ v (a i) + i • γ) := by
  have huniq := expansionCoeff_eq_of_sum_eq hq hd hdeg hf
  apply le_antisymm
  · rw [Finset.le_inf_iff]
    intro i hi
    rw [← huniq.1 i (Finset.mem_range.mp hi)]
    exact weightedMin_le hq hd v γ f i
  · rw [le_weightedMin_iff_forall hq hd]
    intro i
    by_cases hi : i < n
    · rw [huniq.1 i hi]; exact Finset.inf_le (Finset.mem_range.mpr hi)
    · rw [huniq.2 i (Nat.le_of_not_lt hi), v.map_zero, top_add]; exact le_top

/-- **Unique strict minimizer attainment**: if `i₀ ≤ expansionDeg q f` strictly minimizes
`i ↦ v (expansionCoeff q f i) + i • v q`, then `weightedMin v q (v q) f = v f`. -/
theorem weightedMin_eq_val_of_expansion_sum {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (v : AddValuation R[X] Γ₀) (f : R[X]) {i₀ : ℕ} (hi₀ : i₀ ≤ expansionDeg q f)
    (hmin : ∀ i ≤ expansionDeg q f, i ≠ i₀ →
      v (expansionCoeff q f i₀) + i₀ • v q < v (expansionCoeff q f i) + i • v q) :
    weightedMin v q (v q) f = v f := by
  have hval : v f = v (expansionCoeff q f i₀) + i₀ • v q := by
    conv_lhs => rw [← sum_range_expansionDeg_succ hq hd f]
    have hsum := v.map_sum_eq_of_lt (s := Finset.range (expansionDeg q f + 1))
      (f := fun i ↦ expansionCoeff q f i * q ^ i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi₀)) fun i hi hne ↦ by
        rw [v.map_mul, v.map_pow, v.map_mul, v.map_pow]
        exact hmin i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    rw [hsum, v.map_mul, v.map_pow]
  refine le_antisymm (weightedMin_le_val hq hd v f) ?_
  rw [hval, le_weightedMin_iff]
  intro i hi
  by_cases h : i = i₀
  · subst h; exact le_rfl
  · exact (hmin i hi h).le

end WeightedMin

end PaperLib.Polynomial

/-! ### Truncation and $q$-adic Weight Valuations -/

namespace PaperLib.AddValuation

open _root_.AddValuation

section Truncation

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- The $q$-truncation of `v : AddValuation R[X] Γ₀` at `q : R[X]`, defined as
`PaperLib.Polynomial.weightedMin v q (v q) f`. -/
@[expose] noncomputable def truncation (v : AddValuation R[X] Γ₀) (q : R[X]) (f : R[X]) : Γ₀ :=
  Polynomial.weightedMin v q (v q) f

/-- Definitional unfolding of `PaperLib.AddValuation.truncation`. -/
theorem truncation_def (v : AddValuation R[X] Γ₀) (q : R[X]) (f : R[X]) :
    truncation v q f = Polynomial.weightedMin v q (v q) f := rfl

/-- Representation of `truncation v q f` as `inf'` of `v (expansionCoeff q f i * q ^ i)`. -/
theorem truncation_eq_inf_range_expansionDeg_succ (v : AddValuation R[X] Γ₀) (q : R[X])
    (f : R[X]) :
    truncation v q f =
      (Finset.range (Polynomial.expansionDeg q f + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ v (Polynomial.expansionCoeff q f i * q ^ i)) := by
  rw [truncation_def, Polynomial.weightedMin_eq_inf_range_expansionDeg_succ]
  refine Finset.inf'_congr Finset.nonempty_range_add_one rfl fun i _ ↦ ?_
  rw [v.map_mul, v.map_pow]

theorem truncation_le (v : AddValuation R[X] Γ₀) {q : R[X]} (hq : q.Monic)
    (hd : 0 < q.natDegree) (f : R[X]) : truncation v q f ≤ v f :=
  Polynomial.weightedMin_le_val hq hd v f

theorem truncation_of_degree_lt (v : AddValuation R[X] Γ₀) {q : R[X]} (hq : q.Monic)
    (hd : 0 < q.natDegree) {f : R[X]} (hf : f.degree < q.degree) : truncation v q f = v f :=
  Polynomial.weightedMin_of_degree_lt hq hd v (v q) hf

theorem truncation_self (v : AddValuation R[X] Γ₀) {q : R[X]} (hq : q.Monic)
    (hd : 0 < q.natDegree) : truncation v q q = v q :=
  Polynomial.weightedMin_self hq hd v (v q)

theorem truncation_congr {v w : AddValuation R[X] Γ₀} {q : R[X]} (hq : q.Monic)
    (hd : 0 < q.natDegree) (hvw : ∀ p : R[X], p.degree < q.degree → v p = w p)
    (hq_eq : v q = w q) (f : R[X]) : truncation v q f = truncation w q f := by
  rw [truncation_def, truncation_def, hq_eq]
  exact Polynomial.weightedMin_congr hq hd hvw (w q) f

end Truncation

section QAdicWeight

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- Predicate asserting that `PaperLib.Polynomial.weightedMin v q γ` defines a multiplicative
$q$-adic weight valuation on `R[X]`. -/
@[expose] def IsQAdicWeight (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀) : Prop :=
  q.Monic ∧ 0 < q.natDegree ∧
    ∀ f g : R[X], Polynomial.weightedMin v q γ (f * g) =
      Polynomial.weightedMin v q γ f + Polynomial.weightedMin v q γ g

/-- Definitional unfolding of `PaperLib.AddValuation.IsQAdicWeight`. -/
theorem isQAdicWeight_def (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀) :
    IsQAdicWeight v q γ = (q.Monic ∧ 0 < q.natDegree ∧
      ∀ f g : R[X], Polynomial.weightedMin v q γ (f * g) =
        Polynomial.weightedMin v q γ f + Polynomial.weightedMin v q γ g) := rfl

/-- Characterization of `PaperLib.AddValuation.IsQAdicWeight`. -/
theorem isQAdicWeight_iff (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀) :
    IsQAdicWeight v q γ ↔ q.Monic ∧ 0 < q.natDegree ∧
      ∀ f g : R[X], Polynomial.weightedMin v q γ (f * g) =
        Polynomial.weightedMin v q γ f + Polynomial.weightedMin v q γ g := Iff.rfl

/-- Construct the $q$-adic weight valuation `AddValuation R[X] Γ₀` associated to
`h : IsQAdicWeight v q γ`. -/
@[expose] noncomputable def ofQAdicWeight (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀)
    (h : IsQAdicWeight v q γ) : AddValuation R[X] Γ₀ :=
  AddValuation.of (Polynomial.weightedMin v q γ)
    (Polynomial.weightedMin_zero v q γ)
    (Polynomial.weightedMin_one h.1 h.2.1 v γ)
    (Polynomial.weightedMin_add_ge_min h.1 h.2.1 v γ)
    h.2.2

theorem ofQAdicWeight_apply (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀)
    (h : IsQAdicWeight v q γ) (f : R[X]) :
    ofQAdicWeight v q γ h f = Polynomial.weightedMin v q γ f := rfl

theorem ofQAdicWeight_of_degree_lt (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀)
    (h : IsQAdicWeight v q γ) {f : R[X]} (hf : f.degree < q.degree) :
    ofQAdicWeight v q γ h f = v f :=
  Polynomial.weightedMin_of_degree_lt h.1 h.2.1 v γ hf

@[simp]
theorem ofQAdicWeight_self (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀)
    (h : IsQAdicWeight v q γ) : ofQAdicWeight v q γ h q = γ :=
  Polynomial.weightedMin_self h.1 h.2.1 v γ

@[simp]
theorem ofQAdicWeight_C (v : AddValuation R[X] Γ₀) (q : R[X]) (γ : Γ₀)
    (h : IsQAdicWeight v q γ) (c : R) :
    ofQAdicWeight v q γ h (Polynomial.C c) = v (Polynomial.C c) :=
  Polynomial.weightedMin_C h.1 h.2.1 v γ c

/-- Support membership characterization for `ofQAdicWeight` when `γ = ⊤`. -/
theorem mem_supp_ofQAdicWeight_of_eq_top_iff (v : AddValuation R[X] Γ₀) (q : R[X]) {γ : Γ₀}
    (h : IsQAdicWeight v q γ) (hγ : γ = ⊤) (f : R[X]) :
    f ∈ (ofQAdicWeight v q γ h).supp ↔ f %ₘ q ∈ v.supp := by
  subst hγ
  rw [mem_supp_iff, ofQAdicWeight_apply, Polynomial.weightedMin_top, mem_supp_iff]

/-- When `γ = ⊤` and `v` has no nonzero support elements of degree `< q.degree`, the support
ideal of `ofQAdicWeight v q γ h` is `Ideal.span {q}`. -/
theorem ofQAdicWeight_supp_of_eq_top (v : AddValuation R[X] Γ₀) (q : R[X]) {γ : Γ₀}
    (h : IsQAdicWeight v q γ) (hγ : γ = ⊤)
    (hfin : ∀ p : R[X], p.degree < q.degree → v p = ⊤ → p = 0) :
    (ofQAdicWeight v q γ h).supp = Ideal.span {q} := by
  ext f
  rw [mem_supp_ofQAdicWeight_of_eq_top_iff v q h hγ, mem_supp_iff, Ideal.mem_span_singleton,
    ← Polynomial.modByMonic_eq_zero_iff_dvd h.1]
  have hdeg : (f %ₘ q).degree < q.degree := by
    simpa [Polynomial.expansionCoeff_zero] using
      Polynomial.degree_expansionCoeff_lt h.1 h.2.1 f 0
  exact ⟨fun htop ↦ hfin _ hdeg htop, fun h0 ↦ by rw [h0, v.map_zero]⟩

end QAdicWeight

end PaperLib.AddValuation

namespace PaperLib.Polynomial

/-- Multiplicativity of `PaperLib.Polynomial.weightedMin` on finite products whenever
`PaperLib.AddValuation.IsQAdicWeight v q γ`. -/
theorem weightedMin_prod {R Γ₀ ι : Type*} [CommRing R]
    [LinearOrderedAddCommMonoidWithTop Γ₀] {v : _root_.AddValuation R[X] Γ₀} {q : R[X]} {γ : Γ₀}
    (h : AddValuation.IsQAdicWeight v q γ) (s : Finset ι) (f : ι → R[X]) :
    weightedMin v q γ (∏ i ∈ s, f i) = ∑ i ∈ s, weightedMin v q γ (f i) :=
  (AddValuation.ofQAdicWeight v q γ h).map_prod s f

end PaperLib.Polynomial

namespace PaperLib.AddValuation

/-! ### Multiplicativity Criterion for $q$-adic Weight Valuations -/

section Criterion

variable {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma degree_divByMonic_mul_lt {q a b : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (ha : a.degree < q.degree) (hb : b.degree < q.degree) :
    (a * b /ₘ q).degree < q.degree := by
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hd
  by_cases h0 : a * b /ₘ q = 0
  · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hq0]
    exact WithBot.bot_lt_coe _
  · have ha_nd : a.natDegree < q.natDegree := by
      by_cases ha0 : a = 0
      · simp [ha0, hd]
      · exact Polynomial.natDegree_lt_natDegree ha0 ha
    have hb_nd : b.natDegree < q.natDegree := by
      by_cases hb0 : b = 0
      · simp [hb0, hd]
      · exact Polynomial.natDegree_lt_natDegree hb0 hb
    have hnd_mul : (a * b).natDegree ≤ a.natDegree + b.natDegree := Polynomial.natDegree_mul_le
    rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hq0, Nat.cast_lt,
      Polynomial.natDegree_divByMonic _ hq]
    omega

private lemma expansionCoeff_mul_decomp {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (f g : R[X]) (k : ℕ) :
    let m := Polynomial.expansionDeg q f + 1
    let n := Polynomial.expansionDeg q g + 1
    let s := Finset.range m ×ˢ Finset.range n
    Polynomial.expansionCoeff q (f * g) k =
      (∑ p ∈ s.filter (fun p ↦ p.1 + p.2 = k),
        Polynomial.expansionCoeff q f p.1 * Polynomial.expansionCoeff q g p.2 %ₘ q) +
      (∑ p ∈ s.filter (fun p ↦ p.1 + p.2 + 1 = k),
        Polynomial.expansionCoeff q f p.1 * Polynomial.expansionCoeff q g p.2 /ₘ q) := by
  intro m n s
  have hfg : f * g = ∑ p ∈ s,
      ((Polynomial.expansionCoeff q f p.1 * Polynomial.expansionCoeff q g p.2 %ₘ q) *
          q ^ (p.1 + p.2) +
        (Polynomial.expansionCoeff q f p.1 * Polynomial.expansionCoeff q g p.2 /ₘ q) *
          q ^ (p.1 + p.2 + 1)) := by
    conv_lhs =>
      rw [← Polynomial.sum_range_expansionDeg_succ hq hd f,
        ← Polynomial.sum_range_expansionDeg_succ hq hd g]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    set a := Polynomial.expansionCoeff q f p.1
    set b := Polynomial.expansionCoeff q g p.2
    have hdiv := Polynomial.modByMonic_add_div (a * b) q
    calc a * q ^ p.1 * (b * q ^ p.2)
        = (a * b) * q ^ (p.1 + p.2) := by rw [pow_add]; ring
      _ = (a * b %ₘ q + q * (a * b /ₘ q)) * q ^ (p.1 + p.2) := by rw [hdiv]
      _ = (a * b %ₘ q) * q ^ (p.1 + p.2) + (a * b /ₘ q) * q ^ (p.1 + p.2 + 1) := by
          rw [pow_succ]; ring
  rw [hfg, Polynomial.expansionCoeff_sum]
  have hterm : ∀ p ∈ s,
      Polynomial.expansionCoeff q
        ((Polynomial.expansionCoeff q f p.1 * Polynomial.expansionCoeff q g p.2 %ₘ q) *
            q ^ (p.1 + p.2) +
          (Polynomial.expansionCoeff q f p.1 * Polynomial.expansionCoeff q g p.2 /ₘ q) *
            q ^ (p.1 + p.2 + 1)) k =
      (if p.1 + p.2 = k then
        Polynomial.expansionCoeff q f p.1 * Polynomial.expansionCoeff q g p.2 %ₘ q else 0) +
      (if p.1 + p.2 + 1 = k then
        Polynomial.expansionCoeff q f p.1 * Polynomial.expansionCoeff q g p.2 /ₘ q else 0) := by
    intro p _
    have hda := Polynomial.degree_expansionCoeff_lt hq hd f p.1
    have hdb := Polynomial.degree_expansionCoeff_lt hq hd g p.2
    have hmod_deg :
        (Polynomial.expansionCoeff q f p.1 * Polynomial.expansionCoeff q g p.2 %ₘ q).degree <
          q.degree := by
      have : Nontrivial R := by
        by_contra h
        rw [not_nontrivial_iff_subsingleton] at h
        have hq0 : q = 0 := Subsingleton.elim q 0
        simp [hq0] at hd
      exact Polynomial.degree_modByMonic_lt _ hq
    have hdiv_deg := degree_divByMonic_mul_lt hq hd hda hdb
    rw [Polynomial.expansionCoeff_add,
      Polynomial.expansionCoeff_mul_pow hq, Polynomial.expansionCoeff_mul_pow hq]
    congr 1
    · by_cases hEq : p.1 + p.2 = k
      · subst hEq; simp [Polynomial.expansionCoeff_of_degree_lt hq hd hmod_deg]
      · simp only [hEq, ↓reduceIte]
        split_ifs with hle
        · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
            (Nat.sub_pos_of_lt (lt_of_le_of_ne hle hEq)).ne'
          rw [hr, Polynomial.expansionCoeff_succ_of_degree_lt hq hd hmod_deg r]
        · rfl
    · by_cases hEq : p.1 + p.2 + 1 = k
      · subst hEq; simp [Polynomial.expansionCoeff_of_degree_lt hq hd hdiv_deg]
      · simp only [hEq, ↓reduceIte]
        split_ifs with hle
        · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
            (Nat.sub_pos_of_lt (lt_of_le_of_ne hle hEq)).ne'
          rw [hr, Polynomial.expansionCoeff_succ_of_degree_lt hq hd hdiv_deg r]
        · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]

private lemma le_val_sum_add {ι : Type*} (v : AddValuation R[X] (WithTop Γ))
    {s : Finset ι} {t : ι → R[X]} {A c : WithTop Γ} (ht : ∀ i ∈ s, A ≤ v (t i) + c) :
    A ≤ v (∑ i ∈ s, t i) + c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s (fun i ↦ v (t i)) hs
    exact (ht i₀ hi₀).trans (add_le_add_left (v.map_le_sum fun j hj ↦ hmin j hj) c)

private lemma add_lt_add_of_lt_of_le_withTop {a b c d : WithTop Γ}
    (hab : a < b) (hcd : c ≤ d) (hc : c ≠ ⊤) : a + c < b + d := by
  lift c to Γ using hc
  have ha : a ≠ ⊤ := hab.ne_top
  lift a to Γ using ha
  cases d with
  | top => rw [add_top, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
  | coe d =>
    cases b with
    | top => rw [top_add, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
    | coe b =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_lt_add_of_lt_of_le (WithTop.coe_lt_coe.mp hab) (WithTop.coe_le_coe.mp hcd)

private lemma add_lt_add_of_le_of_lt_withTop {a b c d : WithTop Γ}
    (hab : a ≤ b) (hcd : c < d) (ha : a ≠ ⊤) : a + c < b + d := by
  rw [add_comm a c, add_comm b d]; exact add_lt_add_of_lt_of_le_withTop hcd hab ha

private lemma lt_of_add_lt_add_right_withTop {a b c : WithTop Γ} (hc : c ≠ ⊤)
    (h : a + c < b + c) : a < b := by
  lift c to Γ using hc
  cases a with
  | top => simp at h
  | coe a =>
    cases b with
    | top => exact WithTop.coe_lt_top _
    | coe b =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at h
      exact WithTop.coe_lt_coe.mpr (lt_of_add_lt_add_right h)

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
private lemma nsmul_ne_top_of_ne_top {γ : WithTop Γ} (hγ : γ ≠ ⊤) (k : ℕ) : k • γ ≠ ⊤ := by
  lift γ to Γ using hγ
  rw [← WithTop.coe_nsmul]
  exact WithTop.coe_ne_top

private lemma exists_min_weightedMin_idx (v : AddValuation R[X] (WithTop Γ))
    {q : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree) (γ : WithTop Γ) (f : R[X]) :
    ∃ i₀ ≤ Polynomial.expansionDeg q f,
      v (Polynomial.expansionCoeff q f i₀) + i₀ • γ = Polynomial.weightedMin v q γ f ∧
      ∀ i < i₀, Polynomial.weightedMin v q γ f < v (Polynomial.expansionCoeff q f i) + i • γ := by
  classical
  have hex : ∃ i, i ≤ Polynomial.expansionDeg q f ∧
      v (Polynomial.expansionCoeff q f i) + i • γ = Polynomial.weightedMin v q γ f := by
    obtain ⟨i, hi, heq⟩ := Polynomial.exists_weightedMin_eq v q γ f
    exact ⟨i, hi, heq.symm⟩
  let i₀ := Nat.find hex
  obtain ⟨hi₀_le, hi₀_eq⟩ := Nat.find_spec hex
  refine ⟨i₀, hi₀_le, hi₀_eq, fun i hilt ↦ ?_⟩
  have hle := Polynomial.weightedMin_le hq hd v γ f i
  have hne : v (Polynomial.expansionCoeff q f i) + i • γ ≠ Polynomial.weightedMin v q γ f :=
    fun heq ↦ Nat.find_min hex hilt ⟨le_trans hilt.le hi₀_le, heq⟩
  exact lt_of_le_of_ne hle (Ne.symm hne)

/-- **General multiplicativity criterion for $q$-adic weight valuations**:
for monic `q` of positive degree, if for all `a, b : R[X]` of degree `< q.degree`,
1. `v (a * b %ₘ q) = v a + v b`, and
2. `v a + v b ≤ v (a * b /ₘ q) + γ`,

then `IsQAdicWeight v q γ`. Holds for arbitrary `γ : WithTop Γ` (including `γ = ⊤`) and
non-Krull `v`. -/
theorem isQAdicWeight_of_mod_div {v : AddValuation R[X] (WithTop Γ)} {q : R[X]} {γ : WithTop Γ}
    (hq : q.Monic) (hd : 0 < q.natDegree)
    (hmod : ∀ a b : R[X], a.degree < q.degree → b.degree < q.degree →
      v (a * b %ₘ q) = v a + v b)
    (hdiv : ∀ a b : R[X], a.degree < q.degree → b.degree < q.degree →
      v a + v b ≤ v (a * b /ₘ q) + γ) :
    IsQAdicWeight v q γ := by
  classical
  refine ⟨hq, hd, fun f g ↦ ?_⟩
  set wf := Polynomial.weightedMin v q γ f
  set wg := Polynomial.weightedMin v q γ g
  set s := Finset.range (Polynomial.expansionDeg q f + 1) ×ˢ
    Finset.range (Polynomial.expansionDeg q g + 1)
  let a := Polynomial.expansionCoeff q f
  let b := Polynomial.expansionCoeff q g
  have hda : ∀ i, (a i).degree < q.degree := fun i ↦ Polynomial.degree_expansionCoeff_lt hq hd f i
  have hdb : ∀ j, (b j).degree < q.degree := fun j ↦ Polynomial.degree_expansionCoeff_lt hq hd g j
  have hge : wf + wg ≤ Polynomial.weightedMin v q γ (f * g) := by
    rw [Polynomial.le_weightedMin_iff_forall hq hd]
    intro k
    have hdecomp := expansionCoeff_mul_decomp hq hd f g k
    dsimp only at hdecomp
    rw [hdecomp]
    set x := ∑ p ∈ s.filter (fun p ↦ p.1 + p.2 = k), a p.1 * b p.2 %ₘ q
    set y := ∑ p ∈ s.filter (fun p ↦ p.1 + p.2 + 1 = k), a p.1 * b p.2 /ₘ q
    have hx : wf + wg ≤ v x + k • γ := by
      refine le_val_sum_add v fun p hp ↦ ?_
      have hk : p.1 + p.2 = k := (Finset.mem_filter.mp hp).2
      rw [hmod _ _ (hda p.1) (hdb p.2), ← hk, add_nsmul]
      calc wf + wg
          ≤ (v (a p.1) + p.1 • γ) + (v (b p.2) + p.2 • γ) :=
            add_le_add (Polynomial.weightedMin_le hq hd v γ f p.1)
              (Polynomial.weightedMin_le hq hd v γ g p.2)
        _ = v (a p.1) + v (b p.2) + (p.1 • γ + p.2 • γ) := by ac_rfl
    have hy : wf + wg ≤ v y + k • γ := by
      refine le_val_sum_add v fun p hp ↦ ?_
      have hk : p.1 + p.2 + 1 = k := (Finset.mem_filter.mp hp).2
      have hkγ : k • γ = γ + p.1 • γ + p.2 • γ := by
        rw [← hk, succ_nsmul, add_nsmul]; ac_rfl
      calc wf + wg
          ≤ (v (a p.1) + p.1 • γ) + (v (b p.2) + p.2 • γ) :=
            add_le_add (Polynomial.weightedMin_le hq hd v γ f p.1)
              (Polynomial.weightedMin_le hq hd v γ g p.2)
        _ = (v (a p.1) + v (b p.2)) + (p.1 • γ + p.2 • γ) := by ac_rfl
        _ ≤ (v (a p.1 * b p.2 /ₘ q) + γ) + (p.1 • γ + p.2 • γ) :=
            add_le_add_left (hdiv _ _ (hda p.1) (hdb p.2)) _
        _ = v (a p.1 * b p.2 /ₘ q) + k • γ := by rw [hkγ]; ac_rfl
    rcases v.map_add' x y with h | h
    · exact hx.trans (add_le_add_left h (k • γ))
    · exact hy.trans (add_le_add_left h (k • γ))
  apply le_antisymm _ hge
  by_cases hwf : wf = ⊤
  · rw [hwf, top_add]; exact le_top
  by_cases hwg : wg = ⊤
  · rw [hwg, add_top]; exact le_top
  obtain ⟨i₀, hi₀_le, hi₀_eq, hi₀_min⟩ := exists_min_weightedMin_idx v hq hd γ f
  obtain ⟨j₀, hj₀_le, hj₀_eq, hj₀_min⟩ := exists_min_weightedMin_idx v hq hd γ g
  by_cases hγ : γ = ⊤
  · subst hγ
    have hi₀_zero : i₀ = 0 := by
      by_contra hne
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hpos : (i₀ • (⊤ : WithTop Γ)) = ⊤ := by rw [hr, succ_nsmul, add_top]
      rw [hpos, add_top] at hi₀_eq
      exact hwf hi₀_eq.symm
    have hj₀_zero : j₀ = 0 := by
      by_contra hne
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hpos : (j₀ • (⊤ : WithTop Γ)) = ⊤ := by rw [hr, succ_nsmul, add_top]
      rw [hpos, add_top] at hj₀_eq
      exact hwg hj₀_eq.symm
    rw [hi₀_zero, zero_nsmul, add_zero] at hi₀_eq
    rw [hj₀_zero, zero_nsmul, add_zero] at hj₀_eq
    rw [Polynomial.weightedMin_top, Polynomial.mul_modByMonic]
    change v (a 0 * b 0 %ₘ q) ≤ wf + wg
    rw [hmod _ _ (hda 0) (hdb 0)]
    change v (Polynomial.expansionCoeff q f 0) + v (Polynomial.expansionCoeff q g 0) ≤ wf + wg
    rw [hi₀_eq, hj₀_eq]
  · set k := i₀ + j₀
    have hkγ_ne : k • γ ≠ ⊤ := nsmul_ne_top_of_ne_top hγ k
    have hdecomp := expansionCoeff_mul_decomp hq hd f g k
    dsimp only at hdecomp
    set s₁ := s.filter (fun p ↦ p.1 + p.2 = k)
    set s₂ := s.filter (fun p ↦ p.1 + p.2 + 1 = k)
    set x := ∑ p ∈ s₁, a p.1 * b p.2 %ₘ q
    set y := ∑ p ∈ s₂, a p.1 * b p.2 /ₘ q
    have hmem0 : (i₀, j₀) ∈ s₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi₀_le),
         Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀_le)⟩, rfl⟩
    have h0_eq : v (a i₀ * b j₀ %ₘ q) + k • γ = wf + wg := by
      rw [hmod _ _ (hda i₀) (hdb j₀)]
      change v (Polynomial.expansionCoeff q f i₀) + v (Polynomial.expansionCoeff q g j₀) +
          (i₀ + j₀) • γ = wf + wg
      rw [add_nsmul]
      calc v (Polynomial.expansionCoeff q f i₀) + v (Polynomial.expansionCoeff q g j₀) +
            (i₀ • γ + j₀ • γ)
          = (v (Polynomial.expansionCoeff q f i₀) + i₀ • γ) +
            (v (Polynomial.expansionCoeff q g j₀) + j₀ • γ) := by ac_rfl
        _ = wf + wg := by rw [hi₀_eq, hj₀_eq]
    have hpair_lt : ∀ i j, i < i₀ ∨ j < j₀ →
        wf + wg < (v (a i) + i • γ) + (v (b j) + j • γ) := by
      intro i j hij
      rcases hij with hi | hj
      · exact add_lt_add_of_lt_of_le_withTop (hi₀_min i hi)
          (Polynomial.weightedMin_le hq hd v γ g j) hwg
      · exact add_lt_add_of_le_of_lt_withTop
          (Polynomial.weightedMin_le hq hd v γ f i) (hj₀_min j hj) hwf
    have hvx : v x = v (a i₀ * b j₀ %ₘ q) := by
      refine v.map_sum_eq_of_lt hmem0 fun p hp hne ↦ ?_
      have hsum : p.1 + p.2 = i₀ + j₀ := (Finset.mem_filter.mp hp).2
      have hij : p.1 < i₀ ∨ p.2 < j₀ := by
        by_contra hnot; push Not at hnot; exact hne (Prod.ext (by omega) (by omega))
      refine lt_of_add_lt_add_right_withTop hkγ_ne ?_
      rw [h0_eq, hmod _ _ (hda p.1) (hdb p.2)]
      have hrew : v (a p.1) + v (b p.2) + k • γ =
          (v (a p.1) + p.1 • γ) + (v (b p.2) + p.2 • γ) := by
        have hk_eq : k = p.1 + p.2 := hsum.symm
        rw [hk_eq, add_nsmul]; ac_rfl
      rw [hrew]
      exact hpair_lt p.1 p.2 hij
    have hv0_ne : v (a i₀ * b j₀ %ₘ q) ≠ ⊤ := by
      intro htop
      rw [htop, top_add] at h0_eq
      exact (WithTop.add_ne_top.mpr ⟨hwf, hwg⟩) h0_eq.symm
    have hvy : v (a i₀ * b j₀ %ₘ q) < v y := by
      refine v.map_lt_sum hv0_ne fun p hp ↦ ?_
      have hsum : p.1 + p.2 + 1 = i₀ + j₀ := (Finset.mem_filter.mp hp).2
      have hij : p.1 < i₀ ∨ p.2 < j₀ := by by_contra hnot; push Not at hnot; omega
      refine lt_of_add_lt_add_right_withTop hkγ_ne ?_
      rw [h0_eq]
      have hkγ : k • γ = γ + p.1 • γ + p.2 • γ := by
        have hk_eq : k = p.1 + p.2 + 1 := hsum.symm
        rw [hk_eq, succ_nsmul, add_nsmul]; ac_rfl
      have hstep : (v (a p.1) + p.1 • γ) + (v (b p.2) + p.2 • γ) ≤
          v (a p.1 * b p.2 /ₘ q) + k • γ := by
        calc (v (a p.1) + p.1 • γ) + (v (b p.2) + p.2 • γ)
            = (v (a p.1) + v (b p.2)) + (p.1 • γ + p.2 • γ) := by ac_rfl
          _ ≤ (v (a p.1 * b p.2 /ₘ q) + γ) + (p.1 • γ + p.2 • γ) :=
              add_le_add_left (hdiv _ _ (hda p.1) (hdb p.2)) _
          _ = v (a p.1 * b p.2 /ₘ q) + k • γ := by rw [hkγ]; ac_rfl
      exact lt_of_lt_of_le (hpair_lt p.1 p.2 hij) hstep
    have hxy : v (x + y) = v (a i₀ * b j₀ %ₘ q) := by
      have hlt : v x < v y := by rwa [hvx]
      rw [v.map_add_eq_of_lt_left hlt, hvx]
    calc Polynomial.weightedMin v q γ (f * g)
        ≤ v (Polynomial.expansionCoeff q (f * g) k) + k • γ :=
          Polynomial.weightedMin_le hq hd v γ (f * g) k
      _ = v (x + y) + k • γ := by rw [hdecomp]
      _ = v (a i₀ * b j₀ %ₘ q) + k • γ := by rw [hxy]
      _ = wf + wg := h0_eq

private lemma degree_le_zero_of_lt_one {p : R[X]} (hp : p.degree < 1) : p.degree ≤ 0 := by
  cases h : p.degree with
  | bot => exact bot_le
  | coe n =>
    rw [h] at hp
    have hn : n < 1 := WithBot.coe_lt_coe.mp hp
    have : n = 0 := Nat.lt_one_iff.mp hn
    subst this
    exact le_rfl

/-- For any nontrivial commutative ring `R`, `b : R`, `v : AddValuation R[X] (WithTop Γ)`, and
`γ : WithTop Γ`, `X - C b` satisfies `IsQAdicWeight v (X - C b) γ`. -/
theorem isQAdicWeight_X_sub_C [Nontrivial R] (v : AddValuation R[X] (WithTop Γ))
    (b : R) (γ : WithTop Γ) :
    IsQAdicWeight v (Polynomial.X - Polynomial.C b) γ := by
  have hqm : (Polynomial.X - Polynomial.C b : R[X]).Monic := Polynomial.monic_X_sub_C b
  have hqd : 0 < (Polynomial.X - Polynomial.C b : R[X]).natDegree := by simp
  have hdeg_mul : ∀ a c : R[X],
      a.degree < (Polynomial.X - Polynomial.C b).degree →
      c.degree < (Polynomial.X - Polynomial.C b).degree →
      (a * c).degree < (Polynomial.X - Polynomial.C b).degree := by
    intro a c ha hc
    rw [Polynomial.degree_X_sub_C] at ha hc ⊢
    calc (a * c).degree ≤ a.degree + c.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 0 := add_le_add (degree_le_zero_of_lt_one ha) (degree_le_zero_of_lt_one hc)
      _ < 1 := by simp
  refine isQAdicWeight_of_mod_div hqm hqd (fun a c ha hc ↦ ?_) (fun a c ha hc ↦ ?_)
  · rw [(Polynomial.modByMonic_eq_self_iff hqm).mpr (hdeg_mul a c ha hc), v.map_mul]
  · rw [(Polynomial.divByMonic_eq_zero_iff hqm).mpr (hdeg_mul a c ha hc), v.map_zero, top_add]
    exact le_top

/-- Any `v : AddValuation R[X] (WithTop Γ)` over a nontrivial commutative ring gives an `X`-adic
weight valuation for every `γ : WithTop Γ`. -/
theorem isQAdicWeight_X [Nontrivial R] (v : AddValuation R[X] (WithTop Γ)) (γ : WithTop Γ) :
    IsQAdicWeight v Polynomial.X γ := by
  simpa using isQAdicWeight_X_sub_C v 0 γ

/-- Extending `v₀ : AddValuation K (WithTop Γ)` along `evalRingHom b` yields an `(X - C b)`-adic
weight for any `γ : WithTop Γ`. -/
theorem isQAdicWeight_X_sub_C_of_field {K : Type*} [Field K]
    (v₀ : AddValuation K (WithTop Γ)) (b : K) (γ : WithTop Γ) :
    IsQAdicWeight (v₀.comap (Polynomial.evalRingHom b)) (Polynomial.X - Polynomial.C b) γ :=
  isQAdicWeight_X_sub_C (v₀.comap (Polynomial.evalRingHom b)) b γ

/-- The linear `(X - C b)`-adic extension of `v₀ : AddValuation R (WithTop Γ)` to `R[X]`,
assigning weight `γ : WithTop Γ` to `X - C b`. -/
@[expose] noncomputable def linearExtension [Nontrivial R] (v₀ : AddValuation R (WithTop Γ))
    (b : R) (γ : WithTop Γ) : AddValuation R[X] (WithTop Γ) :=
  ofQAdicWeight (v₀.comap (Polynomial.evalRingHom b)) (Polynomial.X - Polynomial.C b) γ
    (isQAdicWeight_X_sub_C (v₀.comap (Polynomial.evalRingHom b)) b γ)

theorem linearExtension_apply [Nontrivial R] (v₀ : AddValuation R (WithTop Γ))
    (b : R) (γ : WithTop Γ) (f : R[X]) :
    linearExtension v₀ b γ f =
      Polynomial.weightedMin (v₀.comap (Polynomial.evalRingHom b))
        (Polynomial.X - Polynomial.C b) γ f := rfl

private lemma comap_apply_eq {S : Type*} [Ring S] (φ : S →+* R)
    (v : AddValuation R (WithTop Γ)) (s : S) :
    v.comap φ s = v (φ s) := rfl

@[simp]
theorem linearExtension_C [Nontrivial R] (v₀ : AddValuation R (WithTop Γ))
    (b : R) (γ : WithTop Γ) (c : R) :
    linearExtension v₀ b γ (Polynomial.C c) = v₀ c := by
  rw [linearExtension, ofQAdicWeight_C, comap_apply_eq]
  simp

@[simp]
theorem linearExtension_self [Nontrivial R] (v₀ : AddValuation R (WithTop Γ))
    (b : R) (γ : WithTop Γ) :
    linearExtension v₀ b γ (Polynomial.X - Polynomial.C b) = γ :=
  ofQAdicWeight_self _ _ _ _

/-- Explicit Taylor-coefficient formula for `linearExtension v₀ b γ f`. -/
theorem linearExtension_eq_inf_coeff [Nontrivial R] (v₀ : AddValuation R (WithTop Γ))
    (b : R) (γ : WithTop Γ) (f : R[X]) :
    linearExtension v₀ b γ f =
      (Finset.range (f.natDegree + 1)).inf
        (fun i ↦ v₀ ((f.comp (Polynomial.X + Polynomial.C b)).coeff i) + i • γ) := by
  rw [linearExtension_apply, Polynomial.weightedMin_def]
  have hdeg : Polynomial.expansionDeg (Polynomial.X - Polynomial.C b) f = f.natDegree := by
    simp [Polynomial.expansionDeg_def]
  rw [hdeg]
  refine Finset.inf_congr rfl fun i _ ↦ ?_
  rw [Polynomial.expansionCoeff_X_sub_C, comap_apply_eq]
  simp

/-- Over a field `K`, the support ideal of `linearExtension v₀ b ⊤` is `Ideal.span {X - C b}`. -/
theorem linearExtension_supp_of_eq_top {K : Type*} [Field K]
    (v₀ : AddValuation K (WithTop Γ)) (b : K) :
    (linearExtension v₀ b ⊤).supp = Ideal.span {Polynomial.X - Polynomial.C b} := by
  refine ofQAdicWeight_supp_of_eq_top _ _ _ rfl fun p hp htop ↦ ?_
  rw [Polynomial.degree_X_sub_C] at hp
  have hp0 : p.degree ≤ 0 := degree_le_zero_of_lt_one hp
  rw [Polynomial.eq_C_of_degree_le_zero hp0] at htop
  rw [comap_apply_eq, Polynomial.coe_evalRingHom, Polynomial.eval_C] at htop
  conv_lhs => rw [Polynomial.eq_C_of_degree_le_zero hp0]
  rw [v₀.top_iff.mp htop, Polynomial.C_0]

end Criterion

/-! ### Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def trivialAddValRat : AddValuation ℚ (WithTop ℤ) :=
  AddValuation.of (fun x : ℚ ↦ if x = 0 then (⊤ : WithTop ℤ) else 0)
    (by simp) (by simp)
    (fun x y ↦ by
      by_cases hx : x = 0
      · by_cases hy : y = 0 <;> simp [hx, hy]
      · by_cases hxy : x + y = 0 <;> simp [hx, hxy])
    (fun x y ↦ by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy])

private noncomputable def trivialAddValRatPoly : AddValuation ℚ[X] (WithTop ℤ) :=
  AddValuation.of (fun f : ℚ[X] ↦ if f = 0 then (⊤ : WithTop ℤ) else 0)
    (by simp) (by simp)
    (fun f g ↦ by
      by_cases hf : f = 0
      · by_cases hg : g = 0 <;> simp [hf, hg]
      · by_cases hfg : f + g = 0 <;> simp [hf, hfg])
    (fun f g ↦ by by_cases hf : f = 0 <;> by_cases hg : g = 0 <;> simp [hf, hg])

/-- Concrete `(X - 1)`-adic expansion of `X ^ 2 + 1` over `ℚ[X]`. -/
theorem expansionCoeff_X_sub_one_sq_add_one_rat :
    Polynomial.expansionCoeff (Polynomial.X - 1 : ℚ[X]) (Polynomial.X ^ 2 + 1) 0 = 2 ∧
    Polynomial.expansionCoeff (Polynomial.X - 1 : ℚ[X]) (Polynomial.X ^ 2 + 1) 1 = 2 ∧
    Polynomial.expansionCoeff (Polynomial.X - 1 : ℚ[X]) (Polynomial.X ^ 2 + 1) 2 = 1 ∧
    ∀ i ≥ 3, Polynomial.expansionCoeff (Polynomial.X - 1 : ℚ[X]) (Polynomial.X ^ 2 + 1) i = 0 := by
  have hqm : (Polynomial.X - 1 : ℚ[X]).Monic := by
    simpa [map_one] using Polynomial.monic_X_sub_C (1 : ℚ)
  have hqd : 0 < (Polynomial.X - 1 : ℚ[X]).natDegree := by
    have : (Polynomial.X - 1 : ℚ[X]) = Polynomial.X - Polynomial.C (1 : ℚ) := by simp
    rw [this, Polynomial.natDegree_X_sub_C]
    exact zero_lt_one
  let a : ℕ → ℚ[X]
    | 0 => 2
    | 1 => 2
    | 2 => 1
    | _ + 3 => 0
  have hdeg : ∀ i < 3, (a i).degree < (Polynomial.X - 1 : ℚ[X]).degree := by
    intro i hi
    have hqdeg : (Polynomial.X - 1 : ℚ[X]).degree = 1 := by
      simpa [map_one] using Polynomial.degree_X_sub_C (1 : ℚ)
    rw [hqdeg]
    match i, hi with
    | 0, _ => exact (Polynomial.degree_C_le (a := (2 : ℚ))).trans_lt zero_lt_one
    | 1, _ => exact (Polynomial.degree_C_le (a := (2 : ℚ))).trans_lt zero_lt_one
    | 2, _ => exact (Polynomial.degree_one (R := ℚ)).symm ▸ zero_lt_one
  have hsum : (Polynomial.X ^ 2 + 1 : ℚ[X]) =
      ∑ i ∈ Finset.range 3, a i * (Polynomial.X - 1 : ℚ[X]) ^ i := by
    simp [Finset.sum_range_succ, a]
    ring
  have huniq := Polynomial.expansionCoeff_eq_of_sum_eq hqm hqd hdeg hsum
  exact ⟨huniq.1 0 (by omega), huniq.1 1 (by omega), huniq.1 2 (by omega), huniq.2⟩

/-- Non-vacuity witness showing both positive and negative instances of
`PaperLib.AddValuation.IsQAdicWeight` over `ℚ[X]`. -/
theorem exists_qAdicWeight_and_not_qAdicWeight_rat :
    (∃ (v : AddValuation ℚ[X] (WithTop ℤ)),
        IsQAdicWeight v Polynomial.X (1 : WithTop ℤ) ∧
        IsQAdicWeight v (Polynomial.X - 1) (0 : WithTop ℤ)) ∧
    (∃ (v : AddValuation ℚ[X] (WithTop ℤ)),
        ¬ IsQAdicWeight v (Polynomial.X ^ 2) (⊤ : WithTop ℤ)) := by
  refine ⟨⟨linearExtension trivialAddValRat 0 0, ?_, ?_⟩, ⟨trivialAddValRatPoly, ?_⟩⟩
  · exact isQAdicWeight_X _ (1 : WithTop ℤ)
  · simpa [map_one] using isQAdicWeight_X_sub_C (linearExtension trivialAddValRat 0 0) (1 : ℚ) 0
  · intro h
    have hmul := h.2.2 Polynomial.X Polynomial.X
    have hX_deg : (Polynomial.X : ℚ[X]).degree < (Polynomial.X ^ 2 : ℚ[X]).degree := by simp
    have hX_val : Polynomial.weightedMin trivialAddValRatPoly (Polynomial.X ^ 2) ⊤ Polynomial.X =
        0 := by
      rw [Polynomial.weightedMin_of_degree_lt h.1 h.2.1 _ _ hX_deg]
      change (if (Polynomial.X : ℚ[X]) = 0 then (⊤ : WithTop ℤ) else 0) = 0
      simp
    have hX2_val : Polynomial.weightedMin trivialAddValRatPoly (Polynomial.X ^ 2) ⊤
        (Polynomial.X * Polynomial.X) = ⊤ := by
      have hsq : (Polynomial.X * Polynomial.X : ℚ[X]) = Polynomial.X ^ 2 := by ring
      rw [hsq, Polynomial.weightedMin_self h.1 h.2.1]
    rw [hX_val, hX2_val, add_zero] at hmul
    exact WithTop.top_ne_coe hmul

end Witnesses

end PaperLib.AddValuation
