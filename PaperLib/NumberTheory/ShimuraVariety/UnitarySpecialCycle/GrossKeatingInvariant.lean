/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gross–Keating Invariants and Unramified Unitary Local Representation-Density Polynomials

Develops the textbook theory of Gross–Keating valuation invariants, optimal valuation sequences,
and exact unramified unitary local Hermitian representation-density polynomials in ranks `1`, `2`,
and `3`, following Benedict H. Gross and Kevin Keating (*On the intersection of modular
correspondences*, *Invent. Math.* **112**, 1993, 225–245), Stephen S. Kudla and Michael Rapoport
(*Special cycles on unitary Shimura varieties I. Unramified local theory*, *Invent. Math.* **184**,
2011, 629–682), Yoshiyuki Kitaoka (*Arithmetic of Quadratic Forms*, Cambridge Univ. Press, 1993),
and Chao Li and Wei Zhang (*Kudla–Rapoport cycles and derivatives of local densities*, *J. Amer.
Math. Soc.* **35**, 2022, 705–797), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Valuation Tuples, Optimal Sequences, and Gross–Keating Invariants**: Defines non-negative
   fundamental valuation tuples `ValTuple n := Fin n → ℕ`, sortedness `IsSortedTuple`, determinant
   valuation sum `tupleValSum`, Hermitian lattice parity `tupleParity`, Bruhat–Tits odd-invariant
   type `oddInvCount`, scaling shifts `valShift`, and strict lexicographic order `LexLt` (proved
   irreflexive, asymmetric, transitive, and trichotomous). Defines Gross–Keating optimal valuation
   sequences `IsOptimalValSeq` over unimodular congruence orbits, proves uniqueness, finite-orbit
   existence, and shift equivariance, and establishes binary (`binaryScaleVal`, `binaryGK`) and
   ternary (`ternarySort`) Gross–Keating invariants together with the type-parity equivalence
   `oddInvCount_odd_iff`.
2. **Unramified Unitary Representation-Density Polynomials (`n = 1, 2, 3`)**: Constructs the exact
   normalized local Hermitian representation-density polynomials `hermDensityPoly1`,
   `hermDensityPoly2`, and `hermDensityPoly3` over `ℤ[X]`, matching the Cho–Yamauchi /
   Kudla–Rapoport / Li–Zhang Bruhat–Tits overlattice counts. Proves exact boundary reductions
   (`hermDensityPoly2_zero_left`, `hermDensityPoly3_zero_left`, `hermDensityPoly3_zero_zero`), the
   rank-1 overlattice recursion (`hermDensityPoly1_add_two`), the rank-2 shift recurrence
   (`hermDensityPoly2_succ_succ`), the rank-3 type-3 Deligne–Lusztig Fermat factorization
   (`hermDensityPoly3_one_one_one`), exact palindromic functional equations
   `x^(∑ a_i) * P(x⁻¹) = (-1)^(∑ a_i) * P(x)` in all three ranks, the exact unramified parity
   dichotomy at `X = 1` (even parity nonvanishing vs. odd parity central vanishing), and exact
   closed formulas for the central polynomial derivative `-eval 1 (Polynomial.derivative P)` in
   all odd-parity cases.
3. **Analytic `s`-Variable Local Representation-Density Functions**: Defines the `p`-adic analytic
   local density `localDensityFn P q s := eval (q^(-s)) (P.map Int.cast)`, proves exact `s = 0`
   differentiability (`hasDerivAt_localDensityFn_zero`), identifies the central analytic derivative
   `deriv (localDensityFn P q) 0 = log q * (-eval 1 (Polynomial.derivative P))`, and lifts the
   algebraic palindromic reciprocity to the analytic functional equation `s ↦ -s`.

## Main definitions

* `ValTuple`, `IsSortedTuple`, `tupleValSum`, `tupleParity`, `valShift`, `oddInvCount`, `LexLt`,
  `IsOptimalValSeq`: abstract valuation tuples, Bruhat–Tits type, and optimal Gross–Keating
  valuation sequences.
* `valTuple2`, `valTuple3`, `binaryScaleVal`, `binaryGK`, `ternarySort`: concrete rank-2 and
  rank-3 valuation tuples and Gross–Keating invariants.
* `hermDensityPoly1`, `hermDensityPoly2`, `hermDensityPoly3Bound`, `hermDensityPoly3`: exact
  normalized unramified unitary local representation-density polynomials in ranks `1`, `2`, `3`.
* `localDensityFn`: analytic `s`-variable local representation-density function `s ↦ P(q^(-s))`.

## Main results

* `oddInvCount_odd_iff`, `lexLt_trichotomy`, `IsOptimalValSeq.unique`,
  `exists_isOptimalValSeq_of_finset`, `IsOptimalValSeq.shift`, `binaryGK_sorted`,
  `binaryGK_sum`, `binaryScaleVal_shear_le`, `ternarySort_sorted`, `ternarySort_sum`.
* `hermDensityPoly1_functional_eq`, `eval_one_hermDensityPoly1_even`,
  `eval_one_hermDensityPoly1_odd`, `neg_eval_one_deriv_hermDensityPoly1_odd`.
* `hermDensityPoly2_functional_eq`, `eval_one_hermDensityPoly2_even`,
  `eval_one_hermDensityPoly2_odd`, `neg_eval_one_deriv_hermDensityPoly2_odd`.
* `hermDensityPoly3_one_one_one`, `hermDensityPoly3_functional_eq`,
  `eval_one_hermDensityPoly3_even`, `eval_one_hermDensityPoly3_odd`,
  `neg_eval_one_deriv_hermDensityPoly3_odd`.
* `hasDerivAt_localDensityFn_zero`, `deriv_localDensityFn_zero`,
  `localDensityFn_functional_eq`.

## References

* B. H. Gross and K. Keating, *On the intersection of modular correspondences*, Invent. Math.
  **112** (1993), 225–245, doi:10.1007/bf01232433.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682, doi:10.1007/s00222-010-0298-z.
* Y. Kitaoka, *Arithmetic of Quadratic Forms*, Cambridge Tracts in Mathematics **106**, Cambridge
  University Press (1993), doi:10.1017/cbo9780511666155.
* C. Li and W. Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer. Math.
  Soc. **35** (2022), no. 3, 705–797.
-/

public noncomputable section

open Finset Polynomial
open scoped BigOperators Real

namespace PaperLib.GrossKeatingInvariant

/-! ### Section 1: Valuation Tuples, Optimal Sequences, and Gross–Keating Invariants -/

section ValuationTuples

/-- A non-negative valuation tuple `(a_0, …, a_{n-1})` recording the fundamental invariants of a
rank-`n` integral `p`-adic Hermitian or quadratic lattice. -/
abbrev ValTuple (n : ℕ) := Fin n → ℕ

/-- A valuation tuple is sorted (non-decreasing) when `a_0 ≤ a_1 ≤ … ≤ a_{n-1}`. -/
@[expose]
def IsSortedTuple {n : ℕ} (a : ValTuple n) : Prop :=
  Monotone a

/-- Total determinant valuation `∑_{i} a_i` of a valuation tuple `a`. -/
@[expose]
def tupleValSum {n : ℕ} (a : ValTuple n) : ℕ :=
  ∑ i : Fin n, a i

/-- Hermitian lattice parity sign `(-1)^(∑_i a_i) ∈ {-1, 1}` determining the local Hasse–Weil
dichotomy (coherent / even parity vs. incoherent / odd parity). -/
@[expose]
def tupleParity {n : ℕ} (a : ValTuple n) : ℤ :=
  (-1 : ℤ) ^ tupleValSum a

/-- Uniform valuation shift `a_i ↦ a_i + k`, corresponding to scaling a lattice `L ↦ ϖ^m L`
when `k = 2 * m`. -/
@[expose]
def valShift {n : ℕ} (k : ℕ) (a : ValTuple n) : ValTuple n :=
  fun i ↦ a i + k

/-- Bruhat–Tits vertex type `t(a) = #{i : a_i odd}`, counting the number of odd fundamental
invariants of a Hermitian lattice. -/
@[expose]
def oddInvCount {n : ℕ} (a : ValTuple n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ Odd (a i)).card

@[simp]
theorem valShift_apply {n : ℕ} (k : ℕ) (a : ValTuple n) (i : Fin n) :
    valShift k a i = a i + k :=
  rfl

@[simp]
theorem valShift_zero {n : ℕ} (a : ValTuple n) : valShift 0 a = a := by
  ext i
  simp [valShift]

@[simp]
theorem valShift_add {n : ℕ} (k₁ k₂ : ℕ) (a : ValTuple n) :
    valShift k₂ (valShift k₁ a) = valShift (k₁ + k₂) a := by
  ext i
  simp [valShift, Nat.add_assoc]

@[simp]
theorem tupleValSum_zero_rank (a : ValTuple 0) : tupleValSum a = 0 := by
  simp [tupleValSum]

@[simp]
theorem tupleValSum_valShift {n : ℕ} (k : ℕ) (a : ValTuple n) :
    tupleValSum (valShift k a) = tupleValSum a + n * k := by
  simp [tupleValSum, valShift, Finset.sum_add_distrib]

theorem isSortedTuple_valShift_iff {n : ℕ} (k : ℕ) (a : ValTuple n) :
    IsSortedTuple (valShift k a) ↔ IsSortedTuple a := by
  constructor
  · intro h i j hij
    have := h hij
    simp only [valShift] at this
    omega
  · intro h i j hij
    exact Nat.add_le_add_right (h hij) k

theorem tupleParity_even {n : ℕ} {a : ValTuple n} (h : Even (tupleValSum a)) :
    tupleParity a = 1 := by
  rcases h with ⟨m, hm⟩
  rw [tupleParity, hm, ← two_mul, pow_mul]
  norm_num

theorem tupleParity_odd {n : ℕ} {a : ValTuple n} (h : Odd (tupleValSum a)) :
    tupleParity a = -1 := by
  rcases h with ⟨m, hm⟩
  rw [tupleParity, hm, pow_add, pow_mul]
  norm_num

@[simp]
theorem tupleParity_mul_self {n : ℕ} (a : ValTuple n) :
    tupleParity a * tupleParity a = 1 := by
  rw [tupleParity, ← pow_add, ← two_mul, pow_mul]
  norm_num

@[simp]
theorem tupleParity_valShift_two_mul {n : ℕ} (k : ℕ) (a : ValTuple n) :
    tupleParity (valShift (2 * k) a) = tupleParity a := by
  rw [tupleParity, tupleValSum_valShift, pow_add]
  have hev : (-1 : ℤ) ^ (n * (2 * k)) = 1 := by
    have hmul : n * (2 * k) = 2 * (n * k) := by ring
    rw [hmul, pow_mul]
    norm_num
  rw [hev, mul_one, tupleParity]

/-- **Bruhat–Tits Type-Parity Equivalence**: the determinant valuation sum `∑_i a_i` is odd if and
only if the number of odd fundamental invariants `oddInvCount a` is odd. -/
theorem oddInvCount_odd_iff {n : ℕ} (a : ValTuple n) :
    Odd (oddInvCount a) ↔ Odd (tupleValSum a) := by
  have hmod : tupleValSum a % 2 = oddInvCount a % 2 := by
    have hsum :
        (∑ i : Fin n, a i) % 2 = (∑ i : Fin n, a i % 2) % 2 := by
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Nat.add_mod, ih, ← Nat.add_mod, Nat.mod_add_mod]
    have hcard :
        ∑ i : Fin n, a i % 2 = oddInvCount a := by
      rw [oddInvCount, Finset.card_eq_sum_ones]
      refine (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ Odd (a i))
        (fun i ↦ a i % 2)).symm.trans ?_
      have h1 :
          ∑ i ∈ Finset.univ.filter (fun i ↦ Odd (a i)), a i % 2 =
            ∑ i ∈ Finset.univ.filter (fun i ↦ Odd (a i)), 1 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact Nat.odd_iff.mp (Finset.mem_filter.mp hi).2
      have h2 :
          ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ Odd (a i)), a i % 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : a i % 2 ≠ 1 := by
          intro h1
          exact (Finset.mem_filter.mp hi).2 (Nat.odd_iff.mpr h1)
        omega
      rw [h1, h2, add_zero]
    rw [tupleValSum, hsum, hcard]
  rw [Nat.odd_iff, Nat.odd_iff, hmod]

theorem oddInvCount_even_iff {n : ℕ} (a : ValTuple n) :
    Even (oddInvCount a) ↔ Even (tupleValSum a) := by
  rw [← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, oddInvCount_odd_iff]

/-- Strict lexicographic order on valuation tuples `ValTuple n`: `a` precedes `b` iff at the first
coordinate where `a` and `b` differ, `a i < b i`. -/
@[expose]
def LexLt {n : ℕ} (a b : ValTuple n) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → a j = b j) ∧ a i < b i

theorem LexLt.irrefl {n : ℕ} (a : ValTuple n) : ¬ LexLt a a := by
  rintro ⟨i, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

theorem LexLt.asymm {n : ℕ} {a b : ValTuple n} (h : LexLt a b) : ¬ LexLt b a := by
  rintro ⟨j, hj_eq, hj_lt⟩
  rcases h with ⟨i, hi_eq, hi_lt⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := hj_eq i hij
    omega
  · omega
  · have := hi_eq j hji
    omega

theorem LexLt.trans {n : ℕ} {a b c : ValTuple n} (hab : LexLt a b) (hbc : LexLt b c) :
    LexLt a c := by
  rcases hab with ⟨i, hi_eq, hi_lt⟩
  rcases hbc with ⟨j, hj_eq, hj_lt⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun k hk ↦ (hi_eq k hk).trans (hj_eq k (lt_trans hk hij)), ?_⟩
    rw [← hj_eq i hij]
    exact hi_lt
  · exact ⟨i, fun k hk ↦ (hi_eq k hk).trans (hj_eq k hk), lt_trans hi_lt hj_lt⟩
  · refine ⟨j, fun k hk ↦ (hi_eq k (lt_trans hk hji)).trans (hj_eq k hk), ?_⟩
    rw [hi_eq j hji]
    exact hj_lt

/-- Trichotomy of strict lexicographic order on `ValTuple n`. -/
theorem lexLt_trichotomy {n : ℕ} (a b : ValTuple n) :
    a = b ∨ LexLt a b ∨ LexLt b a := by
  by_cases heq : a = b
  · exact Or.inl heq
  · right
    have hne : ∃ i : Fin n, a i ≠ b i := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ a i ≠ b i
    have hS : S.Nonempty := by
      rcases hne with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S.min' hS
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
    have hi₀_ne : a i₀ ≠ b i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hprev : ∀ j : Fin n, j < i₀ → a j = b j := by
      intro j hj
      by_contra hjne
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
      exact not_le_of_gt hj (Finset.min'_le S j hjS)
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
    · exact Or.inl ⟨i₀, hprev, hlt⟩
    · exact Or.inr ⟨i₀, fun j hj ↦ (hprev j hj).symm, hgt⟩

theorem lexLt_valShift_iff {n : ℕ} (k : ℕ) {a b : ValTuple n} :
    LexLt (valShift k a) (valShift k b) ↔ LexLt a b := by
  constructor
  · rintro ⟨i, heq, hlt⟩
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · have := heq j hj
      simp only [valShift] at this
      omega
    · simp only [valShift] at hlt
      omega
  · rintro ⟨i, heq, hlt⟩
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · simp only [valShift, heq j hj]
    · simp only [valShift]
      omega

/-- **Gross–Keating Optimal Valuation Sequence**: a sorted valuation tuple `a ∈ S` that is
lexicographically maximal among all sorted tuples in `S` (representing diagonal valuations attained
on a unimodular congruence orbit). -/
@[expose]
def IsOptimalValSeq {n : ℕ} (S : Set (ValTuple n)) (a : ValTuple n) : Prop :=
  a ∈ S ∧ IsSortedTuple a ∧ ∀ b ∈ S, IsSortedTuple b → b = a ∨ LexLt b a

/-- Uniqueness of the Gross–Keating optimal valuation sequence on any orbit `S`. -/
theorem IsOptimalValSeq.unique {n : ℕ} {S : Set (ValTuple n)} {a b : ValTuple n}
    (ha : IsOptimalValSeq S a) (hb : IsOptimalValSeq S b) : a = b := by
  rcases ha.2.2 b hb.1 hb.2.1 with hba | hlt_ba
  · exact hba.symm
  · rcases hb.2.2 a ha.1 ha.2.1 with hab | hlt_ab
    · exact hab
    · exact (hlt_ba.asymm hlt_ab).elim

/-- Existence of a unique Gross–Keating optimal valuation sequence for every nonempty finite set of
sorted valuation tuples. -/
theorem exists_isOptimalValSeq_of_finset {n : ℕ} (F : Finset (ValTuple n))
    (hne : F.Nonempty) (hsort : ∀ b ∈ F, IsSortedTuple b) :
    ∃ a : ValTuple n, IsOptimalValSeq (F : Set (ValTuple n)) a := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert x s hxs ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha_mem, ha_sort, ha_max⟩ :=
        ih hs (fun b hb ↦ hsort b (Finset.mem_insert_of_mem hb))
      have hx_sort : IsSortedTuple x := hsort x (Finset.mem_insert_self x s)
      rcases lexLt_trichotomy x a with rfl | hxa | hax
      · refine ⟨x, Finset.mem_insert_self x s, hx_sort, fun b hb hsb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inl rfl
        · exact ha_max b hbs hsb
      · refine ⟨a, Finset.mem_insert_of_mem ha_mem, ha_sort, fun b hb hsb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inr hxa
        · exact ha_max b hbs hsb
      · refine ⟨x, Finset.mem_insert_self x s, hx_sort, fun b hb hsb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inl rfl
        · rcases ha_max b hbs hsb with rfl | hba
          · exact Or.inr hax
          · exact Or.inr (hba.trans hax)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨x, Finset.mem_singleton_self x, hsort x (Finset.mem_singleton_self x), ?_⟩
      intro b hb _
      exact Or.inl (Finset.mem_singleton.mp hb)

/-- Uniform scaling shift equivariance of Gross–Keating optimal valuation sequences. -/
theorem IsOptimalValSeq.shift {n : ℕ} {S : Set (ValTuple n)} {a : ValTuple n}
    (h : IsOptimalValSeq S a) (k : ℕ) :
    IsOptimalValSeq (valShift k '' S) (valShift k a) := by
  refine ⟨⟨a, h.1, rfl⟩, (isSortedTuple_valShift_iff k a).mpr h.2.1, ?_⟩
  rintro _ ⟨b, hbS, rfl⟩ hbs
  have hb_sort : IsSortedTuple b := (isSortedTuple_valShift_iff k b).mp hbs
  rcases h.2.2 b hbS hb_sort with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr ((lexLt_valShift_iff k).mpr hlt)

/-- Concrete rank-2 valuation tuple `![a₁, a₂]`. -/
@[expose]
def valTuple2 (a₁ a₂ : ℕ) : ValTuple 2 := ![a₁, a₂]

/-- Concrete rank-3 valuation tuple `![a₁, a₂, a₃]`. -/
@[expose]
def valTuple3 (a₁ a₂ a₃ : ℕ) : ValTuple 3 := ![a₁, a₂, a₃]

@[simp]
theorem tupleValSum_valTuple2 (a₁ a₂ : ℕ) :
    tupleValSum (valTuple2 a₁ a₂) = a₁ + a₂ := by
  simp [tupleValSum, valTuple2, Fin.sum_univ_two]

@[simp]
theorem tupleValSum_valTuple3 (a₁ a₂ a₃ : ℕ) :
    tupleValSum (valTuple3 a₁ a₂ a₃) = a₁ + a₂ + a₃ := by
  simp [tupleValSum, valTuple3, Fin.sum_univ_three]

theorem isSortedTuple_valTuple2_iff (a₁ a₂ : ℕ) :
    IsSortedTuple (valTuple2 a₁ a₂) ↔ a₁ ≤ a₂ := by
  constructor
  · intro h
    exact h (show (0 : Fin 2) ≤ 1 by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> simp_all [valTuple2]

theorem isSortedTuple_valTuple3_iff (a₁ a₂ a₃ : ℕ) :
    IsSortedTuple (valTuple3 a₁ a₂ a₃) ↔ a₁ ≤ a₂ ∧ a₂ ≤ a₃ := by
  constructor
  · intro h
    exact ⟨h (show (0 : Fin 3) ≤ 1 by decide), h (show (1 : Fin 3) ≤ 2 by decide)⟩
  · rintro ⟨h12, h23⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk,
      valTuple3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, le_refl,
      Fin.reduceLE]
    exact le_trans h12 h23

/-- Scale valuation `min(v₁₁, v₁₂, v₂₂)` of an integral `2 × 2` Hermitian or symmetric Gram
matrix (the first binary Gross–Keating invariant `a₁`). -/
@[expose]
def binaryScaleVal (v₁₁ v₁₂ v₂₂ : ℕ) : ℕ :=
  min v₁₁ (min v₁₂ v₂₂)

/-- Binary Gross–Keating invariant pair `(a₁, a₂) = (s, d - s)` for an integral rank-2 Hermitian
lattice of scale valuation `s = binaryScaleVal v₁₁ v₁₂ v₂₂` and determinant valuation `d`. -/
@[expose]
def binaryGK (v₁₁ v₁₂ v₂₂ d : ℕ) : ℕ × ℕ :=
  (binaryScaleVal v₁₁ v₁₂ v₂₂, d - binaryScaleVal v₁₁ v₁₂ v₂₂)

@[simp]
theorem binaryScaleVal_diag (a b : ℕ) :
    binaryScaleVal a (a + b) b = min a b := by
  simp only [binaryScaleVal]
  omega

theorem binaryGK_sorted {v₁₁ v₁₂ v₂₂ d : ℕ} (hd : 2 * binaryScaleVal v₁₁ v₁₂ v₂₂ ≤ d) :
    (binaryGK v₁₁ v₁₂ v₂₂ d).1 ≤ (binaryGK v₁₁ v₁₂ v₂₂ d).2 := by
  simp only [binaryGK]
  omega

theorem binaryGK_sum {v₁₁ v₁₂ v₂₂ d : ℕ} (hd : binaryScaleVal v₁₁ v₁₂ v₂₂ ≤ d) :
    (binaryGK v₁₁ v₁₂ v₂₂ d).1 + (binaryGK v₁₁ v₁₂ v₂₂ d).2 = d := by
  simp only [binaryGK]
  omega

/-- Unimodular shear stability of the binary scale valuation: under any integral congruence
replacing `(v₁₁, v₁₂, v₂₂)` by `(v₁₁, v'₁₂, v'₂₂)` whose new valuations are bounded below by the
ultrametric minima `min v₁₂ (v₁₁ + k)` and `min v₂₂ (min (v₁₂ + k) (v₁₁ + 2 * k))`, the scale
valuation cannot decrease. -/
theorem binaryScaleVal_shear_le {v₁₁ v₁₂ v₂₂ v'₁₂ v'₂₂ k : ℕ}
    (h12 : min v₁₂ (v₁₁ + k) ≤ v'₁₂)
    (h22 : min v₂₂ (min (v₁₂ + k) (v₁₁ + 2 * k)) ≤ v'₂₂) :
    binaryScaleVal v₁₁ v₁₂ v₂₂ ≤ binaryScaleVal v₁₁ v'₁₂ v'₂₂ := by
  simp only [binaryScaleVal] at *
  omega

/-- Canonical sorted triple `(a₁ ≤ a₂ ≤ a₃)` obtained from any three diagonal valuations
`(v₀, v₁, v₂)` of a rank-3 diagonalized Hermitian lattice. -/
@[expose]
def ternarySort (v₀ v₁ v₂ : ℕ) : ℕ × ℕ × ℕ :=
  (min v₀ (min v₁ v₂),
   v₀ + v₁ + v₂ - min v₀ (min v₁ v₂) - max v₀ (max v₁ v₂),
   max v₀ (max v₁ v₂))

theorem ternarySort_sorted (v₀ v₁ v₂ : ℕ) :
    (ternarySort v₀ v₁ v₂).1 ≤ (ternarySort v₀ v₁ v₂).2.1 ∧
      (ternarySort v₀ v₁ v₂).2.1 ≤ (ternarySort v₀ v₁ v₂).2.2 := by
  simp only [ternarySort]
  omega

theorem ternarySort_sum (v₀ v₁ v₂ : ℕ) :
    (ternarySort v₀ v₁ v₂).1 + (ternarySort v₀ v₁ v₂).2.1 + (ternarySort v₀ v₁ v₂).2.2 =
      v₀ + v₁ + v₂ := by
  simp only [ternarySort]
  omega

theorem ternarySort_of_le {a₁ a₂ a₃ : ℕ} (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) :
    ternarySort a₁ a₂ a₃ = (a₁, a₂, a₃) := by
  simp only [ternarySort]
  ext <;> simp <;> omega

end ValuationTuples

/-! ### Section 2: Unramified Unitary Representation-Density Polynomials (`n = 1, 2, 3`) -/

section DensityPolynomials

private theorem eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    Polynomial.eval x (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval x (f i) :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Normalized rank-1 unramified Hermitian local representation-density polynomial
`Den₁(a; X) = ∑_{j=0}^a (-X)^j ∈ ℤ[X]`. -/
@[expose]
def hermDensityPoly1 (a : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (a + 1), Polynomial.C ((-1 : ℤ) ^ j) * Polynomial.X ^ j

@[simp]
theorem hermDensityPoly1_zero : hermDensityPoly1 0 = 1 := by
  simp [hermDensityPoly1]

@[simp]
theorem hermDensityPoly1_one : hermDensityPoly1 1 = 1 - Polynomial.X := by
  simp [hermDensityPoly1, Finset.sum_range_succ, sub_eq_add_neg]

theorem hermDensityPoly1_succ (a : ℕ) :
    hermDensityPoly1 (a + 1) =
      hermDensityPoly1 a + Polynomial.C ((-1 : ℤ) ^ (a + 1)) * Polynomial.X ^ (a + 1) := by
  simp [hermDensityPoly1, Finset.sum_range_succ]

/-- **Rank-1 Bruhat–Tits Overlattice Recursion**:
`Den₁(a + 2; X) = (1 - X) + X^2 * Den₁(a; X)`. -/
theorem hermDensityPoly1_add_two (a : ℕ) :
    hermDensityPoly1 (a + 2) =
      (1 - Polynomial.X) + Polynomial.X ^ 2 * hermDensityPoly1 a := by
  induction a with
  | zero =>
    simp [hermDensityPoly1, Finset.sum_range_succ]
    ring
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, hermDensityPoly1_succ, ih, hermDensityPoly1_succ]
    have hsign : (-1 : ℤ) ^ (m + 3) = (-1 : ℤ) ^ (m + 1) := by
      rw [show m + 3 = (m + 1) + 2 by omega, pow_add]
      norm_num
    rw [hsign]
    ring

theorem eval_hermDensityPoly1 {R : Type*} [CommRing R] (a : ℕ) (x : R) :
    Polynomial.eval x ((hermDensityPoly1 a).map (Int.castRingHom R)) =
      ∑ j ∈ Finset.range (a + 1), (-x) ^ j := by
  rw [hermDensityPoly1, Polynomial.map_sum, eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    eq_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow, neg_one_mul]

@[simp]
theorem eval_zero_hermDensityPoly1 (a : ℕ) :
    Polynomial.eval 0 (hermDensityPoly1 a) = 1 := by
  have h := eval_hermDensityPoly1 (R := ℤ) a 0
  rw [Int.castRingHom_int, Polynomial.map_id] at h
  rw [h, Finset.sum_range_succ']
  simp

/-- Closed rational-function identity `(1 + X) * Den₁(a; X) = 1 - (-X)^(a + 1)`. -/
theorem one_add_X_mul_hermDensityPoly1 (a : ℕ) :
    (1 + Polynomial.X) * hermDensityPoly1 a = 1 - (-Polynomial.X) ^ (a + 1) := by
  induction a with
  | zero =>
    simp [hermDensityPoly1]
  | succ m ih =>
    rw [hermDensityPoly1_succ, mul_add, ih]
    have hpow : (-Polynomial.X : Polynomial ℤ) ^ (m + 1) =
        Polynomial.C ((-1 : ℤ) ^ (m + 1)) * Polynomial.X ^ (m + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
    rw [pow_succ (-Polynomial.X) (m + 1), hpow]
    ring

/-- **Rank-1 Palindromic Functional Equation**: for every field `K` and nonzero `x ∈ K`,
`x^a * Den₁(a; x⁻¹) = (-1)^a * Den₁(a; x)`. -/
theorem hermDensityPoly1_functional_eq {K : Type*} [Field K] (a : ℕ) {x : K} (hx : x ≠ 0) :
    x ^ a * Polynomial.eval x⁻¹ ((hermDensityPoly1 a).map (Int.castRingHom K)) =
      (-1 : K) ^ a * Polynomial.eval x ((hermDensityPoly1 a).map (Int.castRingHom K)) := by
  rw [eval_hermDensityPoly1, eval_hermDensityPoly1, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j ↦ (-1 : K) ^ a * (-x) ^ j) (a + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : a + 1 - 1 - j = a - j := by omega
  rw [hsub]
  have hpow : x ^ a = x ^ (a - j) * x ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hja]
  have hneg1 : (-x⁻¹ : K) ^ j = (-1 : K) ^ j * (x ^ j)⁻¹ := by
    rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
  have hneg2 : (-x : K) ^ (a - j) = (-1 : K) ^ (a - j) * x ^ (a - j) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hsign : (-1 : K) ^ a * (-1 : K) ^ (a - j) = (-1 : K) ^ j := by
    rw [← pow_add, show a + (a - j) = 2 * (a - j) + j by omega, pow_add, pow_mul]
    norm_num
  rw [hpow, hneg1, hneg2]
  have hxj : x ^ j ≠ 0 := pow_ne_zero j hx
  calc
    x ^ (a - j) * x ^ j * ((-1 : K) ^ j * (x ^ j)⁻¹)
        = (-1 : K) ^ j * x ^ (a - j) * (x ^ j * (x ^ j)⁻¹) := by ring
    _ = (-1 : K) ^ j * x ^ (a - j) := by rw [mul_inv_cancel₀ hxj, mul_one]
    _ = (-1 : K) ^ a * ((-1 : K) ^ (a - j) * x ^ (a - j)) := by
        rw [← mul_assoc, hsign]

/-- **Rank-1 Even-Parity Central Value**: `Den₁(a; 1) = 1` for every even `a`. -/
theorem eval_one_hermDensityPoly1_even {a : ℕ} (ha : Even a) :
    Polynomial.eval 1 (hermDensityPoly1 a) = 1 := by
  rcases ha with ⟨m, rfl⟩
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) + (k + 1) = (k + k) + 2 by omega, hermDensityPoly1_add_two]
    simp [ih]

/-- **Rank-1 Odd-Parity Central Vanishing**: `Den₁(a; 1) = 0` for every odd `a`. -/
theorem eval_one_hermDensityPoly1_odd {a : ℕ} (ha : Odd a) :
    Polynomial.eval 1 (hermDensityPoly1 a) = 0 := by
  rcases ha with ⟨m, rfl⟩
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, hermDensityPoly1_add_two]
    simp [ih]

/-- **Rank-1 Exact Central Derivative Formula**: for every odd `a`,
`-Den₁'(a; 1) = (a + 1) / 2`. -/
theorem neg_eval_one_deriv_hermDensityPoly1_odd {a : ℕ} (ha : Odd a) :
    -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly1 a)) = (((a + 1) / 2 : ℕ) : ℤ) := by
  rcases ha with ⟨m, rfl⟩
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  induction m with
  | zero =>
    simp [hermDensityPoly1_one]
  | succ k ih =>
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, hermDensityPoly1_add_two]
    have hev0 : Polynomial.eval 1 (hermDensityPoly1 (2 * k + 1)) = 0 :=
      eval_one_hermDensityPoly1_odd ⟨k, rfl⟩
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_zero, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Nat.cast_ofNat, one_pow, mul_one, one_mul, hev0, mul_zero, zero_add]
    push_cast at ih ⊢
    linarith

/-- Normalized rank-2 unramified Hermitian local representation-density polynomial
`Den₂(q; a₁, a₂; X) = ∑_{k=0}^{a₁} q^k X^k Den₁(a₁ + a₂ - 2k; X) ∈ ℤ[X]`. -/
@[expose]
def hermDensityPoly2 (q : ℤ) (a₁ a₂ : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (a₁ + 1),
    Polynomial.C (q ^ k) * Polynomial.X ^ k * hermDensityPoly1 (a₁ + a₂ - 2 * k)

@[simp]
theorem hermDensityPoly2_zero_left (q : ℤ) (a₂ : ℕ) :
    hermDensityPoly2 q 0 a₂ = hermDensityPoly1 a₂ := by
  simp [hermDensityPoly2]

theorem hermDensityPoly2_eq_sum (q : ℤ) (a₁ a₂ : ℕ) :
    hermDensityPoly2 q a₁ a₂ =
      ∑ k ∈ Finset.range (a₁ + 1),
        Polynomial.C (q ^ k) * Polynomial.X ^ k * hermDensityPoly1 (a₁ + a₂ - 2 * k) :=
  rfl

/-- **Rank-2 Scaling Shift Recurrence**:
`Den₂(q; a₁ + 1, a₂ + 1; X) = Den₁(a₁ + a₂ + 2; X) + q X · Den₂(q; a₁, a₂; X)`. -/
theorem hermDensityPoly2_succ_succ (q : ℤ) (a₁ a₂ : ℕ) :
    hermDensityPoly2 q (a₁ + 1) (a₂ + 1) =
      hermDensityPoly1 (a₁ + a₂ + 2) +
        Polynomial.C q * Polynomial.X * hermDensityPoly2 q a₁ a₂ := by
  rw [hermDensityPoly2, Finset.sum_range_succ']
  simp only [pow_zero, map_one, one_mul, mul_zero, Nat.sub_zero,
    show a₁ + 1 + (a₂ + 1) = a₁ + a₂ + 2 by omega]
  rw [add_comm, hermDensityPoly2, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : a₁ + a₂ + 2 - 2 * (k + 1) = a₁ + a₂ - 2 * k := by omega
  rw [hsub, pow_succ', pow_succ', map_mul]
  ring

@[simp]
theorem eval_zero_hermDensityPoly2 (q : ℤ) (a₁ a₂ : ℕ) :
    Polynomial.eval 0 (hermDensityPoly2 q a₁ a₂) = 1 := by
  rw [hermDensityPoly2, eval_finset_sum, Finset.sum_range_succ']
  simp only [pow_zero, map_one, one_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, eval_zero_hermDensityPoly1]

/-- **Rank-2 Palindromic Functional Equation**: for every field `K`, `a₁ ≤ a₂`, and `x ≠ 0`,
`x^(a₁ + a₂) * Den₂(q; a₁, a₂; x⁻¹) = (-1)^(a₁ + a₂) * Den₂(q; a₁, a₂; x)`. -/
theorem hermDensityPoly2_functional_eq {K : Type*} [Field K] (q : ℤ) {a₁ a₂ : ℕ}
    (h12 : a₁ ≤ a₂) {x : K} (hx : x ≠ 0) :
    x ^ (a₁ + a₂) * Polynomial.eval x⁻¹ ((hermDensityPoly2 q a₁ a₂).map (Int.castRingHom K)) =
      (-1 : K) ^ (a₁ + a₂) *
        Polynomial.eval x ((hermDensityPoly2 q a₁ a₂).map (Int.castRingHom K)) := by
  rw [hermDensityPoly2, Polynomial.map_sum, eval_finset_sum, eval_finset_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, eq_intCast, Int.cast_pow]
  have hka : k ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h2k : 2 * k ≤ a₁ + a₂ := by omega
  have hfe := hermDensityPoly1_functional_eq (K := K) (a₁ + a₂ - 2 * k) hx
  have hsplit : x ^ (a₁ + a₂) = x ^ k * x ^ k * x ^ (a₁ + a₂ - 2 * k) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hsign : (-1 : K) ^ (a₁ + a₂ - 2 * k) = (-1 : K) ^ (a₁ + a₂) := by
    have hsum : a₁ + a₂ = (a₁ + a₂ - 2 * k) + 2 * k := by omega
    conv_rhs => rw [hsum, pow_add, pow_mul]
    norm_num
  have hxk : x ^ k * (x ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero k hx)
  calc
    x ^ (a₁ + a₂) * ((q : K) ^ k * x⁻¹ ^ k *
        Polynomial.eval x⁻¹ ((hermDensityPoly1 (a₁ + a₂ - 2 * k)).map (Int.castRingHom K)))
        = (q : K) ^ k * x ^ k * (x ^ k * (x ^ k)⁻¹) *
            (x ^ (a₁ + a₂ - 2 * k) *
              Polynomial.eval x⁻¹
                ((hermDensityPoly1 (a₁ + a₂ - 2 * k)).map (Int.castRingHom K))) := by
          rw [hsplit, inv_pow]
          ring
    _ = (q : K) ^ k * x ^ k * ((-1 : K) ^ (a₁ + a₂ - 2 * k) *
          Polynomial.eval x ((hermDensityPoly1 (a₁ + a₂ - 2 * k)).map (Int.castRingHom K))) := by
          rw [hxk, mul_one, hfe]
    _ = (-1 : K) ^ (a₁ + a₂) * ((q : K) ^ k * x ^ k *
          Polynomial.eval x ((hermDensityPoly1 (a₁ + a₂ - 2 * k)).map (Int.castRingHom K))) := by
          rw [hsign]
          ring

/-- **Rank-2 Even-Parity Central Value**: for `a₁ ≤ a₂` with `a₁ + a₂` even,
`Den₂(q; a₁, a₂; 1) = ∑_{k=0}^{a₁} q^k`. -/
theorem eval_one_hermDensityPoly2_even (q : ℤ) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hev : Even (a₁ + a₂)) :
    Polynomial.eval 1 (hermDensityPoly2 q a₁ a₂) = ∑ k ∈ Finset.range (a₁ + 1), q ^ k := by
  rw [hermDensityPoly2, eval_finset_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hka : k ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hevk : Even (a₁ + a₂ - 2 * k) := by
    rcases hev with ⟨m, hm⟩
    exact ⟨m - k, by omega⟩
  simp [eval_one_hermDensityPoly1_even hevk]

/-- **Rank-2 Even-Parity Positivity**: for `1 ≤ q`, `a₁ ≤ a₂`, and `a₁ + a₂` even,
`0 < Den₂(q; a₁, a₂; 1)`. -/
theorem eval_one_hermDensityPoly2_even_pos {q : ℤ} (hq : 1 ≤ q) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hev : Even (a₁ + a₂)) :
    0 < Polynomial.eval 1 (hermDensityPoly2 q a₁ a₂) := by
  rw [eval_one_hermDensityPoly2_even q h12 hev]
  have h0 : 0 ∈ Finset.range (a₁ + 1) := Finset.mem_range.mpr (Nat.succ_pos a₁)
  have hnonneg : ∀ k ∈ Finset.range (a₁ + 1), (0 : ℤ) ≤ q ^ k :=
    fun k _ ↦ pow_nonneg (by omega) k
  have hle : q ^ 0 ≤ ∑ k ∈ Finset.range (a₁ + 1), q ^ k :=
    Finset.single_le_sum hnonneg h0
  simp only [pow_zero] at hle
  omega

/-- **Rank-2 Odd-Parity Central Vanishing**: for `a₁ ≤ a₂` with `a₁ + a₂` odd,
`Den₂(q; a₁, a₂; 1) = 0`. -/
theorem eval_one_hermDensityPoly2_odd (q : ℤ) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hodd : Odd (a₁ + a₂)) :
    Polynomial.eval 1 (hermDensityPoly2 q a₁ a₂) = 0 := by
  rw [hermDensityPoly2, eval_finset_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hka : k ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hoddk : Odd (a₁ + a₂ - 2 * k) := by
    rcases hodd with ⟨m, hm⟩
    exact ⟨m - k, by omega⟩
  simp [eval_one_hermDensityPoly1_odd hoddk]

/-- **Rank-2 Exact Central Derivative Formula**: for `a₁ ≤ a₂` with `a₁ + a₂` odd,
`-Den₂'(q; a₁, a₂; 1) = ∑_{k=0}^{a₁} q^k * ((a₁ + a₂ + 1 - 2k) / 2)`. -/
theorem neg_eval_one_deriv_hermDensityPoly2_odd (q : ℤ) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hodd : Odd (a₁ + a₂)) :
    -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly2 q a₁ a₂)) =
      ∑ k ∈ Finset.range (a₁ + 1), q ^ k * (((a₁ + a₂ + 1 - 2 * k) / 2 : ℕ) : ℤ) := by
  rw [hermDensityPoly2, map_sum, eval_finset_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hka : k ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hoddk : Odd (a₁ + a₂ - 2 * k) := by
    rcases hodd with ⟨m, hm⟩
    exact ⟨m - k, by omega⟩
  have hev0 := eval_one_hermDensityPoly1_odd hoddk
  have hder := neg_eval_one_deriv_hermDensityPoly1_odd hoddk
  have hsub : a₁ + a₂ - 2 * k + 1 = a₁ + a₂ + 1 - 2 * k := by omega
  rw [hsub] at hder
  simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, hev0, mul_zero,
    zero_add]
  rw [← mul_neg, hder]

/-- Inner summation upper bound `min(a₁ + a₂ - 2i, (a₁ + a₂ + a₃ - 3i) / 2)` for the exact rank-3
unramified unitary representation-density polynomial `Den₃(q; a₁, a₂, a₃; X)`. -/
@[expose]
def hermDensityPoly3Bound (a₁ a₂ a₃ i : ℕ) : ℕ :=
  min (a₁ + a₂ - 2 * i) ((a₁ + a₂ + a₃ - 3 * i) / 2)

theorem hermDensityPoly3Bound_eq (a₁ a₂ a₃ i : ℕ) :
    hermDensityPoly3Bound a₁ a₂ a₃ i = min (a₁ + a₂ - 2 * i) ((a₁ + a₂ + a₃ - 3 * i) / 2) :=
  rfl

@[simp]
theorem hermDensityPoly3Bound_zero_left {a₂ a₃ : ℕ} (h23 : a₂ ≤ a₃) :
    hermDensityPoly3Bound 0 a₂ a₃ 0 = a₂ := by
  simp only [hermDensityPoly3Bound]
  omega

theorem hermDensityPoly3Bound_eq_left {a₁ a₂ a₃ : ℕ} (i : ℕ) (hstab : a₁ + a₂ ≤ a₃) :
    hermDensityPoly3Bound a₁ a₂ a₃ i = a₁ + a₂ - 2 * i := by
  simp only [hermDensityPoly3Bound]
  omega

/-- Normalized rank-3 unramified Hermitian local representation-density polynomial
`Den₃(q; a₁, a₂, a₃; X) = ∑_{i=0}^{a₁} ∑_{j=0}^{B(i)} (-q^2)^i q^j X^{i+j} Den₁(d - 2i - 2j; X)`,
matching Kudla–Rapoport (2011) and Li–Zhang (2022) for sorted fundamental invariants
`0 ≤ a₁ ≤ a₂ ≤ a₃`. -/
@[expose]
def hermDensityPoly3 (q : ℤ) (a₁ a₂ a₃ : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (a₁ + 1),
    ∑ j ∈ Finset.range (hermDensityPoly3Bound a₁ a₂ a₃ i + 1),
      Polynomial.C ((-q ^ 2) ^ i * q ^ j) * Polynomial.X ^ (i + j) *
        hermDensityPoly1 (a₁ + a₂ + a₃ - 2 * i - 2 * j)

theorem hermDensityPoly3_eq_sum (q : ℤ) (a₁ a₂ a₃ : ℕ) :
    hermDensityPoly3 q a₁ a₂ a₃ =
      ∑ i ∈ Finset.range (a₁ + 1),
        ∑ j ∈ Finset.range (hermDensityPoly3Bound a₁ a₂ a₃ i + 1),
          Polynomial.C ((-q ^ 2) ^ i * q ^ j) * Polynomial.X ^ (i + j) *
            hermDensityPoly1 (a₁ + a₂ + a₃ - 2 * i - 2 * j) :=
  rfl

/-- Boundary reduction from rank 3 to rank 2 when `a₁ = 0`. -/
theorem hermDensityPoly3_zero_left (q : ℤ) {a₂ a₃ : ℕ} (h23 : a₂ ≤ a₃) :
    hermDensityPoly3 q 0 a₂ a₃ = hermDensityPoly2 q a₂ a₃ := by
  simp [hermDensityPoly3, hermDensityPoly2, hermDensityPoly3Bound_zero_left h23]

/-- Boundary reduction from rank 3 to rank 1 when `a₁ = a₂ = 0`. -/
@[simp]
theorem hermDensityPoly3_zero_zero (q : ℤ) (a₃ : ℕ) :
    hermDensityPoly3 q 0 0 a₃ = hermDensityPoly1 a₃ := by
  rw [hermDensityPoly3_zero_left q (Nat.zero_le a₃), hermDensityPoly2_zero_left]

/-- **Type-3 Deligne–Lusztig Fermat Factorization**: for the minimal odd-parity rank-3 lattice
`(1, 1, 1)`, `Den₃(q; 1, 1, 1; X) = (1 - X) * (1 + (q - q^2) * X + X^2)`. -/
theorem hermDensityPoly3_one_one_one (q : ℤ) :
    hermDensityPoly3 q 1 1 1 =
      (1 - Polynomial.X) *
        (1 + Polynomial.C (q - q ^ 2) * Polynomial.X + Polynomial.X ^ 2) := by
  have hb0 : hermDensityPoly3Bound 1 1 1 0 = 1 := by simp [hermDensityPoly3Bound]
  have hb1 : hermDensityPoly3Bound 1 1 1 1 = 0 := by simp [hermDensityPoly3Bound]
  rw [hermDensityPoly3, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hb0, hb1, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
  simp only [pow_zero, pow_one, mul_one, one_mul, zero_add, add_zero, map_one,
    show 1 + 1 + 1 - 2 * 0 - 2 * 0 = 3 by omega,
    show 1 + 1 + 1 - 2 * 0 - 2 * 1 = 1 by omega,
    show hermDensityPoly1 3 = (1 - Polynomial.X) + Polynomial.X ^ 2 * (1 - Polynomial.X) by
      rw [show (3 : ℕ) = 1 + 2 by rfl, hermDensityPoly1_add_two, hermDensityPoly1_one],
    hermDensityPoly1_one, map_sub, map_neg, map_pow]
  ring

/-- **Rank-3 Palindromic Functional Equation**: for every field `K`, sorted `a₁ ≤ a₂ ≤ a₃`, and
`x ≠ 0`, `x^(a₁+a₂+a₃) * Den₃(q; a₁, a₂, a₃; x⁻¹) = (-1)^(a₁+a₂+a₃) * Den₃(q; a₁, a₂, a₃; x)`. -/
theorem hermDensityPoly3_functional_eq {K : Type*} [Field K] (q : ℤ) {a₁ a₂ a₃ : ℕ}
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) {x : K} (hx : x ≠ 0) :
    x ^ (a₁ + a₂ + a₃) *
        Polynomial.eval x⁻¹ ((hermDensityPoly3 q a₁ a₂ a₃).map (Int.castRingHom K)) =
      (-1 : K) ^ (a₁ + a₂ + a₃) *
        Polynomial.eval x ((hermDensityPoly3 q a₁ a₂ a₃).map (Int.castRingHom K)) := by
  rw [hermDensityPoly3, Polynomial.map_sum, eval_finset_sum, eval_finset_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.map_sum, eval_finset_sum, eval_finset_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, eq_intCast]
  have hia : i ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hjb : j ≤ hermDensityPoly3Bound a₁ a₂ a₃ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h2ij : 2 * i + 2 * j ≤ a₁ + a₂ + a₃ := by
    have hj2 : j ≤ (a₁ + a₂ + a₃ - 3 * i) / 2 := le_trans hjb (min_le_right _ _)
    omega
  have hfe := hermDensityPoly1_functional_eq (K := K) (a₁ + a₂ + a₃ - 2 * i - 2 * j) hx
  have hsplit :
      x ^ (a₁ + a₂ + a₃) =
        x ^ (i + j) * x ^ (i + j) * x ^ (a₁ + a₂ + a₃ - 2 * i - 2 * j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hsign : (-1 : K) ^ (a₁ + a₂ + a₃ - 2 * i - 2 * j) = (-1 : K) ^ (a₁ + a₂ + a₃) := by
    have hsum : a₁ + a₂ + a₃ = (a₁ + a₂ + a₃ - 2 * i - 2 * j) + 2 * (i + j) := by omega
    conv_rhs => rw [hsum, pow_add, pow_mul]
    norm_num
  have hxij : x ^ (i + j) * (x ^ (i + j))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero (i + j) hx)
  calc
    x ^ (a₁ + a₂ + a₃) * ((((-q ^ 2) ^ i * q ^ j : ℤ) : K) * x⁻¹ ^ (i + j) *
        Polynomial.eval x⁻¹
          ((hermDensityPoly1 (a₁ + a₂ + a₃ - 2 * i - 2 * j)).map (Int.castRingHom K)))
        = (((-q ^ 2) ^ i * q ^ j : ℤ) : K) * x ^ (i + j) *
            (x ^ (i + j) * (x ^ (i + j))⁻¹) *
            (x ^ (a₁ + a₂ + a₃ - 2 * i - 2 * j) *
              Polynomial.eval x⁻¹
                ((hermDensityPoly1 (a₁ + a₂ + a₃ - 2 * i - 2 * j)).map (Int.castRingHom K))) := by
          rw [hsplit, inv_pow]
          ring
    _ = (((-q ^ 2) ^ i * q ^ j : ℤ) : K) * x ^ (i + j) *
          ((-1 : K) ^ (a₁ + a₂ + a₃ - 2 * i - 2 * j) *
            Polynomial.eval x
              ((hermDensityPoly1 (a₁ + a₂ + a₃ - 2 * i - 2 * j)).map (Int.castRingHom K))) := by
          rw [hxij, mul_one, hfe]
    _ = (-1 : K) ^ (a₁ + a₂ + a₃) * ((((-q ^ 2) ^ i * q ^ j : ℤ) : K) * x ^ (i + j) *
          Polynomial.eval x
            ((hermDensityPoly1 (a₁ + a₂ + a₃ - 2 * i - 2 * j)).map (Int.castRingHom K))) := by
          rw [hsign]
          ring

/-- **Rank-3 Even-Parity Central Value**: whenever `a₁ + a₂ + a₃` is even,
`Den₃(q; a₁, a₂, a₃; 1) = ∑_i ∑_j (-q^2)^i q^j`. -/
theorem eval_one_hermDensityPoly3_even (q : ℤ) {a₁ a₂ a₃ : ℕ}
    (hev : Even (a₁ + a₂ + a₃)) :
    Polynomial.eval 1 (hermDensityPoly3 q a₁ a₂ a₃) =
      ∑ i ∈ Finset.range (a₁ + 1),
        ∑ j ∈ Finset.range (hermDensityPoly3Bound a₁ a₂ a₃ i + 1),
          (-q ^ 2) ^ i * q ^ j := by
  rw [hermDensityPoly3, eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hevij : Even (a₁ + a₂ + a₃ - 2 * i - 2 * j) := by
    rcases hev with ⟨m, hm⟩
    exact ⟨m - i - j, by omega⟩
  simp [eval_one_hermDensityPoly1_even hevij]

/-- **Rank-3 Odd-Parity Central Vanishing**: for `a₁ ≤ a₂` with `a₁ + a₂ + a₃` odd,
`Den₃(q; a₁, a₂, a₃; 1) = 0`. -/
theorem eval_one_hermDensityPoly3_odd (q : ℤ) {a₁ a₂ a₃ : ℕ}
    (h12 : a₁ ≤ a₂) (hodd : Odd (a₁ + a₂ + a₃)) :
    Polynomial.eval 1 (hermDensityPoly3 q a₁ a₂ a₃) = 0 := by
  rw [hermDensityPoly3, eval_finset_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [eval_finset_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hia : i ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hjb : j ≤ hermDensityPoly3Bound a₁ a₂ a₃ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj2 : j ≤ (a₁ + a₂ + a₃ - 3 * i) / 2 := le_trans hjb (min_le_right _ _)
  have hoddij : Odd (a₁ + a₂ + a₃ - 2 * i - 2 * j) := by
    rcases hodd with ⟨m, hm⟩
    exact ⟨m - i - j, by omega⟩
  simp [eval_one_hermDensityPoly1_odd hoddij]

/-- **Rank-3 Exact Central Derivative Formula**: for `a₁ ≤ a₂ ≤ a₃` with `a₁ + a₂ + a₃` odd,
`-Den₃'(q; a₁, a₂, a₃; 1) = ∑_i ∑_j (-q^2)^i q^j ((a₁ + a₂ + a₃ + 1 - 2i - 2j) / 2)`. -/
theorem neg_eval_one_deriv_hermDensityPoly3_odd (q : ℤ) {a₁ a₂ a₃ : ℕ}
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (hodd : Odd (a₁ + a₂ + a₃)) :
    -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly3 q a₁ a₂ a₃)) =
      ∑ i ∈ Finset.range (a₁ + 1),
        ∑ j ∈ Finset.range (hermDensityPoly3Bound a₁ a₂ a₃ i + 1),
          (-q ^ 2) ^ i * q ^ j * (((a₁ + a₂ + a₃ + 1 - 2 * i - 2 * j) / 2 : ℕ) : ℤ) := by
  rw [hermDensityPoly3, map_sum, eval_finset_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_sum, eval_finset_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hia : i ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hjb : j ≤ hermDensityPoly3Bound a₁ a₂ a₃ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj2 : j ≤ (a₁ + a₂ + a₃ - 3 * i) / 2 := le_trans hjb (min_le_right _ _)
  have hoddij : Odd (a₁ + a₂ + a₃ - 2 * i - 2 * j) := by
    rcases hodd with ⟨m, hm⟩
    exact ⟨m - i - j, by omega⟩
  have hev0 := eval_one_hermDensityPoly1_odd hoddij
  have hder := neg_eval_one_deriv_hermDensityPoly1_odd hoddij
  have hsub : a₁ + a₂ + a₃ - 2 * i - 2 * j + 1 = a₁ + a₂ + a₃ + 1 - 2 * i - 2 * j := by omega
  rw [hsub] at hder
  simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, hev0, mul_zero,
    zero_add]
  rw [← mul_neg, hder]

end DensityPolynomials

/-! ### Section 3: Analytic `s`-Variable Local Representation-Density Functions -/

section AnalyticDensity

/-- Analytic `s`-variable local representation-density function `s ↦ P(q^(-s))` obtained by
evaluating an integer density polynomial `P ∈ ℤ[X]` at `X = q^(-s)`. -/
@[expose]
def localDensityFn (P : Polynomial ℤ) (q : ℝ) (s : ℝ) : ℝ :=
  Polynomial.eval (q ^ (-s)) (P.map (Int.castRingHom ℝ))

@[simp]
theorem localDensityFn_zero_arg (P : Polynomial ℤ) (q : ℝ) :
    localDensityFn P q 0 = ((Polynomial.eval (1 : ℤ) P : ℤ) : ℝ) := by
  simp [localDensityFn]

theorem localDensityFn_C (c : ℤ) (q s : ℝ) :
    localDensityFn (Polynomial.C c) q s = (c : ℝ) := by
  simp [localDensityFn]

@[simp]
theorem localDensityFn_X (q s : ℝ) :
    localDensityFn Polynomial.X q s = q ^ (-s) := by
  simp [localDensityFn]

@[simp]
theorem localDensityFn_add (P Q : Polynomial ℤ) (q s : ℝ) :
    localDensityFn (P + Q) q s = localDensityFn P q s + localDensityFn Q q s := by
  simp [localDensityFn]

@[simp]
theorem localDensityFn_mul (P Q : Polynomial ℤ) (q s : ℝ) :
    localDensityFn (P * Q) q s = localDensityFn P q s * localDensityFn Q q s := by
  simp [localDensityFn]

/-- Exact derivative of `s ↦ P(q^(-s))` at `s = 0` for `0 < q`:
`HasDerivAt (localDensityFn P q) (log q * (-eval 1 (derivative P))) 0`. -/
theorem hasDerivAt_localDensityFn_zero (P : Polynomial ℤ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (localDensityFn P q)
      (Real.log q * (-((Polynomial.eval (1 : ℤ) (Polynomial.derivative P) : ℤ) : ℝ))) 0 := by
  have hpow : HasDerivAt (fun s : ℝ ↦ q ^ (-s)) (-Real.log q) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h2 := h1.const_rpow hq
    simpa [Real.rpow_zero] using h2
  have hpoly : HasDerivAt (fun x : ℝ ↦ Polynomial.eval x (P.map (Int.castRingHom ℝ)))
      (Polynomial.eval 1 (Polynomial.derivative (P.map (Int.castRingHom ℝ)))) 1 :=
    Polynomial.hasDerivAt (P.map (Int.castRingHom ℝ)) 1
  have hcomp := HasDerivAt.comp (0 : ℝ)
    (by simpa [Real.rpow_zero] using hpoly) hpow
  have hfun : localDensityFn P q =
      (fun x : ℝ ↦ Polynomial.eval x (P.map (Int.castRingHom ℝ))) ∘ (fun s : ℝ ↦ q ^ (-s)) :=
    rfl
  rw [hfun]
  convert hcomp using 1
  ring

/-- Central `s = 0` analytic derivative formula for `localDensityFn P q`. -/
theorem deriv_localDensityFn_zero (P : Polynomial ℤ) {q : ℝ} (hq : 0 < q) :
    deriv (localDensityFn P q) 0 =
      Real.log q * (-((Polynomial.eval (1 : ℤ) (Polynomial.derivative P) : ℤ) : ℝ)) :=
  (hasDerivAt_localDensityFn_zero P hq).deriv

/-- **Analytic Functional Equation**: any polynomial `P ∈ ℤ[X]` satisfying the algebraic
palindromic functional equation `x^d * P(x⁻¹) = ε * P(x)` lifts to the `s ↦ -s` functional
equation `P(q^s) = ε * q^(d * s) * P(q^(-s))` for all `q > 0` and `s : ℝ`. -/
theorem localDensityFn_functional_eq {P : Polynomial ℤ} {d : ℕ} {ε : ℝ}
    (hfe : ∀ x : ℝ, x ≠ 0 →
      x ^ d * Polynomial.eval x⁻¹ (P.map (Int.castRingHom ℝ)) =
        ε * Polynomial.eval x (P.map (Int.castRingHom ℝ)))
    {q : ℝ} (hq : 0 < q) (s : ℝ) :
    localDensityFn P q (-s) = ε * q ^ ((d : ℝ) * s) * localDensityFn P q s := by
  have hx_pos : 0 < q ^ (-s) := Real.rpow_pos_of_pos hq (-s)
  have hx_ne : q ^ (-s) ≠ 0 := ne_of_gt hx_pos
  have hinv : (q ^ (-s))⁻¹ = q ^ (-(-s)) := by
    rw [neg_neg, ← Real.rpow_neg (le_of_lt hq), neg_neg]
  have hpow : (q ^ (-s)) ^ d = (q ^ ((d : ℝ) * s))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq),
      ← Real.rpow_neg (le_of_lt hq)]
    congr 1
    ring
  have h := hfe (q ^ (-s)) hx_ne
  rw [hinv, hpow] at h
  have hqd_ne : q ^ ((d : ℝ) * s) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq _)
  have hmul := congrArg (fun t ↦ q ^ ((d : ℝ) * s) * t) h
  rw [← mul_assoc, mul_inv_cancel₀ hqd_ne, one_mul] at hmul
  simpa only [localDensityFn, mul_assoc, mul_left_comm] using hmul

end AnalyticDensity

/-! ### Section 4: Non-Vacuity Witness -/

/-- Closed `0`-binder non-vacuity witness confirming concrete optimal sequences, binary/ternary
Gross–Keating invariants, exact rank-1/2/3 density polynomials, the type-3 Fermat factorization,
central parity vanishing, and analytic `s = 0` derivatives. -/
private theorem grossKeatingInvariant_witness :
    IsSortedTuple (valTuple3 1 2 3) ∧
      oddInvCount (valTuple3 1 2 3) = 2 ∧
      binaryGK 1 2 2 3 = (1, 2) ∧
      ternarySort 3 1 2 = (1, 2, 3) ∧
      Polynomial.eval 1 (hermDensityPoly1 3) = 0 ∧
      -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly1 3)) = 2 ∧
      Polynomial.eval 1 (hermDensityPoly2 3 1 2) = 0 ∧
      -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly2 3 1 2)) = 5 ∧
      Polynomial.eval 1 (hermDensityPoly3 3 1 1 1) = 0 ∧
      -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly3 3 1 1 1)) = -4 ∧
      deriv (localDensityFn (hermDensityPoly2 3 1 2) 3) 0 = Real.log 3 * 5 := by
  have hsort : IsSortedTuple (valTuple3 1 2 3) :=
    (isSortedTuple_valTuple3_iff 1 2 3).mpr ⟨by omega, by omega⟩
  have hodd_cnt : oddInvCount (valTuple3 1 2 3) = 2 := by
    decide
  have hbin : binaryGK 1 2 2 3 = (1, 2) := by
    simp [binaryGK, binaryScaleVal]
  have htern : ternarySort 3 1 2 = (1, 2, 3) := by
    simp [ternarySort]
  have h1_val : Polynomial.eval 1 (hermDensityPoly1 3) = 0 :=
    eval_one_hermDensityPoly1_odd ⟨1, rfl⟩
  have h1_der : -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly1 3)) = 2 := by
    simpa using neg_eval_one_deriv_hermDensityPoly1_odd (a := 3) ⟨1, rfl⟩
  have h2_val : Polynomial.eval 1 (hermDensityPoly2 3 1 2) = 0 :=
    eval_one_hermDensityPoly2_odd 3 (by omega) ⟨1, rfl⟩
  have h2_der : -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly2 3 1 2)) = 5 := by
    rw [neg_eval_one_deriv_hermDensityPoly2_odd 3 (a₁ := 1) (a₂ := 2) (by omega) ⟨1, rfl⟩]
    simp [Finset.sum_range_succ]
  have h3_val : Polynomial.eval 1 (hermDensityPoly3 3 1 1 1) = 0 :=
    eval_one_hermDensityPoly3_odd 3 (by omega) ⟨1, rfl⟩
  have h3_der : -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly3 3 1 1 1)) = -4 := by
    rw [hermDensityPoly3_one_one_one]
    simp [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub]
  have h2_an : deriv (localDensityFn (hermDensityPoly2 3 1 2) 3) 0 = Real.log 3 * 5 := by
    rw [deriv_localDensityFn_zero _ (by norm_num : (0 : ℝ) < 3)]
    have hcast :
        -((Polynomial.eval (1 : ℤ) (Polynomial.derivative (hermDensityPoly2 3 1 2)) : ℤ) : ℝ) =
          (5 : ℝ) := by
      exact_mod_cast h2_der
    rw [hcast]
  exact ⟨hsort, hodd_cnt, hbin, htern, h1_val, h1_der, h2_val, h2_der, h3_val, h3_der, h2_an⟩

end PaperLib.GrossKeatingInvariant
