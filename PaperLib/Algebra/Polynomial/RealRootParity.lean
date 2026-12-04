/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsRealClosed.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Root-Count Parity on Open Intervals over Real Closed Fields

This module defines the multiplicity-counted root count of a univariate polynomial on an open
interval `(a, b)` over an ordered real closed field and proves under standard Lean axioms that
when `p.eval a * p.eval b ≠ 0`, the number of roots of `p` in `(a, b)` counted with multiplicity is
even if and only if `0 < p.eval a * p.eval b` (and odd if and only if `p.eval a * p.eval b < 0`).

## Main definitions

* `PaperLib.Polynomial.rootCountIoo`: number of roots of `p : R[X]` strictly inside `(a, b)`,
  counted with multiplicity (`p.roots.countP (fun x ↦ a < x ∧ x < b)`).

## Main results

* `PaperLib.Polynomial.rootCountIoo_mul`: additivity of `rootCountIoo` on nonzero products.
* `PaperLib.Polynomial.rootCountIoo_eq_zero_iff`: `rootCountIoo p a b = 0` for `p ≠ 0` iff `p`
  has no roots in `Set.Ioo a b`.
* `PaperLib.Polynomial.even_rootCountIoo_iff_mul_pos`: for `a < b` and `p.eval a * p.eval b ≠ 0`,
  `Even (rootCountIoo p a b) ↔ 0 < p.eval a * p.eval b`.
* `PaperLib.Polynomial.odd_rootCountIoo_iff_mul_neg`: for `a < b` and `p.eval a * p.eval b ≠ 0`,
  `Odd (rootCountIoo p a b) ↔ p.eval a * p.eval b < 0`.

## References

* S. Basu, R. Pollack, and M.-F. Roy (2006), *Algorithms in Real Algebraic Geometry*, 2nd ed.,
  Algorithms and Computation in Mathematics, vol. 10, Springer, Chapter 2,
  `doi:10.1007/3-540-33099-2`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section OrderedCommRing

variable {R : Type*} [CommRing R] [IsDomain R] [LinearOrder R] [DecidableRel ((· < ·) : R → R →
  Prop)]

/-- The number of roots of a univariate polynomial `p : R[X]` strictly inside the open interval
`(a, b)`, counted with multiplicity. For `p = 0`, this evaluates to `0`. -/
noncomputable def rootCountIoo (p : R[X]) (a b : R) : ℕ :=
  p.roots.countP (fun x ↦ a < x ∧ x < b)

/-- The zero polynomial has `rootCountIoo 0 a b = 0`. -/
@[simp]
theorem rootCountIoo_zero (a b : R) : rootCountIoo (0 : R[X]) a b = 0 := by
  simp [rootCountIoo]

/-- A nonzero constant polynomial has zero roots in `(a, b)`. -/
@[simp]
theorem rootCountIoo_C (c : R) (a b : R) : rootCountIoo (C c) a b = 0 := by
  simp [rootCountIoo]

/-- On nonzero polynomials over an integral domain, `rootCountIoo` is additive under
multiplication. -/
theorem rootCountIoo_mul {p q : R[X]} (hp : p ≠ 0) (hq : q ≠ 0) (a b : R) :
    rootCountIoo (p * q) a b = rootCountIoo p a b + rootCountIoo q a b := by
  simp [rootCountIoo, roots_mul (mul_ne_zero hp hq)]

/-- A linear factor `X - C r` contributes `1` to `rootCountIoo` when `r ∈ (a, b)` and `0`
otherwise. -/
theorem rootCountIoo_X_sub_C (r a b : R) :
    rootCountIoo (X - C r) a b = if a < r ∧ r < b then 1 else 0 := by
  classical
  rw [rootCountIoo, roots_X_sub_C, ← Multiset.cons_zero, Multiset.countP_cons,
    Multiset.countP_zero]
  split_ifs <;> rfl

/-- A nonzero polynomial has `rootCountIoo p a b = 0` if and only if it vanishes nowhere on
`Set.Ioo a b`. -/
theorem rootCountIoo_eq_zero_iff {p : R[X]} (hp : p ≠ 0) {a b : R} :
    rootCountIoo p a b = 0 ↔ ∀ x ∈ Set.Ioo a b, p.eval x ≠ 0 := by
  simp only [rootCountIoo, Multiset.countP_eq_zero, mem_roots hp, IsRoot.def, Set.mem_Ioo,
    not_and]
  exact ⟨fun h x hx hpx ↦ h x hpx hx.1 hx.2, fun h x hpx hax hxb ↦ h x ⟨hax, hxb⟩ hpx⟩

end OrderedCommRing

section RealClosed

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [DecidableRel ((· < ·) : R → R → Prop)]

private lemma even_rootCountIoo_iff_mul_pos_aux :
    ∀ (n : ℕ) (p : R[X]), p.natDegree = n → ∀ {a b : R}, a < b → p.eval a * p.eval b ≠ 0 →
      (Even (rootCountIoo p a b) ↔ 0 < p.eval a * p.eval b)
  | n, p, hdeg, a, b, hab, hab_ne => by
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hab_ne
    have ha0 : p.eval a ≠ 0 := left_ne_zero_of_mul hab_ne
    have hb0 : p.eval b ≠ 0 := right_ne_zero_of_mul hab_ne
    by_cases hroots : ∀ x ∈ Set.Ioo a b, p.eval x ≠ 0
    · have hzero : rootCountIoo p a b = 0 := (rootCountIoo_eq_zero_iff hp0).mpr hroots
      have hno : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0 := by
        intro x hx
        rcases eq_or_lt_of_le hx.1 with rfl | hax
        · exact ha0
        · rcases eq_or_lt_of_le hx.2 with rfl | hxb
          · exact hb0
          · exact hroots x ⟨hax, hxb⟩
      rw [hzero]
      exact ⟨fun _ ↦ p.eval_mul_pos_of_no_roots hab.le hno, fun _ ↦ Even.zero⟩
    · push Not at hroots
      obtain ⟨r, ⟨har, hrb⟩, hr0⟩ := hroots
      obtain ⟨q, hpq⟩ := dvd_iff_isRoot.mpr hr0
      have hlin0 : (X - C r : R[X]) ≠ 0 := X_sub_C_ne_zero r
      have hq0 : q ≠ 0 := by
        rintro rfl
        exact hp0 (by simpa using hpq)
      have hdeg_q : q.natDegree < n := by
        have hsum : p.natDegree = (X - C r).natDegree + q.natDegree := by
          rw [hpq, natDegree_mul hlin0 hq0]
        rw [natDegree_X_sub_C] at hsum
        omega
      have heval_a : p.eval a = (a - r) * q.eval a := by simp [hpq]
      have heval_b : p.eval b = (b - r) * q.eval b := by simp [hpq]
      have hprod_ab : (a - r) * (b - r) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr har) (sub_pos.mpr hrb)
      have hmul_eq : p.eval a * p.eval b = ((a - r) * (b - r)) * (q.eval a * q.eval b) := by
        rw [heval_a, heval_b]
        ring
      have hq_ne : q.eval a * q.eval b ≠ 0 := by
        intro hq_zero
        apply hab_ne
        rw [hmul_eq, hq_zero, mul_zero]
      have ih := even_rootCountIoo_iff_mul_pos_aux q.natDegree q rfl hab hq_ne
      have hrc : rootCountIoo p a b = rootCountIoo q a b + 1 := by
        rw [hpq, rootCountIoo_mul hlin0 hq0, rootCountIoo_X_sub_C]
        simp [har, hrb, add_comm]
      have hsign : 0 < p.eval a * p.eval b ↔ ¬ (0 < q.eval a * q.eval b) := by
        rw [hmul_eq]
        constructor
        · intro hpos hq_pos
          linarith [mul_neg_of_neg_of_pos hprod_ab hq_pos]
        · intro hnot_pos
          have hq_neg : q.eval a * q.eval b < 0 :=
            lt_of_le_of_ne (not_lt.mp hnot_pos) hq_ne
          exact mul_pos_of_neg_of_neg hprod_ab hq_neg
      rw [hrc, Nat.even_add_one, ih, hsign]
termination_by n _ => n

/-- Over any real closed ordered field, a polynomial `p` nonvanishing at the endpoints of `(a, b)`
(`a < b`) has an even number of roots in `(a, b)` counted with multiplicity if and only if
`0 < p.eval a * p.eval b`. -/
theorem even_rootCountIoo_iff_mul_pos (p : R[X]) {a b : R} (hab : a < b)
    (hne : p.eval a * p.eval b ≠ 0) :
    Even (rootCountIoo p a b) ↔ 0 < p.eval a * p.eval b :=
  even_rootCountIoo_iff_mul_pos_aux p.natDegree p rfl hab hne

/-- Over any real closed ordered field, a polynomial `p` nonvanishing at the endpoints of `(a, b)`
(`a < b`) has an odd number of roots in `(a, b)` counted with multiplicity if and only if
`p.eval a * p.eval b < 0`. -/
theorem odd_rootCountIoo_iff_mul_neg (p : R[X]) {a b : R} (hab : a < b)
    (hne : p.eval a * p.eval b ≠ 0) :
    Odd (rootCountIoo p a b) ↔ p.eval a * p.eval b < 0 := by
  rw [← Nat.not_even_iff_odd, even_rootCountIoo_iff_mul_pos p hab hne]
  exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) hne, fun h ↦ not_lt.mpr h.le⟩

example : Odd (rootCountIoo ((X - C (1 : ℝ)) ^ 2 * (X - C 2)) 0 3) := by
  have hlt : (0 : ℝ) < 3 := by norm_num
  have hneg : (((X - C (1 : ℝ)) ^ 2 * (X - C 2)).eval 0) *
      (((X - C (1 : ℝ)) ^ 2 * (X - C 2)).eval 3) < 0 := by
    norm_num
  exact (odd_rootCountIoo_iff_mul_neg _ hlt hneg.ne).mpr hneg

end RealClosed

end PaperLib.Polynomial
