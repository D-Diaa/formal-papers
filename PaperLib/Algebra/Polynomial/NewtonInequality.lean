/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import TauCeti.Algebra.Polynomial.Rolle

import PaperLib.Algebra.Polynomial.DerivativeSplits
import TauCeti.FieldTheory.RealClosure.AbstractRolle

/-!
# Binomial-Weighted Polynomials, Reflection Splitting, and Newton's Inequality

This module develops binomial-weighted univariate polynomials, splitting preservation under
polynomial reflection and reversal, and Newton's inequality for split polynomials over ordered
fields satisfying the polynomial Rolle property (and in particular over ordered real closed fields
such as `ℝ`):

1. **Binomial-weighted polynomials (`PaperLib.Polynomial.binomPoly`)**:
   given `a : Fin (n + 1) → R` over any semiring `R`, `PaperLib.Polynomial.binomPoly n a` is the
   polynomial $\sum_{i=0}^n \binom{n}{i} a_i X^i$. Its coefficients, degree bounds, formal
   derivative
   (`derivative (binomPoly (n + 1) a) = C (n + 1 : R) * binomPoly n (fun i ↦ a i.succ)`), and
   order-`n` reflection (`reflect n (binomPoly n a) = binomPoly n (a ∘ Fin.rev)`) satisfy clean
   algebraic identities, and over any characteristic-zero field every polynomial of degree at most
   `n` is recovered from its binomial-normalized coefficients
   (`PaperLib.Polynomial.binomPoly_div_choose_eq`).
2. **Splitting under reflection and reversal**:
   if `p : R[X]` splits over a field `R` and `p.natDegree ≤ n`, then `p.reflect n` splits over `R`
   (`PaperLib.Polynomial.Splits.reflect`), and in particular `p.reverse` splits
   (`PaperLib.Polynomial.Splits.reverse_of_field`).
3. **Newton's inequality and ultra-log-concavity of split polynomials**:
   combining `Polynomial.discr_nonneg_of_splits` and `Polynomial.discr_quadratic` in degree `2` with
   induction via `Polynomial.Splits.derivative_of_polynomialRolle` and
   `PaperLib.Polynomial.Splits.reflect` establishes `a_{j-1} a_{j+1} ≤ a_j^2` whenever
   `binomPoly n a` splits (`PaperLib.Polynomial.Splits.mul_le_sq_of_binomPoly_of_polynomialRolle`,
   `PaperLib.Polynomial.Splits.mul_le_sq_of_binomPoly`), hence `IsLogConcaveFin a` and
   `IsUltraLogConcaveFin (fun i : Fin (n + 1) ↦ p.coeff i)`
   (`PaperLib.Polynomial.Splits.isUltraLogConcaveFin_coeff`).
4. **Positive and sharpness examples**:
   concrete examples over `ℝ` verify that `1 + 12 * X + X ^ 2 = binomPoly 2 ![1, 6, 1]` splits and
   has log-concave binomial coefficients, whereas `1 + X ^ 2 = binomPoly 2 ![1, 0, 1]` does not
   split over `ℝ` and violates Newton's inequality at `j = 1`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Polynomial.binomPoly`: the order-`n` binomial-weighted polynomial
  $\sum_{i=0}^n \binom{n}{i} a_i X^i$.

## Main results

* `PaperLib.Polynomial.coeff_binomPoly`, `PaperLib.Polynomial.natDegree_binomPoly_le`,
  `PaperLib.Polynomial.derivative_binomPoly`, `PaperLib.Polynomial.reflect_binomPoly`,
  `PaperLib.Polynomial.binomPoly_div_choose_eq`: coefficient, degree, derivative, reflection, and
  characteristic-zero inversion calculus for `binomPoly`.
* `PaperLib.Polynomial.Splits.reflect`, `PaperLib.Polynomial.Splits.reverse_of_field`:
  splitting preservation under polynomial reflection and reversal over fields.
* `PaperLib.Polynomial.Splits.mul_le_sq_of_binomPoly_of_polynomialRolle`,
  `PaperLib.Polynomial.Splits.mul_le_sq_of_binomPoly`,
  `PaperLib.Polynomial.Splits.isLogConcaveFin_of_binomPoly_of_polynomialRolle`,
  `PaperLib.Polynomial.Splits.isLogConcaveFin_of_binomPoly`: Newton's inequality and log-concavity
  of binomial-normalized coefficients over Rolle fields and ordered real closed fields.
* `PaperLib.Polynomial.Splits.isUltraLogConcaveFin_coeff_of_polynomialRolle`,
  `PaperLib.Polynomial.Splits.isUltraLogConcaveFin_coeff`,
  `PaperLib.Polynomial.Splits.isLogConcaveFin_coeff_of_isRealClosed`: ultra-log-concavity and
  log-concavity of the coefficient sequence of split polynomials.
* `PaperLib.Polynomial.splits_binomPoly_fin2_one_six_one`,
  `PaperLib.Polynomial.not_splits_binomPoly_fin2_one_zero_one`: positive and sharpness examples
  over `ℝ`.

## References

* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  §2.22 (Theorem 51).
* R. P. Stanley, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry*,
  Ann. New York Acad. Sci. **576** (1989), 500--535.
-/

public section

open _root_.Polynomial

namespace PaperLib.Polynomial

/-! ### Binomial-weighted polynomials and derivative-reflection calculus -/

section BinomPoly

/-- The binomial-weighted polynomial $\sum_{i=0}^n \binom{n}{i} a_i X^i \in R[X]$ attached to a
finite sequence `a : Fin (n + 1) → R` over a semiring `R`. -/
noncomputable def binomPoly {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 1) → R) : R[X] :=
  ∑ i : Fin (n + 1), C ((n.choose i.1 : R) * a i) * X ^ i.1

/-- Definitional sum expansion of `PaperLib.Polynomial.binomPoly`. -/
lemma binomPoly_def {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 1) → R) :
    binomPoly n a = ∑ i : Fin (n + 1), C ((n.choose i.1 : R) * a i) * X ^ i.1 := by
  rfl

/-- Coefficient formula for `Polynomial.binomPoly n a` at any degree `k : ℕ`. -/
@[simp, grind =]
theorem coeff_binomPoly {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 1) → R) (k : ℕ) :
    (binomPoly n a).coeff k = if hk : k < n + 1 then (n.choose k : R) * a ⟨k, hk⟩ else 0 := by
  rw [binomPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hne
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    omega

/-- Coefficient of `Polynomial.binomPoly n a` at an index `i : Fin (n + 1)`. -/
theorem coeff_binomPoly_fin {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 1) → R)
    (i : Fin (n + 1)) :
    (binomPoly n a).coeff i.1 = (n.choose i.1 : R) * a i := by
  rw [coeff_binomPoly]
  split_ifs with hk
  · rfl
  · exact absurd i.2 hk

/-- Coefficients of `Polynomial.binomPoly n a` vanish strictly above degree `n`. -/
theorem coeff_binomPoly_of_gt {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 1) → R) {k : ℕ}
    (hk : n < k) : (binomPoly n a).coeff k = 0 := by
  rw [coeff_binomPoly]
  split_ifs with hk'
  · omega
  · rfl

/-- Explicit formula for `Polynomial.binomPoly 0 a`. -/
theorem binomPoly_zero {R : Type*} [Semiring R] (a : Fin 1 → R) :
    binomPoly 0 a = C (a 0) := by
  simp [binomPoly_def]

/-- Explicit formula for `Polynomial.binomPoly 1 a`. -/
theorem binomPoly_one {R : Type*} [Semiring R] (a : Fin 2 → R) :
    binomPoly 1 a = C (a 0) + C (a 1) * X := by
  rw [binomPoly_def, Fin.sum_univ_two]
  simp

/-- Explicit formula for `Polynomial.binomPoly 2 a`. -/
theorem binomPoly_two {R : Type*} [Semiring R] (a : Fin 3 → R) :
    binomPoly 2 a = C (a 0) + C ((2 : R) * a 1) * X + C (a 2) * X ^ 2 := by
  rw [binomPoly_def, Fin.sum_univ_three]
  simp [Nat.choose]

/-- Mapping a ring homomorphism across `Polynomial.binomPoly` maps the underlying sequence. -/
theorem map_binomPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ)
    (a : Fin (n + 1) → R) :
    (binomPoly n a).map f = binomPoly n (f ∘ a) := by
  ext k
  rw [coeff_map, coeff_binomPoly, coeff_binomPoly]
  split_ifs with hk
  · simp
  · simp

/-- Left multiplication by `C c` scales the sequence inside `Polynomial.binomPoly`. -/
theorem C_mul_binomPoly {R : Type*} [Semiring R] (c : R) (n : ℕ) (a : Fin (n + 1) → R) :
    C c * binomPoly n a = binomPoly n (fun i ↦ c * a i) := by
  ext k
  rw [coeff_C_mul, coeff_binomPoly, coeff_binomPoly]
  split_ifs with hk
  · rw [← mul_assoc, ← (Nat.cast_commute (n.choose k) c).eq, mul_assoc]
  · rw [mul_zero]

/-- The natural degree of `Polynomial.binomPoly n a` is at most `n`. -/
@[simp]
theorem natDegree_binomPoly_le {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 1) → R) :
    (binomPoly n a).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_binomPoly_of_gt n a hk

/-- The `WithBot ℕ` degree of `Polynomial.binomPoly n a` is at most `n`. -/
theorem degree_binomPoly_le {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 1) → R) :
    (binomPoly n a).degree ≤ n :=
  degree_le_of_natDegree_le (natDegree_binomPoly_le n a)

/-- Differentiating `Polynomial.binomPoly (n + 1) a` shifts the sequence by one step and multiplies
by `C (n + 1 : R)`. -/
@[simp]
theorem derivative_binomPoly {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 2) → R) :
    derivative (binomPoly (n + 1) a) = C (n + 1 : R) * binomPoly n (fun i ↦ a i.succ) := by
  ext k
  rw [coeff_derivative, coeff_C_mul, coeff_binomPoly, coeff_binomPoly]
  split_ifs with hk hk'
  · have hchoose : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq n k
    have hkcast : ((k : R) + 1) = ((k + 1 : ℕ) : R) := by norm_cast
    have hncast : ((n + 1 : ℕ) : R) = (n : R) + 1 := by norm_cast
    rw [hkcast, mul_assoc, ← (Nat.cast_commute (k + 1) (a ⟨k + 1, hk⟩)).eq, ← mul_assoc,
      ← Nat.cast_mul, ← hchoose, Nat.cast_mul, hncast, mul_assoc]
    rfl
  · omega
  · omega
  · simp

/-- Reflecting `Polynomial.binomPoly n a` at order `n` reverses the sequence via `Fin.rev`. -/
@[simp]
theorem reflect_binomPoly {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 1) → R) :
    reflect n (binomPoly n a) = binomPoly n (a ∘ Fin.rev) := by
  ext k
  rw [coeff_reflect, coeff_binomPoly, coeff_binomPoly]
  by_cases hk : k < n + 1
  · have hle : k ≤ n := Nat.lt_succ_iff.mp hk
    rw [revAt_le hle]
    split_ifs with hrev
    · rw [Nat.choose_symm hle]
      congr 2
      ext
      simp [Fin.rev]
    · omega
  · have hgt : n < k := by omega
    rw [revAt_eq_self_of_lt hgt]
    simp [hk]

/-- Over a characteristic-zero field, any polynomial `p` of natural degree at most `n` equals
`Polynomial.binomPoly n` applied to `i ↦ p.coeff i / (n.choose i : R)`. -/
theorem binomPoly_div_choose_eq {R : Type*} [Field R] [CharZero R] {n : ℕ} {p : R[X]}
    (hdeg : p.natDegree ≤ n) :
    binomPoly n (fun i : Fin (n + 1) ↦ p.coeff i.1 / (n.choose i.1 : R)) = p := by
  ext k
  rw [coeff_binomPoly]
  split_ifs with hk
  · have hne : (n.choose k : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp hk)).ne'
    exact mul_div_cancel₀ (p.coeff k) hne
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

end BinomPoly

/-! ### Splitting preservation under reflection and reversal -/

section SplitsReflect

private lemma splits_reflect_prod_X_sub_C {R : Type*} [Field R] (s : Multiset R) :
    (s.map (fun r : R ↦ X - C r)).prod.natDegree ≤ s.card ∧
      (reflect s.card (s.map (fun r : R ↦ X - C r)).prod).Splits := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [_root_.Polynomial.Splits.one]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hlin_deg : (X - C a).natDegree ≤ 1 := by compute_degree
    have hprod_deg : ((X - C a) * (s.map (fun r : R ↦ X - C r)).prod).natDegree ≤ s.card + 1 := by
      calc ((X - C a) * (s.map (fun r : R ↦ X - C r)).prod).natDegree
          ≤ (X - C a).natDegree + (s.map (fun r : R ↦ X - C r)).prod.natDegree := natDegree_mul_le
        _ ≤ 1 + s.card := Nat.add_le_add hlin_deg ih.1
        _ = s.card + 1 := Nat.add_comm 1 s.card
    refine ⟨hprod_deg, ?_⟩
    rw [Nat.add_comm s.card 1, reflect_mul _ _ hlin_deg ih.1]
    have hrefl_lin : (reflect 1 (X - C a)).Splits := by
      refine _root_.Polynomial.Splits.of_natDegree_le_one ?_
      exact natDegree_reflect_le.trans (max_le le_rfl hlin_deg)
    exact hrefl_lin.mul ih.2

/-- If a polynomial `p : R[X]` over a field `R` splits and has `p.natDegree ≤ n`, then its
order-`n` reflection `p.reflect n` also splits over `R`. -/
theorem Splits.reflect {R : Type*} [Field R] {p : R[X]} (hp : p.Splits) {n : ℕ}
    (hdeg : p.natDegree ≤ n) : (p.reflect n).Splits := by
  have hroots := splits_reflect_prod_X_sub_C p.roots
  have hcard : p.roots.card = p.natDegree := hp.natDegree_eq_card_roots.symm
  have hC_deg : (C p.leadingCoeff).natDegree ≤ n - p.roots.card := by simp
  have hsum : (n - p.roots.card) + p.roots.card = n := by omega
  have hprod := hp.eq_prod_roots
  rw [hprod, ← hsum, reflect_mul _ _ hC_deg hroots.1, reflect_C]
  exact (_root_.Polynomial.Splits.C_mul_X_pow p.leadingCoeff (n - p.roots.card)).mul hroots.2

/-- Over any field `R`, the polynomial reversal `p.reverse` of a split polynomial `p : R[X]`
splits over `R`. -/
theorem Splits.reverse_of_field {R : Type*} [Field R] {p : R[X]} (hp : p.Splits) :
    p.reverse.Splits := by
  have heq : p.reverse = _root_.Polynomial.reflect p.natDegree p := by
    ext k
    rw [coeff_reverse, coeff_reflect]
  rw [heq]
  exact Splits.reflect hp le_rfl

end SplitsReflect

/-! ### Newton's inequality and ultra-log-concavity -/

section NewtonInequality

private lemma splits_of_C_mul {R : Type*} [Field R] {c : R} (hc : c ≠ 0) {q : R[X]}
    (hq : (C c * q).Splits) : q.Splits := by
  have hscale : (C c⁻¹ * (C c * q)).Splits := hq.C_mul c⁻¹
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at hscale

private lemma mul_le_sq_of_binomPoly_two {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : Fin 3 → R} (h : (binomPoly 2 a).Splits) :
    a 0 * a 2 ≤ a 1 ^ 2 := by
  rcases eq_or_ne (a 2) 0 with ha2 | ha2
  · rw [ha2, mul_zero]
    exact sq_nonneg (a 1)
  · have hnonneg : 0 ≤ (binomPoly 2 a).discr := discr_nonneg_of_splits h
    have hquad : binomPoly 2 a = C (a 2) * X ^ 2 + C ((2 : R) * a 1) * X + C (a 0) := by
      rw [binomPoly_two]
      ring
    rw [hquad, discr_quadratic ha2 ((2 : R) * a 1) (a 0)] at hnonneg
    nlinarith

/-- **Newton's inequality (polynomial Rolle form)**: over any strictly linearly ordered field `R`
satisfying `TauCeti.PolynomialRolle R`, if `PaperLib.Polynomial.binomPoly n a` splits over `R`, then
`a_{j-1} * a_{j+1} ≤ a_j ^ 2` for every `1 ≤ j` with `j + 1 ≤ n`. -/
theorem Splits.mul_le_sq_of_binomPoly_of_polynomialRolle {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (hR : TauCeti.PolynomialRolle R) {n : ℕ} {a : Fin (n + 1) → R}
    (h : (binomPoly n a).Splits) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n) :
    a ⟨j - 1, by omega⟩ * a ⟨j + 1, by omega⟩ ≤ a ⟨j, by omega⟩ ^ 2 := by
  induction n generalizing j with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (by omega : 1 ≤ m) with rfl | hm2
    · obtain rfl : j = 1 := by omega
      exact mul_le_sq_of_binomPoly_two h
    · have hstep_ge_two : ∀ {b : Fin (m + 2) → R} (hb : (binomPoly (m + 1) b).Splits)
          {k : ℕ} (hk2 : 2 ≤ k) (hkm : k + 1 ≤ m + 1),
          b ⟨k - 1, by omega⟩ * b ⟨k + 1, by omega⟩ ≤ b ⟨k, by omega⟩ ^ 2 := by
        intro b hb k hk2 hkm
        have hder : (_root_.Polynomial.derivative (binomPoly (m + 1) b)).Splits :=
          _root_.Polynomial.Splits.derivative_of_polynomialRolle hR hb
        rw [derivative_binomPoly] at hder
        have hm_ne : (m + 1 : R) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
        have hb' : (binomPoly m (fun i ↦ b i.succ)).Splits := splits_of_C_mul hm_ne hder
        have hih := ih hb' (j := k - 1) (by omega) (by omega)
        have h0 : (⟨k - 1 - 1, by omega⟩ : Fin (m + 1)).succ = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h1 : (⟨k - 1 + 1, by omega⟩ : Fin (m + 1)).succ = ⟨k + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨k - 1, by omega⟩ : Fin (m + 1)).succ = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa only [h0, h1, h2] using hih
      by_cases hj2 : 2 ≤ j
      · exact hstep_ge_two h hj2 hjn
      · obtain rfl : j = 1 := by omega
        have hrefl : (binomPoly (m + 1) (a ∘ Fin.rev)).Splits := by
          rw [← reflect_binomPoly]
          exact Splits.reflect h (natDegree_binomPoly_le (m + 1) a)
        have hrev := hstep_ge_two hrefl (k := m) (by omega) (by omega)
        have hr0 : (⟨m - 1, by omega⟩ : Fin (m + 2)).rev = ⟨2, by omega⟩ :=
          Fin.ext (by dsimp [Fin.rev]; omega)
        have hr1 : (⟨m + 1, by omega⟩ : Fin (m + 2)).rev = ⟨0, by omega⟩ :=
          Fin.ext (by simp [Fin.rev])
        have hr2 : (⟨m, by omega⟩ : Fin (m + 2)).rev = ⟨1, by omega⟩ :=
          Fin.ext (by simp [Fin.rev])
        simp only [Function.comp_apply, hr0, hr1, hr2] at hrev
        simpa [mul_comm] using hrev

/-- **Newton's inequality**: over any ordered real closed field `R` (such as `ℝ`), if
`PaperLib.Polynomial.binomPoly n a` splits over `R`, then `a_{j-1} * a_{j+1} ≤ a_j ^ 2` for every
`1 ≤ j` with `j + 1 ≤ n`. -/
theorem Splits.mul_le_sq_of_binomPoly {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} {a : Fin (n + 1) → R}
    (h : (binomPoly n a).Splits) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n) :
    a ⟨j - 1, by omega⟩ * a ⟨j + 1, by omega⟩ ≤ a ⟨j, by omega⟩ ^ 2 :=
  Splits.mul_le_sq_of_binomPoly_of_polynomialRolle
    TauCeti.RealClosure.polynomialRolle_of_isRealClosed h hj1 hjn

/-- Over any strictly linearly ordered field `R` satisfying `TauCeti.PolynomialRolle R`, if
`PaperLib.Polynomial.binomPoly n a` splits over `R`, then `a` is log-concave (`IsLogConcaveFin a`).
-/
theorem Splits.isLogConcaveFin_of_binomPoly_of_polynomialRolle {R : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] (hR : TauCeti.PolynomialRolle R) {n : ℕ}
    {a : Fin (n + 1) → R} (h : (binomPoly n a).Splits) :
    IsLogConcaveFin a := by
  intro k hk
  simpa using Splits.mul_le_sq_of_binomPoly_of_polynomialRolle hR h (j := k + 1) (by omega)
    (by omega)

/-- Over any ordered real closed field `R` (such as `ℝ`), if `PaperLib.Polynomial.binomPoly n a`
splits over `R`, then `a` is log-concave (`IsLogConcaveFin a`). -/
theorem Splits.isLogConcaveFin_of_binomPoly {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} {a : Fin (n + 1) → R}
    (h : (binomPoly n a).Splits) :
    IsLogConcaveFin a :=
  Splits.isLogConcaveFin_of_binomPoly_of_polynomialRolle
    TauCeti.RealClosure.polynomialRolle_of_isRealClosed h

/-- Over any strictly linearly ordered field `R` satisfying `TauCeti.PolynomialRolle R`, the
coefficients up to degree `n` of any split polynomial `p : R[X]` with `p.natDegree ≤ n` form an
ultra-log-concave sequence of order `n`. -/
theorem Splits.isUltraLogConcaveFin_coeff_of_polynomialRolle {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (hR : TauCeti.PolynomialRolle R) {n : ℕ} {p : R[X]} (hp : p.Splits)
    (hdeg : p.natDegree ≤ n) :
    IsUltraLogConcaveFin (fun i : Fin (n + 1) ↦ p.coeff i) := by
  let a : Fin (n + 1) → R := fun i ↦ p.coeff i.1 / (n.choose i.1 : R)
  have hbinom : (binomPoly n a).Splits := by
    rwa [binomPoly_div_choose_eq hdeg]
  intro k hk
  have hnewton := Splits.mul_le_sq_of_binomPoly_of_polynomialRolle hR hbinom (j := k + 1)
    (by omega) (by omega)
  simp only [a, Nat.add_sub_cancel] at hnewton
  have hc0 : (0 : R) < (n.choose k : R) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc1 : (0 : R) < (n.choose (k + 1) : R) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : R) < (n.choose (k + 2) : R) := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos : (0 : R) ≤ (n.choose (k + 1) : R) ^ 2 * ((n.choose k : R) * (n.choose (k + 2) : R)) :=
    by positivity
  have hmul := mul_le_mul_of_nonneg_left hnewton hpos
  have hlhs :
      (n.choose (k + 1) : R) ^ 2 * ((n.choose k : R) * (n.choose (k + 2) : R)) *
          (p.coeff k / (n.choose k : R) * (p.coeff (k + 2) / (n.choose (k + 2) : R))) =
        (n.choose (k + 1) : R) ^ 2 * (p.coeff k * p.coeff (k + 2)) := by
    field_simp [hc0.ne', hc2.ne']
  have hrhs :
      (n.choose (k + 1) : R) ^ 2 * ((n.choose k : R) * (n.choose (k + 2) : R)) *
          (p.coeff (k + 1) / (n.choose (k + 1) : R)) ^ 2 =
        (n.choose k : R) * (n.choose (k + 2) : R) * p.coeff (k + 1) ^ 2 := by
    field_simp [hc1.ne']
  simpa only [hlhs, hrhs] using hmul

/-- **Newton's ultra-log-concavity theorem**: over any ordered real closed field `R` (such as `ℝ`),
the coefficients up to degree `n` of any split polynomial `p : R[X]` with `p.natDegree ≤ n` form an
ultra-log-concave sequence of order `n`. -/
theorem Splits.isUltraLogConcaveFin_coeff {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} {p : R[X]} (hp : p.Splits)
    (hdeg : p.natDegree ≤ n) :
    IsUltraLogConcaveFin (fun i : Fin (n + 1) ↦ p.coeff i) :=
  Splits.isUltraLogConcaveFin_coeff_of_polynomialRolle
    TauCeti.RealClosure.polynomialRolle_of_isRealClosed hp hdeg

/-- Over any ordered real closed field `R`, the coefficients up to degree `n` of any split
polynomial `p : R[X]` with `p.natDegree ≤ n` form a log-concave sequence. -/
theorem Splits.isLogConcaveFin_coeff_of_isRealClosed {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} {p : R[X]} (hp : p.Splits)
    (hdeg : p.natDegree ≤ n) :
    IsLogConcaveFin (fun i : Fin (n + 1) ↦ p.coeff i) :=
  (Splits.isUltraLogConcaveFin_coeff hp hdeg).isLogConcaveFin

end NewtonInequality

/-! ### Positive and sharpness examples over `ℝ` -/

section Examples

/-- Positive example over `ℝ`: the polynomial `binomPoly 2 ![1, 6, 1] = 1 + 12 * X + X ^ 2` splits
over `ℝ`, and consequently `(1, 6, 1)` is log-concave (`1 * 1 ≤ 6 ^ 2`). -/
theorem splits_binomPoly_fin2_one_six_one :
    let a : Fin 3 → ℝ := ![1, 6, 1]
    binomPoly 2 a = 1 + 12 * X + X ^ 2 ∧
      (1 + 12 * X + X ^ 2 : ℝ[X]).Splits ∧
      IsLogConcaveFin a ∧
      a 0 * a 2 ≤ a 1 ^ 2 := by
  let a : Fin 3 → ℝ := ![1, 6, 1]
  have hpoly : binomPoly 2 a = 1 + 12 * X + X ^ 2 := by
    rw [binomPoly_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, map_mul,
      map_ofNat]
    ring
  have hfac :
      (X - C (-6 + Real.sqrt 35)) * (X - C (-6 - Real.sqrt 35)) =
        (1 + 12 * X + X ^ 2 : ℝ[X]) := by
    calc
      (X - C (-6 + Real.sqrt 35)) * (X - C (-6 - Real.sqrt 35))
        = X ^ 2 + C 12 * X + (C 36 - C (Real.sqrt 35) * C (Real.sqrt 35)) := by
            simp only [map_add, map_sub, map_neg, map_ofNat]
            ring
      _ = 1 + 12 * X + X ^ 2 := by
            rw [← C_mul, Real.mul_self_sqrt (by norm_num)]
            simp only [map_ofNat]
            ring
  have hsplits : (1 + 12 * X + X ^ 2 : ℝ[X]).Splits := by
    rw [← hfac]
    exact (_root_.Polynomial.Splits.X_sub_C _).mul (_root_.Polynomial.Splits.X_sub_C _)
  have hbinom_splits : (binomPoly 2 a).Splits := by rwa [hpoly]
  exact ⟨hpoly, hsplits, Splits.isLogConcaveFin_of_binomPoly hbinom_splits,
    Splits.mul_le_sq_of_binomPoly hbinom_splits (j := 1) le_rfl le_rfl⟩

/-- Sharpness example over `ℝ`: the polynomial `binomPoly 2 ![1, 0, 1] = 1 + X ^ 2` does not split
over `ℝ`, and `(1, 0, 1)` fails Newton's inequality at `j = 1` (`0 ^ 2 < 1 * 1`). -/
theorem not_splits_binomPoly_fin2_one_zero_one :
    let a : Fin 3 → ℝ := ![1, 0, 1]
    binomPoly 2 a = 1 + X ^ 2 ∧
      ¬ (1 + X ^ 2 : ℝ[X]).Splits ∧
      a 1 ^ 2 < a 0 * a 2 ∧
      ¬ IsLogConcaveFin a := by
  let a : Fin 3 → ℝ := ![1, 0, 1]
  have hpoly : binomPoly 2 a = 1 + X ^ 2 := by
    rw [binomPoly_two]
    simp [a]
  have hnsplits : ¬ (1 + X ^ 2 : ℝ[X]).Splits := by
    rw [add_comm]
    exact not_splits_X_sq_add_one_real
  have hfail : a 1 ^ 2 < a 0 * a 2 := by
    simp [a]
  have hnlc : ¬ IsLogConcaveFin a := by
    intro hlc
    have h0 := hlc 0 (by omega)
    exact not_lt_of_ge h0 hfail
  exact ⟨hpoly, hnsplits, hfail, hnlc⟩

end Examples

end PaperLib.Polynomial
