module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import TauCeti.Algebra.Polynomial.XPow.SubC

/-!
# Linear-Fractional (Möbius) Transformations of Minimal Polynomials

This module develops homogeneous Möbius polynomial transforms
(`PaperLib.Polynomial.mobiusTransformBounded`, `PaperLib.Polynomial.mobiusTransform`),
linear-fractional images (`PaperLib.Algebra.mobiusEval`) in arbitrary (possibly noncommutative)
unital algebras, and the exact minimal-polynomial formula under invertible `GL₂(K)`
linear-fractional transformations, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.mobiusTransformBounded`: degree-`N` homogeneous Möbius transform sending
  `p : R[X]` to
  `∑ j ∈ Finset.range (N + 1), C (p.coeff j) * (C d * X - C b) ^ j * (-C c * X + C a) ^ (N - j)`.
* `PaperLib.Polynomial.mobiusTransform`: intrinsic-degree homogeneous Möbius transform
  `mobiusTransformBounded a b c d p.natDegree p`.
* `PaperLib.Algebra.mobiusEval`: linear-fractional image
  `(algebraMap R A a * x + algebraMap R A b) *`
  `Ring.inverse (algebraMap R A c * x + algebraMap R A d)` in any unital `R`-algebra `A`.

## Main results

* `PaperLib.Polynomial.mobiusTransformBounded_map`,
  `PaperLib.Polynomial.natDegree_mobiusTransformBounded_le`,
  `PaperLib.Polynomial.coeff_mobiusTransformBounded_self`: linearity, base change, degree bound,
  and top-degree coefficient formula, together with specializations `mobiusTransform_id`,
  `mobiusTransform_reverse`, `mobiusTransform_shift`, and `mobiusTransform_scale`.
* `PaperLib.Algebra.aeval_mobiusTransformBounded_mul_pow`,
  `PaperLib.Algebra.mobiusEval_inv_restore`: commutation identities, clearing-denominators
  evaluation identity, and inverse restoration law.
* `PaperLib.IntermediateField.adjoin_mobiusEval_eq`,
  `PaperLib.minpoly.isIntegral_mobiusEval_iff`, `PaperLib.minpoly.mobiusEval`,
  `PaperLib.minpoly.natDegree_mobiusEval`: simple intermediate field invariance, integrality
  equivalence, exact minimal-polynomial formula, and unconditional degree invariance, plus the
  concrete `ℚ`-algebra example `PaperLib.minpoly.adjoinRoot_X_sq_add_one_mobiusEval_rat`.

## References

* D. A. Cox, *Galois Theory*, 2nd ed., John Wiley & Sons, 2012, doi:10.1002/9781118218457.
* S. Lang, *Algebra*, Graduate Texts in Mathematics, vol. 211, 3rd ed., Springer, 2002,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* R. Lidl and H. Niederreiter, *Introduction to Finite Fields and their Applications*, Cambridge
  University Press, 1994, doi:10.1017/cbo9781139172769.
-/

public section

open Polynomial
open scoped IntermediateField

namespace PaperLib

namespace Polynomial

section MobiusTransform

variable {R : Type*} [CommRing R]

/-- The degree-`N` homogeneous Möbius polynomial transform of `p : R[X]` with coefficients
`(a, b, c, d) : R⁴`, sending `p` to
`∑ j ∈ Finset.range (N + 1), C (p.coeff j) * (C d * X - C b) ^ j * (-C c * X + C a) ^ (N - j)`. -/
@[expose]
noncomputable def mobiusTransformBounded (a b c d : R) (N : ℕ) (p : R[X]) : R[X] :=
  ∑ j ∈ Finset.range (N + 1), C (p.coeff j) * (C d * X - C b) ^ j * (-C c * X + C a) ^ (N - j)

/-- Definitional finite-sum expansion of `PaperLib.Polynomial.mobiusTransformBounded`. -/
theorem mobiusTransformBounded_def (a b c d : R) (N : ℕ) (p : R[X]) :
    mobiusTransformBounded a b c d N p =
      ∑ j ∈ Finset.range (N + 1),
        C (p.coeff j) * (C d * X - C b) ^ j * (-C c * X + C a) ^ (N - j) :=
  rfl

/-- The degree-`N` homogeneous Möbius transform sends `0` to `0`. -/
@[simp, grind =]
theorem mobiusTransformBounded_zero (a b c d : R) (N : ℕ) :
    mobiusTransformBounded a b c d N 0 = 0 := by
  simp [mobiusTransformBounded_def]

/-- The degree-`N` homogeneous Möbius transform is additive in the polynomial argument. -/
@[simp, grind =]
theorem mobiusTransformBounded_add (a b c d : R) (N : ℕ) (p q : R[X]) :
    mobiusTransformBounded a b c d N (p + q) =
      mobiusTransformBounded a b c d N p + mobiusTransformBounded a b c d N q := by
  simp only [mobiusTransformBounded_def, coeff_add, C_add, add_mul, Finset.sum_add_distrib]

/-- The degree-`N` homogeneous Möbius transform preserves negation in the polynomial argument. -/
@[simp, grind =]
theorem mobiusTransformBounded_neg (a b c d : R) (N : ℕ) (p : R[X]) :
    mobiusTransformBounded a b c d N (-p) = -mobiusTransformBounded a b c d N p := by
  simp only [mobiusTransformBounded_def, coeff_neg, C_neg, neg_mul, Finset.sum_neg_distrib]

/-- The degree-`N` homogeneous Möbius transform preserves subtraction in the polynomial
argument. -/
@[simp, grind =]
theorem mobiusTransformBounded_sub (a b c d : R) (N : ℕ) (p q : R[X]) :
    mobiusTransformBounded a b c d N (p - q) =
      mobiusTransformBounded a b c d N p - mobiusTransformBounded a b c d N q := by
  rw [sub_eq_add_neg, mobiusTransformBounded_add, mobiusTransformBounded_neg, sub_eq_add_neg]

/-- The degree-`N` homogeneous Möbius transform commutes with multiplication by a constant
polynomial `C r`. -/
@[simp, grind =]
theorem mobiusTransformBounded_C_mul (a b c d r : R) (N : ℕ) (p : R[X]) :
    mobiusTransformBounded a b c d N (C r * p) = C r * mobiusTransformBounded a b c d N p := by
  simp only [mobiusTransformBounded_def, coeff_C_mul, C_mul, mul_assoc, Finset.mul_sum]

/-- The degree-`N` homogeneous Möbius transform commutes with scalar multiplication by `r : R`. -/
@[simp, grind =]
theorem mobiusTransformBounded_smul (a b c d r : R) (N : ℕ) (p : R[X]) :
    mobiusTransformBounded a b c d N (r • p) = r • mobiusTransformBounded a b c d N p := by
  rw [smul_eq_C_mul, mobiusTransformBounded_C_mul, smul_eq_C_mul]

/-- The degree-`N` homogeneous Möbius transform of a constant polynomial `C r` equals
`C r * (-C c * X + C a) ^ N`. -/
@[simp, grind =]
theorem mobiusTransformBounded_C (a b c d r : R) (N : ℕ) :
    mobiusTransformBounded a b c d N (C r) = C r * (-C c * X + C a) ^ N := by
  rw [mobiusTransformBounded_def, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [coeff_C, hj]
  · simp

/-- At degree bound `0`, `PaperLib.Polynomial.mobiusTransformBounded` extracts the constant term
`C (p.coeff 0)`. -/
@[simp, grind =]
theorem mobiusTransformBounded_zero_bound (a b c d : R) (p : R[X]) :
    mobiusTransformBounded a b c d 0 p = C (p.coeff 0) := by
  simp [mobiusTransformBounded_def]

/-- `PaperLib.Polynomial.mobiusTransformBounded` depends only on the coefficients of `p` up to
degree `N`. -/
theorem mobiusTransformBounded_congr (a b c d : R) {N : ℕ} {p q : R[X]}
    (h : ∀ j ≤ N, p.coeff j = q.coeff j) :
    mobiusTransformBounded a b c d N p = mobiusTransformBounded a b c d N q := by
  rw [mobiusTransformBounded_def, mobiusTransformBounded_def]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Mapping the coefficients of `PaperLib.Polynomial.mobiusTransformBounded a b c d N p` along a
ring homomorphism `f : R →+* S` commutes with the transform. -/
@[simp, grind =]
theorem mobiusTransformBounded_map {S : Type*} [CommRing S] (f : R →+* S)
    (a b c d : R) (N : ℕ) (p : R[X]) :
    (mobiusTransformBounded a b c d N p).map f =
      mobiusTransformBounded (f a) (f b) (f c) (f d) N (p.map f) := by
  rw [mobiusTransformBounded_def, mobiusTransformBounded_def, _root_.Polynomial.map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [coeff_map]

private lemma natDegree_C_mul_X_sub_C_le (r s : R) :
    (C r * X - C s).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C s).le.trans (Nat.zero_le 1)))
  simpa using natDegree_C_mul_X_pow_le r 1

private lemma natDegree_C_mul_X_sub_C_pow_le (r s : R) (k : ℕ) :
    ((C r * X - C s) ^ k).natDegree ≤ k :=
  natDegree_pow_le.trans
    ((Nat.mul_le_mul_left k (natDegree_C_mul_X_sub_C_le r s)).trans (Nat.mul_one k).le)

private lemma coeff_mul_add_of_natDegree_le {p q : R[X]} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨u, v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    have hne' : ¬ (u = m ∧ v = n) := fun ⟨hu, hv⟩ ↦ hne (Prod.ext hu hv)
    by_cases hu : m < u
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hu), zero_mul]
    · have hv : n < v := by omega
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt hv), mul_zero]
  · simp

private lemma coeff_C_mul_X_sub_C_pow_self (r s : R) (k : ℕ) :
    ((C r * X - C s) ^ k).coeff k = r ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hc1 : (C r * X - C s).coeff 1 = r := by simp
    rw [pow_succ, coeff_mul_add_of_natDegree_le (natDegree_C_mul_X_sub_C_pow_le r s m)
      (natDegree_C_mul_X_sub_C_le r s), ih, hc1, pow_succ]

/-- The degree-`N` homogeneous Möbius transform of any polynomial `p : R[X]` has degree at most
`N`. -/
theorem natDegree_mobiusTransformBounded_le (a b c d : R) (N : ℕ) (p : R[X]) :
    (mobiusTransformBounded a b c d N p).natDegree ≤ N := by
  rw [mobiusTransformBounded_def]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hrew : (-C c * X + C a : R[X]) = C (-c) * X - C (-a) := by simp [sub_eq_add_neg]
  rw [hrew]
  calc (C (p.coeff j) * (C d * X - C b) ^ j * (C (-c) * X - C (-a)) ^ (N - j)).natDegree
      ≤ (C (p.coeff j) * (C d * X - C b) ^ j).natDegree +
          ((C (-c) * X - C (-a)) ^ (N - j)).natDegree := natDegree_mul_le
    _ ≤ j + (N - j) :=
        add_le_add ((natDegree_C_mul_le _ _).trans (natDegree_C_mul_X_sub_C_pow_le d b j))
          (natDegree_C_mul_X_sub_C_pow_le (-c) (-a) (N - j))
    _ = N := Nat.add_sub_of_le hj'

/-- Explicit top-degree `X ^ N` coefficient of
`PaperLib.Polynomial.mobiusTransformBounded a b c d N p`. -/
theorem coeff_mobiusTransformBounded_self (a b c d : R) (N : ℕ) (p : R[X]) :
    (mobiusTransformBounded a b c d N p).coeff N =
      ∑ j ∈ Finset.range (N + 1), p.coeff j * d ^ j * (-c) ^ (N - j) := by
  rw [mobiusTransformBounded_def, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hrew : (-C c * X + C a : R[X]) = C (-c) * X - C (-a) := by simp [sub_eq_add_neg]
  have hmul := coeff_mul_add_of_natDegree_le (natDegree_C_mul_X_sub_C_pow_le d b j)
    (natDegree_C_mul_X_sub_C_pow_le (-c) (-a) (N - j))
  rw [Nat.add_sub_of_le hj'] at hmul
  rw [hrew, mul_assoc, coeff_C_mul, hmul, coeff_C_mul_X_sub_C_pow_self,
    coeff_C_mul_X_sub_C_pow_self, mul_assoc]

/-- The intrinsic-degree homogeneous Möbius polynomial transform of `p : R[X]`, specializing
`PaperLib.Polynomial.mobiusTransformBounded` at `N = p.natDegree`. -/
@[expose]
noncomputable def mobiusTransform (a b c d : R) (p : R[X]) : R[X] :=
  mobiusTransformBounded a b c d p.natDegree p

/-- Definitional expansion of `PaperLib.Polynomial.mobiusTransform` in terms of
`PaperLib.Polynomial.mobiusTransformBounded`. -/
theorem mobiusTransform_def (a b c d : R) (p : R[X]) :
    mobiusTransform a b c d p = mobiusTransformBounded a b c d p.natDegree p :=
  rfl

/-- The intrinsic-degree homogeneous Möbius transform sends `0` to `0`. -/
@[simp, grind =]
theorem mobiusTransform_zero (a b c d : R) : mobiusTransform a b c d 0 = 0 := by
  simp [mobiusTransform_def]

/-- The intrinsic-degree homogeneous Möbius transform fixes every constant polynomial `C r`. -/
@[simp, grind =]
theorem mobiusTransform_C (a b c d r : R) : mobiusTransform a b c d (C r) = C r := by
  rw [mobiusTransform_def, natDegree_C, mobiusTransformBounded_zero_bound, coeff_C_zero]

/-- For every `p : R[X]` with `p.natDegree ≤ N`, `(a, b, c, d) = (1, 0, 0, 1)` acts as the
identity under `PaperLib.Polynomial.mobiusTransformBounded`. -/
theorem mobiusTransformBounded_id {N : ℕ} {p : R[X]} (hp : p.natDegree ≤ N) :
    mobiusTransformBounded 1 0 0 1 N p = p := by
  rw [mobiusTransformBounded_def]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      C (p.coeff j) * (C (1 : R) * X - C 0) ^ j * (-C (0 : R) * X + C 1) ^ (N - j) =
        C (p.coeff j) * X ^ j := fun j _ ↦ by simp
  rw [Finset.sum_congr rfl hterm]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

/-- `PaperLib.Polynomial.mobiusTransform 1 0 0 1` is the identity on `R[X]`. -/
theorem mobiusTransform_id (p : R[X]) : mobiusTransform 1 0 0 1 p = p :=
  mobiusTransformBounded_id le_rfl

/-- For every `p : R[X]` with `p.natDegree ≤ N`, `(a, b, c, d) = (0, -1, -1, 0)` recovers
`p.reflect N` under `PaperLib.Polynomial.mobiusTransformBounded`. -/
theorem mobiusTransformBounded_reflect {N : ℕ} {p : R[X]} (hp : p.natDegree ≤ N) :
    mobiusTransformBounded 0 (-1) (-1) 0 N p = p.reflect N := by
  rw [mobiusTransformBounded_def]
  ext k
  rw [finsetSum_coeff, coeff_reflect]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      (C (p.coeff j) * (C (0 : R) * X - C (-1)) ^ j * (-C (-1 : R) * X + C 0) ^ (N - j)).coeff k =
        if k = N - j then p.coeff j else 0 := fun j _ ↦ by simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ≤ N
  · rw [revAt_le hk, Finset.sum_eq_single (N - k)]
    · simp [Nat.sub_sub_self hk]
    · intro j hj hne
      have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne' : k ≠ N - j := fun h ↦ hne (by omega)
      simp [hne']
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [revAt_eq_self_of_lt (not_le.mp hk),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt (not_le.mp hk))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : k ≠ N - j := by omega
    simp [hne]

/-- `PaperLib.Polynomial.mobiusTransform 0 (-1) (-1) 0` recovers the formal reversal
`p.reverse`. -/
@[simp, grind =]
theorem mobiusTransform_reverse (p : R[X]) : mobiusTransform 0 (-1) (-1) 0 p = p.reverse :=
  mobiusTransformBounded_reflect le_rfl

/-- For every `p : R[X]` with `p.natDegree ≤ N`, `(a, b, c, d) = (1, b, 0, 1)` recovers the
coordinate shift `p.comp (X - C b)`. -/
theorem mobiusTransformBounded_shift (b : R) {N : ℕ} {p : R[X]} (hp : p.natDegree ≤ N) :
    mobiusTransformBounded 1 b 0 1 N p = p.comp (X - C b) := by
  rw [mobiusTransformBounded_def, comp_eq_aeval]
  conv_rhs => rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- `PaperLib.Polynomial.mobiusTransform 1 b 0 1 p` equals `p.comp (X - C b)`. -/
@[simp, grind =]
theorem mobiusTransform_shift (b : R) (p : R[X]) :
    mobiusTransform 1 b 0 1 p = p.comp (X - C b) :=
  mobiusTransformBounded_shift b le_rfl

/-- `PaperLib.Polynomial.mobiusTransform a 0 0 1 p` recovers the root-scaled polynomial
`p.scaleRoots a`. -/
theorem mobiusTransform_scale (a : R) (p : R[X]) :
    mobiusTransform a 0 0 1 p = p.scaleRoots a := by
  rw [mobiusTransform_def, mobiusTransformBounded_def]
  ext k
  rw [finsetSum_coeff, coeff_scaleRoots]
  have hterm : ∀ j ∈ Finset.range (p.natDegree + 1),
      (C (p.coeff j) * (C (1 : R) * X - C 0) ^ j *
        (-C (0 : R) * X + C a) ^ (p.natDegree - j)).coeff k =
        if k = j then p.coeff j * a ^ (p.natDegree - j) else 0 := by
    intro j _
    have hrew : C (p.coeff j) * (C (1 : R) * X - C 0) ^ j *
        (-C (0 : R) * X + C a) ^ (p.natDegree - j) =
        C (p.coeff j * a ^ (p.natDegree - j)) * X ^ j := by
      simp only [C_1, one_mul, C_0, sub_zero, neg_zero, zero_mul, zero_add, ← C_pow, C_mul]
      ring
    rw [hrew, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ≤ p.natDegree
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk), zero_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : k ≠ j := by omega
    simp [hne]

end MobiusTransform

section MobiusTransformField

/-- When `c = 0`, the degree-`N` coefficient of
`PaperLib.Polynomial.mobiusTransformBounded a b 0 d N p` is `p.coeff N * d ^ N`. -/
theorem coeff_mobiusTransformBounded_self_of_eq_zero {K : Type*} [Field K]
    (a b d : K) (N : ℕ) (p : K[X]) :
    (mobiusTransformBounded a b 0 d N p).coeff N = p.coeff N * d ^ N := by
  rw [coeff_mobiusTransformBounded_self, Finset.sum_eq_single N]
  · simp
  · intro j hj hne
    have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpos : N - j ≠ 0 := by omega
    simp [zero_pow hpos]
  · simp

/-- Over a field `K`, when `c ≠ 0` and `p.natDegree ≤ N`, the degree-`N` coefficient of
`PaperLib.Polynomial.mobiusTransformBounded a b c d N p` equals `(-c) ^ N * p.eval (-d / c)`. -/
theorem coeff_mobiusTransformBounded_self_of_ne_zero {K : Type*} [Field K]
    (a b : K) {c : K} (hc : c ≠ 0) (d : K) {N : ℕ} {p : K[X]} (hp : p.natDegree ≤ N) :
    (mobiusTransformBounded a b c d N p).coeff N = (-c) ^ N * p.eval (-d / c) := by
  rw [coeff_mobiusTransformBounded_self, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (-c) ^ N = (-c) ^ j * (-c) ^ (N - j) := by rw [← pow_add, Nat.add_sub_of_le hj']
  have hdiv : (-c) ^ j * (-d / c) ^ j = d ^ j := by
    rw [← mul_pow]; congr 1; field_simp [hc]
  calc p.coeff j * d ^ j * (-c) ^ (N - j)
      = p.coeff j * ((-c) ^ j * (-d / c) ^ j) * (-c) ^ (N - j) := by rw [hdiv]
    _ = ((-c) ^ j * (-c) ^ (N - j)) * (p.coeff j * (-d / c) ^ j) := by ring
    _ = (-c) ^ N * (p.coeff j * (-d / c) ^ j) := by rw [← hpow]

end MobiusTransformField

end Polynomial

namespace Algebra

open PaperLib.Polynomial

section MobiusEval

/-- The linear-fractional (Möbius) image
`(algebraMap R A a * x + algebraMap R A b) * Ring.inverse (algebraMap R A c * x + algebraMap R A d)`
of an element `x : A` in a (possibly noncommutative) unital `R`-algebra `A`. -/
@[expose]
noncomputable def mobiusEval {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (a b c d : R) (x : A) : A :=
  (algebraMap R A a * x + algebraMap R A b) *
    Ring.inverse (algebraMap R A c * x + algebraMap R A d)

/-- Definitional expansion of `PaperLib.Algebra.mobiusEval`. -/
theorem mobiusEval_def {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (a b c d : R) (x : A) :
    mobiusEval a b c d x =
      (algebraMap R A a * x + algebraMap R A b) *
        Ring.inverse (algebraMap R A c * x + algebraMap R A d) :=
  rfl

/-- In a division `R`-algebra `D`, `PaperLib.Algebra.mobiusEval` simplifies to multiplication by
`(algebraMap R D c * x + algebraMap R D d)⁻¹`. -/
@[simp, grind =]
theorem mobiusEval_divisionRing {R D : Type*} [CommSemiring R] [DivisionRing D] [Algebra R D]
    (a b c d : R) (x : D) :
    mobiusEval a b c d x =
      (algebraMap R D a * x + algebraMap R D b) * (algebraMap R D c * x + algebraMap R D d)⁻¹ := by
  rw [mobiusEval_def, Ring.inverse_eq_inv]

/-- In a commutative field `R`-algebra `L`, `PaperLib.Algebra.mobiusEval` is the quotient
`(algebraMap R L a * x + algebraMap R L b) / (algebraMap R L c * x + algebraMap R L d)`. -/
theorem mobiusEval_field {R L : Type*} [CommSemiring R] [Field L] [Algebra R L]
    (a b c d : R) (x : L) :
    mobiusEval a b c d x =
      (algebraMap R L a * x + algebraMap R L b) / (algebraMap R L c * x + algebraMap R L d) := by
  rw [mobiusEval_divisionRing, div_eq_mul_inv]

end MobiusEval

section MobiusCommRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma commute_ringInverse_right {u v : A} (h : Commute u v) :
    Commute u (Ring.inverse v) := by
  by_cases hv : IsUnit v
  · obtain ⟨v₀, rfl⟩ := hv
    rw [Ring.inverse_unit]
    exact h.units_inv_right
  · rw [Ring.inverse_non_unit _ hv]
    exact Commute.zero_right u

private lemma commute_self_ringInverse (v : A) : Commute v (Ring.inverse v) :=
  commute_ringInverse_right (Commute.refl v)

/-- Every element `x : A` commutes with `algebraMap R A c * x + algebraMap R A d`. -/
theorem commute_self_affine_algebraMap (c d : R) (x : A) :
    Commute x (algebraMap R A c * x + algebraMap R A d) :=
  ((Algebra.commute_algebraMap_right c x).mul_right (Commute.refl x)).add_right
    (Algebra.commute_algebraMap_right d x)

/-- Any two `R`-affine expressions in the same element `x : A` commute in `A`. -/
theorem commute_affine_algebraMap (a b c d : R) (x : A) :
    Commute (algebraMap R A a * x + algebraMap R A b)
      (algebraMap R A c * x + algebraMap R A d) :=
  ((Algebra.commute_algebraMap_left a _).mul_left
    (commute_self_affine_algebraMap c d x)).add_left (Algebra.commute_algebraMap_left b _)

/-- An `R`-affine expression in `x : A` commutes with `Ring.inverse` of any `R`-affine expression
in `x`. -/
theorem commute_affine_ringInverse (a b c d : R) (x : A) :
    Commute (algebraMap R A a * x + algebraMap R A b)
      (Ring.inverse (algebraMap R A c * x + algebraMap R A d)) :=
  commute_ringInverse_right (commute_affine_algebraMap a b c d x)

/-- `x : A` commutes with `Ring.inverse (algebraMap R A c * x + algebraMap R A d)`. -/
theorem commute_self_ringInverse_affine (c d : R) (x : A) :
    Commute x (Ring.inverse (algebraMap R A c * x + algebraMap R A d)) :=
  commute_ringInverse_right (commute_self_affine_algebraMap c d x)

/-- Every element `x : A` commutes with `PaperLib.Algebra.mobiusEval a b c d x`. -/
theorem commute_self_mobiusEval (a b c d : R) (x : A) :
    Commute x (mobiusEval a b c d x) := by
  rw [mobiusEval_def]
  exact (commute_self_affine_algebraMap a b x).mul_right (commute_self_ringInverse_affine c d x)

/-- `PaperLib.Algebra.mobiusEval a b c d x` commutes with
`algebraMap R A c * x + algebraMap R A d`. -/
theorem commute_mobiusEval_den (a b c d : R) (x : A) :
    Commute (mobiusEval a b c d x) (algebraMap R A c * x + algebraMap R A d) := by
  rw [mobiusEval_def]
  exact (commute_affine_algebraMap a b c d x).mul_left (commute_self_ringInverse _).symm

/-- `PaperLib.Algebra.mobiusEval a b c d x` commutes with
`Ring.inverse (algebraMap R A c * x + algebraMap R A d)`. -/
theorem commute_mobiusEval_ringInverse_den (a b c d : R) (x : A) :
    Commute (mobiusEval a b c d x) (Ring.inverse (algebraMap R A c * x + algebraMap R A d)) :=
  commute_ringInverse_right (commute_mobiusEval_den a b c d x)

/-- `PaperLib.Algebra.mobiusEval` equals left multiplication by
`Ring.inverse (algebraMap R A c * x + algebraMap R A d)`. -/
theorem mobiusEval_eq_ringInverse_mul (a b c d : R) (x : A) :
    mobiusEval a b c d x =
      Ring.inverse (algebraMap R A c * x + algebraMap R A d) *
        (algebraMap R A a * x + algebraMap R A b) :=
  (commute_affine_ringInverse a b c d x).eq

/-- Clearing the invertible denominator `algebraMap R A c * x + algebraMap R A d` in
`PaperLib.Algebra.mobiusEval a b c d x`. -/
theorem mobiusEval_mul_den {a b c d : R} {x : A}
    (hu : IsUnit (algebraMap R A c * x + algebraMap R A d)) :
    mobiusEval a b c d x * (algebraMap R A c * x + algebraMap R A d) =
      algebraMap R A a * x + algebraMap R A b := by
  rw [mobiusEval_def, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

/-- First linear identity for `PaperLib.Algebra.mobiusEval`: multiplying
`algebraMap R A d * mobiusEval a b c d x - algebraMap R A b` on the right by the invertible
denominator `algebraMap R A c * x + algebraMap R A d` yields
`algebraMap R A (a * d - b * c) * x`. -/
theorem sub_mul_mobiusEval_mul_den {a b c d : R} {x : A}
    (hu : IsUnit (algebraMap R A c * x + algebraMap R A d)) :
    (algebraMap R A d * mobiusEval a b c d x - algebraMap R A b) *
        (algebraMap R A c * x + algebraMap R A d) =
      algebraMap R A (a * d - b * c) * x := by
  calc (algebraMap R A d * mobiusEval a b c d x - algebraMap R A b) *
          (algebraMap R A c * x + algebraMap R A d)
      = algebraMap R A d * (algebraMap R A a * x + algebraMap R A b) -
          algebraMap R A b * (algebraMap R A c * x + algebraMap R A d) := by
        rw [sub_mul, mul_assoc, mobiusEval_mul_den hu]
    _ = algebraMap R A (d * a) * x + algebraMap R A (d * b) -
          (algebraMap R A (b * c) * x + algebraMap R A (b * d)) := by
        simp only [mul_add, ← mul_assoc, ← map_mul]
    _ = algebraMap R A (a * d - b * c) * x := by
        rw [mul_comm d a, mul_comm d b, map_sub, sub_mul]; abel

/-- Second linear identity for `PaperLib.Algebra.mobiusEval`: multiplying
`-algebraMap R A c * mobiusEval a b c d x + algebraMap R A a` on the right by the invertible
denominator `algebraMap R A c * x + algebraMap R A d` yields `algebraMap R A (a * d - b * c)`. -/
theorem neg_mul_mobiusEval_add_mul_den {a b c d : R} {x : A}
    (hu : IsUnit (algebraMap R A c * x + algebraMap R A d)) :
    (-algebraMap R A c * mobiusEval a b c d x + algebraMap R A a) *
        (algebraMap R A c * x + algebraMap R A d) =
      algebraMap R A (a * d - b * c) := by
  calc (-algebraMap R A c * mobiusEval a b c d x + algebraMap R A a) *
          (algebraMap R A c * x + algebraMap R A d)
      = -(algebraMap R A c * (algebraMap R A a * x + algebraMap R A b)) +
          algebraMap R A a * (algebraMap R A c * x + algebraMap R A d) := by
        rw [add_mul, neg_mul, neg_mul, mul_assoc, mobiusEval_mul_den hu]
    _ = -(algebraMap R A (c * a) * x + algebraMap R A (c * b)) +
          (algebraMap R A (a * c) * x + algebraMap R A (a * d)) := by
        simp only [mul_add, ← mul_assoc, ← map_mul]
    _ = algebraMap R A (a * d - b * c) := by
        rw [mul_comm c a, mul_comm c b, map_sub]; abel

/-- Clearing-denominators evaluation identity: when `algebraMap R A c * x + algebraMap R A d` is a
unit in `A` and `p.natDegree ≤ N`, evaluating
`PaperLib.Polynomial.mobiusTransformBounded a b c d N p` at `PaperLib.Algebra.mobiusEval a b c d x`
and multiplying on the right by the `N`-th power of the denominator recovers
`algebraMap R A (a * d - b * c) ^ N * aeval x p`. -/
theorem aeval_mobiusTransformBounded_mul_pow {a b c d : R} {x : A}
    (hu : IsUnit (algebraMap R A c * x + algebraMap R A d)) {N : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ N) :
    aeval (mobiusEval a b c d x) (mobiusTransformBounded a b c d N p) *
        (algebraMap R A c * x + algebraMap R A d) ^ N =
      algebraMap R A (a * d - b * c) ^ N * aeval x p := by
  set y := mobiusEval a b c d x
  set u := algebraMap R A c * x + algebraMap R A d
  set v₁ := algebraMap R A d * y - algebraMap R A b
  set v₂ := -algebraMap R A c * y + algebraMap R A a
  have hyu : Commute y u := commute_mobiusEval_den a b c d x
  have hc1 : Commute v₁ u :=
    ((Algebra.commute_algebraMap_left d u).mul_left hyu).sub_left
      (Algebra.commute_algebraMap_left b u)
  have hc2 : Commute v₂ u :=
    (((Algebra.commute_algebraMap_left c u).neg_left).mul_left hyu).add_left
      (Algebra.commute_algebraMap_left a u)
  rw [mobiusTransformBounded_def, map_sum, Finset.sum_mul,
    aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hev1 : aeval y (C d * X - C b) = v₁ := by simp [v₁]
  have hev2 : aeval y (-C c * X + C a) = v₂ := by
    simp only [map_add, map_mul, map_neg, aeval_C, aeval_X, v₂]
  have hevj : aeval y (C (p.coeff j) * (C d * X - C b) ^ j * (-C c * X + C a) ^ (N - j)) =
      algebraMap R A (p.coeff j) * v₁ ^ j * v₂ ^ (N - j) := by
    rw [map_mul, map_mul, aeval_C, map_pow, map_pow, hev1, hev2]
  rw [hevj]
  have huN : u ^ N = u ^ j * u ^ (N - j) := by rw [← pow_add, Nat.add_sub_of_le hj']
  have hmid : v₁ ^ j * v₂ ^ (N - j) * u ^ N = (v₁ * u) ^ j * (v₂ * u) ^ (N - j) := by
    calc v₁ ^ j * v₂ ^ (N - j) * u ^ N
        = v₁ ^ j * ((v₂ ^ (N - j) * u ^ j) * u ^ (N - j)) := by rw [huN, mul_assoc, mul_assoc]
      _ = (v₁ ^ j * u ^ j) * (v₂ ^ (N - j) * u ^ (N - j)) := by
          rw [(hc2.pow_pow (N - j) j).eq]; simp only [mul_assoc]
      _ = (v₁ * u) ^ j * (v₂ * u) ^ (N - j) := by rw [hc1.mul_pow, hc2.mul_pow]
  calc algebraMap R A (p.coeff j) * v₁ ^ j * v₂ ^ (N - j) * u ^ N
      = algebraMap R A (p.coeff j) *
          ((algebraMap R A (a * d - b * c) * x) ^ j *
            algebraMap R A (a * d - b * c) ^ (N - j)) := by
        simp only [mul_assoc]
        rw [← mul_assoc (v₁ ^ j), hmid, sub_mul_mobiusEval_mul_den hu,
          neg_mul_mobiusEval_add_mul_den hu]
    _ = algebraMap R A (p.coeff j) *
          (algebraMap R A (a * d - b * c) ^ j *
            (algebraMap R A (a * d - b * c) ^ (N - j) * x ^ j)) := by
        rw [(Algebra.commute_algebraMap_left (a * d - b * c) x).mul_pow j,
          mul_assoc (algebraMap R A (a * d - b * c) ^ j),
          ((Algebra.commute_algebraMap_left (a * d - b * c) x).pow_pow (N - j) j).symm.eq]
    _ = algebraMap R A (a * d - b * c) ^ N * (p.coeff j • x ^ j) := by
        rw [← mul_assoc (algebraMap R A (a * d - b * c) ^ j), ← pow_add, Nat.add_sub_of_le hj',
          Algebra.smul_def, ← mul_assoc, ← mul_assoc, ← map_pow, ← map_mul, mul_comm (p.coeff j),
          map_mul, map_pow]

end MobiusCommRing

section MobiusField

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Over a field `K`, when `a * d - b * c ≠ 0` and `algebraMap K A c * x + algebraMap K A d` is a
unit in `A`, the inverse-transformation denominator
`-algebraMap K A c * mobiusEval a b c d x + algebraMap K A a` is also a unit in `A`. -/
theorem isUnit_inv_mobiusEval_den {a b c d : K} (hdet : a * d - b * c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) :
    IsUnit (-algebraMap K A c * mobiusEval a b c d x + algebraMap K A a) := by
  have hyu : Commute (-algebraMap K A c * mobiusEval a b c d x + algebraMap K A a)
      (algebraMap K A c * x + algebraMap K A d) :=
    (((Algebra.commute_algebraMap_left c _).neg_left).mul_left
      (commute_mobiusEval_den a b c d x)).add_left (Algebra.commute_algebraMap_left a _)
  have hprod : IsUnit ((-algebraMap K A c * mobiusEval a b c d x + algebraMap K A a) *
      (algebraMap K A c * x + algebraMap K A d)) := by
    rw [neg_mul_mobiusEval_add_mul_den hu]
    exact (IsUnit.mk0 _ hdet).map (algebraMap K A)
  exact (hyu.isUnit_mul_iff.mp hprod).1

/-- Inverse restoration law for `PaperLib.Algebra.mobiusEval`: over a field `K`, when
`a * d - b * c ≠ 0` and `algebraMap K A c * x + algebraMap K A d` is a unit in `A`, applying the
inverse tuple `(d, -b, -c, a)` to `PaperLib.Algebra.mobiusEval a b c d x` recovers `x`. -/
theorem mobiusEval_inv_restore {a b c d : K} (hdet : a * d - b * c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) :
    mobiusEval d (-b) (-c) a (mobiusEval a b c d x) = x := by
  set y := mobiusEval a b c d x
  set u := algebraMap K A c * x + algebraMap K A d
  set v := -algebraMap K A c * y + algebraMap K A a
  have hv_def : algebraMap K A (-c) * y + algebraMap K A a = v := by rw [map_neg]
  have hv_unit : IsUnit v := isUnit_inv_mobiusEval_den hdet hu
  have hv_u : v * u = algebraMap K A (a * d - b * c) := neg_mul_mobiusEval_add_mul_den hu
  have hnum :
      algebraMap K A d * y + algebraMap K A (-b) = algebraMap K A d * y - algebraMap K A b := by
    rw [map_neg, sub_eq_add_neg]
  have hv_comm_u : Commute v u :=
    (((Algebra.commute_algebraMap_left c u).neg_left).mul_left
      (commute_mobiusEval_den a b c d x)).add_left (Algebra.commute_algebraMap_left a u)
  have hinv_v_mul_u : Ring.inverse v * algebraMap K A (a * d - b * c) = u := by
    rw [← hv_u, ← mul_assoc, Ring.inverse_mul_cancel _ hv_unit, one_mul]
  rw [mobiusEval_def, hv_def, hnum]
  refine hu.mul_right_cancel ?_
  calc (algebraMap K A d * y - algebraMap K A b) * Ring.inverse v * u
      = (algebraMap K A d * y - algebraMap K A b) * u * Ring.inverse v := by
        rw [mul_assoc, (commute_ringInverse_right hv_comm_u.symm).symm.eq, ← mul_assoc]
    _ = algebraMap K A (a * d - b * c) * x * Ring.inverse v := by
        rw [sub_mul_mobiusEval_mul_den hu]
    _ = x * (Ring.inverse v * algebraMap K A (a * d - b * c)) := by
        rw [mul_assoc, (Algebra.commute_algebraMap_left (a * d - b * c) (x * Ring.inverse v)).eq,
          mul_assoc]
    _ = x * u := by rw [hinv_v_mul_u]

end MobiusField

end Algebra

namespace IntermediateField

/-- In a field extension `L / K`, an invertible linear-fractional transformation
`PaperLib.Algebra.mobiusEval a b c d x` (`a * d - b * c ≠ 0`,
`algebraMap K L c * x + algebraMap K L d ≠ 0`) generates the same simple intermediate field over
`K` as `x`. -/
theorem adjoin_mobiusEval_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b c d : K} (hdet : a * d - b * c ≠ 0) {x : L}
    (hu : algebraMap K L c * x + algebraMap K L d ≠ 0) :
    K⟮Algebra.mobiusEval a b c d x⟯ = K⟮x⟯ := by
  refine le_antisymm
    (_root_.IntermediateField.adjoin_simple_le_iff.mpr ?_)
    (_root_.IntermediateField.adjoin_simple_le_iff.mpr ?_)
  · rw [Algebra.mobiusEval_field]
    exact div_mem
      (add_mem (mul_mem (_root_.IntermediateField.algebraMap_mem _ a)
        (_root_.IntermediateField.mem_adjoin_simple_self K x))
        (_root_.IntermediateField.algebraMap_mem _ b))
      (add_mem (mul_mem (_root_.IntermediateField.algebraMap_mem _ c)
        (_root_.IntermediateField.mem_adjoin_simple_self K x))
        (_root_.IntermediateField.algebraMap_mem _ d))
  · set y := Algebra.mobiusEval a b c d x
    have hx : x = Algebra.mobiusEval d (-b) (-c) a y :=
      (Algebra.mobiusEval_inv_restore hdet (IsUnit.mk0 _ hu)).symm
    rw [hx, Algebra.mobiusEval_field]
    exact div_mem
      (add_mem (mul_mem (_root_.IntermediateField.algebraMap_mem _ d)
        (_root_.IntermediateField.mem_adjoin_simple_self K y))
        (_root_.IntermediateField.algebraMap_mem _ (-b)))
      (add_mem (mul_mem (_root_.IntermediateField.algebraMap_mem _ (-c))
        (_root_.IntermediateField.mem_adjoin_simple_self K y))
        (_root_.IntermediateField.algebraMap_mem _ a))

end IntermediateField

namespace minpoly

open PaperLib.Polynomial

section Mobius

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- In any `K`-algebra `A` over a field `K`, if `c ≠ 0`, `x` is integral over `K`, and
`algebraMap K A c * x + algebraMap K A d` is a unit in `A`, then
`(minpoly K x).eval (-d / c) ≠ 0`. -/
theorem eval_neg_div_ne_zero_of_isUnit_den {c d : K} (hc : c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) (hx : IsIntegral K x) :
    (minpoly K x).eval (-d / c) ≠ 0 := by
  intro hev
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hev
  have hmon : (minpoly K x).Monic := minpoly.monic hx
  have hlin_mon : (X - C (-d / c)).Monic := monic_X_sub_C _
  have hmul_mon : (q * (X - C (-d / c))).Monic := by rw [mul_comm, ← hq]; exact hmon
  have hq_mon : q.Monic := hlin_mon.of_mul_monic_right hmul_mon
  have haev := minpoly.aeval K x
  rw [hq, map_mul, map_sub, aeval_X, aeval_C] at haev
  have hlin_eval : x - algebraMap K A (-d / c) =
      algebraMap K A c⁻¹ * (algebraMap K A c * x + algebraMap K A d) := by
    have hcd : -d / c = -(c⁻¹ * d) := by field_simp [hc]
    rw [hcd, map_neg, sub_neg_eq_add, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
      map_one, one_mul, ← map_mul]
  have hlin_unit : IsUnit (x - algebraMap K A (-d / c)) := by
    rw [hlin_eval]
    exact ((IsUnit.mk0 c⁻¹ (inv_ne_zero hc)).map (algebraMap K A)).mul hu
  have hq_eval : Polynomial.aeval x q = 0 := hlin_unit.mul_right_eq_zero.mp haev
  have hdeg : (minpoly K x).natDegree = q.natDegree + 1 := by
    rw [hq, mul_comm, hq_mon.natDegree_mul hlin_mon, natDegree_X_sub_C]
  have hlt : q.degree < (minpoly K x).degree := by
    rw [degree_eq_natDegree hq_mon.ne_zero, degree_eq_natDegree hmon.ne_zero, hdeg]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  exact hlt.not_ge (minpoly.min K x hq_mon hq_eval)

/-- When `a * d - b * c ≠ 0`, `algebraMap K A c * x + algebraMap K A d` is a unit in `A`, and `x`
is integral over `K`, the top-degree coefficient of `mobiusTransform a b c d (minpoly K x)` at
`(minpoly K x).natDegree` is nonzero. -/
theorem coeff_mobiusTransform_minpoly_ne_zero {a b c d : K} (hdet : a * d - b * c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) (hx : IsIntegral K x) :
    (mobiusTransform a b c d (minpoly K x)).coeff (minpoly K x).natDegree ≠ 0 := by
  rw [mobiusTransform_def]
  by_cases hc : c = 0
  · subst hc
    rw [coeff_mobiusTransformBounded_self_of_eq_zero]
    have hd : d ≠ 0 := fun hd0 ↦ hdet (by simp [hd0])
    rw [← leadingCoeff, (minpoly.monic hx).leadingCoeff, one_mul]
    exact pow_ne_zero _ hd
  · rw [coeff_mobiusTransformBounded_self_of_ne_zero a b hc d le_rfl]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hc))
      (eval_neg_div_ne_zero_of_isUnit_den hc hu hx)

/-- When `a * d - b * c ≠ 0`, `algebraMap K A c * x + algebraMap K A d` is a unit in `A`, and `x`
is integral over `K`, `mobiusTransform a b c d (minpoly K x)` has exact degree
`(minpoly K x).natDegree`. -/
theorem natDegree_mobiusTransform_minpoly {a b c d : K} (hdet : a * d - b * c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) (hx : IsIntegral K x) :
    (mobiusTransform a b c d (minpoly K x)).natDegree = (minpoly K x).natDegree :=
  le_antisymm (natDegree_mobiusTransformBounded_le a b c d _ _)
    (le_natDegree_of_ne_zero (coeff_mobiusTransform_minpoly_ne_zero hdet hu hx))

/-- Under the hypotheses of `PaperLib.minpoly.natDegree_mobiusTransform_minpoly`, the leading
coefficient of `mobiusTransform a b c d (minpoly K x)` is nonzero in `K`. -/
theorem leadingCoeff_mobiusTransform_minpoly_ne_zero {a b c d : K} (hdet : a * d - b * c ≠ 0)
    {x : A} (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) (hx : IsIntegral K x) :
    (mobiusTransform a b c d (minpoly K x)).leadingCoeff ≠ 0 := by
  rw [leadingCoeff, natDegree_mobiusTransform_minpoly hdet hu hx]
  exact coeff_mobiusTransform_minpoly_ne_zero hdet hu hx

/-- Explicit leading coefficient of `mobiusTransform a b 0 d (minpoly K x)` when `c = 0` and
`a * d ≠ 0`. -/
theorem leadingCoeff_mobiusTransform_minpoly_eq_of_eq_zero {a b d : K} (had : a * d ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A 0 * x + algebraMap K A d)) (hx : IsIntegral K x) :
    (mobiusTransform a b 0 d (minpoly K x)).leadingCoeff = d ^ (minpoly K x).natDegree := by
  have hdet : a * d - b * 0 ≠ 0 := by simpa using had
  rw [leadingCoeff, natDegree_mobiusTransform_minpoly hdet hu hx, mobiusTransform_def,
    coeff_mobiusTransformBounded_self_of_eq_zero, ← leadingCoeff, (minpoly.monic hx).leadingCoeff,
    one_mul]

/-- Explicit leading coefficient of `mobiusTransform a b c d (minpoly K x)` when `c ≠ 0` and
`a * d - b * c ≠ 0`. -/
theorem leadingCoeff_mobiusTransform_minpoly_eq_of_ne_zero {a b c d : K}
    (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) (hx : IsIntegral K x) :
    (mobiusTransform a b c d (minpoly K x)).leadingCoeff =
      (-c) ^ (minpoly K x).natDegree * (minpoly K x).eval (-d / c) := by
  rw [leadingCoeff, natDegree_mobiusTransform_minpoly hdet hu hx, mobiusTransform_def,
    coeff_mobiusTransformBounded_self_of_ne_zero a b hc d le_rfl]

/-- Combined closed-form formula for the leading coefficient of
`mobiusTransform a b c d (minpoly K x)`: `d ^ n` when `c = 0` and `(-c) ^ n * f(-d / c)` when
`c ≠ 0` (`n = (minpoly K x).natDegree`). -/
theorem leadingCoeff_mobiusTransform_minpoly_eq [DecidableEq K] {a b c d : K}
    (hdet : a * d - b * c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) (hx : IsIntegral K x) :
    (mobiusTransform a b c d (minpoly K x)).leadingCoeff =
      if c = 0 then d ^ (minpoly K x).natDegree
      else (-c) ^ (minpoly K x).natDegree * (minpoly K x).eval (-d / c) := by
  split_ifs with hc
  · subst hc
    exact leadingCoeff_mobiusTransform_minpoly_eq_of_eq_zero (by simpa using hdet) hu hx
  · exact leadingCoeff_mobiusTransform_minpoly_eq_of_ne_zero hdet hc hu hx

private lemma monic_inv_leadingCoeff_mul_mobiusTransform {a b c d : K} (hdet : a * d - b * c ≠ 0)
    {x : A} (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) (hx : IsIntegral K x) :
    (C (mobiusTransform a b c d (minpoly K x)).leadingCoeff⁻¹ *
      mobiusTransform a b c d (minpoly K x)).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_mobiusTransform_minpoly_ne_zero hdet hu hx))

private lemma natDegree_inv_leadingCoeff_mul_mobiusTransform {a b c d : K}
    (hdet : a * d - b * c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) (hx : IsIntegral K x) :
    (C (mobiusTransform a b c d (minpoly K x)).leadingCoeff⁻¹ *
      mobiusTransform a b c d (minpoly K x)).natDegree = (minpoly K x).natDegree :=
  (natDegree_C_mul
    (inv_ne_zero (leadingCoeff_mobiusTransform_minpoly_ne_zero hdet hu hx))).trans
    (natDegree_mobiusTransform_minpoly hdet hu hx)

private lemma aeval_mobiusEval_mobiusTransform_minpoly {a b c d : K} {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) :
    Polynomial.aeval (Algebra.mobiusEval a b c d x)
      (mobiusTransform a b c d (minpoly K x)) = 0 := by
  have hmul := Algebra.aeval_mobiusTransformBounded_mul_pow (a := a) (b := b) hu
    (le_rfl : (minpoly K x).natDegree ≤ (minpoly K x).natDegree)
  rw [minpoly.aeval K x, mul_zero, ← mobiusTransform_def] at hmul
  exact (hu.pow _).mul_left_eq_zero.mp hmul

private lemma isUnit_inv_mobiusEval_den' {a b c d : K} (hdet : a * d - b * c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) :
    d * a - (-b) * (-c) ≠ 0 ∧
      IsUnit (algebraMap K A (-c) * Algebra.mobiusEval a b c d x + algebraMap K A a) := by
  have heq : d * a - (-b) * (-c) = a * d - b * c := by ring
  refine ⟨?_, ?_⟩
  · rwa [heq]
  · rw [map_neg]; exact Algebra.isUnit_inv_mobiusEval_den hdet hu

/-- If `x : A` is integral over `K`, `a * d - b * c ≠ 0`, and
`algebraMap K A c * x + algebraMap K A d` is a unit in `A`, then
`PaperLib.Algebra.mobiusEval a b c d x` is integral over `K`. -/
theorem isIntegral_mobiusEval_of_isIntegral {a b c d : K} (hdet : a * d - b * c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) (hx : IsIntegral K x) :
    IsIntegral K (Algebra.mobiusEval a b c d x) := by
  refine ⟨_, monic_inv_leadingCoeff_mul_mobiusTransform hdet hu hx, ?_⟩
  rw [← aeval_def, map_mul, aeval_mobiusEval_mobiusTransform_minpoly hu, mul_zero]

/-- Integrality invariance under invertible linear-fractional transformations: over a field `K`,
when `a * d - b * c ≠ 0` and `algebraMap K A c * x + algebraMap K A d` is a unit in `A`,
`PaperLib.Algebra.mobiusEval a b c d x` is integral over `K` if and only if `x` is integral over
`K`. -/
theorem isIntegral_mobiusEval_iff {a b c d : K} (hdet : a * d - b * c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) :
    IsIntegral K (Algebra.mobiusEval a b c d x) ↔ IsIntegral K x := by
  refine ⟨fun hy ↦ ?_, isIntegral_mobiusEval_of_isIntegral hdet hu⟩
  obtain ⟨hdet', hv⟩ := isUnit_inv_mobiusEval_den' hdet hu
  have hx := isIntegral_mobiusEval_of_isIntegral (b := -b) hdet' hv hy
  rwa [Algebra.mobiusEval_inv_restore hdet hu] at hx

/-- Exact minimal-polynomial formula under an invertible linear-fractional transformation in any
(possibly noncommutative) `K`-algebra `A` over a field `K`: for `a * d - b * c ≠ 0`,
`IsUnit (algebraMap K A c * x + algebraMap K A d)`, and `IsIntegral K x`,
`minpoly K (PaperLib.Algebra.mobiusEval a b c d x)` is the monic normalization of
`mobiusTransform a b c d (minpoly K x)`. -/
theorem mobiusEval {a b c d : K} (hdet : a * d - b * c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) (hx : IsIntegral K x) :
    minpoly K (Algebra.mobiusEval a b c d x) =
      C (mobiusTransform a b c d (minpoly K x)).leadingCoeff⁻¹ *
        mobiusTransform a b c d (minpoly K x) := by
  set y := Algebra.mobiusEval a b c d x
  have hy : IsIntegral K y := isIntegral_mobiusEval_of_isIntegral hdet hu hx
  have hmon := monic_inv_leadingCoeff_mul_mobiusTransform hdet hu hx
  have hdeg_norm := natDegree_inv_leadingCoeff_mul_mobiusTransform hdet hu hx
  have haev_norm :
      Polynomial.aeval y (C (mobiusTransform a b c d (minpoly K x)).leadingCoeff⁻¹ *
        mobiusTransform a b c d (minpoly K x)) = 0 := by
    rw [map_mul, aeval_mobiusEval_mobiusTransform_minpoly hu, mul_zero]
  have hle1 : (minpoly K y).natDegree ≤ (minpoly K x).natDegree := by
    rw [← hdeg_norm]; exact natDegree_le_of_dvd (minpoly.dvd K y haev_norm) hmon.ne_zero
  obtain ⟨hdet', hv⟩ := isUnit_inv_mobiusEval_den' hdet hu
  have hmon' := monic_inv_leadingCoeff_mul_mobiusTransform (b := -b) hdet' hv hy
  have hdeg_norm' := natDegree_inv_leadingCoeff_mul_mobiusTransform (b := -b) hdet' hv hy
  have haev_norm' :
      Polynomial.aeval x (C (mobiusTransform d (-b) (-c) a (minpoly K y)).leadingCoeff⁻¹ *
        mobiusTransform d (-b) (-c) a (minpoly K y)) = 0 := by
    have hev := aeval_mobiusEval_mobiusTransform_minpoly (a := d) (b := -b) hv
    rw [Algebra.mobiusEval_inv_restore hdet hu] at hev
    rw [map_mul, hev, mul_zero]
  have hle2 : (minpoly K x).natDegree ≤ (minpoly K y).natDegree := by
    rw [← hdeg_norm']; exact natDegree_le_of_dvd (minpoly.dvd K x haev_norm') hmon'.ne_zero
  symm
  refine minpoly.unique_of_degree_le_degree_minpoly K y hmon haev_norm ?_
  rw [degree_eq_natDegree hmon.ne_zero, degree_eq_natDegree (minpoly.ne_zero hy),
    hdeg_norm, le_antisymm hle2 hle1]

/-- Unconditional minimal-polynomial degree invariance under an invertible linear-fractional
transformation: for `a * d - b * c ≠ 0` and `IsUnit (algebraMap K A c * x + algebraMap K A d)`
(with no integrality assumption on `x`),
`(minpoly K (PaperLib.Algebra.mobiusEval a b c d x)).natDegree = (minpoly K x).natDegree`. -/
theorem natDegree_mobiusEval {a b c d : K} (hdet : a * d - b * c ≠ 0) {x : A}
    (hu : IsUnit (algebraMap K A c * x + algebraMap K A d)) :
    (minpoly K (Algebra.mobiusEval a b c d x)).natDegree = (minpoly K x).natDegree := by
  by_cases hx : IsIntegral K x
  · rw [mobiusEval hdet hu hx, natDegree_inv_leadingCoeff_mul_mobiusTransform hdet hu hx]
  · rw [minpoly.eq_zero hx, minpoly.eq_zero ((isIntegral_mobiusEval_iff hdet hu).not.mpr hx)]

end Mobius


section Witnesses

/-- Concrete Möbius minimal polynomial witness in `AdjoinRoot (X ^ 2 + 1 : ℚ[X])`: applying the
Cayley linear-fractional transformation `(x + 1) / (x - 1)` (`a = 1, b = 1, c = 1, d = -1`,
determinant `-2 ≠ 0`) to a root `i` of `X ^ 2 + 1` produces an invertible denominator `i - 1` and
transforms `minpoly ℚ i = X ^ 2 + 1` into `minpoly ℚ ((i + 1) / (i - 1)) = X ^ 2 + 1`. -/
theorem adjoinRoot_X_sq_add_one_mobiusEval_rat :
    let p : ℚ[X] := X ^ 2 + 1
    let x : AdjoinRoot p := AdjoinRoot.root p
    IsUnit (algebraMap ℚ (AdjoinRoot p) 1 * x + algebraMap ℚ (AdjoinRoot p) (-1)) ∧
      minpoly ℚ (Algebra.mobiusEval (1 : ℚ) 1 1 (-1) x) = X ^ 2 + 1 := by
  dsimp only
  let instFact : Fact (Irreducible (X ^ 2 + 1 : ℚ[X])) := ⟨irreducible_X_sq_add_one ℚ⟩
  have hmon : (X ^ 2 + 1 : ℚ[X]).Monic := by rw [← C_1]; exact monic_X_pow_add_C 1 two_ne_zero
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by rw [← C_1, natDegree_X_pow_add_C]
  set x : AdjoinRoot (X ^ 2 + 1 : ℚ[X]) := AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])
  have hmin : minpoly ℚ x = X ^ 2 + 1 := by
    rw [AdjoinRoot.minpoly_root hmon.ne_zero, hmon.leadingCoeff, inv_one, C_1, mul_one]
  have hx_int : IsIntegral ℚ x :=
    ⟨X ^ 2 + 1, hmon, AdjoinRoot.eval₂_root (X ^ 2 + 1 : ℚ[X])⟩
  have hden_ne :
      algebraMap ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) 1 * x +
        algebraMap ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) (-1) ≠ 0 := by
    intro h0
    rw [map_one, one_mul, map_neg, map_one] at h0
    have hx1 : x = 1 := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    have hev := AdjoinRoot.eval₂_root (X ^ 2 + 1 : ℚ[X])
    change eval₂ (AdjoinRoot.of (X ^ 2 + 1 : ℚ[X])) x (X ^ 2 + 1) = 0 at hev
    rw [hx1, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, one_pow, one_add_one_eq_two] at hev
    have hmap : algebraMap ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) 2 = 0 := by simpa using hev
    exact two_ne_zero ((algebraMap ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X]))).injective
      (hmap.trans (map_zero _).symm))
  have hu :
      IsUnit (algebraMap ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) 1 * x +
        algebraMap ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) (-1)) :=
    IsUnit.mk0 _ hden_ne
  have hdet : (1 : ℚ) * (-1) - 1 * 1 ≠ 0 := by norm_num
  refine ⟨hu, ?_⟩
  rw [minpoly.mobiusEval hdet hu hx_int, hmin]
  have hM : mobiusTransform (1 : ℚ) 1 1 (-1) (X ^ 2 + 1) = C 2 * (X ^ 2 + 1) := by
    rw [mobiusTransform_def, hdeg, mobiusTransformBounded_def,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : (X ^ 2 + 1 : ℚ[X]).coeff 0 = 1 := by simp
    have hc1 : (X ^ 2 + 1 : ℚ[X]).coeff 1 = 0 := by simp [coeff_one]
    have hc2 : (X ^ 2 + 1 : ℚ[X]).coeff 2 = 1 := by simp [coeff_one]
    rw [hc0, hc1, hc2]
    simp only [C_1, C_0, C_neg, C_ofNat]
    ring
  have hlc : (C (2 : ℚ) * (X ^ 2 + 1)).leadingCoeff = 2 := by
    rw [leadingCoeff_mul_monic hmon, leadingCoeff_C]
  rw [hM, hlc, ← mul_assoc, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1, one_mul]

end Witnesses

end minpoly

end PaperLib
