/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Filter

import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# The Schur–Cohn Transformation and Root-Counting Test

This module formalizes the classical Schur–Cohn reciprocal adjoint transformation and the
four-part Schur–Cohn root-counting test for complex polynomials `p : ℂ[X]`, following I. Schur
(*J. Reine Angew. Math.* 147 (1917), 205–232) and M. Marden (*The Geometry of the Zeros of a
Polynomial in a Complex Variable*, AMS Mathematical Surveys No. 3, 1949), under standard Lean
axioms.

Given a degree bound `n : ℕ` and a polynomial `p : ℂ[X]`, the degree-`n` conjugate-reciprocal
polynomial is
`p^*(z) = ∑ k ∈ Finset.range (n + 1), starRingEnd ℂ (p.coeff (n - k)) * z ^ k`,
which equals `z ^ n * conj (p ((conj z)⁻¹))` for `z ≠ 0` whenever `p.natDegree ≤ n`. Its
Schur–Cohn transform is the lower-degree polynomial
`T_n(p) = conj (p 0) * p - conj (p^* 0) * p^*`,
whose degree-`n` coefficient vanishes identically and whose constant term is the real number
`‖p.eval 0‖ ^ 2 - ‖p.coeff n‖ ^ 2`.

## Main definitions

* `Polynomial.conjReciprocal`: the degree-`n` conjugate-reciprocal polynomial `p^*`.
* `Polynomial.schurTransform`: the degree-`n` Schur–Cohn transform `T_n(p)`.
* `Polynomial.cardRootsInUnitDisk`: multiplicity-counted number of roots of `p` with `‖z‖ < 1`.
* `Polynomial.cardRootsOutsideUnitDisk`: multiplicity-counted number of roots in `{z | 1 < ‖z‖}`.

## Main results

* `Polynomial.eval_conjReciprocal_eq_zero_iff`,
  `Polynomial.cardRootsInUnitDisk_conjReciprocal`,
  `Polynomial.cardRootsOutsideUnitDisk_conjReciprocal`: Part 1 (unit-circle inversion bijection
  between roots of `p` and roots of `p^*`, preserving multiplicities).
* `Polynomial.eval_conjReciprocal_eq_zero_iff_of_norm_eq_one`,
  `Polynomial.eval_schurTransform_eq_zero_iff_of_norm_eq_one`: Part 2 (agreement of unit-circle
  zeros of `p`, `p^*`, and `T_n(p)` when `T_n(p)(0) ≠ 0`).
* `Polynomial.cardRootsInUnitDisk_schurTransform_of_pos`: Part 3 (when `‖p.coeff n‖ < ‖p.eval 0‖`,
  `T_n(p)` is nonzero and has the same number of roots inside the open unit disk as `p`).
* `Polynomial.cardRootsInUnitDisk_schurTransform_of_neg`,
  `Polynomial.cardRootsInUnitDisk_schurTransform_of_neg_eq_outside`: Part 4 (when
  `‖p.eval 0‖ < ‖p.coeff n‖`, `T_n(p)` is nonzero and has the same number of roots inside the open
  unit disk as `p^*`, which equals the number of roots of `p` outside the closed unit disk when
  `p.natDegree = n`).
* Concrete degree-2 example and sharpness witness `2 * X - 1` demonstrating why Part 4 counts
  roots inside the unit disk rather than outside.
-/

public section

namespace Polynomial

open Complex

/-! ### Conjugate-reciprocal polynomial -/

/-- The degree-`n` conjugate-reciprocal (reciprocal adjoint) polynomial `p^*` of `p : ℂ[X]`,
defined by reflecting and conjugating the coefficients of `p` up to degree `n`. -/
noncomputable def conjReciprocal (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (starRingEnd ℂ (p.coeff (n - k))) * X ^ k

/-- Definitional formula for `Polynomial.conjReciprocal`. -/
theorem conjReciprocal_def (n : ℕ) (p : ℂ[X]) :
    conjReciprocal n p =
      ∑ k ∈ Finset.range (n + 1), C (starRingEnd ℂ (p.coeff (n - k))) * X ^ k := by
  rfl

/-- The `k`-th coefficient of `conjReciprocal n p` is `conj (p.coeff (n - k))` for `k ≤ n` and
`0` for `n < k`. -/
@[simp]
theorem coeff_conjReciprocal (n : ℕ) (p : ℂ[X]) (k : ℕ) :
    (conjReciprocal n p).coeff k =
      if k ≤ n then starRingEnd ℂ (p.coeff (n - k)) else 0 := by
  rw [conjReciprocal_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      (fun j _ hjk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    have hjlt : j < n + 1 := Finset.mem_range.mp hj
    omega

/-- The natural degree of `conjReciprocal n p` is at most `n`. -/
theorem natDegree_conjReciprocal_le (n : ℕ) (p : ℂ[X]) :
    (conjReciprocal n p).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_conjReciprocal, ite_eq_right_iff.mpr (by omega)]

/-- Evaluation of `conjReciprocal n p` at `0` equals `conj (p.coeff n)`. -/
@[simp]
theorem eval_zero_conjReciprocal (n : ℕ) (p : ℂ[X]) :
    (conjReciprocal n p).eval 0 = starRingEnd ℂ (p.coeff n) := by
  rw [← coeff_zero_eq_eval_zero, coeff_conjReciprocal]
  simp

/-- Functional equation for `conjReciprocal n p`: for `p.natDegree ≤ n` and `z ≠ 0`,
`(conjReciprocal n p).eval z = z ^ n * conj (p.eval (conj z)⁻¹)`. -/
theorem eval_conjReciprocal_of_ne_zero {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ n)
    {z : ℂ} (hz : z ≠ 0) :
    (conjReciprocal n p).eval z = z ^ n * starRingEnd ℂ (p.eval (starRingEnd ℂ z)⁻¹) := by
  rw [conjReciprocal_def, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    map_sum, Finset.mul_sum, ← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hin
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, map_inv₀,
    RingHomCompTriple.comp_apply, RingHom.id_apply, Nat.add_sub_cancel_left,
    add_tsub_cancel_right]
  rw [pow_add, inv_pow]
  field_simp

/-- Multiplicativity of `conjReciprocal` across degree bounds: if `p.natDegree ≤ m` and
`q.natDegree ≤ n`, then
`conjReciprocal (m + n) (p * q) = conjReciprocal m p * conjReciprocal n q`. -/
theorem conjReciprocal_mul {m n : ℕ} {p q : ℂ[X]}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    conjReciprocal (m + n) (p * q) = conjReciprocal m p * conjReciprocal n q := by
  have hpq : (p * q).natDegree ≤ m + n := natDegree_mul_le.trans (Nat.add_le_add hp hq)
  have hinf : Set.Infinite {z : ℂ |
      (conjReciprocal (m + n) (p * q)).eval z =
        (conjReciprocal m p * conjReciprocal n q).eval z} := by
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by simpa using hz
    change (conjReciprocal (m + n) (p * q)).eval z =
      (conjReciprocal m p * conjReciprocal n q).eval z
    rw [eval_conjReciprocal_of_ne_zero hpq hz0, eval_mul, eval_mul, map_mul,
      eval_conjReciprocal_of_ne_zero hp hz0, eval_conjReciprocal_of_ne_zero hq hz0, pow_add]
    ring
  exact eq_of_infinite_eval_eq _ _ hinf

/-- Degree-1 conjugate-reciprocal of the linear factor `X - C ζ`. -/
@[simp]
theorem conjReciprocal_X_sub_C (ζ : ℂ) :
    conjReciprocal 1 (X - C ζ) = C 1 - C (starRingEnd ℂ ζ) * X := by
  ext k
  rw [coeff_conjReciprocal]
  match k with
  | 0 => simp
  | 1 => simp [coeff_one]
  | k + 2 =>
    have hgt : ¬ k + 2 ≤ 1 := by omega
    simp [hgt, coeff_one]

/-- On the unit circle `‖z‖ = 1`, `conjReciprocal n p` and `p` have equal modulus whenever
`p.natDegree ≤ n`. -/
theorem norm_eval_conjReciprocal_of_norm_eq_one {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ n)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(conjReciprocal n p).eval z‖ = ‖p.eval z‖ := by
  have hz0 : z ≠ 0 := by
    intro h0
    simp [h0] at hz
  have hinv : (starRingEnd ℂ z)⁻¹ = z := by
    have hmul : starRingEnd ℂ z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    exact inv_eq_of_mul_eq_one_right hmul
  rw [eval_conjReciprocal_of_ne_zero hdeg hz0, hinv, norm_mul, norm_pow, hz, one_pow, one_mul,
    Complex.norm_conj]

/-- Double conjugate-reciprocal recovers `p` whenever `p.natDegree ≤ n`. -/
theorem conjReciprocal_conjReciprocal {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ n) :
    conjReciprocal n (conjReciprocal n p) = p := by
  ext k
  rw [coeff_conjReciprocal]
  split_ifs with hk
  · have hsub : n - k ≤ n := Nat.sub_le n k
    rw [coeff_conjReciprocal, ite_eq_left_iff.mpr fun h ↦ absurd hsub h,
      Nat.sub_sub_self hk, RingHomCompTriple.comp_apply, RingHom.id_apply]
  · exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_of_not_ge hk))).symm

/-! ### Schur–Cohn transform -/

/-- The degree-`n` Schur–Cohn transform of a complex polynomial `p : ℂ[X]`:
`T_n(p) = conj (p 0) * p - conj (p^* 0) * p^*`. -/
noncomputable def schurTransform (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C (starRingEnd ℂ (p.eval 0)) * p -
    C (starRingEnd ℂ ((conjReciprocal n p).eval 0)) * conjReciprocal n p

/-- Definitional formula for `Polynomial.schurTransform`. -/
theorem schurTransform_def (n : ℕ) (p : ℂ[X]) :
    schurTransform n p =
      C (starRingEnd ℂ (p.eval 0)) * p -
        C (starRingEnd ℂ ((conjReciprocal n p).eval 0)) * conjReciprocal n p := by
  rfl

/-- Pointwise evaluation of `schurTransform n p`. -/
@[simp]
theorem eval_schurTransform (n : ℕ) (p : ℂ[X]) (z : ℂ) :
    (schurTransform n p).eval z =
      starRingEnd ℂ (p.eval 0) * p.eval z -
        p.coeff n * (conjReciprocal n p).eval z := by
  rw [schurTransform_def, eval_sub, eval_mul, eval_mul, eval_C, eval_C,
    eval_zero_conjReciprocal]
  simp

/-- Constant term of `schurTransform n p`, equal to
`((‖p.eval 0‖ ^ 2 - ‖p.coeff n‖ ^ 2 : ℝ) : ℂ)`. -/
theorem eval_zero_schurTransform (n : ℕ) (p : ℂ[X]) :
    (schurTransform n p).eval 0 = ((‖p.eval 0‖ ^ 2 - ‖p.coeff n‖ ^ 2 : ℝ) : ℂ) := by
  rw [eval_schurTransform, eval_zero_conjReciprocal, mul_comm (starRingEnd ℂ (p.eval 0)),
    Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- The degree-`n` coefficient of `schurTransform n p` vanishes identically. -/
@[simp]
theorem coeff_top_schurTransform (n : ℕ) (p : ℂ[X]) :
    (schurTransform n p).coeff n = 0 := by
  rw [schurTransform_def, coeff_sub, coeff_C_mul, coeff_C_mul, eval_zero_conjReciprocal,
    coeff_conjReciprocal, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_self,
    coeff_zero_eq_eval_zero]
  simp [mul_comm]

/-- For `p.natDegree ≤ n`, the natural degree of `schurTransform n p` is at most `n - 1`. -/
theorem natDegree_schurTransform_le {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ n) :
    (schurTransform n p).natDegree ≤ n - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  by_cases hkn : k = n
  · rw [hkn, coeff_top_schurTransform]
  · have hgt : n < k := by omega
    rw [schurTransform_def, coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt),
      coeff_conjReciprocal, ite_eq_right_iff.mpr (by omega)]
    simp

/-- For `1 ≤ n` and `p.natDegree ≤ n`, the natural degree of `schurTransform n p` is strictly less
than `n`. -/
theorem natDegree_schurTransform_lt {n : ℕ} {p : ℂ[X]} (hn : 1 ≤ n) (hdeg : p.natDegree ≤ n) :
    (schurTransform n p).natDegree < n :=
  lt_of_le_of_lt (natDegree_schurTransform_le hdeg) (by omega)

/-- Multiplying `p` by a unit-circle linear factor `X - C ζ` (`‖ζ‖ = 1`) pulls out of
`schurTransform`:
`schurTransform (n + 1) ((X - C ζ) * p) = C (-starRingEnd ℂ ζ) * (X - C ζ) * schurTransform n p`.
-/
theorem schurTransform_mul_unitCircle {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ n)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    schurTransform (n + 1) ((X - C ζ) * p) =
      C (-starRingEnd ℂ ζ) * (X - C ζ) * schurTransform n p := by
  have h1 : (X - C ζ).natDegree ≤ 1 := by compute_degree!
  have hmul : conjReciprocal (1 + n) ((X - C ζ) * p) =
      conjReciprocal 1 (X - C ζ) * conjReciprocal n p := conjReciprocal_mul h1 hdeg
  have hζconj : starRingEnd ℂ ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  have hlin : conjReciprocal 1 (X - C ζ) = C (-starRingEnd ℂ ζ) * (X - C ζ) := by
    rw [conjReciprocal_X_sub_C]
    calc C (1 : ℂ) - C (starRingEnd ℂ ζ) * X
        = C (starRingEnd ℂ ζ * ζ) - C (starRingEnd ℂ ζ) * X := by rw [hζconj]
      _ = C (-starRingEnd ℂ ζ) * (X - C ζ) := by rw [map_mul, map_neg]; ring
  have hcomm : 1 + n = n + 1 := Nat.add_comm 1 n
  rw [hcomm] at hmul
  rw [schurTransform_def, schurTransform_def, hmul, hlin, eval_mul, eval_sub, eval_X, eval_C,
    eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub]
  have h1' : starRingEnd ℂ (-ζ * p.eval 0) =
      (-starRingEnd ℂ ζ) * starRingEnd ℂ (p.eval 0) := by
    rw [map_mul, map_neg, neg_mul]
  have h2' : starRingEnd ℂ (-starRingEnd ℂ ζ * -ζ * (conjReciprocal n p).eval 0) =
      starRingEnd ℂ ((conjReciprocal n p).eval 0) := by
    have hunit : -starRingEnd ℂ ζ * -ζ = 1 := by rw [neg_mul_neg, hζconj]
    rw [hunit, one_mul]
  rw [h1', h2', map_mul]
  ring

/-! ### Unit-disk root counts -/

/-- Number of roots of `p : ℂ[X]` strictly inside the unit disk `{z | ‖z‖ < 1}`, counted with
multiplicity. -/
noncomputable def cardRootsInUnitDisk (p : ℂ[X]) : ℕ :=
  (p.roots.filter fun z : ℂ ↦ ‖z‖ < 1).card

/-- Number of roots of `p : ℂ[X]` strictly outside the closed unit disk `{z | 1 < ‖z‖}`, counted
with multiplicity. -/
noncomputable def cardRootsOutsideUnitDisk (p : ℂ[X]) : ℕ :=
  (p.roots.filter fun z : ℂ ↦ 1 < ‖z‖).card

/-- Definitional formula for `Polynomial.cardRootsInUnitDisk`. -/
theorem cardRootsInUnitDisk_def (p : ℂ[X]) :
    cardRootsInUnitDisk p = (p.roots.filter fun z : ℂ ↦ ‖z‖ < 1).card := by
  rfl

/-- Definitional formula for `Polynomial.cardRootsOutsideUnitDisk`. -/
theorem cardRootsOutsideUnitDisk_def (p : ℂ[X]) :
    cardRootsOutsideUnitDisk p = (p.roots.filter fun z : ℂ ↦ 1 < ‖z‖).card := by
  rfl

/-- `cardRootsInUnitDisk` is additive on products of nonzero polynomials. -/
theorem cardRootsInUnitDisk_mul {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    cardRootsInUnitDisk (p * q) = cardRootsInUnitDisk p + cardRootsInUnitDisk q := by
  rw [cardRootsInUnitDisk_def, cardRootsInUnitDisk_def, cardRootsInUnitDisk_def,
    roots_mul (mul_ne_zero hp hq), Multiset.filter_add, Multiset.card_add]

/-- `cardRootsOutsideUnitDisk` is additive on products of nonzero polynomials. -/
theorem cardRootsOutsideUnitDisk_mul {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    cardRootsOutsideUnitDisk (p * q) =
      cardRootsOutsideUnitDisk p + cardRootsOutsideUnitDisk q := by
  rw [cardRootsOutsideUnitDisk_def, cardRootsOutsideUnitDisk_def, cardRootsOutsideUnitDisk_def,
    roots_mul (mul_ne_zero hp hq), Multiset.filter_add, Multiset.card_add]

/-- For nonzero `p : ℂ[X]`, the sum of analytic zero orders over `Metric.ball 0 1` equals
`cardRootsInUnitDisk p`. -/
theorem finsum_analyticOrderNatAt_eval_unitBall {p : ℂ[X]} (hp : p ≠ 0) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun w ↦ p.eval w) z) =
      cardRootsInUnitDisk p := by
  rw [finsum_analyticOrderNatAt_eval_ball hp 0 1, cardRootsInUnitDisk_def]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ by simp [dist_zero_right])

/-- A nonzero constant factor does not change `cardRootsInUnitDisk`. -/
@[simp]
theorem cardRootsInUnitDisk_C_mul {c : ℂ} (hc : c ≠ 0) (p : ℂ[X]) :
    cardRootsInUnitDisk (C c * p) = cardRootsInUnitDisk p := by
  rw [cardRootsInUnitDisk_def, cardRootsInUnitDisk_def, roots_C_mul p hc]

/-- A unit-circle linear factor `X - C ζ` (`‖ζ‖ = 1`) contributes no roots inside the open unit
disk. -/
@[simp]
theorem cardRootsInUnitDisk_X_sub_C_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    cardRootsInUnitDisk (X - C ζ) = 0 := by
  rw [cardRootsInUnitDisk_def, roots_X_sub_C]
  simp [hζ]

/-! ### Part 1: Roots of the conjugate-reciprocal polynomial -/

/-- **Schur–Cohn Test, Part 1 (pointwise)**: for `p.natDegree ≤ n` and `z ≠ 0`,
`(conjReciprocal n p).eval z = 0 ↔ p.eval (conj z)⁻¹ = 0`. -/
theorem eval_conjReciprocal_eq_zero_iff {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ n)
    {z : ℂ} (hz : z ≠ 0) :
    (conjReciprocal n p).eval z = 0 ↔ p.eval (starRingEnd ℂ z)⁻¹ = 0 := by
  rw [eval_conjReciprocal_of_ne_zero hdeg hz, mul_eq_zero]
  simp [pow_ne_zero n hz]

private theorem rootMultiplicity_conjReciprocal_of_ne_zero {n : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ n) (hp : p ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (conjReciprocal n p).rootMultiplicity z = p.rootMultiplicity (starRingEnd ℂ z)⁻¹ := by
  have hinv_ne : (starRingEnd ℂ z)⁻¹ ≠ 0 := inv_ne_zero (by simpa using hz)
  have hstar_ne : conjReciprocal n p ≠ 0 := by
    intro h0
    have hback := conjReciprocal_conjReciprocal hdeg
    rw [h0] at hback
    have hcz : conjReciprocal n (0 : ℂ[X]) = 0 := by ext k; simp
    rw [hcz] at hback
    exact hp hback.symm
  suffices hle : ∀ (q : ℂ[X]), q.natDegree ≤ n → q ≠ 0 → ∀ w : ℂ, w ≠ 0 →
      q.rootMultiplicity (starRingEnd ℂ w)⁻¹ ≤ (conjReciprocal n q).rootMultiplicity w by
    refine le_antisymm ?_ (hle p hdeg hp z hz)
    have hle' := hle (conjReciprocal n p) (natDegree_conjReciprocal_le n p) hstar_ne
      (starRingEnd ℂ z)⁻¹ hinv_ne
    rw [conjReciprocal_conjReciprocal hdeg, map_inv₀, RingHomCompTriple.comp_apply,
      RingHom.id_apply, inv_inv] at hle'
    exact hle'
  intro q hqdeg hq0 w hw
  set m := q.rootMultiplicity (starRingEnd ℂ w)⁻¹
  obtain ⟨r, hqr⟩ := pow_rootMultiplicity_dvd q (starRingEnd ℂ w)⁻¹
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hqr ▸ hq0)
  have hfac0 : (X - C (starRingEnd ℂ w)⁻¹) ^ m ≠ 0 :=
    pow_ne_zero m (X_sub_C_ne_zero _)
  have hdeg_sum : ((X - C (starRingEnd ℂ w)⁻¹) ^ m).natDegree + r.natDegree = q.natDegree := by
    rw [← natDegree_mul hfac0 hr0, ← hqr]
  have hdeg_fac : ((X - C (starRingEnd ℂ w)⁻¹) ^ m).natDegree = m := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hm_le : m ≤ n := by omega
  have hr_le : r.natDegree ≤ n - m := by omega
  have hmul : conjReciprocal (m + (n - m)) ((X - C (starRingEnd ℂ w)⁻¹) ^ m * r) =
      conjReciprocal m ((X - C (starRingEnd ℂ w)⁻¹) ^ m) * conjReciprocal (n - m) r :=
    conjReciprocal_mul (by rw [hdeg_fac]) hr_le
  rw [Nat.add_sub_of_le hm_le, ← hqr] at hmul
  have hpow : ∀ k : ℕ, conjReciprocal k ((X - C (starRingEnd ℂ w)⁻¹) ^ k) =
      (conjReciprocal 1 (X - C (starRingEnd ℂ w)⁻¹)) ^ k := by
    intro k
    induction k with
    | zero =>
      ext j
      rw [pow_zero, pow_zero, coeff_conjReciprocal]
      match j with
      | 0 => simp
      | j + 1 => simp [coeff_one]
    | succ k ih =>
      rw [pow_succ', pow_succ', Nat.add_comm k 1]
      have h1 : (X - C (starRingEnd ℂ w)⁻¹).natDegree ≤ 1 := by compute_degree!
      have hk : ((X - C (starRingEnd ℂ w)⁻¹) ^ k).natDegree ≤ k := by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      rw [conjReciprocal_mul h1 hk, ih]
  have hlin : conjReciprocal 1 (X - C (starRingEnd ℂ w)⁻¹) = C (-w⁻¹) * (X - C w) := by
    rw [conjReciprocal_X_sub_C, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hw' : w⁻¹ * w = 1 := inv_mul_cancel₀ hw
    calc C (1 : ℂ) - C w⁻¹ * X
        = C (w⁻¹ * w) - C w⁻¹ * X := by rw [hw']
      _ = C (-w⁻¹) * (X - C w) := by rw [map_mul, map_neg]; ring
  rw [hpow m, hlin, mul_pow] at hmul
  have hdvd : (X - C w) ^ m ∣ conjReciprocal n q := by
    refine ⟨C (-w⁻¹) ^ m * conjReciprocal (n - m) r, ?_⟩
    rw [hmul]; ring
  have hqstar0 : conjReciprocal n q ≠ 0 := by
    intro h0
    have hback := conjReciprocal_conjReciprocal hqdeg
    rw [h0] at hback
    have hcz : conjReciprocal n (0 : ℂ[X]) = 0 := by ext k; simp
    rw [hcz] at hback
    exact hq0 hback.symm
  exact (le_rootMultiplicity_iff hqstar0).mpr hdvd

private theorem multiset_card_filter_invConj {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ n)
    (hp : p ≠ 0) (P Q : ℂ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP0 : ¬ P 0) (hQ0 : ¬ Q 0)
    (hPQ : ∀ z : ℂ, z ≠ 0 → (P z ↔ Q (starRingEnd ℂ z)⁻¹)) :
    ((conjReciprocal n p).roots.filter P).card = (p.roots.filter Q).card := by
  classical
  set m₁ := (conjReciprocal n p).roots.filter P
  set m₂ := p.roots.filter Q
  have hbij : ∀ z ∈ m₁.toFinset, (starRingEnd ℂ z)⁻¹ ∈ m₂.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hz ⊢
    have hz0 : z ≠ 0 := fun h0 ↦ hP0 (h0 ▸ hz.2)
    have hstar0 : conjReciprocal n p ≠ 0 := ne_zero_of_mem_roots hz.1
    have hroot : p.IsRoot (starRingEnd ℂ z)⁻¹ :=
      (eval_conjReciprocal_eq_zero_iff hdeg hz0).mp ((mem_roots hstar0).mp hz.1)
    exact ⟨(mem_roots hp).mpr hroot, (hPQ z hz0).mp hz.2⟩
  rw [← Multiset.toFinset_sum_count_eq m₁, ← Multiset.toFinset_sum_count_eq m₂]
  refine Finset.sum_bij (fun z _ ↦ (starRingEnd ℂ z)⁻¹) hbij ?_ ?_ ?_
  · intro a _ b _ hab
    have hab' := congrArg (fun w : ℂ ↦ starRingEnd ℂ w⁻¹) hab
    simpa using hab'
  · intro w hw
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hw
    have hw0 : w ≠ 0 := fun h0 ↦ hQ0 (h0 ▸ hw.2)
    have hinv_ne : (starRingEnd ℂ w)⁻¹ ≠ 0 := inv_ne_zero (by simpa using hw0)
    have hstar0 : conjReciprocal n p ≠ 0 := by
      intro h0
      have hback := conjReciprocal_conjReciprocal hdeg
      rw [h0] at hback
      have hcz : conjReciprocal n (0 : ℂ[X]) = 0 := by ext k; simp
      rw [hcz] at hback
      exact hp hback.symm
    have hinv_inv : (starRingEnd ℂ (starRingEnd ℂ w)⁻¹)⁻¹ = w := by simp
    refine ⟨(starRingEnd ℂ w)⁻¹, ?_, hinv_inv⟩
    rw [Multiset.mem_toFinset, Multiset.mem_filter]
    refine ⟨(mem_roots hstar0).mpr ?_, (hPQ _ hinv_ne).mpr (by simpa using hw.2)⟩
    rw [IsRoot.def, eval_conjReciprocal_eq_zero_iff hdeg hinv_ne, hinv_inv]
    exact (mem_roots hp).mp hw.1
  · intro z hz
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hz
    have hz0 : z ≠ 0 := fun h0 ↦ hP0 (h0 ▸ hz.2)
    rw [Multiset.count_filter_of_pos hz.2,
      Multiset.count_filter_of_pos ((hPQ z hz0).mp hz.2),
      count_roots, count_roots, rootMultiplicity_conjReciprocal_of_ne_zero hdeg hp hz0]

/-- **Schur–Cohn Test, Part 1 (inside unit disk)**: when `p ≠ 0` and `p.natDegree = n`, the
conjugate-reciprocal polynomial `conjReciprocal n p` has the same number of roots strictly inside
the unit disk as `p` has strictly outside the closed unit disk. -/
theorem cardRootsInUnitDisk_conjReciprocal {n : ℕ} {p : ℂ[X]}
    (hp : p ≠ 0) (hdeg : p.natDegree = n) :
    cardRootsInUnitDisk (conjReciprocal n p) = cardRootsOutsideUnitDisk p := by
  have h0 : (conjReciprocal n p).eval 0 ≠ 0 := by
    rw [eval_zero_conjReciprocal, ← hdeg]
    simpa using leadingCoeff_ne_zero.mpr hp
  have hstar_ne : conjReciprocal n p ≠ 0 := fun h ↦ h0 (by simp [h])
  have hfilt : ((conjReciprocal n p).roots.filter fun z : ℂ ↦ ‖z‖ < 1) =
      ((conjReciprocal n p).roots.filter fun z : ℂ ↦ z ≠ 0 ∧ ‖z‖ < 1) := by
    refine Multiset.filter_congr fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact h0 ((mem_roots hstar_ne).mp hz)
    simp [hz0]
  rw [cardRootsInUnitDisk_def, hfilt, cardRootsOutsideUnitDisk_def]
  refine multiset_card_filter_invConj hdeg.le hp (fun z ↦ z ≠ 0 ∧ ‖z‖ < 1) (fun z ↦ 1 < ‖z‖)
    (by simp) (by simp) fun z hz ↦ ?_
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  simp only [hz, true_and, ne_eq, not_false_eq_true, norm_inv, Complex.norm_conj]
  exact ⟨fun h ↦ one_lt_inv_iff₀.mpr ⟨hpos, h⟩, fun h ↦ (one_lt_inv_iff₀.mp h).2⟩

/-- **Schur–Cohn Test, Part 1 (outside unit disk)**: for `p.natDegree ≤ n` and `p ≠ 0`, the roots
of `conjReciprocal n p` strictly outside the closed unit disk correspond bijectively (with
multiplicity) to the nonzero roots of `p` strictly inside the unit disk. -/
theorem cardRootsOutsideUnitDisk_conjReciprocal {n : ℕ} {p : ℂ[X]}
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ n) :
    cardRootsOutsideUnitDisk (conjReciprocal n p) =
      (p.roots.filter fun z : ℂ ↦ z ≠ 0 ∧ ‖z‖ < 1).card := by
  rw [cardRootsOutsideUnitDisk_def]
  refine multiset_card_filter_invConj hdeg hp (fun z ↦ 1 < ‖z‖) (fun z ↦ z ≠ 0 ∧ ‖z‖ < 1)
    (by simp) (by simp) fun z hz ↦ ?_
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv_ne : (starRingEnd ℂ z)⁻¹ ≠ 0 := inv_ne_zero (by simpa using hz)
  simp only [norm_inv, Complex.norm_conj]
  exact ⟨fun h ↦ ⟨hinv_ne, inv_lt_one_of_one_lt₀ h⟩, fun h ↦ by
    rcases inv_lt_one_iff₀.mp h.2 with hneg | hgt
    · linarith
    · exact hgt⟩

/-- **Schur–Cohn Test, Part 1 (outside unit disk, nonzero constant term)**: when `p.eval 0 ≠ 0`
and `p.natDegree ≤ n`, `cardRootsOutsideUnitDisk (conjReciprocal n p) = cardRootsInUnitDisk p`. -/
theorem cardRootsOutsideUnitDisk_conjReciprocal_of_eval_zero_ne_zero {n : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ n) (hp0 : p.eval 0 ≠ 0) :
    cardRootsOutsideUnitDisk (conjReciprocal n p) = cardRootsInUnitDisk p := by
  have hp : p ≠ 0 := fun h ↦ hp0 (by simp [h])
  rw [cardRootsOutsideUnitDisk_conjReciprocal hp hdeg, cardRootsInUnitDisk_def]
  refine congrArg Multiset.card (Multiset.filter_congr fun z hz ↦ ?_)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hp0 ((mem_roots hp).mp hz)
  simp [hz0]

/-! ### Part 2: Unit-circle zeros -/

/-- **Schur–Cohn Test, Part 2 (conjugate-reciprocal)**: on the unit circle `‖z‖ = 1`,
`(conjReciprocal n p).eval z = 0 ↔ p.eval z = 0` whenever `p.natDegree ≤ n`. -/
theorem eval_conjReciprocal_eq_zero_iff_of_norm_eq_one {n : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    (conjReciprocal n p).eval z = 0 ↔ p.eval z = 0 := by
  rw [← norm_eq_zero, norm_eval_conjReciprocal_of_norm_eq_one hdeg hz, norm_eq_zero]

/-- **Schur–Cohn Test, Part 2 (Schur transform)**: on the unit circle `‖z‖ = 1`, provided
`(schurTransform n p).eval 0 ≠ 0` (i.e., `‖p.eval 0‖ ≠ ‖p.coeff n‖`), `schurTransform n p`
vanishes at `z` if and only if `p` vanishes at `z`. -/
theorem eval_schurTransform_eq_zero_iff_of_norm_eq_one {n : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ n) (hT0 : (schurTransform n p).eval 0 ≠ 0)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (schurTransform n p).eval z = 0 ↔ p.eval z = 0 := by
  constructor
  · intro hTz
    rw [eval_schurTransform, sub_eq_zero] at hTz
    have hnorm := congrArg norm hTz
    rw [norm_mul, norm_mul, Complex.norm_conj,
      norm_eval_conjReciprocal_of_norm_eq_one hdeg hz] at hnorm
    have hdiff : (‖p.eval 0‖ - ‖p.coeff n‖) * ‖p.eval z‖ = 0 := by linarith
    have hne : ‖p.eval 0‖ ≠ ‖p.coeff n‖ := by
      intro heq
      apply hT0
      rw [eval_zero_schurTransform, heq, sub_self, Complex.ofReal_zero]
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact norm_eq_zero.mp h2
  · intro hpz
    rw [eval_schurTransform, hpz,
      (eval_conjReciprocal_eq_zero_iff_of_norm_eq_one hdeg hz).mpr hpz]
    simp

/-! ### Part 3 and Part 4: Root counts inside the unit disk -/

private theorem cardRootsInUnitDisk_schurTransform_of_pos_no_unit_roots {n : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ n) (hpos : 0 < ((schurTransform n p).eval 0).re)
    (hno : ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0) :
    cardRootsInUnitDisk (schurTransform n p) = cardRootsInUnitDisk p := by
  have hre : 0 < ‖p.eval 0‖ ^ 2 - ‖p.coeff n‖ ^ 2 := by
    rw [eval_zero_schurTransform, Complex.ofReal_re] at hpos
    exact hpos
  have hlt_norm : ‖p.coeff n‖ < ‖p.eval 0‖ := by
    nlinarith [norm_nonneg (p.eval 0), norm_nonneg (p.coeff n)]
  have hp0_ne : p.eval 0 ≠ 0 := by
    intro h0
    simp only [h0, norm_zero] at hlt_norm
    linarith [norm_nonneg (p.coeff n)]
  have hp_ne : p ≠ 0 := fun h ↦ hp0_ne (by simp [h])
  have hT_ne : schurTransform n p ≠ 0 := by
    intro h0
    rw [h0, eval_zero, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  let f : ℂ → ℂ := fun z ↦ (C (starRingEnd ℂ (p.eval 0)) * p).eval z
  let g : ℂ → ℂ := fun z ↦ (schurTransform n p).eval z
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1) :=
    (AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _)
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) :=
    (AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _)
  have hrouche : (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt f z) =
      ∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt g z := by
    refine TauCeti.rouche hf_an hg_an fun z hz ↦ ?_
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hdiff : f z - g z = p.coeff n * (conjReciprocal n p).eval z := by
      dsimp only [f, g]
      rw [eval_mul, eval_C, eval_schurTransform]
      ring
    have hf_val : f z = starRingEnd ℂ (p.eval 0) * p.eval z := by
      dsimp only [f]; rw [eval_mul, eval_C]
    rw [hdiff, hf_val, norm_mul, norm_mul, Complex.norm_conj,
      norm_eval_conjReciprocal_of_norm_eq_one hdeg hz1]
    exact mul_lt_mul_of_pos_right hlt_norm (norm_pos_iff.mpr (hno z hz1))
  have hconj0_ne : starRingEnd ℂ (p.eval 0) ≠ 0 := by simpa using hp0_ne
  have hcp_ne : C (starRingEnd ℂ (p.eval 0)) * p ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hconj0_ne) hp_ne
  rw [finsum_analyticOrderNatAt_eval_unitBall hcp_ne,
    finsum_analyticOrderNatAt_eval_unitBall hT_ne,
    cardRootsInUnitDisk_C_mul hconj0_ne p] at hrouche
  exact hrouche.symm

/-- **Schur–Cohn Test, Part 3**: if `p.natDegree ≤ n` and `0 < ((schurTransform n p).eval 0).re`
(equivalently `‖p.coeff n‖ < ‖p.eval 0‖`), then `schurTransform n p ≠ 0` and
`cardRootsInUnitDisk (schurTransform n p) = cardRootsInUnitDisk p`. -/
theorem cardRootsInUnitDisk_schurTransform_of_pos {n : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ n) (hpos : 0 < ((schurTransform n p).eval 0).re) :
    schurTransform n p ≠ 0 ∧
      cardRootsInUnitDisk (schurTransform n p) = cardRootsInUnitDisk p := by
  have hT_ne : schurTransform n p ≠ 0 := by
    intro h0
    rw [h0, eval_zero, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  refine ⟨hT_ne, ?_⟩
  suffices hgen : ∀ k : ℕ, ∀ m : ℕ, ∀ q : ℂ[X],
      (q.roots.filter fun z : ℂ ↦ ‖z‖ = 1).card = k →
      q.natDegree ≤ m →
      0 < ((schurTransform m q).eval 0).re →
      cardRootsInUnitDisk (schurTransform m q) = cardRootsInUnitDisk q from
    hgen _ n p rfl hdeg hpos
  intro k
  induction k with
  | zero =>
    intro m q hk hqdeg hqpos
    refine cardRootsInUnitDisk_schurTransform_of_pos_no_unit_roots hqdeg hqpos fun z hz hqz ↦ ?_
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0] at hqpos
      simp [schurTransform_def] at hqpos
    have hmem : z ∈ q.roots.filter fun w : ℂ ↦ ‖w‖ = 1 :=
      Multiset.mem_filter.mpr ⟨(mem_roots hq_ne).mpr hqz, hz⟩
    have hpos_card : 0 < (q.roots.filter fun w : ℂ ↦ ‖w‖ = 1).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨z, hmem⟩
    omega
  | succ k ih =>
    intro m q hk hqdeg hqpos
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0] at hqpos
      simp [schurTransform_def] at hqpos
    have hne_empty : (q.roots.filter fun z : ℂ ↦ ‖z‖ = 1) ≠ 0 :=
      Multiset.card_pos.mp (by omega)
    obtain ⟨ζ, hζmem⟩ := Multiset.exists_mem_of_ne_zero hne_empty
    obtain ⟨hζroot, hζnorm⟩ := Multiset.mem_filter.mp hζmem
    have hζeval : q.eval ζ = 0 := (mem_roots hq_ne).mp hζroot
    obtain ⟨r, hqr⟩ := dvd_iff_isRoot.mpr hζeval
    have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hqr ▸ hq_ne)
    have hdeg_q : q.natDegree = r.natDegree + 1 := by
      rw [hqr, natDegree_mul (X_sub_C_ne_zero ζ) hr_ne, natDegree_X_sub_C, Nat.add_comm]
    have hm_pos : 1 ≤ m := by omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hr_deg : r.natDegree ≤ m' := by omega
    have hTmul : schurTransform (m' + 1) q =
        C (-starRingEnd ℂ ζ) * (X - C ζ) * schurTransform m' r := by
      rw [hqr, schurTransform_mul_unitCircle hr_deg hζnorm]
    have hζ_ne : ζ ≠ 0 := by
      intro h0
      simp [h0] at hζnorm
    have hζ_conj_mul : (-starRingEnd ℂ ζ) * (-ζ) = 1 := by
      rw [neg_mul_neg, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζnorm]
      norm_num
    have hre_r : ((schurTransform (m' + 1) q).eval 0).re =
        ((schurTransform m' r).eval 0).re := by
      rw [hTmul, eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub,
        hζ_conj_mul, one_mul]
    have hr_pos : 0 < ((schurTransform m' r).eval 0).re := hre_r ▸ hqpos
    have hTr_ne : schurTransform m' r ≠ 0 := by
      intro h0
      rw [h0, eval_zero, Complex.zero_re] at hr_pos
      exact lt_irrefl _ hr_pos
    have hroots_card : (r.roots.filter fun z : ℂ ↦ ‖z‖ = 1).card = k := by
      have hrmul : q.roots = (X - C ζ).roots + r.roots := by
        rw [hqr, roots_mul (mul_ne_zero (X_sub_C_ne_zero ζ) hr_ne)]
      rw [hrmul, Multiset.filter_add, Multiset.card_add, roots_X_sub_C] at hk
      have hsing : (({ζ} : Multiset ℂ).filter fun z : ℂ ↦ ‖z‖ = 1).card = 1 := by
        rw [Multiset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hζnorm h,
          Multiset.card_singleton]
      rw [hsing] at hk
      omega
    have hih := ih m' r hroots_card hr_deg hr_pos
    have hneg_ne : -starRingEnd ℂ ζ ≠ 0 := neg_ne_zero.mpr (by simpa using hζ_ne)
    rw [hTmul, mul_assoc, cardRootsInUnitDisk_C_mul hneg_ne,
      cardRootsInUnitDisk_mul (X_sub_C_ne_zero ζ) hTr_ne,
      cardRootsInUnitDisk_X_sub_C_of_norm_eq_one hζnorm, zero_add, hih,
      hqr, cardRootsInUnitDisk_mul (X_sub_C_ne_zero ζ) hr_ne,
      cardRootsInUnitDisk_X_sub_C_of_norm_eq_one hζnorm, zero_add]

/-- **Schur–Cohn Test, Part 4**: if `p.natDegree ≤ n` and `((schurTransform n p).eval 0).re < 0`
(equivalently `‖p.eval 0‖ < ‖p.coeff n‖`), then `schurTransform n p ≠ 0`,
`conjReciprocal n p ≠ 0`, and
`cardRootsInUnitDisk (schurTransform n p) = cardRootsInUnitDisk (conjReciprocal n p)`. -/
theorem cardRootsInUnitDisk_schurTransform_of_neg {n : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree ≤ n) (hneg : ((schurTransform n p).eval 0).re < 0) :
    schurTransform n p ≠ 0 ∧ conjReciprocal n p ≠ 0 ∧
      cardRootsInUnitDisk (schurTransform n p) = cardRootsInUnitDisk (conjReciprocal n p) := by
  have hT_ne : schurTransform n p ≠ 0 := by
    intro h0
    rw [h0, eval_zero, Complex.zero_re] at hneg
    exact lt_irrefl _ hneg
  have hstar_eq : schurTransform n (conjReciprocal n p) = -schurTransform n p := by
    rw [schurTransform_def, schurTransform_def, conjReciprocal_conjReciprocal hdeg]
    ring
  have hstar_pos : 0 < ((schurTransform n (conjReciprocal n p)).eval 0).re := by
    rw [hstar_eq, eval_neg, Complex.neg_re]
    linarith
  have hstar_ne : conjReciprocal n p ≠ 0 := by
    intro h0
    rw [h0] at hstar_pos
    simp [schurTransform_def] at hstar_pos
  have hpart3 := cardRootsInUnitDisk_schurTransform_of_pos (natDegree_conjReciprocal_le n p)
    hstar_pos
  refine ⟨hT_ne, hstar_ne, ?_⟩
  have hneg_card : cardRootsInUnitDisk (-schurTransform n p) =
      cardRootsInUnitDisk (schurTransform n p) := by
    rw [cardRootsInUnitDisk_def, cardRootsInUnitDisk_def, roots_neg]
  rw [← hneg_card, ← hstar_eq]
  exact hpart3.2

/-- **Schur–Cohn Test, Part 4 (outside root count)**: when `p.natDegree = n` and
`((schurTransform n p).eval 0).re < 0`, `cardRootsInUnitDisk (schurTransform n p)` equals
`cardRootsOutsideUnitDisk p`. -/
theorem cardRootsInUnitDisk_schurTransform_of_neg_eq_outside {n : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree = n) (hneg : ((schurTransform n p).eval 0).re < 0) :
    cardRootsInUnitDisk (schurTransform n p) = cardRootsOutsideUnitDisk p := by
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0] at hneg
    simp [schurTransform_def] at hneg
  rw [(cardRootsInUnitDisk_schurTransform_of_neg hdeg.le hneg).2.2,
    cardRootsInUnitDisk_conjReciprocal hp_ne hdeg]

/-! ### Non-trivial examples and sharpness witnesses -/

/-- Degree-2 non-trivial example: for `p(X) = X ^ 2 - 4 * X + 3 = (X - 1)(X - 3)`, we have
`p.natDegree = 2`, `0 < ((schurTransform 2 p).eval 0).re` (`‖p(0)‖ = 3 > 1 = ‖p_2‖`),
`schurTransform 2 p = -8 * X + 8`, and both `p` and `schurTransform 2 p` have `0` roots strictly
inside the unit disk (illustrating Part 3 in the presence of a unit-circle root at `z = 1`). -/
theorem schurTransform_degree_two_example :
    let p : ℂ[X] := X ^ 2 - C 4 * X + C 3
    p.natDegree = 2 ∧
      0 < ((schurTransform 2 p).eval 0).re ∧
      schurTransform 2 p = C (-8) * X + C 8 ∧
      cardRootsInUnitDisk (schurTransform 2 p) = 0 ∧
      cardRootsInUnitDisk p = 0 := by
  intro p
  have hp_deg : p.natDegree = 2 := by
    dsimp only [p]; compute_degree!
  have hstar_eq : conjReciprocal 2 p = C 3 * X ^ 2 - C 4 * X + C 1 := by
    ext k
    rw [coeff_conjReciprocal]
    match k with
    | 0 => simp [p, coeff_X]
    | 1 => simp [p, coeff_X, coeff_one, map_ofNat]
    | 2 => simp [p, coeff_X, coeff_one, map_ofNat]
    | k + 3 =>
      have hgt : ¬ k + 3 ≤ 2 := by omega
      simp [hgt, coeff_one]
  have hT_eq : schurTransform 2 p = C (-8) * X + C 8 := by
    rw [schurTransform_def, hstar_eq]
    have hp0 : p.eval 0 = 3 := by simp [p]
    have hs0 : (C (3 : ℂ) * X ^ 2 - C 4 * X + C 1).eval 0 = 1 := by simp
    rw [hp0, hs0, map_ofNat, map_one]
    dsimp only [p]
    ext k
    match k with
    | 0 => simp; norm_num
    | 1 => simp [coeff_one]; norm_num
    | 2 => simp [coeff_one]
    | k + 3 => simp [coeff_one]
  have hpos : 0 < ((schurTransform 2 p).eval 0).re := by
    rw [hT_eq]
    norm_num
  have hT_card : cardRootsInUnitDisk (schurTransform 2 p) = 0 := by
    rw [hT_eq]
    have hfac : C (-8 : ℂ) * X + C 8 = C (-8) * (X - C 1) := by
      rw [mul_sub, ← map_mul]; norm_num
    rw [hfac, cardRootsInUnitDisk_C_mul (by norm_num),
      cardRootsInUnitDisk_X_sub_C_of_norm_eq_one (by norm_num)]
  have hp_card : cardRootsInUnitDisk p = 0 := by
    rw [← (cardRootsInUnitDisk_schurTransform_of_pos hp_deg.le hpos).2, hT_card]
  exact ⟨hp_deg, hpos, hT_eq, hT_card, hp_card⟩

/-- Sharpness witness for Part 4: for `p(X) = 2 * X - 1`, we have `p.natDegree = 1`,
`((schurTransform 1 p).eval 0).re < 0`, `cardRootsInUnitDisk (schurTransform 1 p) = 0` and
`cardRootsInUnitDisk (conjReciprocal 1 p) = 0` (matching Part 4), whereas
`cardRootsOutsideUnitDisk (conjReciprocal 1 p) = 1 ≠ 0` while
`cardRootsOutsideUnitDisk (schurTransform 1 p) = 0`.
This shows that Part 4 counts roots *inside* the unit disk, not outside. -/
theorem schurTransform_sharpness_witness :
    let p : ℂ[X] := C 2 * X - C 1
    p.natDegree = 1 ∧
      ((schurTransform 1 p).eval 0).re < 0 ∧
      cardRootsInUnitDisk (schurTransform 1 p) = 0 ∧
      cardRootsInUnitDisk (conjReciprocal 1 p) = 0 ∧
      cardRootsOutsideUnitDisk (conjReciprocal 1 p) = 1 ∧
      cardRootsOutsideUnitDisk (schurTransform 1 p) = 0 := by
  intro p
  have hp_deg : p.natDegree = 1 := by
    dsimp only [p]; compute_degree!
  have hstar_eq : conjReciprocal 1 p = C 2 - X := by
    ext k
    rw [coeff_conjReciprocal]
    match k with
    | 0 => simp [p, coeff_one, map_ofNat]
    | 1 => simp [p]
    | k + 2 =>
      have hgt : ¬ k + 2 ≤ 1 := by omega
      simp [hgt, coeff_X]
  have hT_eq : schurTransform 1 p = C (-3) := by
    ext k
    rw [schurTransform_def, hstar_eq]
    match k with
    | 0 => simp [p, map_ofNat]; norm_num
    | 1 => simp [p, coeff_one, map_ofNat]
    | k + 2 => simp [p, coeff_one, coeff_X]
  have hneg : ((schurTransform 1 p).eval 0).re < 0 := by
    rw [hT_eq]; norm_num
  have hT_in : cardRootsInUnitDisk (schurTransform 1 p) = 0 := by
    rw [hT_eq, cardRootsInUnitDisk_def, roots_C]; simp
  have hT_out : cardRootsOutsideUnitDisk (schurTransform 1 p) = 0 := by
    rw [hT_eq, cardRootsOutsideUnitDisk_def, roots_C]; simp
  have hstar_fac : conjReciprocal 1 p = C (-1) * (X - C 2) := by
    rw [hstar_eq, mul_sub, ← map_mul]
    simp
    ring
  have hstar_in : cardRootsInUnitDisk (conjReciprocal 1 p) = 0 := by
    rw [hstar_fac, cardRootsInUnitDisk_C_mul (by norm_num), cardRootsInUnitDisk_def,
      roots_X_sub_C]
    norm_num
  have hstar_out : cardRootsOutsideUnitDisk (conjReciprocal 1 p) = 1 := by
    have hgt1 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
    rw [hstar_fac, cardRootsOutsideUnitDisk_def, roots_C_mul _ (by norm_num), roots_X_sub_C,
      Multiset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hgt1 h,
      Multiset.card_singleton]
  exact ⟨hp_deg, hneg, hT_in, hstar_in, hstar_out, hT_out⟩

end Polynomial
