module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial Quotient Unit Orders, Primitive Irreducible Polynomials, and Geometric Sums

This module develops polynomial and finite-field arithmetic for the multiplicative order of
$X \bmod P(X)^e$, ceiling-logarithm bounds, primitive irreducible polynomials, unit-group
exponents of primary polynomial quotients, and geometric-sum divisibility modulo $(X - 1)^e$ and
$(X - a)^2$:

1. **Ceiling-logarithm inequalities (`Nat.clog`)**: bridge `PaperLib.Nat.clog_eq_natCeil_logb` to
   `⌈Real.logb p e⌉₊`, companion-block bounds `PaperLib.Nat.clog_le_pred`,
   `PaperLib.Nat.pow_clog_le_pow_pred`, `PaperLib.Nat.clog_le_sub_two_iff`,
   `PaperLib.Nat.clog_eq_pred_iff`, `PaperLib.Nat.pow_clog_eq_pow_pred_iff`, and exact small
   values.
2. **Multiplicative order of `X` modulo `P ^ e` (Lidl--Niederreiter)**: canonical unit
   `PaperLib.Polynomial.quotientXUnit P e hP0 : (K[X] ⧸ Ideal.span {P ^ e})ˣ`
   (`u ^ k = 1 ↔ P ^ e ∣ X ^ k - 1`), root-order equality
   `PaperLib.Polynomial.orderOf_quotientXUnit_one_eq_orderOf_root`, coprimality with `p`, and
   the Lidl--Niederreiter prime-power order formula (`PaperLib.Polynomial.orderOf_quotientXUnit`,
   `PaperLib.Polynomial.orderOf_quotientXUnit_eq_orderOf_root_mul_pow_clog`).
3. **Primitive irreducible polynomials (`PaperLib.Polynomial.IsPrimitiveIrreducible`)**: `_def`,
   `_iff`, cyclic-generator and root-order criteria, existence in every degree `d ≥ 1`
   (`PaperLib.Polynomial.exists_isPrimitiveIrreducible`), and `[Nontrivial]` witnesses over
   `ZMod 2`.
4. **Unit-group exponents of primary polynomial quotients**:
   `PaperLib.Polynomial.exponent_units_quotient_span_irreducible` (`Nat.card K ^ P.natDegree - 1`),
   `PaperLib.Polynomial.exponent_units_quotient_span_X_sub_C_sq` (`p * (Nat.card K - 1)`), and
   `PaperLib.Polynomial.exponent_units_quotient_span_X_sub_C_sq_zmod` (`p * (p - 1)`).
5. **Geometric-sum divisibility modulo `(X - 1)^e` and `(X - C a)^2`**: evaluations modulo `X - 1`
   and `(X - 1) ^ 2`, odd-prime divisibility by `(X - 1) ^ 2`, characteristic-`2` dichotomy
   (`2 * d` with `Odd d` vs `4 ∣ m`), and divisibility modulo `(X - C a) ^ 2`.

## Main declarations

* `PaperLib.Nat.clog_eq_natCeil_logb`, `PaperLib.Nat.clog_two`, `PaperLib.Nat.clog_two_three`,
  `PaperLib.Nat.clog_two_four`, `PaperLib.Nat.clog_three_of_three_le`,
  `PaperLib.Nat.clog_le_pred`, `PaperLib.Nat.pow_clog_le_pow_pred`,
  `PaperLib.Nat.clog_le_sub_two_iff`, `PaperLib.Nat.clog_eq_pred_iff`,
  `PaperLib.Nat.pow_clog_eq_pow_pred_iff`
* `PaperLib.Polynomial.isUnit_quotient_mk_X`, `PaperLib.Polynomial.quotientXUnit`,
  `PaperLib.Polynomial.quotientXUnit_def`, `PaperLib.Polynomial.quotientXUnit_val`,
  `PaperLib.Polynomial.quotientXUnit_pow_val`, `PaperLib.Polynomial.quotientXUnit_pow_eq_one_iff`,
  `PaperLib.Polynomial.orderOf_quotientXUnit_dvd_iff`,
  `PaperLib.Polynomial.natCard_quotient_span_irreducible`,
  `PaperLib.Polynomial.natCard_units_quotient_span_irreducible`,
  `PaperLib.Polynomial.orderOf_quotientXUnit_one_dvd`,
  `PaperLib.Polynomial.coprime_orderOf_quotientXUnit_one`,
  `PaperLib.Polynomial.ne_zero_of_aeval_eq_zero`,
  `PaperLib.Polynomial.orderOf_quotientXUnit_one_eq_orderOf_root`,
  `PaperLib.Polynomial.orderOf_quotientXUnit`,
  `PaperLib.Polynomial.orderOf_quotientXUnit_eq_orderOf_root_mul_pow_clog`
* `PaperLib.Polynomial.IsPrimitiveIrreducible`, `PaperLib.Polynomial.isPrimitiveIrreducible_def`,
  `PaperLib.Polynomial.isPrimitiveIrreducible_iff`,
  `PaperLib.Polynomial.isPrimitiveIrreducible_iff_zpowers_eq_top`,
  `PaperLib.Polynomial.isPrimitiveIrreducible_iff_orderOf_root`,
  `PaperLib.Polynomial.exists_isPrimitiveIrreducible`,
  `PaperLib.Polynomial.isPrimitiveIrreducible_X_sq_add_X_add_one_zmod_two`,
  `PaperLib.Polynomial.isPrimitiveIrreducible_X_sub_one_zmod_two`,
  `PaperLib.Polynomial.not_isPrimitiveIrreducible_X_zmod_two`,
  `PaperLib.Polynomial.not_isPrimitiveIrreducible_cyclotomic_five_zmod_two`
* `PaperLib.Polynomial.exponent_units_quotient_span_irreducible`,
  `PaperLib.Polynomial.exponent_units_quotient_span_irreducible_eq_orderOf`,
  `PaperLib.Polynomial.exponent_units_quotient_span_X_sub_C_sq`,
  `PaperLib.Polynomial.exponent_units_quotient_span_X_sub_C_sq_zmod`,
  `PaperLib.Polynomial.orderOf_quotientXUnit_X_sub_C_sq_eq_exponent`
* `PaperLib.Polynomial.mk_geomSum_mod_X_sub_one`, `PaperLib.Polynomial.X_sub_one_dvd_geomSum_iff`,
  `PaperLib.Polynomial.X_sub_one_dvd_geomSum_zmod_iff`,
  `PaperLib.Polynomial.mk_X_pow_mod_X_sub_one_sq`,
  `PaperLib.Polynomial.mk_geomSum_mod_X_sub_one_sq`,
  `PaperLib.Polynomial.X_sub_one_sq_dvd_geomSum_of_dvd`,
  `PaperLib.Polynomial.X_sub_one_dvd_and_not_sq_dvd_geomSum_two_mul`,
  `PaperLib.Polynomial.X_sub_one_cube_dvd_geomSum_of_four_dvd`,
  `PaperLib.Polynomial.X_sub_C_sq_dvd_geomSum_prime_mul`
-/

public section

/-! ### 1. Ceiling-logarithm inequalities (`Nat.clog`) -/

namespace PaperLib.Nat

section ClogInequalities

/-- `Nat.clog p e` coincides with `⌈Real.logb p e⌉₊` for all natural numbers `p` and `e`. -/
theorem clog_eq_natCeil_logb (p e : ℕ) :
    _root_.Nat.clog p e = ⌈Real.logb (p : ℝ) (e : ℝ)⌉₊ :=
  (Real.natCeil_logb_natCast p e).symm

/-- For `2 ≤ p`, `Nat.clog p 2 = 1`. -/
theorem clog_two {p : ℕ} (hp : 2 ≤ p) : _root_.Nat.clog p 2 = 1 :=
  _root_.Nat.clog_eq_one le_rfl hp

/-- `Nat.clog 2 3 = 2`. -/
theorem clog_two_three : _root_.Nat.clog 2 3 = 2 := by
  refine le_antisymm ((_root_.Nat.clog_le_iff_le_pow (by decide)).mpr (by norm_num)) ?_
  rw [_root_.Nat.succ_le_iff, _root_.Nat.lt_clog_iff_pow_lt (by decide)]
  norm_num

/-- `Nat.clog 2 4 = 2`. -/
theorem clog_two_four : _root_.Nat.clog 2 4 = 2 := by
  simpa using _root_.Nat.clog_pow 2 2 (by decide)

/-- For `3 ≤ p`, `Nat.clog p 3 = 1`. -/
theorem clog_three_of_three_le {p : ℕ} (hp : 3 ≤ p) : _root_.Nat.clog p 3 = 1 :=
  _root_.Nat.clog_eq_one (by decide) hp

/-- For `2 ≤ p` and `1 ≤ e`, `Nat.clog p e ≤ e - 1`. -/
theorem clog_le_pred {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) : _root_.Nat.clog p e ≤ e - 1 := by
  rw [_root_.Nat.clog_le_iff_le_pow (by omega)]
  have h2 : e ≤ 2 ^ (e - 1) := by
    obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' he
    simp only [_root_.Nat.add_sub_cancel]
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ']; omega
  exact h2.trans (_root_.Nat.pow_le_pow_left hp _)

/-- For `2 ≤ p` and `1 ≤ e`, `p ^ Nat.clog p e ≤ p ^ (e - 1)`. -/
theorem pow_clog_le_pow_pred {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) :
    p ^ _root_.Nat.clog p e ≤ p ^ (e - 1) :=
  _root_.Nat.pow_le_pow_right (by omega) (clog_le_pred hp he)

private theorem le_two_pow_sub_two {e : ℕ} (he4 : 4 ≤ e) : e ≤ 2 ^ (e - 2) := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' he4
  rw [show m + 4 - 2 = m + 2 by omega]
  induction m with
  | zero => norm_num
  | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']; omega

/-- For `2 ≤ p` and `2 ≤ e`, `Nat.clog p e ≤ e - 2` holds if and only if `4 ≤ e` or
`(3 ≤ p ∧ 3 ≤ e)`. -/
theorem clog_le_sub_two_iff {p e : ℕ} (hp : 2 ≤ p) (he : 2 ≤ e) :
    _root_.Nat.clog p e ≤ e - 2 ↔ 4 ≤ e ∨ (3 ≤ p ∧ 3 ≤ e) := by
  constructor
  · intro h
    by_cases he4 : 4 ≤ e
    · exact Or.inl he4
    · right
      rcases (show e = 2 ∨ e = 3 by omega) with rfl | rfl
      · rw [clog_two hp] at h; omega
      · refine ⟨?_, le_rfl⟩
        by_contra hp3
        obtain rfl : p = 2 := by omega
        rw [clog_two_three] at h; omega
  · rintro (he4 | ⟨hp3, he3⟩)
    · exact (_root_.Nat.clog_le_iff_le_pow (by omega)).mpr
        ((le_two_pow_sub_two he4).trans (_root_.Nat.pow_le_pow_left hp _))
    · by_cases he4 : 4 ≤ e
      · exact (_root_.Nat.clog_le_iff_le_pow (by omega)).mpr
          ((le_two_pow_sub_two he4).trans (_root_.Nat.pow_le_pow_left hp _))
      · obtain rfl : e = 3 := by omega
        rw [clog_three_of_three_le hp3]

/-- For `2 ≤ p` and `1 ≤ e`, equality `Nat.clog p e = e - 1` holds if and only if
`e = 1`, `e = 2`, or `(p = 2 ∧ e = 3)`. -/
theorem clog_eq_pred_iff {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) :
    _root_.Nat.clog p e = e - 1 ↔ e = 1 ∨ e = 2 ∨ (p = 2 ∧ e = 3) := by
  constructor
  · intro h
    by_cases he1 : e = 1
    · exact Or.inl he1
    by_cases he2 : e = 2
    · exact Or.inr (Or.inl he2)
    by_contra hnot
    have he2' : 2 ≤ e := by omega
    have hcond : 4 ≤ e ∨ (3 ≤ p ∧ 3 ≤ e) := by omega
    have hle := (clog_le_sub_two_iff hp he2').mpr hcond
    omega
  · rintro (rfl | rfl | ⟨rfl, rfl⟩)
    · simp
    · exact clog_two hp
    · exact clog_two_three

/-- For `2 ≤ p` and `1 ≤ e`, equality `p ^ Nat.clog p e = p ^ (e - 1)` holds if and only if
`e = 1`, `e = 2`, or `(p = 2 ∧ e = 3)`. -/
theorem pow_clog_eq_pow_pred_iff {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) :
    p ^ _root_.Nat.clog p e = p ^ (e - 1) ↔ e = 1 ∨ e = 2 ∨ (p = 2 ∧ e = 3) := by
  rw [(_root_.Nat.pow_right_injective hp).eq_iff, clog_eq_pred_iff hp he]

end ClogInequalities

end PaperLib.Nat

section PolynomialOrders

open _root_.Polynomial

namespace PaperLib.Polynomial

/-! ### 2. Multiplicative order of `X` modulo `P ^ e` over finite fields -/

section QuotientXUnit

variable {K : Type*} [Field K]

/-- If `P : K[X]` satisfies `P.eval 0 ≠ 0`, then the residue class of `X` in
`K[X] ⧸ Ideal.span {P ^ e}` is a unit for every `e : ℕ`. -/
theorem isUnit_quotient_mk_X {P : K[X]} (e : ℕ) (hP0 : P.eval 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {P ^ e}) X) := by
  have hnotdvd : ¬ (X : K[X]) ∣ P := by
    rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
  rcases ((Irreducible.coprime_iff_not_dvd irreducible_X).mpr hnotdvd).pow_right with ⟨u, v, huv⟩
  refine isUnit_iff_exists_inv'.mpr ⟨Ideal.Quotient.mk (Ideal.span {P ^ e}) u, ?_⟩
  rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {P ^ e})), ← map_sub,
    show u * X - 1 = -(v * P ^ e) by calc u * X - 1 = u * X - (u * X + v * P ^ e) := by rw [huv]
      _ = -(v * P ^ e) := by ring, Ideal.Quotient.eq_zero_iff_dvd]
  exact dvd_neg.mpr (dvd_mul_left (P ^ e) v)

/-- The canonical unit lifting `X` inside `(K[X] ⧸ Ideal.span {P ^ e})ˣ` whenever
`P.eval 0 ≠ 0`. -/
@[expose] noncomputable def quotientXUnit (P : K[X]) (e : ℕ) (hP0 : P.eval 0 ≠ 0) :
    (K[X] ⧸ Ideal.span {P ^ e})ˣ :=
  (isUnit_quotient_mk_X e hP0).unit

theorem quotientXUnit_def (P : K[X]) (e : ℕ) (hP0 : P.eval 0 ≠ 0) :
    quotientXUnit P e hP0 = (isUnit_quotient_mk_X e hP0).unit :=
  rfl

@[simp, grind =]
theorem quotientXUnit_val (P : K[X]) (e : ℕ) (hP0 : P.eval 0 ≠ 0) :
    ((quotientXUnit P e hP0 : (K[X] ⧸ Ideal.span {P ^ e})ˣ) : K[X] ⧸ Ideal.span {P ^ e}) =
      Ideal.Quotient.mk (Ideal.span {P ^ e}) X :=
  IsUnit.unit_spec (isUnit_quotient_mk_X e hP0)

@[grind =]
theorem quotientXUnit_pow_val (P : K[X]) (e : ℕ) (hP0 : P.eval 0 ≠ 0) (k : ℕ) :
    (((quotientXUnit P e hP0 ^ k : (K[X] ⧸ Ideal.span {P ^ e})ˣ) :
        K[X] ⧸ Ideal.span {P ^ e})) =
      Ideal.Quotient.mk (Ideal.span {P ^ e}) (X ^ k) := by
  rw [Units.val_pow_eq_pow_val, quotientXUnit_val, map_pow]

/-- The `k`-th power of `quotientXUnit P e hP0` equals `1` if and only if `P ^ e ∣ X ^ k - 1`. -/
theorem quotientXUnit_pow_eq_one_iff (P : K[X]) (e : ℕ) (hP0 : P.eval 0 ≠ 0) (k : ℕ) :
    quotientXUnit P e hP0 ^ k = 1 ↔ P ^ e ∣ X ^ k - 1 := by
  rw [Units.ext_iff, Units.val_one, quotientXUnit_pow_val,
    ← map_one (Ideal.Quotient.mk (Ideal.span {P ^ e})), ← sub_eq_zero, ← map_sub,
    Ideal.Quotient.eq_zero_iff_dvd]

/-- The multiplicative order of `quotientXUnit P e hP0` divides `k` if and only if
`P ^ e ∣ X ^ k - 1`. -/
theorem orderOf_quotientXUnit_dvd_iff (P : K[X]) (e : ℕ) (hP0 : P.eval 0 ≠ 0) (k : ℕ) :
    orderOf (quotientXUnit P e hP0) ∣ k ↔ P ^ e ∣ X ^ k - 1 :=
  orderOf_dvd_iff_pow_eq_one.trans (quotientXUnit_pow_eq_one_iff P e hP0 k)

/-- Every root `α` in a field extension `L / K` of a polynomial `P : K[X]` with `P.eval 0 ≠ 0`
is nonzero. -/
theorem ne_zero_of_aeval_eq_zero {L : Type*} [Field L] [Algebra K L]
    {P : K[X]} (hP0 : P.eval 0 ≠ 0) {α : L} (hα : aeval α P = 0) :
    α ≠ 0 := by
  rintro rfl
  have hmap : algebraMap K L (P.eval 0) = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    simpa [aeval_def, eval₂_at_zero] using hα
  exact hP0 ((algebraMap K L).injective (by simpa using hmap))

/-- For an irreducible polynomial `P : K[X]` with `P.eval 0 ≠ 0`, any root `α` of `P` in any
field extension `L / K` has the same multiplicative order as `quotientXUnit P 1 hP0`. -/
theorem orderOf_quotientXUnit_one_eq_orderOf_root {L : Type*} [Field L] [Algebra K L]
    {P : K[X]} (hirr : Irreducible P) (hP0 : P.eval 0 ≠ 0)
    {α : L} (hα : aeval α P = 0) :
    orderOf (quotientXUnit P 1 hP0) = orderOf α := by
  rw [orderOf_eq_orderOf_iff]
  intro k
  rw [quotientXUnit_pow_eq_one_iff, pow_one, ← hirr.dvd_iff_aeval_eq_zero hα, map_sub, map_pow,
    aeval_X, map_one, sub_eq_zero]

/-- For an irreducible polynomial `P : K[X]` over a field `K`, the quotient field
`K[X] ⧸ Ideal.span {P}` has cardinality `Nat.card K ^ P.natDegree`. -/
theorem natCard_quotient_span_irreducible {P : K[X]} (hirr : Irreducible P) :
    Nat.card (K[X] ⧸ Ideal.span {P}) = Nat.card K ^ P.natDegree := by
  have hfin : Module.finrank K (K[X] ⧸ Ideal.span {P}) = P.natDegree :=
    finrank_quotient_span_eq_natDegree (f := P)
  have : Module.Finite K (K[X] ⧸ Ideal.span {P}) :=
    Module.finite_of_finrank_pos (hfin.symm ▸ hirr.natDegree_pos)
  rw [Module.natCard_eq_pow_finrank (K := K), hfin]

/-- For an irreducible polynomial `P : K[X]` over a field `K`, the unit group
`(K[X] ⧸ Ideal.span {P})ˣ` has cardinality `Nat.card K ^ P.natDegree - 1`. -/
theorem natCard_units_quotient_span_irreducible {P : K[X]} (hirr : Irreducible P) :
    Nat.card (K[X] ⧸ Ideal.span {P})ˣ = Nat.card K ^ P.natDegree - 1 := by
  have : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  let _ : Field (K[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field (Ideal.span {P})
  rw [Nat.card_units, natCard_quotient_span_irreducible hirr]

private theorem natCard_units_quotient_span_pow_one {P : K[X]} (hirr : Irreducible P) :
    Nat.card (K[X] ⧸ Ideal.span {P ^ 1})ˣ = Nat.card K ^ P.natDegree - 1 := by
  have heq : Ideal.span {P ^ 1} = Ideal.span {P} := by rw [pow_one]
  rw [Nat.card_congr (Units.mapEquiv (Ideal.quotEquivOfEq heq).toMulEquiv).toEquiv,
    natCard_units_quotient_span_irreducible hirr]

/-- For an irreducible polynomial `P : K[X]` over a field `K` with `P.eval 0 ≠ 0`,
`orderOf (quotientXUnit P 1 hP0)` divides `Nat.card K ^ P.natDegree - 1`. -/
theorem orderOf_quotientXUnit_one_dvd {P : K[X]} (hirr : Irreducible P) (hP0 : P.eval 0 ≠ 0) :
    orderOf (quotientXUnit P 1 hP0) ∣ Nat.card K ^ P.natDegree - 1 := by
  rw [← natCard_units_quotient_span_pow_one hirr]
  exact orderOf_dvd_natCard (quotientXUnit P 1 hP0)

end QuotientXUnit

section FiniteFieldOrders

variable {K : Type*} [Field K] [Finite K]

private theorem card_pow_sub_one_pos {d : ℕ} (hd : 0 < d) : 0 < Nat.card K ^ d - 1 := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hpow : 2 ≤ Nat.card K ^ d :=
    le_trans (by simpa using hq) (Nat.pow_le_pow_right (by omega) hd)
  omega

private theorem prime_dvd_natCard_of_charP {p : ℕ} [CharP K p] :
    p ∣ Nat.card K := by
  let _ := Fintype.ofFinite K
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  rw [Nat.card_eq_fintype_card, hn]
  exact dvd_pow_self p n.ne_zero

private theorem coprime_pow_sub_one_of_dvd {p q : ℕ} (hp : p.Prime) (hq : p ∣ q)
    (hq1 : 1 ≤ q) : Nat.Coprime (q - 1) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have hsub := Nat.dvd_sub hq hdvd
  rw [Nat.sub_sub_self hq1] at hsub
  exact hp.not_dvd_one hsub

/-- Over a finite field `K` of prime characteristic `p`, `orderOf (quotientXUnit P 1 hP0)` is
coprime to `p` for every irreducible `P : K[X]` with `P.eval 0 ≠ 0`. -/
theorem coprime_orderOf_quotientXUnit_one {p : ℕ} [Fact p.Prime] [CharP K p]
    {P : K[X]} (hirr : Irreducible P) (hP0 : P.eval 0 ≠ 0) :
    Nat.Coprime (orderOf (quotientXUnit P 1 hP0)) p := by
  have hp : p.Prime := Fact.out
  have hpow_dvd : p ∣ Nat.card K ^ P.natDegree :=
    (prime_dvd_natCard_of_charP (K := K)).trans (dvd_pow_self _ hirr.natDegree_pos.ne')
  exact (coprime_pow_sub_one_of_dvd hp hpow_dvd (Nat.one_le_pow _ _ Nat.card_pos)).coprime_dvd_left
    (orderOf_quotientXUnit_one_dvd hirr hP0)

/-- Over a finite field `K` of prime characteristic `p`, for any irreducible polynomial `P : K[X]`
with `P.eval 0 ≠ 0` and any `0 < e`, the multiplicative order of `X` modulo `P ^ e` equals
`orderOf (quotientXUnit P 1 hP0) * p ^ Nat.clog p e` (Lidl--Niederreiter). -/
theorem orderOf_quotientXUnit {p : ℕ} [Fact p.Prime] [CharP K p]
    {P : K[X]} (hirr : Irreducible P) (hP0 : P.eval 0 ≠ 0) {e : ℕ} (he : 0 < e) :
    orderOf (quotientXUnit P e hP0) = orderOf (quotientXUnit P 1 hP0) * p ^ Nat.clog p e := by
  have hp : p.Prime := Fact.out
  set m := orderOf (quotientXUnit P 1 hP0) with hm_def
  set n := orderOf (quotientXUnit P e hP0) with hn_def
  set t := Nat.clog p e with ht_def
  have hcop : m.Coprime p := coprime_orderOf_quotientXUnit_one hirr hP0
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos (orderOf_quotientXUnit_one_dvd hirr hP0)
    (card_pow_sub_one_pos hirr.natDegree_pos)
  have hP_dvd : P ∣ X ^ m - 1 := by
    simpa [pow_one] using (orderOf_quotientXUnit_dvd_iff P 1 hP0 m).mp dvd_rfl
  have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hP2_not_dvd : ¬ P ^ 2 ∣ X ^ m - 1 := by
    rintro ⟨Q, hQ⟩
    have hderiv := congr_arg derivative hQ
    rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero,
      derivative_mul, derivative_pow_succ] at hderiv
    have hP_dvd_deriv : P ∣ C (m : K) * X ^ (m - 1) :=
      ⟨C ((1 : ℕ) + 1 : K) * derivative P * Q + P * derivative Q,
        by rw [hderiv]; simp only [pow_one]; ring⟩
    have hmK : (m : K) ≠ 0 := fun h0 ↦
      hp.not_dvd_one (hcop ▸ Nat.dvd_gcd ((CharP.cast_eq_zero_iff K p m).mp h0) dvd_rfl)
    have hP_dvd_Xpow : P ∣ X ^ (m - 1) :=
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hmK)).dvd_mul_left.mp hP_dvd_deriv
    have hassoc := hirr.associated_of_dvd irreducible_X (hP_prime.dvd_of_dvd_pow hP_dvd_Xpow)
    have hX_dvd_P : X ∣ P := hassoc.symm.dvd
    rw [X_dvd_iff, coeff_zero_eq_eval_zero] at hX_dvd_P
    exact hP0 hX_dvd_P
  have hn_dvd : n ∣ m * p ^ t := by
    rw [hn_def, orderOf_quotientXUnit_dvd_iff, pow_mul, ← one_pow (p ^ t), ← sub_pow_char_pow]
    exact (pow_dvd_pow P (Nat.le_pow_clog hp.one_lt e)).trans (pow_dvd_pow_of_dvd hP_dvd _)
  have hm_dvd_n : m ∣ n := by
    rw [hm_def, orderOf_quotientXUnit_dvd_iff, pow_one]
    exact (dvd_pow_self P he.ne').trans ((orderOf_quotientXUnit_dvd_iff P e hP0 n).mp dvd_rfl)
  rcases hm_dvd_n with ⟨r, hr⟩
  obtain ⟨s, hs_le, rfl⟩ :=
    (Nat.dvd_prime_pow hp).mp ((mul_dvd_mul_iff_left hm_pos.ne').mp (hr ▸ hn_dvd))
  have ht_le_s : t ≤ s := by
    rw [ht_def, Nat.clog_le_iff_le_pow hp.one_lt]
    by_contra hlt
    push Not at hlt
    have hPe_dvd : P ^ e ∣ (X ^ m - 1) ^ p ^ s := by
      have h1 : P ^ e ∣ X ^ (m * p ^ s) - 1 :=
        hr ▸ (orderOf_quotientXUnit_dvd_iff P e hP0 n).mp dvd_rfl
      rwa [pow_mul, ← one_pow (p ^ s), ← sub_pow_char_pow] at h1
    rcases hP_dvd with ⟨R, hR⟩
    have hnot_dvd_R : ¬ P ∣ R := fun ⟨S, hS⟩ ↦ hP2_not_dvd ⟨S, by rw [hR, hS]; ring⟩
    rw [hR, mul_pow] at hPe_dvd
    have hsucc_dvd : P ^ (p ^ s) * P ∣ P ^ (p ^ s) * R ^ (p ^ s) :=
      (pow_succ P (p ^ s) ▸ pow_dvd_pow P (Nat.succ_le_of_lt hlt)).trans hPe_dvd
    exact hnot_dvd_R (hP_prime.dvd_of_dvd_pow
      ((mul_dvd_mul_iff_left (pow_ne_zero _ hirr.ne_zero)).mp hsucc_dvd))
  rw [hr, le_antisymm hs_le ht_le_s]

/-- Over a finite field `K` of prime characteristic `p`, for an irreducible polynomial `P : K[X]`
with `P.eval 0 ≠ 0`, `0 < e`, and any root `α` of `P` in any field extension `L / K`,
`orderOf (quotientXUnit P e hP0) = orderOf α * p ^ Nat.clog p e`. -/
theorem orderOf_quotientXUnit_eq_orderOf_root_mul_pow_clog
    {L : Type*} [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime] [CharP K p]
    {P : K[X]} (hirr : Irreducible P) (hP0 : P.eval 0 ≠ 0) {e : ℕ} (he : 0 < e)
    {α : L} (hα : aeval α P = 0) :
    orderOf (quotientXUnit P e hP0) = orderOf α * p ^ Nat.clog p e := by
  rw [orderOf_quotientXUnit hirr hP0 he, orderOf_quotientXUnit_one_eq_orderOf_root hirr hP0 hα]

end FiniteFieldOrders

/-! ### 3. Primitive irreducible polynomials over finite fields -/

section PrimitiveIrreducibleDefs

variable {K : Type*} [Field K]

/-- A polynomial `P : K[X]` over a field `K` is *primitive irreducible* if `K` is finite, `P` is
monic and irreducible with nonzero constant term `P.eval 0 ≠ 0`, and the residue class of `X` has
maximal multiplicative order `Nat.card K ^ P.natDegree - 1` in `(K[X] ⧸ Ideal.span {P ^ 1})ˣ`. -/
@[expose] def IsPrimitiveIrreducible (P : K[X]) : Prop :=
  Finite K ∧ P.Monic ∧ Irreducible P ∧ ∃ hP0 : P.eval 0 ≠ 0,
    orderOf (quotientXUnit P 1 hP0) = Nat.card K ^ P.natDegree - 1

theorem isPrimitiveIrreducible_def {P : K[X]} :
    IsPrimitiveIrreducible P ↔
      Finite K ∧ P.Monic ∧ Irreducible P ∧ ∃ hP0 : P.eval 0 ≠ 0,
        orderOf (quotientXUnit P 1 hP0) = Nat.card K ^ P.natDegree - 1 :=
  Iff.rfl

theorem isPrimitiveIrreducible_iff [Finite K] {P : K[X]} :
    IsPrimitiveIrreducible P ↔
      P.Monic ∧ Irreducible P ∧ P.eval 0 ≠ 0 ∧
        ∀ hP0 : P.eval 0 ≠ 0,
          orderOf (quotientXUnit P 1 hP0) = Nat.card K ^ P.natDegree - 1 :=
  ⟨fun ⟨_, hm, hi, hP0, hord⟩ ↦ ⟨hm, hi, hP0, fun _ ↦ hord⟩,
    fun ⟨hm, hi, hP0, hord⟩ ↦ ⟨inferInstance, hm, hi, hP0, hord hP0⟩⟩

theorem IsPrimitiveIrreducible.finite {P : K[X]} (hP : IsPrimitiveIrreducible P) : Finite K :=
  hP.1

theorem IsPrimitiveIrreducible.monic {P : K[X]} (hP : IsPrimitiveIrreducible P) : P.Monic :=
  hP.2.1

theorem IsPrimitiveIrreducible.irreducible {P : K[X]} (hP : IsPrimitiveIrreducible P) :
    Irreducible P :=
  hP.2.2.1

theorem IsPrimitiveIrreducible.eval_zero_ne_zero {P : K[X]} (hP : IsPrimitiveIrreducible P) :
    P.eval 0 ≠ 0 :=
  hP.2.2.2.1

theorem IsPrimitiveIrreducible.orderOf_quotientXUnit_one {P : K[X]}
    (hP : IsPrimitiveIrreducible P) :
    orderOf (quotientXUnit P 1 hP.eval_zero_ne_zero) = Nat.card K ^ P.natDegree - 1 :=
  hP.2.2.2.2

end PrimitiveIrreducibleDefs

section PrimitiveIrreducible

variable {K : Type*} [Field K] [Finite K]

/-- A polynomial `P : K[X]` over a finite field `K` is primitive irreducible if and only if it is
monic, irreducible, has `P.eval 0 ≠ 0`, and `quotientXUnit P 1 hP0` generates the full unit group
`(K[X] ⧸ Ideal.span {P ^ 1})ˣ`. -/
theorem isPrimitiveIrreducible_iff_zpowers_eq_top {P : K[X]} :
    IsPrimitiveIrreducible P ↔
      P.Monic ∧ Irreducible P ∧ ∃ hP0 : P.eval 0 ≠ 0,
        Subgroup.zpowers (quotientXUnit P 1 hP0) = ⊤ := by
  constructor
  · rintro ⟨_, hm, hi, hP0, hord⟩
    refine ⟨hm, hi, hP0, ?_⟩
    have hcard := natCard_units_quotient_span_pow_one hi
    have hpos : 0 < Nat.card (K[X] ⧸ Ideal.span {P ^ 1})ˣ :=
      hcard ▸ card_pow_sub_one_pos hi.natDegree_pos
    have : Finite (K[X] ⧸ Ideal.span {P ^ 1})ˣ := Nat.finite_of_card_ne_zero hpos.ne'
    exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  · rintro ⟨hm, hi, hP0, htop⟩
    exact ⟨inferInstance, hm, hi, hP0,
      by rw [← natCard_units_quotient_span_pow_one hi, ← Nat.card_zpowers, htop, Subgroup.card_top]⟩

/-- For a monic irreducible polynomial `P : K[X]` over a finite field `K` and any root `α` of `P`
in a field extension `L / K`, `P` is primitive irreducible if and only if
`orderOf α = Nat.card K ^ P.natDegree - 1`. -/
theorem isPrimitiveIrreducible_iff_orderOf_root {L : Type*} [Field L] [Algebra K L]
    {P : K[X]} (hm : P.Monic) (hirr : Irreducible P) {α : L} (hα : aeval α P = 0) :
    IsPrimitiveIrreducible P ↔ orderOf α = Nat.card K ^ P.natDegree - 1 := by
  constructor
  · intro hP
    rw [← orderOf_quotientXUnit_one_eq_orderOf_root hirr hP.eval_zero_ne_zero hα,
      hP.orderOf_quotientXUnit_one]
  · intro hord
    have hpos : 0 < Nat.card K ^ P.natDegree - 1 := card_pow_sub_one_pos hirr.natDegree_pos
    have hα_ne : α ≠ 0 := by
      rintro rfl
      have hord0 : orderOf (0 : L) = 0 := orderOf_eq_zero_iff.mpr fun hfin ↦ by
        rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨k, hk, hpow⟩
        exact zero_ne_one (by rwa [zero_pow hk.ne'] at hpow)
      omega
    have hP0 : P.eval 0 ≠ 0 := fun h0 ↦ by
      have hXdvd : (X : K[X]) ∣ P := by rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
      have hPX := eq_of_monic_of_associated hm monic_X
        (irreducible_X.associated_of_dvd hirr hXdvd).symm
      exact hα_ne (by simpa [hPX] using hα)
    exact ⟨inferInstance, hm, hirr, hP0,
      by rw [orderOf_quotientXUnit_one_eq_orderOf_root hirr hP0 hα, hord]⟩

end PrimitiveIrreducible

section PrimitiveIrreducibleExistenceAndWitnesses

/-- Over every finite field `K` and for every positive integer `d`, there exists a primitive
irreducible polynomial `P : K[X]` of degree `d`. -/
theorem exists_isPrimitiveIrreducible (K : Type*) [Field K] [Finite K] {d : ℕ} (hd : 0 < d) :
    ∃ P : K[X], IsPrimitiveIrreducible P ∧ P.natDegree = d := by
  obtain ⟨p, _⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : NeZero d := ⟨hd.ne'⟩
  let L := FiniteField.Extension K p d
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hg_ord : orderOf (g : L) = Nat.card K ^ d - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
      FiniteField.natCard_extension K p d]
  have hint : IsIntegral K (g : L) := Algebra.IsIntegral.isIntegral (g : L)
  have hdeg : (minpoly K (g : L)).natDegree = d := by
    have hadj_top : IntermediateField.adjoin K {(g : L)} = ⊤ := by
      rw [eq_top_iff]
      intro x _
      by_cases hx : x = 0
      · exact hx ▸ zero_mem _
      · obtain ⟨k, hk⟩ := hg (Units.mk0 x hx)
        have hgx : (g : L) ^ k = x := by
          simpa [Units.val_zpow_eq_zpow_val] using congr_arg Units.val hk
        exact hgx ▸ zpow_mem (IntermediateField.mem_adjoin_simple_self K (g : L)) k
    have hfin := IntermediateField.adjoin.finrank hint
    rw [hadj_top, IntermediateField.finrank_top'] at hfin
    rw [← hfin, FiniteField.finrank_extension K p d]
  refine ⟨minpoly K (g : L), ?_, hdeg⟩
  rw [isPrimitiveIrreducible_iff_orderOf_root (minpoly.monic hint)
    (minpoly.irreducible hint) (minpoly.aeval K (g : L)), hdeg, hg_ord]

/-! #### Positive and negative `[Nontrivial]` witnesses for `IsPrimitiveIrreducible` -/

/-- `X ^ 2 + X + 1` over `ZMod 2` is primitive irreducible of degree `2`. -/
theorem isPrimitiveIrreducible_X_sq_add_X_add_one_zmod_two :
    IsPrimitiveIrreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  set P : (ZMod 2)[X] := X ^ 2 + X + 1
  have hdeg : P.natDegree = 2 := by
    rw [show P = X ^ 2 + (X + 1) by ring, natDegree_add_eq_left_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_add_le X 1) (by simp)), natDegree_X_pow]
  have hm : P.Monic := (show P = X ^ 2 + (X + 1) by ring) ▸
    (monic_X_pow 2).add_of_left (lt_of_le_of_lt (degree_add_le X 1) (by simp))
  have hno_root : ∀ a : ZMod 2, P.eval a ≠ 0 := fun a ↦ by
    fin_cases a
    · change eval (0 : ZMod 2) (X ^ 2 + X + 1) ≠ 0; simp
    · change eval (1 : ZMod 2) (X ^ 2 + X + 1) ≠ 0
      simp only [eval_add, eval_pow, eval_X, eval_one, one_pow]; decide
  have hirr : Irreducible P :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun a ha ↦ hno_root a ha
  refine ⟨inferInstance, hm, hirr, hno_root 0, ?_⟩
  have hcard : Nat.card (ZMod 2) ^ P.natDegree - 1 = 3 := by rw [Nat.card_zmod, hdeg]; rfl
  rw [hcard]
  rcases Nat.prime_three.eq_one_or_self_of_dvd _
      (hcard ▸ orderOf_quotientXUnit_one_dvd hirr (hno_root 0)) with h1 | h3
  · exfalso
    have hPdvd : P ∣ X - C 1 := by
      simpa [pow_one] using (orderOf_quotientXUnit_dvd_iff P 1 (hno_root 0) 1).mp (by rw [h1])
    have hle := natDegree_le_of_dvd hPdvd (monic_X_sub_C (1 : ZMod 2)).ne_zero
    rw [hdeg, natDegree_X_sub_C] at hle; omega
  · exact h3

/-- `X - 1` over `ZMod 2` is primitive irreducible of degree `1` (`2 ^ 1 - 1 = 1`). -/
theorem isPrimitiveIrreducible_X_sub_one_zmod_two :
    IsPrimitiveIrreducible (X - 1 : (ZMod 2)[X]) := by
  have hX1 : (X - 1 : (ZMod 2)[X]) = X - C 1 := by simp
  have hirr : Irreducible (X - 1 : (ZMod 2)[X]) := hX1 ▸ irreducible_X_sub_C 1
  have hP0 : (X - 1 : (ZMod 2)[X]).eval 0 ≠ 0 := by simp
  have hdeg : (X - 1 : (ZMod 2)[X]).natDegree = 1 := hX1 ▸ natDegree_X_sub_C 1
  refine ⟨inferInstance, hX1 ▸ monic_X_sub_C 1, hirr, hP0, ?_⟩
  rw [Nat.card_zmod, hdeg]
  exact Nat.eq_one_of_dvd_one
    (by simpa [Nat.card_zmod, hdeg] using orderOf_quotientXUnit_one_dvd hirr hP0)

/-- `X` over `ZMod 2` is monic and irreducible yet not primitive irreducible because
`X.eval 0 = 0`. -/
theorem not_isPrimitiveIrreducible_X_zmod_two :
    ¬ IsPrimitiveIrreducible (X : (ZMod 2)[X]) :=
  fun h ↦ h.eval_zero_ne_zero (by simp)

/-- `X ^ 4 + X ^ 3 + X ^ 2 + X + 1` over `ZMod 2` is monic, irreducible of degree `4`, and has
nonzero constant term, yet is not primitive irreducible because its multiplicative order divides
`5 < 2 ^ 4 - 1 = 15`. -/
theorem not_isPrimitiveIrreducible_cyclotomic_five_zmod_two :
    Irreducible (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) ∧
      ¬ IsPrimitiveIrreducible (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  set P : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  have hlt_deg : (X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).degree < (X ^ 4 : (ZMod 2)[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (by simp))
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (by simp))
    exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (by rw [degree_X_pow]; decide) (by rw [degree_X_pow]; decide))
  have hm : P.Monic := (show P = X ^ 4 + (X ^ 3 + X ^ 2 + X + 1) by ring) ▸
    (monic_X_pow 4).add_of_left hlt_deg
  have hdeg : P.natDegree = 4 := by
    rw [show P = X ^ 4 + (X ^ 3 + X ^ 2 + X + 1) by ring,
      natDegree_add_eq_left_of_degree_lt hlt_deg, natDegree_X_pow]
  have hno_root : ∀ a : ZMod 2, P.eval a ≠ 0 := fun a ↦ by
    fin_cases a
    · change eval (0 : ZMod 2) (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ≠ 0; simp
    · change eval (1 : ZMod 2) (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ≠ 0
      simp only [eval_add, eval_pow, eval_X, eval_one, one_pow]; decide
  have hP5 : P ∣ X ^ 5 - 1 := ⟨X - 1, by
    rw [← geom_sum_mul (X : (ZMod 2)[X]) 5]; congr 1; simp [P, Finset.sum_range_succ]; ring⟩
  have hirr : Irreducible P := by
    obtain ⟨Q, hQ_irr, hQ_dvd⟩ := exists_irreducible_of_natDegree_pos (by omega : 0 < P.natDegree)
    have hQ0 : Q.eval 0 ≠ 0 := fun h0 ↦ by
      rcases hQ_dvd with ⟨R, hR⟩; exact hno_root 0 (by rw [hR, eval_mul, h0, zero_mul])
    have hdvd5 : orderOf (quotientXUnit Q 1 hQ0) ∣ 5 :=
      (orderOf_quotientXUnit_dvd_iff Q 1 hQ0 5).mpr (by simpa using hQ_dvd.trans hP5)
    rcases Nat.prime_five.eq_one_or_self_of_dvd _ hdvd5 with h1 | h5
    · exfalso
      have hQdvd1 : Q ∣ X - C 1 := by
        simpa [pow_one] using (orderOf_quotientXUnit_dvd_iff Q 1 hQ0 1).mp (by rw [h1])
      have hroot1 := dvd_iff_isRoot.mp
        (hQ_irr.associated_of_dvd (irreducible_X_sub_C (1 : ZMod 2)) hQdvd1).symm.dvd
      rcases hQ_dvd with ⟨R, hR⟩; exact hno_root 1 (by rw [hR, eval_mul, hroot1, zero_mul])
    · have hdvd_card := orderOf_quotientXUnit_one_dvd hQ_irr hQ0
      rw [h5, Nat.card_zmod] at hdvd_card
      have hQ_le : Q.natDegree ≤ 4 := hdeg ▸ natDegree_le_of_dvd hQ_dvd hm.ne_zero
      have hQ_pos : 0 < Q.natDegree := hQ_irr.natDegree_pos
      rcases (show Q.natDegree = 1 ∨ Q.natDegree = 2 ∨ Q.natDegree = 3 ∨ Q.natDegree = 4 by omega)
          with h | h | h | h
      · rw [h] at hdvd_card; exact absurd hdvd_card (by decide)
      · rw [h] at hdvd_card; exact absurd hdvd_card (by decide)
      · rw [h] at hdvd_card; exact absurd hdvd_card (by decide)
      · exact (associated_of_dvd_of_natDegree_le hQ_dvd hm.ne_zero (by omega)).irreducible hQ_irr
  refine ⟨hirr, fun hprim ↦ ?_⟩
  have hdvd5 : orderOf (quotientXUnit P 1 hprim.eval_zero_ne_zero) ∣ 5 := by
    rwa [orderOf_quotientXUnit_dvd_iff, pow_one]
  have hord15 : orderOf (quotientXUnit P 1 hprim.eval_zero_ne_zero) = 15 := by
    rw [hprim.orderOf_quotientXUnit_one, Nat.card_zmod, hdeg]; rfl
  exact absurd (hord15 ▸ hdvd5) (by decide)

end PrimitiveIrreducibleExistenceAndWitnesses

/-! ### 4. Unit-group exponents of primary polynomial quotients -/

section UnitExponents

/-- For an irreducible polynomial `P : K[X]` over a finite field `K`, the exponent of the unit
group `(K[X] ⧸ Ideal.span {P})ˣ` equals `Nat.card K ^ P.natDegree - 1`. -/
theorem exponent_units_quotient_span_irreducible {K : Type*} [Field K] [Finite K]
    {P : K[X]} (hirr : Irreducible P) :
    Monoid.exponent (K[X] ⧸ Ideal.span {P})ˣ = Nat.card K ^ P.natDegree - 1 := by
  have : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  let _ : Field (K[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field (Ideal.span {P})
  have hcard := natCard_quotient_span_irreducible hirr
  have : Finite (K[X] ⧸ Ideal.span {P}) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ Nat.card_pos.ne')
  rw [IsCyclic.exponent_eq_card, natCard_units_quotient_span_irreducible hirr]

/-- When `P : K[X]` is primitive irreducible over a finite field `K`, the exponent of
`(K[X] ⧸ Ideal.span {P})ˣ` equals `orderOf (quotientXUnit P 1 hP.eval_zero_ne_zero)`. -/
theorem exponent_units_quotient_span_irreducible_eq_orderOf {K : Type*} [Field K] [Finite K]
    {P : K[X]} (hP : IsPrimitiveIrreducible P) :
    Monoid.exponent (K[X] ⧸ Ideal.span {P})ˣ =
      orderOf (quotientXUnit P 1 hP.eval_zero_ne_zero) := by
  rw [exponent_units_quotient_span_irreducible hP.irreducible, hP.orderOf_quotientXUnit_one]

/-- Over a finite field `K` of prime characteristic `p` and any `a : K`, the unit group of
`K[X] ⧸ Ideal.span {(X - C a) ^ 2}` has exponent `p * (Nat.card K - 1)`. -/
theorem exponent_units_quotient_span_X_sub_C_sq {K : Type*} [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (a : K) :
    Monoid.exponent (K[X] ⧸ Ideal.span {(X - C a) ^ 2})ˣ = p * (Nat.card K - 1) := by
  have hp : p.Prime := Fact.out
  set I : Ideal K[X] := Ideal.span {(X - C a) ^ 2}
  set mk := Ideal.Quotient.mk I
  apply Nat.dvd_antisymm
  · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro u
    obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (u : K[X] ⧸ I)
    have hQa : Q.eval a ≠ 0 := fun h0 ↦ by
      obtain ⟨V, hV⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (K[X] ⧸ I)ˣ) : K[X] ⧸ I)
      have hmul : mk (Q * V - 1) = 0 := by
        rw [map_sub, map_mul, map_one, hQ, hV, Units.mul_inv, sub_self]
      rw [Ideal.Quotient.eq_zero_iff_dvd] at hmul
      have h10 := dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide)).trans hmul)
      simp [IsRoot.def, h0] at h10
    have hq1 : Q.eval a ^ (Nat.card K - 1) = 1 := by
      have hpow' : (Units.mk0 (Q.eval a) hQa) ^ Nat.card Kˣ = 1 := by
        let _ := Fintype.ofFinite Kˣ
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      simpa [Nat.card_units K] using congr_arg Units.val hpow'
    have hdiv1 : X - C a ∣ Q ^ (Nat.card K - 1) - 1 := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_one, hq1, sub_self]
    rcases hdiv1 with ⟨R, hR⟩
    have hQpow : Q ^ (Nat.card K - 1) = 1 + (X - C a) * R := by
      calc Q ^ (Nat.card K - 1) = (Q ^ (Nat.card K - 1) - 1) + 1 := by ring
        _ = 1 + (X - C a) * R := by rw [hR]; ring
    have hQfull : Q ^ (p * (Nat.card K - 1)) = 1 + (X - C a) ^ p * R ^ p := by
      rw [mul_comm, pow_mul, hQpow, add_pow_char, one_pow, mul_pow]
    have hzero : mk ((X - C a) ^ p * R ^ p) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_dvd]
      exact (pow_dvd_pow (X - C a) hp.two_le).trans (dvd_mul_right _ _)
    exact Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← hQ, ← map_pow, hQfull, map_add, map_one,
        hzero, add_zero])
  · have hcop : p.Coprime (Nat.card K - 1) :=
      (coprime_pow_sub_one_of_dvd hp (prime_dvd_natCard_of_charP (K := K)) Nat.card_pos).symm
    apply hcop.mul_dvd_of_dvd_of_dvd
    · have hnilp : (mk (X - C a)) ^ 2 = 0 := by rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd]
      have hu_unit : IsUnit (mk (1 + (X - C a))) :=
        isUnit_iff_exists_inv.mpr ⟨mk (1 - (X - C a)), by
          rw [← map_mul, show (1 + (X - C a)) * (1 - (X - C a)) = 1 - (X - C a) ^ 2 by ring,
            map_sub, map_one, map_pow, hnilp, sub_zero]⟩
      set u := hu_unit.unit
      have hu_pow : ∀ k : ℕ, ((u ^ k : (K[X] ⧸ I)ˣ) : K[X] ⧸ I) = 1 + k • mk (X - C a) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Units.val_mul, ih, IsUnit.unit_spec, map_add, map_one]
          calc (1 + k • mk (X - C a)) * (1 + mk (X - C a))
              = 1 + k • mk (X - C a) + mk (X - C a) + k • (mk (X - C a) ^ 2) := by
                simp only [add_mul, mul_add, one_mul, mul_one, nsmul_eq_mul, sq]; ring
            _ = 1 + (k + 1) • mk (X - C a) := by
                rw [hnilp, smul_zero, add_zero, add_assoc, add_nsmul, one_nsmul]
      have hp_zero : (p : K[X] ⧸ I) = 0 := by
        rw [← map_natCast mk, ← map_natCast C, CharP.cast_eq_zero, map_zero, map_zero]
      have hu_p : u ^ p = 1 := Units.ext
        (by rw [hu_pow, Units.val_one, nsmul_eq_mul, hp_zero, zero_mul, add_zero])
      have hu_ne : u ≠ 1 := fun h1 ↦ by
        have hval := congr_arg Units.val h1
        rw [IsUnit.unit_spec, Units.val_one, map_add, map_one, add_eq_left,
          Ideal.Quotient.eq_zero_iff_dvd] at hval
        have hle := natDegree_le_of_dvd hval (monic_X_sub_C a).ne_zero
        rw [natDegree_pow, natDegree_X_sub_C] at hle; omega
      exact orderOf_eq_prime hu_p hu_ne ▸ Monoid.order_dvd_exponent u
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      have hu_unit : IsUnit (mk (C (g : K))) :=
        isUnit_iff_exists_inv.mpr ⟨mk (C ((g⁻¹ : Kˣ) : K)), by
          rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]⟩
      set u := hu_unit.unit
      have hord_u : orderOf u = Nat.card K - 1 := by
        rw [← Nat.card_units K, ← orderOf_eq_card_of_forall_mem_zpowers hg, orderOf_eq_orderOf_iff]
        intro k
        rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, IsUnit.unit_spec,
          ← map_pow, ← map_pow, ← map_one mk, ← sub_eq_zero, ← map_sub,
          Ideal.Quotient.eq_zero_iff_dvd, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
        exact ⟨fun hdvd ↦ by
            simpa [IsRoot.def, sub_eq_zero] using
              dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide)).trans hdvd),
          fun hk ↦ by rw [hk, map_one, sub_self]; exact dvd_zero _⟩
      exact hord_u ▸ Monoid.order_dvd_exponent u

/-- Over `ZMod p` for prime `p` and any `a : ZMod p`, the unit group of
`((ZMod p)[X] ⧸ Ideal.span {(X - C a) ^ 2})ˣ` has exponent `p * (p - 1)`. -/
theorem exponent_units_quotient_span_X_sub_C_sq_zmod {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    Monoid.exponent ((ZMod p)[X] ⧸ Ideal.span {(X - C a) ^ 2})ˣ = p * (p - 1) := by
  simpa [Nat.card_zmod] using exponent_units_quotient_span_X_sub_C_sq (K := ZMod p) (p := p) a

/-- Over `ZMod p` for prime `p`, if `a : ZMod p` has maximal multiplicative order `p - 1`, then
the multiplicative order of `X` modulo `(X - C a) ^ 2` equals `p * (p - 1)`, matching the full
unit-group exponent of `(ZMod p)[X] ⧸ Ideal.span {(X - C a) ^ 2}`. -/
theorem orderOf_quotientXUnit_X_sub_C_sq_eq_exponent {p : ℕ} [Fact p.Prime]
    {a : ZMod p} (hord : orderOf a = p - 1) (hP0 : (X - C a : (ZMod p)[X]).eval 0 ≠ 0) :
    orderOf (quotientXUnit (X - C a) 2 hP0) =
      Monoid.exponent ((ZMod p)[X] ⧸ Ideal.span {(X - C a) ^ 2})ˣ := by
  have hp : p.Prime := Fact.out
  rw [orderOf_quotientXUnit_eq_orderOf_root_mul_pow_clog (p := p) (irreducible_X_sub_C a) hP0
      (by decide) (by simp : aeval a (X - C a : (ZMod p)[X]) = 0),
    hord, PaperLib.Nat.clog_two hp.two_le, pow_one, mul_comm,
    exponent_units_quotient_span_X_sub_C_sq_zmod]

end UnitExponents

/-! ### 5. Geometric-sum divisibility modulo `(X - 1)^e` and `(X - C a)^2` -/

section GeomSumDivisibility

/-- Over any commutative ring `R`, the residue class of `∑ k ∈ Finset.range m, X ^ k` modulo
`X - 1` equals `m`. -/
theorem mk_geomSum_mod_X_sub_one {R : Type*} [CommRing R] (m : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(X - 1 : R[X])}) (∑ k ∈ Finset.range m, X ^ k) =
      (m : R[X] ⧸ Ideal.span {(X - 1 : R[X])}) := by
  have hX : Ideal.Quotient.mk (Ideal.span {(X - 1 : R[X])}) X = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {(X - 1 : R[X])})), ← map_sub,
      Ideal.Quotient.eq_zero_iff_dvd]
  rw [map_sum]; simp [map_pow, hX]

/-- Over any commutative ring `R`, `X - 1 ∣ ∑ k ∈ Finset.range m, X ^ k` if and only if
`(m : R) = 0`. -/
theorem X_sub_one_dvd_geomSum_iff {R : Type*} [CommRing R] (m : ℕ) :
    (X - 1 : R[X]) ∣ ∑ k ∈ Finset.range m, X ^ k ↔ (m : R) = 0 := by
  rw [show (X - 1 : R[X]) = X - C 1 by simp, dvd_iff_isRoot, IsRoot.def]; simp

/-- Over `ZMod n`, `X - 1 ∣ ∑ k ∈ Finset.range m, X ^ k` if and only if `n ∣ m`. -/
theorem X_sub_one_dvd_geomSum_zmod_iff (n m : ℕ) :
    (X - 1 : (ZMod n)[X]) ∣ ∑ k ∈ Finset.range m, X ^ k ↔ n ∣ m := by
  rw [X_sub_one_dvd_geomSum_iff, ZMod.natCast_eq_zero_iff]

/-- Over any commutative ring `R`, `X ^ k ≡ k • (X - 1) + 1 (mod (X - 1) ^ 2)`. -/
theorem mk_X_pow_mod_X_sub_one_sq {R : Type*} [CommRing R] (k : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(X - 1 : R[X]) ^ 2}) (X ^ k) =
      k • Ideal.Quotient.mk (Ideal.span {(X - 1 : R[X]) ^ 2}) (X - 1) + 1 := by
  set I : Ideal R[X] := Ideal.span {(X - 1 : R[X]) ^ 2}
  set mk := Ideal.Quotient.mk I
  set y := mk (X - 1)
  have hy2 : y ^ 2 = 0 := by rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd]
  have hX : mk X = y + 1 := by rw [show y = mk X - 1 by simp [y, mk]]; abel
  induction k with
  | zero => simp [mk]
  | succ k ih =>
    rw [pow_succ, map_mul, ih, hX]
    calc (k • y + 1) * (y + 1) = k • (y ^ 2) + k • y + y + 1 := by
          simp only [add_mul, mul_add, one_mul, mul_one, nsmul_eq_mul, sq]; ring
      _ = (k + 1) • y + 1 := by rw [hy2, smul_zero, zero_add, add_nsmul, one_nsmul]

/-- Over any commutative ring `R`,
`∑ k ∈ Finset.range m, X ^ k ≡ (m * (m - 1) / 2) • (X - 1) + m (mod (X - 1) ^ 2)`. -/
theorem mk_geomSum_mod_X_sub_one_sq {R : Type*} [CommRing R] (m : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(X - 1 : R[X]) ^ 2}) (∑ k ∈ Finset.range m, X ^ k) =
      (m * (m - 1) / 2) • Ideal.Quotient.mk (Ideal.span {(X - 1 : R[X]) ^ 2}) (X - 1) +
        (m : R[X] ⧸ Ideal.span {(X - 1 : R[X]) ^ 2}) := by
  rw [map_sum]
  simp_rw [mk_X_pow_mod_X_sub_one_sq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  congr 1; simp_rw [nsmul_eq_mul]; rw [← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_range_id]

/-- Over a commutative ring `R` of odd prime characteristic `p > 2`, if `p ∣ m`, then
`(X - 1) ^ 2 ∣ ∑ k ∈ Finset.range m, X ^ k`. -/
theorem X_sub_one_sq_dvd_geomSum_of_dvd {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (hp2 : 2 < p) {m : ℕ} (hm : p ∣ m) :
    (X - 1 : R[X]) ^ 2 ∣ ∑ k ∈ Finset.range m, X ^ k := by
  have hp : p.Prime := Fact.out
  rw [← Ideal.Quotient.eq_zero_iff_dvd, mk_geomSum_mod_X_sub_one_sq]
  have hzero_of_dvd : ∀ n : ℕ, p ∣ n → (n : R[X] ⧸ Ideal.span {(X - 1 : R[X]) ^ 2}) = 0 :=
    fun n hn ↦ by
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_natCast C,
        (CharP.cast_eq_zero_iff R p n).mpr hn, map_zero, map_zero]
  have heven : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩
  have hcop : p.Coprime 2 :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
  have hmul : p ∣ 2 * (m * (m - 1) / 2) := by
    rw [Nat.mul_div_cancel' heven]; exact dvd_mul_of_dvd_left hm _
  rw [nsmul_eq_mul, hzero_of_dvd _ (hcop.dvd_of_dvd_mul_left hmul), zero_mul, zero_add,
    hzero_of_dvd _ hm]

/-- Over a nontrivial commutative ring `R` of characteristic `2`, if `d` is odd, then `X - 1`
divides `∑ k ∈ Finset.range (2 * d), X ^ k` while `(X - 1) ^ 2` does not. -/
theorem X_sub_one_dvd_and_not_sq_dvd_geomSum_two_mul {R : Type*} [CommRing R] [Nontrivial R]
    [CharP R 2] {d : ℕ} (hd : Odd d) :
    ((X - 1 : R[X]) ∣ ∑ k ∈ Finset.range (2 * d), X ^ k) ∧
      ¬ ((X - 1 : R[X]) ^ 2 ∣ ∑ k ∈ Finset.range (2 * d), X ^ k) := by
  refine ⟨by rw [X_sub_one_dvd_geomSum_iff, Nat.cast_mul, CharP.cast_eq_zero, zero_mul],
    fun hdvd ↦ ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_dvd, mk_geomSum_mod_X_sub_one_sq] at hdvd
  have htwo : ((2 : ℕ) : R[X] ⧸ Ideal.span {(X - 1 : R[X]) ^ 2}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_natCast C,
      CharP.cast_eq_zero, map_zero, map_zero]
  have hodd_tri : Odd (2 * d * (2 * d - 1) / 2) := by
    rw [mul_assoc, Nat.mul_div_right _ (by decide)]
    rcases hd with ⟨k, rfl⟩
    exact ⟨4 * k ^ 2 + 3 * k, by rw [show 2 * (2 * k + 1) - 1 = 4 * k + 1 by omega]; ring⟩
  rcases hodd_tri with ⟨t, ht⟩
  rw [Nat.cast_mul, htwo, zero_mul, add_zero, ht, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, htwo,
    zero_mul, zero_add, Nat.cast_one, one_mul, Ideal.Quotient.eq_zero_iff_dvd,
    show (X - 1 : R[X]) = X - C 1 by simp] at hdvd
  rcases hdvd with ⟨Q, hQ⟩
  have hderiv := congr_arg derivative hQ
  rw [derivative_X_sub_C, derivative_mul, derivative_pow_succ] at hderiv
  have heval := congr_arg (eval (1 : R)) hderiv
  simp only [eval_one, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
    pow_one, mul_zero, zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0)] at heval
  exact one_ne_zero heval

/-- Over a commutative ring `R` of characteristic `2`, if `4 ∣ m`, then
`(X - 1) ^ 3 ∣ ∑ k ∈ Finset.range m, X ^ k`. -/
theorem X_sub_one_cube_dvd_geomSum_of_four_dvd {R : Type*} [CommRing R] [CharP R 2]
    {m : ℕ} (hm : 4 ∣ m) :
    (X - 1 : R[X]) ^ 3 ∣ ∑ k ∈ Finset.range m, X ^ k := by
  rcases hm with ⟨r, rfl⟩
  have hfactor : ∑ k ∈ Finset.range (4 * r), (X : R[X]) ^ k =
      (∑ k ∈ Finset.range 4, X ^ k) * ∑ j ∈ Finset.range r, (X ^ 4) ^ j := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (n := r), mul_add]
      congr 1; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_add, add_comm]
  rw [hfactor]
  refine dvd_mul_of_dvd_left ?_ _
  have h2 : (2 : R[X]) = 0 := by
    rw [← Nat.cast_ofNat, ← map_natCast C, CharP.cast_eq_zero, map_zero]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one]
  have hdiff : (1 + X + X ^ 2 + X ^ 3) - (X - 1 : R[X]) ^ 3 = 2 * (2 * X ^ 2 - X + 1) := by ring
  rw [h2, zero_mul, sub_eq_zero] at hdiff; rw [hdiff]

/-- Over a field `K` of prime characteristic `p`, if `a : K` satisfies `a ≠ 1` and `a ^ d = 1`,
then `(X - C a) ^ 2 ∣ ∑ k ∈ Finset.range (p * d), X ^ k`. -/
theorem X_sub_C_sq_dvd_geomSum_prime_mul {K : Type*} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {a : K} (ha1 : a ≠ 1) {d : ℕ} (had : a ^ d = 1) :
    (X - C a : K[X]) ^ 2 ∣ ∑ k ∈ Finset.range (p * d), X ^ k := by
  have hp : p.Prime := Fact.out
  have h1 : (X - C a : K[X]) ∣ X ^ d - 1 := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, had, sub_self]
  have hp_dvd : (X - C a : K[X]) ^ p ∣ X ^ (p * d) - 1 := by
    rw [mul_comm, pow_mul, ← one_pow p, ← sub_pow_char]; exact pow_dvd_pow_of_dvd h1 p
  have h2_dvd : (X - C a : K[X]) ^ 2 ∣ (∑ k ∈ Finset.range (p * d), X ^ k) * (X - 1) := by
    rw [geom_sum_mul]; exact (pow_dvd_pow (X - C a) hp.two_le).trans hp_dvd
  have hcop : IsCoprime (X - C a : K[X]) (X - 1) :=
    ⟨C (-(a - 1)⁻¹), C ((a - 1)⁻¹), by
      calc C (-(a - 1)⁻¹) * (X - C a) + C (a - 1)⁻¹ * (X - 1)
          = C ((a - 1)⁻¹ * (a - 1)) := by simp only [map_mul, map_sub, map_neg, map_one]; ring
        _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr ha1), map_one]⟩
  exact hcop.pow_left.dvd_of_dvd_mul_right h2_dvd

end GeomSumDivisibility

end PaperLib.Polynomial

end PolynomialOrders
