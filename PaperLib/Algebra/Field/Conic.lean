module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.SetTheory.Cardinal.Basic
import TauCeti.Algebra.Field.Conic

/-!
# Sharpness and Dichotomy for Nonzero Coordinate Points on Binary Conics

Over every field `F` satisfying `5 < Cardinal.mk F` and `(2 : F) ≠ 0`, every binary conic
`a ^ 2 + b ^ 2 * δ = 1` admits a rational point `(a, b)` with `a ≠ 0` and `b ≠ 0`
(`PaperLib.Field.exists_sq_add_sq_mul_eq_one`). This module exposes that existence theorem and
establishes unconditionally under standard Lean axioms that neither hypothesis can be weakened,
recording also the characteristic dichotomy over rational function fields `RatFunc K`:

* Over `ZMod 3` (characteristic `3 ≠ 2`, cardinality `3`) and `ZMod 5` (characteristic `5 ≠ 2`,
  cardinality `5`), every solution to `a ^ 2 + b ^ 2 = 1` satisfies `a = 0` or `b = 0`, so the
  unit circle `a ^ 2 + b ^ 2 * 1 = 1` has no point with both coordinates nonzero.
* Over any field `F` of characteristic `2`, if `δ : F` is not a square (`¬ IsSquare δ`), then
  every solution `(a, b)` to `a ^ 2 + b ^ 2 * δ = 1` is `(1, 0)`.
* Over any integral domain `K`, `RatFunc K` is infinite (hence `5 < Cardinal.mk (RatFunc K)`).
  When `K` is a field with `(2 : K) ≠ 0`, every binary conic `a ^ 2 + b ^ 2 * δ = 1` over
  `RatFunc K` has a solution with `a ≠ 0` and `b ≠ 0`; by contrast, when `CharP K 2`, elements
  of odd `RatFunc.intDegree` (in particular `RatFunc.X`) are non-squares, so
  `a ^ 2 + b ^ 2 * RatFunc.X = 1` has no solution in `RatFunc K` (in particular in
  `RatFunc (ZMod 2)`, which has cardinality `> 5`) with both coordinates nonzero.

## Main results

* `PaperLib.ZMod.eq_zero_or_eq_zero_of_sq_add_sq_eq_one_zmod_three`: in `ZMod 3`,
  `a ^ 2 + b ^ 2 = 1` forces `a = 0 ∨ b = 0`.
* `PaperLib.ZMod.not_exists_ne_zero_sq_add_sq_eq_one_zmod_three`: in `ZMod 3`, there are no
  nonzero `a, b` with `a ^ 2 + b ^ 2 * 1 = 1`.
* `PaperLib.ZMod.eq_zero_or_eq_zero_of_sq_add_sq_eq_one_zmod_five`: in `ZMod 5`, `a ^ 2 + b ^ 2 = 1`
  forces `a = 0 ∨ b = 0`.
* `PaperLib.ZMod.not_exists_ne_zero_sq_add_sq_eq_one_zmod_five`: in `ZMod 5`, there are no nonzero
  `a, b` with `a ^ 2 + b ^ 2 * 1 = 1`.
* `PaperLib.Field.exists_sq_add_sq_mul_eq_one`: over any field `F` with `NeZero (2 : F)` and
  `5 < Cardinal.mk F`, every conic `a ^ 2 + b ^ 2 * δ = 1` admits a solution with `a ≠ 0` and
  `b ≠ 0`.
* `PaperLib.Field.eq_one_and_eq_zero_of_sq_add_sq_mul_eq_one_of_not_isSquare`: over any
  characteristic-`2` field `F` and non-square `δ : F`, `a ^ 2 + b ^ 2 * δ = 1` forces
  `a = 1 ∧ b = 0`.
* `PaperLib.Field.not_exists_ne_zero_sq_add_sq_mul_eq_one_of_not_isSquare`: over any
  characteristic-`2` field `F` and non-square `δ : F`, `a ^ 2 + b ^ 2 * δ = 1` has no solution with
  `a ≠ 0` and `b ≠ 0`.
* `PaperLib.Field.exists_ne_zero_sq_add_sq_mul_sq_eq_one`: over any characteristic-`2` field `F`
  and `c ≠ 1`, `a ^ 2 + b ^ 2 * c ^ 2 = 1` admits a solution with `a ≠ 0` and `b ≠ 0`.
* `PaperLib.RatFunc.instInfinite`: `RatFunc K` is infinite for any integral domain `K` (scoped in
  `PaperLib.RatFunc`).
* `PaperLib.RatFunc.natCast_lt_card`: `(n : Cardinal) < Cardinal.mk (RatFunc K)` for any
  integral domain `K` and natural number `n`.
* `PaperLib.RatFunc.five_lt_card`: `5 < Cardinal.mk (RatFunc K)` for any integral domain `K`.
* `PaperLib.RatFunc.card_ratFunc_zmod_two_gt_five`: `5 < Cardinal.mk (RatFunc (ZMod 2))`.
* `PaperLib.RatFunc.exists_sq_add_sq_mul_eq_one`: over any field `K` with `NeZero (2 : K)`, every
  conic `a ^ 2 + b ^ 2 * δ = 1` over `RatFunc K` admits a solution with `a ≠ 0` and `b ≠ 0`.
* `PaperLib.RatFunc.not_isSquare_of_odd_intDegree`: every nonzero element of `RatFunc K` of odd
  `RatFunc.intDegree` is a non-square.
* `PaperLib.RatFunc.not_isSquare_X`: `RatFunc.X` is not a square in `RatFunc K`.
* `PaperLib.RatFunc.eq_one_and_eq_zero_of_sq_add_sq_mul_X_eq_one`: over any field `K` of
  characteristic `2`, `a ^ 2 + b ^ 2 * RatFunc.X = 1` in `RatFunc K` implies `a = 1 ∧ b = 0`.
* `PaperLib.RatFunc.eq_zero_of_sq_add_sq_mul_X_eq_one`: in `RatFunc (ZMod 2)`,
  `a ^ 2 + b ^ 2 * RatFunc.X = 1` implies `b = 0`.
* `PaperLib.RatFunc.not_exists_ne_zero_sq_add_sq_mul_X_eq_one_of_charTwo`: over any field `K` of
  characteristic `2`, `a ^ 2 + b ^ 2 * RatFunc.X = 1` has no solution in `RatFunc K` with
  `a ≠ 0` and `b ≠ 0`.
* `PaperLib.RatFunc.not_exists_ne_zero_sq_add_sq_mul_X_eq_one`: in `RatFunc (ZMod 2)`, there are no
  nonzero `a, b` with `a ^ 2 + b ^ 2 * RatFunc.X = 1`.

## References

* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* [M. Rosen, *Number Theory in Function Fields*][rosen2002] (2002), Graduate Texts in Mathematics,
  ISBN 978-0-387-95335-9.
* [R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*][elman-karpenko-merkurjev-2008] (2008), AMS Colloquium Publications 56,
  doi:10.1090/coll/056, ISBN 978-0-8218-4329-1, MR2427530.
-/

public section

namespace PaperLib

namespace ZMod

/-- Over `ZMod 3`, every point `(a, b)` on the unit circle `a ^ 2 + b ^ 2 = 1` has a vanishing
coordinate (`a = 0 ∨ b = 0`). -/
theorem eq_zero_or_eq_zero_of_sq_add_sq_eq_one_zmod_three {a b : ZMod 3}
    (h : a ^ 2 + b ^ 2 = 1) :
    a = 0 ∨ b = 0 := by
  have hall : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 1 → x = 0 ∨ y = 0 := by decide
  exact hall a b h

/-- Over `ZMod 3` (where `(2 : ZMod 3) ≠ 0` and `#(ZMod 3) = 3 ≤ 5`), the conic
`a ^ 2 + b ^ 2 * 1 = 1` has no point with both coordinates nonzero, witnessing failure of
`PaperLib.Field.exists_sq_add_sq_mul_eq_one` below the `5 < Cardinal.mk F` threshold. -/
theorem not_exists_ne_zero_sq_add_sq_eq_one_zmod_three :
    ¬ ∃ a b : ZMod 3, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 2 * 1 = 1 := by
  decide

/-- Over `ZMod 5`, every point `(a, b)` on the unit circle `a ^ 2 + b ^ 2 = 1` has a vanishing
coordinate (`a = 0 ∨ b = 0`). -/
theorem eq_zero_or_eq_zero_of_sq_add_sq_eq_one_zmod_five {a b : ZMod 5}
    (h : a ^ 2 + b ^ 2 = 1) :
    a = 0 ∨ b = 0 := by
  have hall : ∀ x y : ZMod 5, x ^ 2 + y ^ 2 = 1 → x = 0 ∨ y = 0 := by decide
  exact hall a b h

/-- Over `ZMod 5` (where `(2 : ZMod 5) ≠ 0` and `#(ZMod 5) = 5`), the conic `a ^ 2 + b ^ 2 * 1 = 1`
has no point with both coordinates nonzero, witnessing sharpness of `5 < Cardinal.mk F` in
`PaperLib.Field.exists_sq_add_sq_mul_eq_one`. -/
theorem not_exists_ne_zero_sq_add_sq_eq_one_zmod_five :
    ¬ ∃ a b : ZMod 5, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 2 * 1 = 1 := by
  decide

end ZMod

namespace Field

/-- Over any field `F` with `(2 : F) ≠ 0` and `5 < Cardinal.mk F`, every binary conic
`a ^ 2 + b ^ 2 * δ = 1` admits a point with both coordinates nonzero. -/
theorem exists_sq_add_sq_mul_eq_one {F : Type*} [Field F] [NeZero (2 : F)]
    (hcard : 5 < Cardinal.mk F) (δ : F) :
    ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 2 * δ = 1 :=
  TauCeti.exists_sq_add_sq_mul_eq_one hcard δ

/-- Over any field `F` of characteristic `2`, if `δ : F` is not a square, then every solution
`(a, b)` to the binary conic `a ^ 2 + b ^ 2 * δ = 1` is the axial point `(1, 0)`. -/
theorem eq_one_and_eq_zero_of_sq_add_sq_mul_eq_one_of_not_isSquare {F : Type*} [Field F]
    [CharP F 2] {δ : F} (hδ : ¬ IsSquare δ) {a b : F} (h : a ^ 2 + b ^ 2 * δ = 1) :
    a = 1 ∧ b = 0 := by
  have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have hb : b = 0 := by
    by_contra hb0
    have heq : b ^ 2 * δ = (1 + a) ^ 2 := by
      calc
        b ^ 2 * δ = (a ^ 2 + b ^ 2 * δ) + a ^ 2 - 2 * a ^ 2 := by ring
        _ = 1 + 0 * a + a ^ 2 := by rw [h, h2]; ring
        _ = 1 + 2 * a + a ^ 2 := by rw [h2]
        _ = (1 + a) ^ 2 := by ring
    refine hδ ⟨(1 + a) / b, ?_⟩
    calc
      δ = b ^ 2 * δ / b ^ 2 := (mul_div_cancel_left₀ δ (pow_ne_zero 2 hb0)).symm
      _ = (1 + a) ^ 2 / b ^ 2 := by rw [heq]
      _ = (1 + a) / b * ((1 + a) / b) := by ring
  refine ⟨?_, hb⟩
  have ha1 : (a - 1) ^ 2 = 0 := by
    calc
      (a - 1) ^ 2 = (a ^ 2 + b ^ 2 * δ) - 2 * a + 1 - b ^ 2 * δ := by ring
      _ = 1 - 0 * a + 1 - 0 ^ 2 * δ := by rw [h, hb, h2]
      _ = 2 := by ring
      _ = 0 := h2
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha1)

/-- Over any field `F` of characteristic `2`, if `δ : F` is not a square, then the conic
`a ^ 2 + b ^ 2 * δ = 1` has no point with both coordinates nonzero. -/
theorem not_exists_ne_zero_sq_add_sq_mul_eq_one_of_not_isSquare {F : Type*} [Field F] [CharP F 2]
    {δ : F} (hδ : ¬ IsSquare δ) :
    ¬ ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 2 * δ = 1 := by
  rintro ⟨a, b, _, hb, h⟩
  exact hb (eq_one_and_eq_zero_of_sq_add_sq_mul_eq_one_of_not_isSquare hδ h).2

/-- Over any field `F` of characteristic `2`, if `c : F` satisfies `c ≠ 1`, then the binary conic
`a ^ 2 + b ^ 2 * c ^ 2 = 1` admits a point with both coordinates nonzero, namely `(c + 1, 1)`.
This shows that the non-square hypothesis in
`not_exists_ne_zero_sq_add_sq_mul_eq_one_of_not_isSquare` is necessary. -/
theorem exists_ne_zero_sq_add_sq_mul_sq_eq_one {F : Type*} [Field F] [CharP F 2] {c : F}
    (hc1 : c ≠ 1) :
    ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 2 * c ^ 2 = 1 := by
  have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have ha : c + 1 ≠ 0 := by
    intro h0
    apply hc1
    calc
      c = (c + 1) + 1 - 2 := by ring
      _ = 0 + 1 - 0 := by rw [h0, h2]
      _ = 1 := by ring
  refine ⟨c + 1, 1, ha, one_ne_zero, ?_⟩
  calc
    (c + 1) ^ 2 + 1 ^ 2 * c ^ 2 = 2 * c ^ 2 + 2 * c + 1 := by ring
    _ = 0 * c ^ 2 + 0 * c + 1 := by rw [h2]
    _ = 1 := by ring

end Field

namespace RatFunc

/-- The rational function field `RatFunc K` over any integral domain `K` is infinite (scoped in
`PaperLib.RatFunc` to avoid adding an orphan global instance on Mathlib types). -/
scoped instance instInfinite (K : Type*) [CommRing K] [IsDomain K] : Infinite (RatFunc K) :=
  Infinite.of_injective (algebraMap (Polynomial K) (RatFunc K)) (RatFunc.algebraMap_injective K)

/-- For any integral domain `K` and natural number `n`, `RatFunc K` has cardinality strictly
greater than `n`. -/
theorem natCast_lt_card (K : Type*) [CommRing K] [IsDomain K] (n : ℕ) :
    (n : Cardinal) < Cardinal.mk (RatFunc K) :=
  (Cardinal.natCast_lt_aleph0 (n := n)).trans_le
    (@Cardinal.aleph0_le_mk (RatFunc K) (instInfinite K))

/-- For any integral domain `K`, `RatFunc K` has cardinality strictly greater than `5`. -/
theorem five_lt_card (K : Type*) [CommRing K] [IsDomain K] :
    5 < Cardinal.mk (RatFunc K) :=
  natCast_lt_card K 5

/-- The rational function field `RatFunc (ZMod 2)` has cardinality strictly greater than `5`. -/
theorem card_ratFunc_zmod_two_gt_five :
    5 < Cardinal.mk (RatFunc (ZMod 2)) :=
  five_lt_card (ZMod 2)

/-- Over the rational function field `RatFunc K` of any field `K` with `(2 : K) ≠ 0`, every binary
conic `a ^ 2 + b ^ 2 * δ = 1` admits a point with both coordinates nonzero. -/
theorem exists_sq_add_sq_mul_eq_one {K : Type*} [Field K] [NeZero (2 : K)] (δ : RatFunc K) :
    ∃ a b : RatFunc K, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 2 * δ = 1 := by
  have h2K : (2 : K) ≠ 0 := NeZero.ne 2
  have h2R : (2 : RatFunc K) ≠ 0 := by
    intro h0
    apply h2K
    apply RatFunc.C_injective (K := K)
    simpa [map_ofNat] using h0
  have : NeZero (2 : RatFunc K) := ⟨h2R⟩
  exact Field.exists_sq_add_sq_mul_eq_one (five_lt_card K) δ

/-- Over any field `K`, every nonzero element `f : RatFunc K` of odd integer degree is not a square
in `RatFunc K`. -/
theorem not_isSquare_of_odd_intDegree {K : Type*} [Field K] {f : RatFunc K} (hf : f ≠ 0)
    (hodd : Odd f.intDegree) :
    ¬ IsSquare f := by
  rintro ⟨c, rfl⟩
  have hc : c ≠ 0 := fun h0 ↦ hf (by simp [h0])
  have hdeg : (c * c).intDegree = c.intDegree + c.intDegree := RatFunc.intDegree_mul hc hc
  rw [hdeg] at hodd
  exact (Int.not_odd_iff_even.mpr ⟨c.intDegree, rfl⟩) hodd

/-- Over any field `K`, the indeterminate `RatFunc.X` is not a square in `RatFunc K`. -/
theorem not_isSquare_X (K : Type*) [Field K] :
    ¬ IsSquare (RatFunc.X : RatFunc K) :=
  not_isSquare_of_odd_intDegree RatFunc.X_ne_zero (by rw [RatFunc.intDegree_X]; exact odd_one)

/-- Over any field `K` of characteristic `2`, every solution `(a, b)` in `RatFunc K` to the binary
conic `a ^ 2 + b ^ 2 * RatFunc.X = 1` is the axial point `(1, 0)`. -/
theorem eq_one_and_eq_zero_of_sq_add_sq_mul_X_eq_one {K : Type*} [Field K] [CharP K 2]
    {a b : RatFunc K} (h : a ^ 2 + b ^ 2 * RatFunc.X = 1) :
    a = 1 ∧ b = 0 :=
  Field.eq_one_and_eq_zero_of_sq_add_sq_mul_eq_one_of_not_isSquare (not_isSquare_X K) h

/-- In `RatFunc (ZMod 2)`, any solution to `a ^ 2 + b ^ 2 * RatFunc.X = 1` forces `b = 0`. -/
theorem eq_zero_of_sq_add_sq_mul_X_eq_one {a b : RatFunc (ZMod 2)}
    (h : a ^ 2 + b ^ 2 * RatFunc.X = 1) :
    b = 0 :=
  (eq_one_and_eq_zero_of_sq_add_sq_mul_X_eq_one h).2

/-- Over any field `K` of characteristic `2`, the conic `a ^ 2 + b ^ 2 * RatFunc.X = 1` over the
infinite field `RatFunc K` has no point with both coordinates nonzero. -/
theorem not_exists_ne_zero_sq_add_sq_mul_X_eq_one_of_charTwo (K : Type*) [Field K] [CharP K 2] :
    ¬ ∃ a b : RatFunc K, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 2 * RatFunc.X = 1 :=
  Field.not_exists_ne_zero_sq_add_sq_mul_eq_one_of_not_isSquare (not_isSquare_X K)

/-- Over the infinite characteristic-`2` field `RatFunc (ZMod 2)`, the conic
`a ^ 2 + b ^ 2 * RatFunc.X = 1` has no point with both coordinates nonzero, witnessing sharpness
of `[NeZero (2 : F)]` in `PaperLib.Field.exists_sq_add_sq_mul_eq_one`. -/
theorem not_exists_ne_zero_sq_add_sq_mul_X_eq_one :
    ¬ ∃ a b : RatFunc (ZMod 2), a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 2 * RatFunc.X = 1 :=
  not_exists_ne_zero_sq_add_sq_mul_X_eq_one_of_charTwo (ZMod 2)

end RatFunc

end PaperLib

end
