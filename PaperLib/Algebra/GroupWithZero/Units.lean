/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# Units, Two-Element Classification, Cancellation Equivalences, and Mixed Powers

Structural characterizations of the unit group `G₀ˣ` of a group with zero `G₀`, canonical
multiplicative isomorphism `G₀ ≃* WithZero Unit` in the trivial-unit case, exact necessary and
sufficient conditions for division-multiplication cancellation in the presence of zero, and mixed
natural/inverse power identities in integer exponents. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.GroupWithZero.mulEquivWithZeroUnit`: canonical multiplicative equivalence
  `G₀ ≃* WithZero Unit` when `Subsingleton G₀ˣ`, sending `0` to `0` and nonzero elements to `1`.

## Main results

* `PaperLib.GroupWithZero.subsingleton_units_iff_forall_eq_zero_or_one`,
  `PaperLib.GroupWithZero.subsingleton_units_iff_natCard_eq_two`:
  `Subsingleton G₀ˣ` iff every element of `G₀` is `0` or `1`, iff `Nat.card G₀ = 2`.
* `PaperLib.GroupWithZero.nontrivial_units_iff_exists_ne_zero_ne_one`,
  `PaperLib.GroupWithZero.nontrivial_units_iff_two_lt_natCard`:
  dual characterizations of `Nontrivial G₀ˣ`.
* `PaperLib.GroupWithZero.mul_comm_of_subsingleton_units`:
  multiplication on `G₀` is commutative whenever `Subsingleton G₀ˣ`.
* `PaperLib.GroupWithZero.div_mul_cancel_iff_imp`,
  `PaperLib.GroupWithZero.div_mul_cancel_iff_dvd`,
  `PaperLib.GroupWithZero.mul_div_cancel_iff_imp`,
  `PaperLib.GroupWithZero.div_mul_div_cancel_iff_imp`,
  `PaperLib.GroupWithZero.div_div_div_cancel_right_iff_imp`,
  `PaperLib.CommGroupWithZero.div_div_cancel_of_imp`,
  `PaperLib.CommGroupWithZero.div_div_cancel_iff_imp`:
  exact implication guards for totalized division cancellation.
* `PaperLib.GroupWithZero.pow_mul_inv_pow_eq_zpow_sub₀`,
  `PaperLib.GroupWithZero.inv_pow_mul_pow_eq_zpow_sub₀`,
  `PaperLib.GroupWithZero.inv_pow_mul_pow_eq_zpow₀`:
  mixed natural and inverse power identities in integer exponents.

## References

* [N. Jacobson, *Basic Algebra. I*][jacobson1974] (1974), W. H. Freeman and Co., San Francisco, CA,
  Chapter 1, MR356989.
* [N. Bourbaki, *Algebra. I. Chapters 1--3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Chapter
  I, §§1--2, ISBN 3-540-64243-9, Zbl 0904.00001.
-/

public section

namespace PaperLib

namespace GroupWithZero

section SubsingletonUnits

variable {G₀ : Type*} [GroupWithZero G₀]

/-- In a group with zero `G₀`, the unit group `G₀ˣ` is a subsingleton if and only if every element
of `G₀` is equal to `0` or `1`. -/
theorem subsingleton_units_iff_forall_eq_zero_or_one :
    Subsingleton G₀ˣ ↔ ∀ x : G₀, x = 0 ∨ x = 1 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨fun u v ↦ Units.ext ?_⟩⟩
  · obtain rfl | hx := eq_or_ne x 0
    · exact Or.inl rfl
    · exact Or.inr (congrArg Units.val (Subsingleton.elim (Units.mk0 x hx) 1))
  · rcases h u with hu | hu
    · exact (u.ne_zero hu).elim
    · rcases h v with hv | hv
      · exact (v.ne_zero hv).elim
      · exact hu.trans hv.symm

/-- A group with zero whose unit group is a subsingleton is finite. -/
theorem finite_of_subsingleton_units [Subsingleton G₀ˣ] : Finite G₀ := by
  refine Finite.of_surjective (fun b : Bool ↦ if b then (1 : G₀) else 0) fun x ↦ ?_
  rcases subsingleton_units_iff_forall_eq_zero_or_one.mp inferInstance x with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- For any group with zero `G₀`, the unit group `G₀ˣ` is a subsingleton if and only if
`Nat.card G₀ = 2`. -/
theorem subsingleton_units_iff_natCard_eq_two :
    Subsingleton G₀ˣ ↔ Nat.card G₀ = 2 := by
  refine ⟨fun h ↦ ?_, TauCeti.subsingleton_units_of_natCard_eq_two⟩
  have : Finite G₀ := finite_of_subsingleton_units
  have : Unique G₀ˣ := uniqueOfSubsingleton 1
  rw [Nat.card_eq_card_units_add_one, Nat.card_unique]

/-- In a group with zero `G₀`, the unit group `G₀ˣ` is nontrivial if and only if `G₀` contains an
element distinct from both `0` and `1`. -/
theorem nontrivial_units_iff_exists_ne_zero_ne_one :
    Nontrivial G₀ˣ ↔ ∃ x : G₀, x ≠ 0 ∧ x ≠ 1 := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_units_iff_forall_eq_zero_or_one]
  push Not
  rfl

/-- In a finite group with zero `G₀`, the unit group `G₀ˣ` is nontrivial if and only if
`2 < Nat.card G₀`. -/
theorem nontrivial_units_iff_two_lt_natCard [Finite G₀] :
    Nontrivial G₀ˣ ↔ 2 < Nat.card G₀ := by
  have hpos : 0 < Nat.card G₀ˣ := Nat.card_pos
  have hcard : Nat.card G₀ = Nat.card G₀ˣ + 1 := Nat.card_eq_card_units_add_one G₀
  rw [← not_subsingleton_iff_nontrivial, subsingleton_units_iff_natCard_eq_two]
  omega

/-- Canonical multiplicative equivalence between a group with zero `G₀` having trivial unit group
and `WithZero Unit`, sending `0` to `0` and every nonzero element to `1`. -/
noncomputable def mulEquivWithZeroUnit [Subsingleton G₀ˣ] : G₀ ≃* WithZero Unit :=
  have := Classical.decEq G₀
  { toFun := fun x ↦ if x = 0 then 0 else 1
    invFun := WithZero.recZeroCoe 0 fun _ ↦ 1
    left_inv := fun x ↦ by
      rcases subsingleton_units_iff_forall_eq_zero_or_one.mp inferInstance x with rfl | rfl <;>
        simp
    right_inv := fun y ↦ by
      induction y using WithZero.recZeroCoe with
      | zero => simp
      | coe u =>
        cases u
        rw [← PUnit.one_eq, WithZero.coe_one]
        simp
    map_mul' := fun x y ↦ by
      rcases subsingleton_units_iff_forall_eq_zero_or_one.mp inferInstance x with rfl | rfl <;>
        rcases subsingleton_units_iff_forall_eq_zero_or_one.mp inferInstance y with rfl | rfl <;>
        simp }

/-- Defining specification of `PaperLib.GroupWithZero.mulEquivWithZeroUnit` on zero and nonzero
elements. -/
theorem mulEquivWithZeroUnit_def [Subsingleton G₀ˣ] (x : G₀) :
    (x = 0 → mulEquivWithZeroUnit x = 0) ∧ (x ≠ 0 → mulEquivWithZeroUnit x = 1) := by
  dsimp only [mulEquivWithZeroUnit, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  split_ifs with hx
  · exact ⟨fun _ ↦ rfl, fun h ↦ (h hx).elim⟩
  · exact ⟨fun h ↦ (hx h).elim, fun _ ↦ rfl⟩

/-- `PaperLib.GroupWithZero.mulEquivWithZeroUnit` maps `0` to `0`. -/
@[simp, grind =]
theorem mulEquivWithZeroUnit_zero [Subsingleton G₀ˣ] :
    mulEquivWithZeroUnit (0 : G₀) = 0 :=
  (mulEquivWithZeroUnit_def (0 : G₀)).1 rfl

/-- `PaperLib.GroupWithZero.mulEquivWithZeroUnit` maps every nonzero element to `1`. -/
theorem mulEquivWithZeroUnit_of_ne_zero [Subsingleton G₀ˣ] {x : G₀} (hx : x ≠ 0) :
    mulEquivWithZeroUnit x = 1 :=
  (mulEquivWithZeroUnit_def x).2 hx

/-- `PaperLib.GroupWithZero.mulEquivWithZeroUnit` maps `1` to `1`. -/
@[simp, grind =]
theorem mulEquivWithZeroUnit_one [Subsingleton G₀ˣ] :
    mulEquivWithZeroUnit (1 : G₀) = 1 :=
  mulEquivWithZeroUnit_of_ne_zero one_ne_zero

/-- Evaluation formula for the inverse of `PaperLib.GroupWithZero.mulEquivWithZeroUnit`. -/
theorem mulEquivWithZeroUnit_symm_apply [Subsingleton G₀ˣ] (y : WithZero Unit) :
    (mulEquivWithZeroUnit (G₀ := G₀)).symm y = WithZero.recZeroCoe 0 (fun _ ↦ 1) y := by
  rfl

/-- The inverse of `PaperLib.GroupWithZero.mulEquivWithZeroUnit` maps `0` to `0`. -/
@[simp, grind =]
theorem mulEquivWithZeroUnit_symm_zero [Subsingleton G₀ˣ] :
    (mulEquivWithZeroUnit (G₀ := G₀)).symm 0 = 0 := by
  rfl

/-- The inverse of `PaperLib.GroupWithZero.mulEquivWithZeroUnit` maps `1` to `1`. -/
@[simp, grind =]
theorem mulEquivWithZeroUnit_symm_one [Subsingleton G₀ˣ] :
    (mulEquivWithZeroUnit (G₀ := G₀)).symm 1 = 1 := by
  rfl

/-- Multiplication in any group with zero having a subsingleton unit group is commutative. -/
theorem mul_comm_of_subsingleton_units [Subsingleton G₀ˣ] (a b : G₀) : a * b = b * a :=
  mulEquivWithZeroUnit.injective (by rw [map_mul, map_mul, mul_comm])

-- Non-vacuity benchmark: `WithZero Unit` is a nontrivial group with zero of cardinality `2` whose
-- unit group is a subsingleton.
example : Nontrivial (WithZero Unit) ∧ Subsingleton (WithZero Unit)ˣ ∧
    Nat.card (WithZero Unit) = 2 := by
  have hsub : Subsingleton (WithZero Unit)ˣ :=
    subsingleton_units_iff_forall_eq_zero_or_one.mpr fun x ↦ by
      induction x using WithZero.recZeroCoe with
      | zero => exact Or.inl rfl
      | coe u =>
        cases u
        exact Or.inr (by rw [← PUnit.one_eq, WithZero.coe_one])
  exact ⟨inferInstance, hsub, subsingleton_units_iff_natCard_eq_two.mp hsub⟩

-- Sharpness benchmark: `WithZero ℤˣ` is a nontrivial group with zero of cardinality `3` whose
-- unit group is nontrivial (hence not a subsingleton).
example : Nontrivial (WithZero ℤˣ) ∧ Nontrivial (WithZero ℤˣ)ˣ ∧
    ¬ Subsingleton (WithZero ℤˣ)ˣ ∧ Nat.card (WithZero ℤˣ) = 3 := by
  have hne1 : ((-1 : ℤˣ) : WithZero ℤˣ) ≠ 1 := by
    rw [← WithZero.coe_one, ne_eq, WithZero.coe_inj]
    decide
  have hnt : Nontrivial (WithZero ℤˣ)ˣ :=
    nontrivial_units_iff_exists_ne_zero_ne_one.mpr
      ⟨((-1 : ℤˣ) : WithZero ℤˣ), WithZero.coe_ne_zero, hne1⟩
  have : Finite (WithZero ℤˣ) := inferInstanceAs (Finite (Option ℤˣ))
  have hcard : Nat.card (WithZero ℤˣ) = 3 := by
    rw [Nat.card_eq_card_units_add_one, Nat.card_congr WithZero.unitsWithZeroEquiv.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  exact ⟨inferInstance, hnt, not_subsingleton_iff_nontrivial.mpr hnt, hcard⟩

end SubsingletonUnits

section DivCancelIffs

variable {G₀ : Type*} [GroupWithZero G₀] {a b c : G₀}

/-- In a group with zero, `a / b * b = a` holds if and only if `b = 0` implies `a = 0`. -/
theorem div_mul_cancel_iff_imp : a / b * b = a ↔ (b = 0 → a = 0) :=
  ⟨by rintro h rfl; simpa using h.symm, div_mul_cancel_of_imp⟩

/-- In a group with zero, `a / b * b = a` holds if and only if `b ∣ a`. -/
theorem div_mul_cancel_iff_dvd : a / b * b = a ↔ b ∣ a :=
  div_mul_cancel_iff_imp.trans _root_.GroupWithZero.dvd_iff.symm

/-- In a group with zero, `a * b / b = a` holds if and only if `b = 0` implies `a = 0`. -/
theorem mul_div_cancel_iff_imp : a * b / b = a ↔ (b = 0 → a = 0) :=
  ⟨by rintro h rfl; simpa using h.symm, mul_div_cancel_of_imp⟩

/-- In a group with zero, `a / b * (b / c) = a / c` holds if and only if `b = 0` implies
`a = 0 ∨ c = 0`. -/
theorem div_mul_div_cancel_iff_imp :
    a / b * (b / c) = a / c ↔ (b = 0 → a = 0 ∨ c = 0) := by
  refine ⟨by rintro h rfl; exact div_eq_zero_iff.mp (by simpa using h.symm), fun h ↦ ?_⟩
  obtain rfl | hc := eq_or_ne c 0
  · simp
  · exact TauCeti.div_mul_div_cancel_of_imp fun hb ↦ (h hb).resolve_right hc

/-- In a group with zero, `(a / c) / (b / c) = a / b` holds if and only if `c = 0` implies
`a = 0 ∨ b = 0`. -/
theorem div_div_div_cancel_right_iff_imp :
    (a / c) / (b / c) = a / b ↔ (c = 0 → a = 0 ∨ b = 0) := by
  refine ⟨by rintro h rfl; exact div_eq_zero_iff.mp (by simpa using h.symm), fun h ↦ ?_⟩
  obtain rfl | hc := eq_or_ne c 0
  · rcases h rfl with rfl | rfl <;> simp
  · exact div_div_div_cancel_right₀ hc a b

end DivCancelIffs

section PowInvZPow

variable {G₀ : Type*} [GroupWithZero G₀] {a : G₀}

/-- For a nonzero element `a` of a group with zero and `i j : ℕ`, `a ^ i * a⁻¹ ^ j` equals the
integer power `a ^ ((i : ℤ) - j)`. -/
theorem pow_mul_inv_pow_eq_zpow_sub₀ (ha : a ≠ 0) (i j : ℕ) :
    a ^ i * a⁻¹ ^ j = a ^ ((i : ℤ) - j) := by
  rw [zpow_sub₀ ha, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-- For a nonzero element `a` of a group with zero and `i j : ℕ`, `a⁻¹ ^ j * a ^ i` equals the
integer power `a ^ ((i : ℤ) - j)`. -/
theorem inv_pow_mul_pow_eq_zpow_sub₀ (ha : a ≠ 0) (i j : ℕ) :
    a⁻¹ ^ j * a ^ i = a ^ ((i : ℤ) - j) := by
  rw [inv_pow, ← zpow_natCast a j, ← zpow_neg, ← zpow_natCast a i, ← zpow_add₀ ha]
  congr 1
  omega

/-- For a nonzero element `a` of a group with zero and `i ≤ n`, `a⁻¹ ^ (n - i) * a ^ i` equals
`a ^ (2 * (i : ℤ) - n)`. -/
theorem inv_pow_mul_pow_eq_zpow₀ (ha : a ≠ 0) {i n : ℕ} (hi : i ≤ n) :
    a⁻¹ ^ (n - i) * a ^ i = a ^ (2 * (i : ℤ) - n) := by
  rw [inv_pow_mul_pow_eq_zpow_sub₀ ha]
  congr 1
  omega

end PowInvZPow

end GroupWithZero

namespace CommGroupWithZero

variable {G₀ : Type*} [CommGroupWithZero G₀] {a b : G₀}

/-- In a commutative group with zero, `a / (a / b) = b` whenever `a = 0` implies `b = 0`. -/
theorem div_div_cancel_of_imp (h : a = 0 → b = 0) : a / (a / b) = b := by
  obtain rfl | ha := eq_or_ne a 0
  · simp [h rfl]
  · exact div_div_cancel₀ ha

/-- In a commutative group with zero, `a / (a / b) = b` holds if and only if `a = 0` implies
`b = 0`. -/
theorem div_div_cancel_iff_imp : a / (a / b) = b ↔ (a = 0 → b = 0) :=
  ⟨by rintro h rfl; simpa using h.symm, div_div_cancel_of_imp⟩

end CommGroupWithZero

end PaperLib
