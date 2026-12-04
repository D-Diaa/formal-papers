/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Ring.Rat
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.Algebra.GroupWithZero.Hom
import TauCeti.Algebra.GroupWithZero.Indicator

/-!
# Reduced Monoids with Zero, Multiplicative Maps, and Indicator Families

This module develops characterizations of reduced commutative monoids with zero, congruence of
integer powers modulo multiplicative order in groups with zero, the three-way classification and
homomorphism promotion of multiplicative maps into left-cancellative magmas with zero and one, the
kernel-triviality criterion for injectivity of `MonoidWithZeroHom`s out of groups with zero, and
commutation laws for zero-extended indicator families and their powers. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.MonoidWithZeroHom.ofMulHom`: promotes a non-constant-`0`, non-constant-`1` `MulHom`
  into a left-cancellative `MulZeroOneClass` to a `MonoidWithZeroHom`.

## Main results

- `PaperLib.CommMonoidWithZero.isReduced_iff_forall_mul_pow_eq_zero`: characterization of
  `IsReduced M` by power cancellation in annihilation relations `a * b ^ k = 0 → a * b = 0`.
- `PaperLib.CommMonoidWithZero.pow_mul_pow_eq_zero_iff`: in a reduced commutative monoid with zero,
  `a ^ m * b ^ n = 0 ↔ a * b = 0` for `m ≠ 0` and `n ≠ 0`.
- `PaperLib.GroupWithZero.zpow_eq_zpow_of_modEq_orderOf`: congruence modulo `orderOf a` implies
  equality of integer powers `a ^ l = a ^ m` in any group with zero.
- `PaperLib.MulHomClass.map_zero_eq_zero_or_one`: a multiplicative map from a `MulZeroClass` into
  a left-cancellative `MulZeroOneClass` sends `0` to `0` or `1`.
- `PaperLib.MulHomClass.forall_apply_eq_one_of_map_zero_eq_one`: a multiplicative map from a
  `MulZeroClass` into a `MulOneClass` sending `0` to `1` is identically `1`.
- `PaperLib.MulHomClass.trichotomy_of_mulZeroOne`: a multiplicative map between `MulZeroOneClass`es
  with left-cancellative codomain is identically `0`, identically `1`, or preserves both `0` and
  `1`.
- `PaperLib.MonoidWithZeroHom.ofMulHom_def`, `PaperLib.MonoidWithZeroHom.ofMulHom_apply`,
  `PaperLib.MonoidWithZeroHom.coe_ofMulHom`, `PaperLib.MonoidWithZeroHom.toMulHom_ofMulHom`:
  structural, evaluation, and coercion lemmas for `PaperLib.MonoidWithZeroHom.ofMulHom`.
- `PaperLib.MonoidWithZeroHomClass.injective_iff_map_eq_one`: a `MonoidWithZeroHomClass` map from
  a `GroupWithZero` into a `MonoidWithZero` is injective iff its `1`-fiber is `{1}`.
- `PaperLib.Set.commute_indicator_of_commute`: zero-extended indicator families of families
  commuting on their supports commute everywhere.
- `PaperLib.Set.Pairwise.pairwise_commute_indicator_pow`: powers of a zero-extended indicator
  family of a pairwise commuting family in a monoid with zero commute pairwise everywhere.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. I,
  ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. I–II,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
-/

public section

open MulHomClass (forall_apply_eq_zero_or_map_one map_one_of_exists_apply_ne_zero)
open Set (indicator_of_mem indicator_of_notMem)

namespace PaperLib

namespace CommMonoidWithZero

section Reduced

variable {M : Type*} [CommMonoidWithZero M]

/-- A commutative monoid with zero is reduced if and only if powers can be cancelled from right
annihilation relations `a * b ^ k = 0 → a * b = 0`. -/
theorem isReduced_iff_forall_mul_pow_eq_zero :
    IsReduced M ↔ ∀ (a b : M) (k : ℕ), a * b ^ k = 0 → a * b = 0 := by
  refine ⟨fun hRed a b k hk ↦ ?_, fun h ↦ ⟨fun x ⟨k, hk⟩ ↦ ?_⟩⟩
  · exact @TauCeti.mul_eq_zero_of_mul_pow_eq_zero M _ hRed a b k hk
  · simpa only [one_mul] using h 1 x k (by rw [one_mul, hk])

/-- In a reduced commutative monoid with zero, positive powers can be stripped simultaneously from
both factors of a product annihilation `a ^ m * b ^ n = 0 ↔ a * b = 0`. -/
theorem pow_mul_pow_eq_zero_iff [IsReduced M] {a b : M} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    a ^ m * b ^ n = 0 ↔ a * b = 0 := by
  refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
  · have h₁ : b * a ^ m = 0 := by
      rw [mul_comm]
      exact TauCeti.mul_eq_zero_of_mul_pow_eq_zero h
    rw [mul_comm]
    exact TauCeti.mul_eq_zero_of_mul_pow_eq_zero h₁
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ, pow_succ', ← mul_assoc, mul_assoc (a ^ m') a b, hab, mul_zero, zero_mul]

end Reduced

-- Non-vacuity and sharpness sanity checks for `IsReduced`.
example : Nontrivial ℤ ∧ IsReduced ℤ :=
  ⟨inferInstance, inferInstance⟩

example : Nontrivial (ZMod 4) ∧ ¬ IsReduced (ZMod 4) := by
  refine ⟨⟨0, 1, by decide⟩, fun h ↦ ?_⟩
  have h2 : (2 : ZMod 4) = 0 := h.eq_zero 2 ⟨2, by decide⟩
  exact absurd h2 (by decide)

end CommMonoidWithZero

namespace GroupWithZero

/-- In a group with zero, integer powers of any element `a` depend only on the exponent modulo
`orderOf a`. -/
theorem zpow_eq_zpow_of_modEq_orderOf {G₀ : Type*} [GroupWithZero G₀] (a : G₀) {l m : ℤ}
    (h : l ≡ m [ZMOD orderOf a]) : a ^ l = a ^ m :=
  TauCeti.zpow_eq_zpow_of_modEq (pow_orderOf_eq_one a) h

end GroupWithZero

namespace MulHomClass

/-- Any multiplicative map from a magma with absorbing zero into a left-cancellative unital magma
with absorbing zero sends `0` to either `0` or `1`. -/
theorem map_zero_eq_zero_or_one {A B F : Type*} [MulZeroClass A] [MulZeroOneClass B]
    [IsLeftCancelMulZero B] [FunLike F A B] [MulHomClass F A B] (f : F) :
    f 0 = 0 ∨ f 0 = 1 := by
  by_cases h0 : f 0 = 0
  · exact .inl h0
  · exact .inr <| mul_left_cancel₀ h0 <| by rw [← map_mul, zero_mul, mul_one]

/-- Any multiplicative map from a magma with absorbing zero into a unital magma sending `0` to `1`
is identically `1`. -/
theorem forall_apply_eq_one_of_map_zero_eq_one {A B F : Type*} [MulZeroClass A] [MulOneClass B]
    [FunLike F A B] [MulHomClass F A B] {f : F} (h0 : f 0 = 1) : ∀ x : A, f x = 1 := fun x ↦
  calc
    f x = 1 * f x := (one_mul (f x)).symm
    _ = f 0 * f x := by rw [h0]
    _ = f (0 * x) := (map_mul f 0 x).symm
    _ = f 0 := by rw [zero_mul]
    _ = 1 := h0

/-- Trichotomy for multiplicative maps between unital magmas with absorbing zero when nonzero
elements of the codomain are left-cancellative: such a map is identically `0`, identically `1`, or
preserves both `0` and `1`. -/
theorem trichotomy_of_mulZeroOne {A B F : Type*} [MulZeroOneClass A] [MulZeroOneClass B]
    [IsLeftCancelMulZero B] [FunLike F A B] [MulHomClass F A B] (f : F) :
    (∀ x, f x = 0) ∨ (∀ x, f x = 1) ∨ (f 0 = 0 ∧ f 1 = 1) := by
  rcases forall_apply_eq_zero_or_map_one f with hzero | h1
  · exact .inl hzero
  · rcases map_zero_eq_zero_or_one f with h0 | h0
    · exact .inr (.inr ⟨h0, h1⟩)
    · exact .inr (.inl (forall_apply_eq_one_of_map_zero_eq_one h0))

end MulHomClass

namespace MonoidWithZeroHom

section OfMulHom

variable {A B : Type*} [MulZeroOneClass A] [MulZeroOneClass B] [IsLeftCancelMulZero B]

/-- Promote a multiplicative map `f : A →ₙ* B` into a left-cancellative `MulZeroOneClass` that is
neither identically `0` nor identically `1` to a bundled `MonoidWithZeroHom`. -/
@[expose]
def ofMulHom (f : A →ₙ* B) (h0 : ∃ x, f x ≠ 0) (h1 : ∃ y, f y ≠ 1) : A →*₀ B where
  toFun := f
  map_zero' := by
    exact (MulHomClass.map_zero_eq_zero_or_one f).resolve_right fun hz1 ↦
      let ⟨y, hy⟩ := h1
      hy (MulHomClass.forall_apply_eq_one_of_map_zero_eq_one hz1 y)
  map_one' := by exact map_one_of_exists_apply_ne_zero h0
  map_mul' := f.map_mul'

/-- Structural characterization of `PaperLib.MonoidWithZeroHom.ofMulHom`. -/
theorem ofMulHom_def (f : A →ₙ* B) (h0 : ∃ x, f x ≠ 0) (h1 : ∃ y, f y ≠ 1) :
    ofMulHom f h0 h1 =
      { toFun := f
        map_zero' := (ofMulHom f h0 h1).map_zero'
        map_one' := (ofMulHom f h0 h1).map_one'
        map_mul' := f.map_mul' } :=
  rfl

/-- Evaluation of `PaperLib.MonoidWithZeroHom.ofMulHom` agrees with `f`. -/
@[simp, grind =]
theorem ofMulHom_apply (f : A →ₙ* B) (h0 : ∃ x, f x ≠ 0) (h1 : ∃ y, f y ≠ 1) (x : A) :
    ofMulHom f h0 h1 x = f x :=
  rfl

/-- Function coercion of `PaperLib.MonoidWithZeroHom.ofMulHom` equals `f`. -/
@[simp]
theorem coe_ofMulHom (f : A →ₙ* B) (h0 : ∃ x, f x ≠ 0) (h1 : ∃ y, f y ≠ 1) :
    (ofMulHom f h0 h1 : A → B) = f :=
  rfl

/-- Underlying `MulHom` of `PaperLib.MonoidWithZeroHom.ofMulHom` equals `f`. -/
@[simp]
theorem toMulHom_ofMulHom (f : A →ₙ* B) (h0 : ∃ x, f x ≠ 0) (h1 : ∃ y, f y ≠ 1) :
    ((ofMulHom f h0 h1 : A →*₀ B) : A →ₙ* B) = f :=
  MulHom.ext (ofMulHom_apply f h0 h1)

end OfMulHom

end MonoidWithZeroHom

namespace MonoidWithZeroHomClass

/-- A zero- and identity-preserving multiplicative homomorphism from a group with zero into any
monoid with zero is injective if and only if its fiber over `1` is `{1}`. -/
theorem injective_iff_map_eq_one {G₀ M₀ F : Type*} [GroupWithZero G₀] [MonoidWithZero M₀]
    [FunLike F G₀ M₀] [MonoidWithZeroHomClass F G₀ M₀] (f : F) :
    Function.Injective f ↔ ∀ a : G₀, f a = 1 → a = 1 := by
  refine ⟨fun hf a ha ↦ hf (ha.trans (map_one f).symm), fun h x y hxy ↦ ?_⟩
  obtain rfl | hy := eq_or_ne y 0
  · obtain rfl | hx := eq_or_ne x 0
    · rfl
    · have h01 : (0 : M₀) = 1 :=
        calc
          (0 : M₀) = 0 * f x⁻¹ := (zero_mul (f x⁻¹)).symm
          _ = f 0 * f x⁻¹ := by rw [map_zero]
          _ = f x * f x⁻¹ := by rw [hxy]
          _ = f (x * x⁻¹) := (map_mul f x x⁻¹).symm
          _ = f 1 := by rw [mul_inv_cancel₀ hx]
          _ = 1 := map_one f
      exact (zero_ne_one (h 0 ((map_zero f).trans h01))).elim
  · have hxy1 : f (x * y⁻¹) = 1 :=
      calc
        f (x * y⁻¹) = f x * f y⁻¹ := map_mul f x y⁻¹
        _ = f y * f y⁻¹ := by rw [hxy]
        _ = f (y * y⁻¹) := (map_mul f y y⁻¹).symm
        _ = f 1 := by rw [mul_inv_cancel₀ hy]
        _ = 1 := map_one f
    calc
      x = x * y⁻¹ * y := (inv_mul_cancel_right₀ hy x).symm
      _ = 1 * y := by rw [h (x * y⁻¹) hxy1]
      _ = y := one_mul y

end MonoidWithZeroHomClass

namespace Set

open scoped Function

/-- Zero-extended indicator families of two families that commute on their supports commute
everywhere. -/
theorem commute_indicator_of_commute {ι κ M₀ : Type*} [MulZeroClass M₀]
    {s : Set ι} {t : Set κ} {x : ι → M₀} {y : κ → M₀}
    (hc : ∀ i ∈ s, ∀ j ∈ t, Commute (x i) (y j)) (i : ι) (j : κ) :
    Commute (s.indicator x i) (t.indicator y j) := by
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ t
    · rw [indicator_of_mem hi, indicator_of_mem hj]
      exact hc i hi j hj
    · rw [indicator_of_notMem hj]
      exact Commute.zero_right _
  · rw [indicator_of_notMem hi]
    exact Commute.zero_left _

/-- Powers of a zero-extended indicator family of a pairwise commuting family in a monoid with
zero commute pairwise everywhere. -/
theorem Pairwise.pairwise_commute_indicator_pow {ι M₀ : Type*} [MonoidWithZero M₀]
    {s : Set ι} {x : ι → M₀} (hc : s.Pairwise (Commute on x)) (n : ℕ) :
    Pairwise (Commute on fun i ↦ s.indicator x i ^ n) :=
  fun _ _ hij ↦ (hc.pairwise_commute_indicator hij).pow_pow n n

end Set

end PaperLib

-- Sanity checks on `ℚ`: `ofMulHom` recovers `MonoidWithZeroHom.id ℚ`, and positive/negative
-- injectivity behavior for `MonoidWithZeroHomClass.injective_iff_map_eq_one`.
example :
    PaperLib.MonoidWithZeroHom.ofMulHom (MulHom.id ℚ) ⟨1, one_ne_zero⟩ ⟨0, zero_ne_one⟩ =
      MonoidWithZeroHom.id ℚ :=
  MonoidWithZeroHom.ext
    (PaperLib.MonoidWithZeroHom.ofMulHom_apply (MulHom.id ℚ) ⟨1, one_ne_zero⟩ ⟨0, zero_ne_one⟩)

example :
    Function.Injective (MonoidWithZeroHom.id ℚ) ∧
      ¬ Function.Injective (powMonoidWithZeroHom (M₀ := ℚ) two_ne_zero) := by
  refine ⟨fun _ _ h ↦ h, ?_⟩
  rw [PaperLib.MonoidWithZeroHomClass.injective_iff_map_eq_one]
  intro h
  have hsq : powMonoidWithZeroHom (M₀ := ℚ) two_ne_zero (-1) = 1 := by
    rw [powMonoidWithZeroHom_apply]
    decide
  exact absurd (h (-1) hsq) (by decide)

end
