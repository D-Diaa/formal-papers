/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated

import Mathlib.Algebra.GroupWithZero.Prod
import Mathlib.Data.Rat.Cast.Defs
import TauCeti.Algebra.GroupWithZero.Divisibility
import TauCeti.Algebra.GroupWithZero.Irreducible

/-!
# Divisibility-Reflecting Homomorphisms and `NeZero` Factorizations

This module introduces the `Prop`-valued mixin `PaperLib.IsDvdReflecting` for maps reflecting the
divisibility relation (`f x ∣ f y → x ∣ y`) and establishes pullback theorems for `Prime`,
`Irreducible`, `DvdNotUnit`, and `Associated` along divisibility-reflecting homomorphisms, together
with factor-wise `NeZero` propagation in `MulZeroClass`. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.IsDvdReflecting`: `Prop`-valued typeclass on `FunLike` maps satisfying
  `f x ∣ f y → x ∣ y`.

## Main results

* `PaperLib.isDvdReflecting_iff`: characterization of `PaperLib.IsDvdReflecting f` via
  `∀ ⦃x y⦄, f x ∣ f y → x ∣ y`.
* `PaperLib.IsDvdReflecting.map_dvd_iff`, `PaperLib.isDvdReflecting_iff_map_dvd_iff`: under
  `[PaperLib.IsDvdReflecting f]`, a multiplicative homomorphism satisfies `f x ∣ f y ↔ x ∣ y`,
  characterizing `PaperLib.IsDvdReflecting f`.
* `PaperLib.MonoidHom.instIsDvdReflectingId`, `PaperLib.MonoidWithZeroHom.instIsDvdReflectingId`:
  identity homomorphisms reflect divisibility.
* `PaperLib.IsDvdReflecting.comp`, `PaperLib.MonoidHom.instIsDvdReflectingComp`,
  `PaperLib.MonoidWithZeroHom.instIsDvdReflectingComp`: closure of divisibility reflection under
  pointwise agreement and composition.
* `PaperLib.IsDvdReflecting.instIsDvdReflectingOfMulEquivClass`: multiplicative equivalences
  reflect divisibility.
* `PaperLib.GroupWithZero.instIsDvdReflectingOfMonoidWithZeroHomClass`: every
  `MonoidWithZeroHomClass` between `GroupWithZero`s reflects divisibility.
* `PaperLib.IsDvdReflecting.toIsLocalHom`: on a Dedekind-finite monoid, a divisibility-reflecting
  monoid homomorphism is a local homomorphism (`IsLocalHom`).
* `PaperLib.Prime.of_map_of_dvd`, `PaperLib.Prime.of_isDvdReflecting`: primality pulls back along
  pointwise or global divisibility reflection.
* `PaperLib.Irreducible.of_isDvdReflecting`: irreducibility pulls back along divisibility
  reflection on a left-cancellative commutative monoid with zero.
* `PaperLib.DvdNotUnit.of_map_of_dvd`, `PaperLib.IsDvdReflecting.map_dvdNotUnit_iff`: pullback and
  equivalence for strict divisibility `DvdNotUnit`.
* `PaperLib.Associated.of_map_of_dvd`, `PaperLib.IsDvdReflecting.map_associated_iff`: pullback along
  any map and equivalence for `Associated` on a left-cancellative monoid with zero.
* `PaperLib.NeZero.of_mul_left`, `PaperLib.NeZero.of_mul_right`,
  `PaperLib.NeZero.of_mul_dvd_left`, `PaperLib.NeZero.of_mul_dvd_right`: factor-wise `NeZero`
  propagation from nonzero products and multiples.

## References

* [N. Jacobson, *Basic Algebra. I*][jacobson1974] (1974), W. H. Freeman and Co., San Francisco, CA,
  Chapters 1--2, MR356989.
* [N. Bourbaki, *Algebra. I. Chapters 1--3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Chapter
  I, §§1--2, ISBN 3-540-64243-9, Zbl 0904.00001.

## Tags

divisibility, divisibility-reflecting, prime, irreducible, associated, NeZero
-/

public section

namespace PaperLib

section IsDvdReflecting

/-- A `FunLike` map `f : F` between types with divisibility is *divisibility-reflecting* if
`f x ∣ f y` implies `x ∣ y` for all `x, y` in the domain. -/
class IsDvdReflecting {M N F : Type*} [Dvd M] [Dvd N] [FunLike F M N] (f : F) : Prop where
  /-- Divisibility in the codomain pulls back to divisibility in the domain. -/
  dvd_of_map_dvd : ∀ {x y : M}, f x ∣ f y → x ∣ y

/-- A `FunLike` map `f` reflects divisibility if and only if `f x ∣ f y` implies `x ∣ y` for all
`x, y` in the domain. -/
theorem isDvdReflecting_iff {M N F : Type*} [Dvd M] [Dvd N] [FunLike F M N] {f : F} :
    IsDvdReflecting f ↔ ∀ ⦃x y : M⦄, f x ∣ f y → x ∣ y :=
  ⟨fun h _ _ ↦ h.dvd_of_map_dvd, fun h ↦ ⟨fun hxy ↦ h hxy⟩⟩

namespace IsDvdReflecting

/-- A divisibility-reflecting monoid homomorphism preserves and reflects divisibility. -/
@[simp, grind =]
theorem map_dvd_iff {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) [IsDvdReflecting f] {x y : M} : f x ∣ f y ↔ x ∣ y :=
  ⟨IsDvdReflecting.dvd_of_map_dvd, map_dvd f⟩

/-- If `g` and `f` reflect divisibility and `h` agrees pointwise with `g ∘ f`, then `h` reflects
divisibility. -/
theorem comp {M N P F G H : Type*} [Dvd M] [Dvd N] [Dvd P]
    [FunLike F M N] [FunLike G N P] [FunLike H M P]
    (g : G) (f : F) (h : H) [IsDvdReflecting g] [IsDvdReflecting f]
    (hcomp : ∀ x, h x = g (f x)) : IsDvdReflecting h where
  dvd_of_map_dvd {x y} hdvd := by
    rw [hcomp x, hcomp y] at hdvd
    exact IsDvdReflecting.dvd_of_map_dvd (IsDvdReflecting.dvd_of_map_dvd hdvd)

/-- Any multiplicative equivalence between monoids reflects divisibility. -/
instance instIsDvdReflectingOfMulEquivClass {M N F : Type*} [Monoid M] [Monoid N]
    [EquivLike F M N] [MulEquivClass F M N] (e : F) : IsDvdReflecting e where
  dvd_of_map_dvd h := (_root_.map_dvd_iff e).mp h

/-- On a Dedekind-finite monoid, any divisibility-reflecting monoid homomorphism is local:
elements mapped to units are themselves units. -/
theorem toIsLocalHom {M N F : Type*} [Monoid M] [IsDedekindFiniteMonoid M]
    [Monoid N] [FunLike F M N] [MonoidHomClass F M N] (f : F) [IsDvdReflecting f] :
    IsLocalHom f where
  map_nonunit a ha := by
    have hdvd : f a ∣ f 1 := by
      rw [map_one]
      exact ha.dvd
    obtain ⟨b, hb⟩ := IsDvdReflecting.dvd_of_map_dvd (f := f) hdvd
    exact isUnit_of_mul_isUnit_left (hb ▸ isUnit_one)

end IsDvdReflecting

/-- A monoid homomorphism `f` reflects divisibility if and only if `f x ∣ f y ↔ x ∣ y` for all
`x, y` in the domain. -/
theorem isDvdReflecting_iff_map_dvd_iff {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] {f : F} :
    IsDvdReflecting f ↔ ∀ x y : M, f x ∣ f y ↔ x ∣ y :=
  ⟨fun _ _ _ ↦ IsDvdReflecting.map_dvd_iff f, fun h ↦ ⟨fun {x y} hxy ↦ (h x y).mp hxy⟩⟩

namespace MonoidHom

/-- The identity monoid homomorphism on `M` reflects divisibility. -/
instance instIsDvdReflectingId {M : Type*} [Monoid M] :
    IsDvdReflecting (_root_.MonoidHom.id M) where
  dvd_of_map_dvd h := h

/-- The composition of two divisibility-reflecting monoid homomorphisms reflects divisibility. -/
instance instIsDvdReflectingComp {M N P : Type*} [Monoid M] [Monoid N] [Monoid P]
    (g : N →* P) (f : M →* N) [IsDvdReflecting g] [IsDvdReflecting f] :
    IsDvdReflecting (g.comp f) :=
  IsDvdReflecting.comp g f (g.comp f) fun _ ↦ rfl

end MonoidHom

namespace MonoidWithZeroHom

/-- The identity monoid-with-zero homomorphism on `M` reflects divisibility. -/
instance instIsDvdReflectingId {M : Type*} [MonoidWithZero M] :
    IsDvdReflecting (_root_.MonoidWithZeroHom.id M) where
  dvd_of_map_dvd h := h

/-- The composition of two divisibility-reflecting monoid-with-zero homomorphisms reflects
divisibility. -/
instance instIsDvdReflectingComp {M N P : Type*}
    [MonoidWithZero M] [MonoidWithZero N] [MonoidWithZero P]
    (g : N →*₀ P) (f : M →*₀ N) [IsDvdReflecting g] [IsDvdReflecting f] :
    IsDvdReflecting (g.comp f) :=
  IsDvdReflecting.comp g f (g.comp f) fun _ ↦ rfl

end MonoidWithZeroHom

namespace GroupWithZero

/-- Every monoid-with-zero homomorphism between groups with zero reflects divisibility. -/
instance instIsDvdReflectingOfMonoidWithZeroHomClass {G₀ H₀ F : Type*}
    [GroupWithZero G₀] [GroupWithZero H₀] [FunLike F G₀ H₀] [MonoidWithZeroHomClass F G₀ H₀]
    (f : F) : IsDvdReflecting f where
  dvd_of_map_dvd {x y} h := by
    rw [_root_.GroupWithZero.dvd_iff, map_eq_zero, map_eq_zero] at h
    exact _root_.GroupWithZero.dvd_iff.mpr h

end GroupWithZero

end IsDvdReflecting

section Pullback

/-- If a monoid-with-zero homomorphism `f` between commutative monoids with zero reflects
divisibility by `x`, then `x` is prime whenever `f x` is prime. -/
theorem Prime.of_map_of_dvd {M N F : Type*} [CommMonoidWithZero M] [CommMonoidWithZero N]
    [FunLike F M N] [MonoidWithZeroHomClass F M N] {f : F} {x : M}
    (hdvd : ∀ y, f x ∣ f y → x ∣ y) (hp : Prime (f x)) : Prime x := by
  refine ⟨?_, fun hu ↦ hp.not_isUnit (hu.map f), fun a b hab ↦ ?_⟩
  · rintro rfl
    exact hp.ne_zero (map_zero f)
  · have hfab : f x ∣ f a * f b := map_mul f a b ▸ map_dvd f hab
    exact (hp.dvd_or_dvd hfab).imp (hdvd a) (hdvd b)

/-- If a monoid-with-zero homomorphism `f` between commutative monoids with zero reflects
divisibility, then `x` is prime whenever `f x` is prime. -/
theorem Prime.of_isDvdReflecting {M N F : Type*} [CommMonoidWithZero M] [CommMonoidWithZero N]
    [FunLike F M N] [MonoidWithZeroHomClass F M N] (f : F) [IsDvdReflecting f] {x : M}
    (hp : Prime (f x)) : Prime x :=
  Prime.of_map_of_dvd (fun _ ↦ IsDvdReflecting.dvd_of_map_dvd) hp

/-- On a left-cancellative commutative monoid with zero, irreducibility pulls back along any
divisibility-reflecting monoid homomorphism. -/
theorem Irreducible.of_isDvdReflecting {M N F : Type*} [CommMonoidWithZero M]
    [IsLeftCancelMulZero M] [Monoid N] [FunLike F M N] [MonoidHomClass F M N]
    (f : F) [IsDvdReflecting f] {x : M} (h : Irreducible (f x)) : Irreducible x :=
  _root_.Irreducible.of_map_of_dvd (fun _ ↦ IsDvdReflecting.dvd_of_map_dvd) h

/-- Between cancellative commutative monoids with zero, strict divisibility `DvdNotUnit` pulls back
along a monoid homomorphism that reflects divisibility by `x`. -/
theorem DvdNotUnit.of_map_of_dvd {M N F : Type*}
    [CommMonoidWithZero M] [IsCancelMulZero M] [CommMonoidWithZero N] [IsCancelMulZero N]
    [FunLike F M N] [MonoidHomClass F M N] {f : F} {x y : M}
    (hx : ∀ z, f x ∣ f z → x ∣ z) (h : DvdNotUnit (f x) (f y)) : DvdNotUnit x y := by
  obtain ⟨hxy, hnyx⟩ := dvd_and_not_dvd_iff.mpr h
  exact dvd_and_not_dvd_iff.mp ⟨hx y hxy, fun hyx ↦ hnyx (map_dvd f hyx)⟩

/-- Between cancellative commutative monoids with zero, a divisibility-reflecting monoid
homomorphism preserves and reflects strict divisibility `DvdNotUnit`. -/
@[simp, grind =]
theorem IsDvdReflecting.map_dvdNotUnit_iff {M N F : Type*}
    [CommMonoidWithZero M] [IsCancelMulZero M] [CommMonoidWithZero N] [IsCancelMulZero N]
    [FunLike F M N] [MonoidHomClass F M N] (f : F) [IsDvdReflecting f] {x y : M} :
    DvdNotUnit (f x) (f y) ↔ DvdNotUnit x y := by
  rw [← dvd_and_not_dvd_iff, ← dvd_and_not_dvd_iff, IsDvdReflecting.map_dvd_iff f,
    IsDvdReflecting.map_dvd_iff f]

/-- From a left-cancellative monoid with zero into a monoid, associatedness pulls back along any
map `f : M → N` reflecting divisibility by both `x` and `y`. -/
theorem Associated.of_map_of_dvd {M N : Type*} [MonoidWithZero M] [IsLeftCancelMulZero M]
    [Monoid N] {f : M → N} {x y : M}
    (hx : ∀ z, f x ∣ f z → x ∣ z) (hy : ∀ z, f y ∣ f z → y ∣ z)
    (h : Associated (f x) (f y)) : Associated x y :=
  associated_of_dvd_dvd (hx y h.dvd) (hy x h.symm.dvd)

/-- From a left-cancellative monoid with zero into a monoid, a divisibility-reflecting monoid
homomorphism preserves and reflects `Associated`. -/
@[simp, grind =]
theorem IsDvdReflecting.map_associated_iff {M N F : Type*} [MonoidWithZero M]
    [IsLeftCancelMulZero M] [Monoid N] [FunLike F M N] [MonoidHomClass F M N]
    (f : F) [IsDvdReflecting f] {x y : M} :
    Associated (f x) (f y) ↔ Associated x y :=
  ⟨Associated.of_map_of_dvd (f := f)
      (fun _ ↦ IsDvdReflecting.dvd_of_map_dvd)
      (fun _ ↦ IsDvdReflecting.dvd_of_map_dvd),
    _root_.Associated.map f⟩

end Pullback

namespace NeZero

/-- In a type with zero and absorbing multiplication, if `a * b` carries `NeZero`, then its left
factor `a` carries `NeZero`. -/
theorem of_mul_left {α : Type*} [MulZeroClass α] {a : α} (b : α) [NeZero (a * b)] : NeZero a :=
  ⟨left_ne_zero_of_mul (_root_.NeZero.ne (a * b))⟩

/-- In a type with zero and absorbing multiplication, if `a * b` carries `NeZero`, then its right
factor `b` carries `NeZero`. -/
theorem of_mul_right {α : Type*} [MulZeroClass α] (a : α) {b : α} [NeZero (a * b)] : NeZero b :=
  ⟨right_ne_zero_of_mul (_root_.NeZero.ne (a * b))⟩

/-- In a semigroup with zero, if `c` carries `NeZero` and `a * b ∣ c`, then the left factor `a`
carries `NeZero`. -/
theorem of_mul_dvd_left {α : Type*} [SemigroupWithZero α] {a b c : α} [NeZero c]
    (h : a * b ∣ c) : NeZero a :=
  have : NeZero (a * b) := _root_.NeZero.of_dvd h
  NeZero.of_mul_left b

/-- In a semigroup with zero, if `c` carries `NeZero` and `a * b ∣ c`, then the right factor `b`
carries `NeZero`. -/
theorem of_mul_dvd_right {α : Type*} [SemigroupWithZero α] {a b c : α} [NeZero c]
    (h : a * b ∣ c) : NeZero b :=
  have : NeZero (a * b) := _root_.NeZero.of_dvd h
  NeZero.of_mul_right a

end NeZero

section Examples

-- Non-vacuity benchmark on the nontrivial domain `ℤ`: the diagonal `MonoidWithZeroHom`
-- `ℤ →*₀ ℤ × ℤ` is non-surjective yet satisfies `IsDvdReflecting`.
example : ∃ f : ℤ →*₀ ℤ × ℤ, ¬ Function.Surjective f ∧ IsDvdReflecting f := by
  refine ⟨{ toFun := fun n ↦ (n, n)
            map_zero' := rfl
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl }, ?_, ?_⟩
  · rintro h
    obtain ⟨n, hn⟩ := h (0, 1)
    have h0 : n = 0 := congrArg Prod.fst hn
    have h1 : n = 1 := congrArg Prod.snd hn
    exact zero_ne_one (h0.symm.trans h1)
  · refine ⟨fun {x y} ⟨c, hc⟩ ↦ ⟨c.1, ?_⟩⟩
    exact congrArg Prod.fst hc

-- Non-tautology benchmark on the nontrivial domain `ℤ`: the injective ring homomorphism
-- `Int.castRingHom ℚ : ℤ →+* ℚ` does not reflect divisibility since `(2 : ℚ) ∣ 1` whereas
-- `¬ ((2 : ℤ) ∣ 1)`.
example : ¬ IsDvdReflecting (Int.castRingHom ℚ) := by
  intro h
  have hdvd_rat : ((Int.castRingHom ℚ) 2 : ℚ) ∣ (Int.castRingHom ℚ) 1 :=
    ⟨2⁻¹, by simp⟩
  obtain ⟨c, hc⟩ := IsDvdReflecting.dvd_of_map_dvd (f := Int.castRingHom ℚ) hdvd_rat
  omega

end Examples

end PaperLib
