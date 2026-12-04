/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quantale.Basic
public import PaperLib.Algebra.Semiring.CommWordUniversal

/-!
# Power-Semigroup Positive Powers and Power-Set Quantale Homomorphisms

This module develops quantale unit and positive-power laws on `PowerSemigroup` together with
universal power-set quantale homomorphisms out of `Set (AddIdempSemiring.CommWord α)` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unital power semigroups and positive powers**: identifying `PowerSemigroup.singleton (1 : M)`
   as a two-sided quantale unit and establishing positive-power (`ℕ+`) laws on singletons and
   commuting elements (`powerSemigroup_ppow_add_comm`, `powerSemigroup_singleton_ppow`,
   `powerSemigroup_singleton_one_ppow`, `powerSemigroup_mul_ppow_of_comm`,
   `powerSemigroup_mul_ppow`).
2. **Power-set quantale homomorphisms**: `commWordPowerSetQuantaleHom` extends any valuation
   `v : α → M` into a commutative semigroup `M` to a quantale homomorphism
   `Quantale.Hom (Set (AddIdempSemiring.CommWord α)) (Set M)` compatible with singletons,
   composition, injectivity, surjectivity, and `PowerSemigroup.map`.

## Main definitions

* `PaperLib.Algebra.Quantale.commWordPowerSetQuantaleHom`: power-set quantale homomorphism
  `Set (AddIdempSemiring.CommWord α) → Set M` induced by `v : α → M`.

## Main results

* `PaperLib.Algebra.Quantale.powerSemigroup_isTwoSidedQuantaleUnit_singleton_one`.
* `PaperLib.Algebra.Quantale.powerSemigroup_ppow_add_comm`,
  `PaperLib.Algebra.Quantale.powerSemigroup_singleton_ppow`,
  `PaperLib.Algebra.Quantale.powerSemigroup_singleton_one_ppow`,
  `PaperLib.Algebra.Quantale.powerSemigroup_mul_ppow_of_comm`,
  `PaperLib.Algebra.Quantale.powerSemigroup_mul_ppow`.
* `PaperLib.Algebra.Quantale.commWordPowerSetQuantaleHom_def`,
  `PaperLib.Algebra.Quantale.commWordPowerSetQuantaleHom_apply`,
  `PaperLib.Algebra.Quantale.commWordPowerSetQuantaleHom_singleton`,
  `PaperLib.Algebra.Quantale.commWordPowerSetQuantaleHom_singleton_of`,
  `PaperLib.Algebra.Quantale.commWordPowerSetQuantaleHom_id`,
  `PaperLib.Algebra.Quantale.commWordPowerSetQuantaleHom_comp`,
  `PaperLib.Algebra.Quantale.commWordPowerSetQuantaleHom_injective_iff`,
  `PaperLib.Algebra.Quantale.commWordPowerSetQuantaleHom_surjective_iff`,
  `PaperLib.Algebra.Quantale.commWordPowerSetQuantaleHom_coe_powerSemigroup`.

## References

* C. J. Mulvey, *&*, Suppl. Rend. Circ. Mat. Palermo (2) **12** (1986), 99–104, Zbl 0633.46065.
* K. I. Rosenthal, *Quantales and their Applications*, Pitman Research Notes in Mathematics
  Series **234**, Longman Scientific & Technical, Harlow, 1990, ISBN 0-582-06423-6.

## Tags

quantale, power semigroup, power-set quantale, quantale homomorphism, positive powers
-/

public section

open PaperLib.Algebra.Semiring
open scoped Pointwise

namespace PaperLib.Algebra.Quantale

/-! ### 1. Quantale Units and Positive Integer Powers in `PowerSemigroup` -/

section PowerSemigroupPowers

/-- The singleton `{1}` in `PowerSemigroup M` is a two-sided quantale unit, via
`PowerSemigroup.singleton_one`. -/
theorem powerSemigroup_isTwoSidedQuantaleUnit_singleton_one {M : Type*} [MulOneClass M] :
    Quantale.IsTwoSidedUnit (PowerSemigroup.singleton (1 : M)) := by
  rw [PowerSemigroup.singleton_one]
  exact Quantale.isTwoSidedUnit_one

/-- Commuted additive exponent law `X ^ (m + n) = X ^ n * X ^ m` in `PowerSemigroup S`. -/
theorem powerSemigroup_ppow_add_comm {S : Type*} [Semigroup S]
    (X : PowerSemigroup S) (m n : ℕ+) : X ^ (m + n) = X ^ n * X ^ m := by
  rw [add_comm m n, PowerSemigroup.ppow_add]

/-- Positive powers of a singleton in `PowerSemigroup M` equal the singleton of the monoid power. -/
theorem powerSemigroup_singleton_ppow {M : Type*} [Monoid M] (a : M) (n : ℕ+) :
    PowerSemigroup.singleton a ^ n = PowerSemigroup.singleton (a ^ (n : ℕ)) := by
  induction n using PNat.recOn with
  | one => rw [PowerSemigroup.ppow_one, PNat.one_coe, pow_one]
  | succ n ih =>
    rw [PowerSemigroup.ppow_succ, ih, PowerSemigroup.singleton_mul_singleton,
      PNat.add_coe, PNat.one_coe, pow_succ]

/-- Every positive power of `PowerSemigroup.singleton (1 : M)` equals `1`. -/
theorem powerSemigroup_singleton_one_ppow {M : Type*} [Monoid M] (n : ℕ+) :
    PowerSemigroup.singleton (1 : M) ^ n = 1 := by
  rw [powerSemigroup_singleton_ppow, one_pow, PowerSemigroup.singleton_one]

/-- Commuting elements `X, Y : PowerSemigroup S` satisfy `(X * Y) ^ n = X ^ n * Y ^ n`. -/
theorem powerSemigroup_mul_ppow_of_comm {S : Type*} [Semigroup S]
    {X Y : PowerSemigroup S} (h : Commute X Y) (n : ℕ+) :
    (X * Y) ^ n = X ^ n * Y ^ n := by
  have hYpow : ∀ k : ℕ+, Commute X (Y ^ k) := fun k ↦ by
    induction k using PNat.recOn with
    | one => rw [ppow_one]; exact h
    | succ k ih => rw [PowerSemigroup.ppow_succ]; exact ih.mul_right h
  induction n using PNat.recOn with
  | one => rw [ppow_one, ppow_one, ppow_one]
  | succ n ih =>
    rw [PowerSemigroup.ppow_succ, ih, PowerSemigroup.ppow_succ, PowerSemigroup.ppow_succ,
      mul_assoc, ← mul_assoc (Y ^ n) X Y, ← (hYpow n).eq, mul_assoc, mul_assoc]

/-- Over a commutative semigroup `S`, positive powers distribute over products in
`PowerSemigroup S`. -/
theorem powerSemigroup_mul_ppow {S : Type*} [CommSemigroup S]
    (X Y : PowerSemigroup S) (n : ℕ+) : (X * Y) ^ n = X ^ n * Y ^ n :=
  powerSemigroup_mul_ppow_of_comm (Commute.all X Y) n

end PowerSemigroupPowers

/-! ### 2. Power-Set Quantale Homomorphisms from `Set (CommWord α)` -/

section PowerSetQuantaleHom

/-- The power-set quantale homomorphism `Set (CommWord α) → Set M` induced by a valuation
`v : α → M` into a commutative semigroup `M`, mapping `A ↦ commWordLift v '' A`. -/
def commWordPowerSetQuantaleHom {α M : Type*} [CommSemigroup M] (v : α → M) :
    Quantale.Hom (Set (AddIdempSemiring.CommWord α)) (Set M) where
  toFun A := commWordLift v '' A
  map_sSup' S := by rw [Set.sSup_eq_sUnion, Set.sSup_eq_sUnion, Set.image_sUnion]
  map_mul' A B := Set.image_mul (commWordLift v)

/-- Definitional formula for the underlying function of `commWordPowerSetQuantaleHom`. -/
theorem commWordPowerSetQuantaleHom_def {α M : Type*} [CommSemigroup M] (v : α → M) :
    ⇑(commWordPowerSetQuantaleHom v) = Set.image (commWordLift v) := by
  unfold commWordPowerSetQuantaleHom; rfl

/-- Application formula for `commWordPowerSetQuantaleHom`. -/
@[simp, grind =]
theorem commWordPowerSetQuantaleHom_apply {α M : Type*} [CommSemigroup M] (v : α → M)
    (A : Set (AddIdempSemiring.CommWord α)) :
    commWordPowerSetQuantaleHom v A = commWordLift v '' A := by
  unfold commWordPowerSetQuantaleHom; rfl

/-- Action of `commWordPowerSetQuantaleHom` on a singleton set of commutative words. -/
theorem commWordPowerSetQuantaleHom_singleton {α M : Type*} [CommSemigroup M] (v : α → M)
    (u : AddIdempSemiring.CommWord α) :
    commWordPowerSetQuantaleHom v {u} = {commWordLift v u} := by
  rw [commWordPowerSetQuantaleHom_apply, Set.image_singleton]

/-- Action of `commWordPowerSetQuantaleHom` on a singleton letter `{CommWord.of a}`. -/
theorem commWordPowerSetQuantaleHom_singleton_of {α M : Type*} [CommSemigroup M] (v : α → M)
    (a : α) : commWordPowerSetQuantaleHom v {AddIdempSemiring.CommWord.of a} = {v a} := by
  rw [commWordPowerSetQuantaleHom_singleton, commWordLift_of]

/-- For `CommWord.of`, `commWordPowerSetQuantaleHom` is the identity quantale homomorphism. -/
@[simp]
theorem commWordPowerSetQuantaleHom_id {α : Type*} :
    commWordPowerSetQuantaleHom (AddIdempSemiring.CommWord.of (α := α)) =
      Quantale.Hom.id (Set (AddIdempSemiring.CommWord α)) := by
  apply Quantale.Hom.ext; intro A; simp [commWordLift_of_eq_id]

/-- Composition law for `commWordPowerSetQuantaleHom` along alphabet relabeling. -/
theorem commWordPowerSetQuantaleHom_comp {α β M : Type*} [CommSemigroup M]
    (v : β → M) (g : α → β) :
    (commWordPowerSetQuantaleHom v).comp
      (commWordPowerSetQuantaleHom (AddIdempSemiring.CommWord.of ∘ g)) =
        commWordPowerSetQuantaleHom (v ∘ g) := by
  apply Quantale.Hom.ext; intro A
  rw [Quantale.Hom.comp_apply, commWordPowerSetQuantaleHom_apply,
    commWordPowerSetQuantaleHom_apply, commWordPowerSetQuantaleHom_apply, ← Set.image_comp]
  have h1 :
      (commWordLift v).comp (commWordLift (AddIdempSemiring.CommWord.of ∘ g)) =
        commWordLift (v ∘ g) :=
    commWordLift_unique (v ∘ g) fun a ↦ by simp
  have hcomp :
      commWordLift v ∘ commWordLift (AddIdempSemiring.CommWord.of ∘ g) = commWordLift (v ∘ g) :=
    funext fun u ↦ DFunLike.congr_fun h1 u
  rw [hcomp]

/-- `commWordPowerSetQuantaleHom v` is injective if and only if `commWordLift v` is injective. -/
theorem commWordPowerSetQuantaleHom_injective_iff {α M : Type*} [CommSemigroup M] (v : α → M) :
    Function.Injective (commWordPowerSetQuantaleHom v) ↔
      Function.Injective (commWordLift v) := by
  rw [commWordPowerSetQuantaleHom_def]; exact Set.image_injective

/-- `commWordPowerSetQuantaleHom v` is surjective if and only if `commWordLift v` is
surjective. -/
theorem commWordPowerSetQuantaleHom_surjective_iff {α M : Type*} [CommSemigroup M] (v : α → M) :
    Function.Surjective (commWordPowerSetQuantaleHom v) ↔
      Function.Surjective (commWordLift v) := by
  rw [commWordPowerSetQuantaleHom_def]; exact Set.image_surjective

/-- On nonempty subsets, `commWordPowerSetQuantaleHom v` agrees with `PowerSemigroup.map`. -/
theorem commWordPowerSetQuantaleHom_coe_powerSemigroup {α M : Type*} [CommSemigroup M]
    (v : α → M) (X : PowerSemigroup (AddIdempSemiring.CommWord α)) :
    commWordPowerSetQuantaleHom v (X : Set (AddIdempSemiring.CommWord α)) =
      (PowerSemigroup.map (commWordLift v) X : Set M) := by
  rw [commWordPowerSetQuantaleHom_apply, PowerSemigroup.coe_map]

end PowerSetQuantaleHom

end PaperLib.Algebra.Quantale
