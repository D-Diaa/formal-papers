/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Automorphism
public import PaperLib.Algebra.Semiring.CommWordFlat

import Mathlib.Algebra.Group.WithOne.Basic

/-!
# Universal Property and Abelianization of Free Commutative Words

This module establishes the universal property of `AddIdempSemiring.CommWord α` as the free
commutative semigroup on an alphabet `α`, unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Abelianization**: `commWordOfFreeSemigroup` maps `FreeSemigroup α` surjectively onto
   `AddIdempSemiring.CommWord α`, identifying words whose letter lists are permutations
   (`commWordOfFreeSemigroup_eq_iff`).
2. **Functorial relabeling and positive powers**: `commWordMap` lifts alphabet maps `f : α → β`
   to semigroup homomorphisms, and `commWordPpow` provides a `PNatPowAssoc` structure on
   `AddIdempSemiring.CommWord α`.
3. **Universal semigroup lifting**: `commWordLift` extends any map `f : α → M` into an arbitrary
   commutative semigroup `M` uniquely to a semigroup homomorphism
   `AddIdempSemiring.CommWord α →ₙ* M` via `WithOne M`, commuting with abelianization, relabeling,
   post-composition, singleton embeddings into `PowerSemigroup M`, and positive powers.

## Main definitions

* `PaperLib.Algebra.Semiring.commWordOfFreeSemigroup`: canonical abelianization homomorphism
  `FreeSemigroup α →ₙ* AddIdempSemiring.CommWord α`.
* `PaperLib.Algebra.Semiring.commWordMap`: functorial pushforward of commutative words along
  `f : α → β`.
* `PaperLib.Algebra.Semiring.commWordPpow`: positive integer power on `AddIdempSemiring.CommWord α`.
* `PaperLib.Algebra.Semiring.commWordLift`: universal semigroup lift
  `AddIdempSemiring.CommWord α →ₙ* M` into any commutative semigroup `M`.

## Main results

* `PaperLib.Algebra.Semiring.commWordOfFreeSemigroup_def`,
  `PaperLib.Algebra.Semiring.commWordOfFreeSemigroup_of`,
  `PaperLib.Algebra.Semiring.commWordOfFreeSemigroup_toMultiset`,
  `PaperLib.Algebra.Semiring.commWordOfFreeSemigroup_surjective`,
  `PaperLib.Algebra.Semiring.commWordOfFreeSemigroup_eq_iff`.
* `PaperLib.Algebra.Semiring.commWordMap_def`,
  `PaperLib.Algebra.Semiring.commWordMap_toMultiset`,
  `PaperLib.Algebra.Semiring.commWordMap_of`,
  `PaperLib.Algebra.Semiring.commWordMap_id`,
  `PaperLib.Algebra.Semiring.commWordMap_comp`,
  `PaperLib.Algebra.Semiring.commWordMap_comp_commWordOfFreeSemigroup`.
* `PaperLib.Algebra.Semiring.toMultiset_commWordPpow`,
  `PaperLib.Algebra.Semiring.commWordPpow_one`,
  `PaperLib.Algebra.Semiring.commWordPpow_add`.
* `PaperLib.Algebra.Semiring.coe_commWordLift`,
  `PaperLib.Algebra.Semiring.commWordLift_of`,
  `PaperLib.Algebra.Semiring.commWordLift_unique`,
  `PaperLib.Algebra.Semiring.commWordLift_comp_commWordOfFreeSemigroup`,
  `PaperLib.Algebra.Semiring.commWordLift_commWordOfFreeSemigroup`,
  `PaperLib.Algebra.Semiring.commWordLift_comp_commWordMap`,
  `PaperLib.Algebra.Semiring.commWordLift_of_eq_id`,
  `PaperLib.Algebra.Semiring.commWordLift_hom_comp`,
  `PaperLib.Algebra.Semiring.commWordLift_singleton_powerSemigroup`,
  `PaperLib.Algebra.Semiring.commWordLift_ppow`,
  `PaperLib.Algebra.Semiring.commWordLift_ppow_of`.

## References

* J. M. Howie, *Fundamentals of Semigroup Theory* (1995), London Mathematical Society Monographs,
  New Series 12, Chs. 1–2, ISBN 0-19-851194-9.
* J. S. Golan, *Semirings and their Applications* (1999), Kluwer Academic Publishers, Chs. 1 and 6,
  doi:10.1007/978-94-015-9333-5, ISBN 978-0-7923-5786-5.

## Tags

commutative word, free commutative semigroup, abelianization, universal property, power semigroup
-/

public section

namespace PaperLib.Algebra.Semiring

section CommWordUniversal

/-- Canonical abelianization semigroup homomorphism from `FreeSemigroup α` onto
`AddIdempSemiring.CommWord α`. -/
def commWordOfFreeSemigroup {α : Type*} :
    FreeSemigroup α →ₙ* AddIdempSemiring.CommWord α :=
  FreeSemigroup.lift AddIdempSemiring.CommWord.of

/-- Definitional formula for `commWordOfFreeSemigroup`. -/
theorem commWordOfFreeSemigroup_def {α : Type*} :
    commWordOfFreeSemigroup (α := α) = FreeSemigroup.lift AddIdempSemiring.CommWord.of := by
  unfold commWordOfFreeSemigroup; rfl

/-- `commWordOfFreeSemigroup` maps a generator `FreeSemigroup.of a` to `CommWord.of a`. -/
@[simp, grind =]
theorem commWordOfFreeSemigroup_of {α : Type*} (a : α) :
    commWordOfFreeSemigroup (FreeSemigroup.of a) = AddIdempSemiring.CommWord.of a := by
  rw [commWordOfFreeSemigroup_def]
  exact FreeSemigroup.lift_of AddIdempSemiring.CommWord.of a

/-- The underlying multiset of `commWordOfFreeSemigroup w` is `Multiset.ofList w.toList`. -/
@[simp]
theorem commWordOfFreeSemigroup_toMultiset {α : Type*} (w : FreeSemigroup α) :
    (commWordOfFreeSemigroup w).toMultiset = Multiset.ofList w.toList := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => rw [commWordOfFreeSemigroup_of, AddIdempSemiring.CommWord.toMultiset_of]; rfl
  | ih2 a w _ ih =>
    rw [map_mul, commWordOfFreeSemigroup_of, AddIdempSemiring.CommWord.toMultiset_mul,
      AddIdempSemiring.CommWord.toMultiset_of, ih, FreeSemigroup.toList_mul,
      FreeSemigroup.toList_of]
    simp [Multiset.cons_coe]

/-- The abelianization `commWordOfFreeSemigroup` is surjective onto `CommWord α`. -/
theorem commWordOfFreeSemigroup_surjective {α : Type*} :
    Function.Surjective (commWordOfFreeSemigroup (α := α)) := by
  intro u
  obtain ⟨l, hl⟩ := Quotient.exists_rep u.toMultiset
  cases l with
  | nil => exact (u.toMultiset_ne_zero hl.symm).elim
  | cons a t =>
    refine ⟨FreeSemigroup.mk a t, AddIdempSemiring.CommWord.toMultiset_injective ?_⟩
    rw [commWordOfFreeSemigroup_toMultiset]
    exact hl

/-- Two free-semigroup words have equal images in `CommWord α` if and only if their letter lists
are permutations of each other. -/
theorem commWordOfFreeSemigroup_eq_iff {α : Type*} {u v : FreeSemigroup α} :
    commWordOfFreeSemigroup u = commWordOfFreeSemigroup v ↔ u.toList.Perm v.toList := by
  rw [← AddIdempSemiring.CommWord.toMultiset_inj, commWordOfFreeSemigroup_toMultiset,
    commWordOfFreeSemigroup_toMultiset, Multiset.coe_eq_coe]

/-- Functorial pushforward of commutative words along a map of alphabets `f : α → β`. -/
def commWordMap {α β : Type*} (f : α → β) :
    AddIdempSemiring.CommWord α →ₙ* AddIdempSemiring.CommWord β where
  toFun u := ⟨u.toMultiset.map f, by simp [u.toMultiset_ne_zero]⟩
  map_mul' u v := AddIdempSemiring.CommWord.toMultiset_injective (by
    change (u.toMultiset + v.toMultiset).map f = u.toMultiset.map f + v.toMultiset.map f
    exact Multiset.map_add f u.toMultiset v.toMultiset)

/-- Definitional formula for the underlying function of `commWordMap`. -/
theorem commWordMap_def {α β : Type*} (f : α → β) :
    ⇑(commWordMap f) = fun u : AddIdempSemiring.CommWord α ↦
      (⟨u.toMultiset.map f, by simp [u.toMultiset_ne_zero]⟩ : AddIdempSemiring.CommWord β) := by
  unfold commWordMap; rfl

/-- Underlying multiset of `commWordMap f u`. -/
@[simp, grind =]
theorem commWordMap_toMultiset {α β : Type*} (f : α → β) (u : AddIdempSemiring.CommWord α) :
    (commWordMap f u).toMultiset = u.toMultiset.map f := by
  unfold commWordMap; rfl

/-- Action of `commWordMap f` on a single-letter commutative word. -/
@[simp, grind =]
theorem commWordMap_of {α β : Type*} (f : α → β) (a : α) :
    commWordMap f (AddIdempSemiring.CommWord.of a) = AddIdempSemiring.CommWord.of (f a) :=
  AddIdempSemiring.CommWord.toMultiset_injective (by simp)

/-- `commWordMap id` is the identity homomorphism on `CommWord α`. -/
@[simp]
theorem commWordMap_id {α : Type*} :
    commWordMap (id : α → α) = MulHom.id (AddIdempSemiring.CommWord α) := by
  ext u
  rw [commWordMap_toMultiset, MulHom.id_apply, Multiset.map_id]

/-- Functoriality of `commWordMap` with respect to function composition. -/
theorem commWordMap_comp {α β γ : Type*} (g : β → γ) (f : α → β) :
    commWordMap (g ∘ f) = (commWordMap g).comp (commWordMap f) := by
  ext u
  rw [commWordMap_toMultiset, MulHom.comp_apply, commWordMap_toMultiset, commWordMap_toMultiset,
    Multiset.map_map]

/-- `commWordMap` commutes with abelianization `commWordOfFreeSemigroup`. -/
theorem commWordMap_comp_commWordOfFreeSemigroup {α β : Type*} (f : α → β) :
    (commWordMap f).comp commWordOfFreeSemigroup =
      commWordOfFreeSemigroup.comp (FreeSemigroup.map f) := by
  ext a; simp

/-- Positive integer power of a commutative word, defined by scalar multiplication on multisets. -/
def commWordPpow {α : Type*} (u : AddIdempSemiring.CommWord α) (n : ℕ+) :
    AddIdempSemiring.CommWord α :=
  ⟨(n : ℕ) • u.toMultiset, by
    intro h
    have hcard : Multiset.card ((n : ℕ) • u.toMultiset) = 0 := by rw [h]; rfl
    rw [Multiset.card_nsmul] at hcard
    have hpos : 0 < (n : ℕ) * Multiset.card u.toMultiset :=
      Nat.mul_pos n.pos u.card_toMultiset_pos
    omega⟩

/-- Underlying multiset of `commWordPpow u n`. -/
@[simp, grind =]
theorem toMultiset_commWordPpow {α : Type*} (u : AddIdempSemiring.CommWord α) (n : ℕ+) :
    (commWordPpow u n).toMultiset = (n : ℕ) • u.toMultiset := by
  unfold commWordPpow; rfl

/-- First positive power of a commutative word is the word itself. -/
@[simp]
theorem commWordPpow_one {α : Type*} (u : AddIdempSemiring.CommWord α) :
    commWordPpow u 1 = u :=
  AddIdempSemiring.CommWord.toMultiset_injective (by simp)

/-- Additive exponent law for `commWordPpow`. -/
theorem commWordPpow_add {α : Type*} (u : AddIdempSemiring.CommWord α) (m n : ℕ+) :
    commWordPpow u (m + n) = commWordPpow u m * commWordPpow u n :=
  AddIdempSemiring.CommWord.toMultiset_injective (by simp [PNat.add_coe, add_nsmul])

/-- Scoped `Pow (AddIdempSemiring.CommWord α) ℕ+` instance given by `commWordPpow`. -/
scoped instance instPowPNatCommWord {α : Type*} : Pow (AddIdempSemiring.CommWord α) ℕ+ :=
  ⟨commWordPpow⟩

/-- Scoped `PNatPowAssoc` instance on `AddIdempSemiring.CommWord α`. -/
scoped instance instPNatPowAssocCommWord {α : Type*} :
    PNatPowAssoc (AddIdempSemiring.CommWord α) where
  ppow_add k n u := commWordPpow_add u k n
  ppow_one u := commWordPpow_one u

private theorem prod_map_withOne_coe_ne_one {α M : Type*} [CommSemigroup M] (f : α → M) :
    ∀ {s : Multiset α}, s ≠ 0 → (s.map (fun a ↦ (f a : WithOne M))).prod ≠ 1 := by
  intro s hs
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a t _ =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    cases h : (t.map (fun b ↦ (f b : WithOne M))).prod with
    | one => rw [mul_one]; exact WithOne.coe_ne_one
    | coe m => rw [← WithOne.coe_mul]; exact WithOne.coe_ne_one

/-- Universal semigroup homomorphism lifting `f : α → M` from `AddIdempSemiring.CommWord α` to
any commutative semigroup `M`, constructed via the multiset product in `WithOne M`. -/
def commWordLift {α M : Type*} [CommSemigroup M] (f : α → M) :
    AddIdempSemiring.CommWord α →ₙ* M where
  toFun u := WithOne.unone (prod_map_withOne_coe_ne_one f u.ne_zero)
  map_mul' u v := by
    apply WithOne.coe_injective
    rw [WithOne.coe_mul, WithOne.coe_unone, WithOne.coe_unone, WithOne.coe_unone]
    change ((u.toMultiset + v.toMultiset).map (fun a ↦ (f a : WithOne M))).prod =
      (u.toMultiset.map (fun a ↦ (f a : WithOne M))).prod *
        (v.toMultiset.map (fun a ↦ (f a : WithOne M))).prod
    rw [Multiset.map_add, Multiset.prod_add]

/-- Definitional characterization of `commWordLift` inside `WithOne M`. -/
theorem coe_commWordLift {α M : Type*} [CommSemigroup M] (f : α → M)
    (u : AddIdempSemiring.CommWord α) :
    (commWordLift f u : WithOne M) = (u.toMultiset.map (fun a ↦ (f a : WithOne M))).prod := by
  unfold commWordLift; exact WithOne.coe_unone _

/-- `commWordLift f` sends each single-letter word `CommWord.of a` to `f a`. -/
@[simp, grind =]
theorem commWordLift_of {α M : Type*} [CommSemigroup M] (f : α → M) (a : α) :
    commWordLift f (AddIdempSemiring.CommWord.of a) = f a := by
  apply WithOne.coe_injective
  rw [coe_commWordLift, AddIdempSemiring.CommWord.toMultiset_of]; simp

/-- Uniqueness of the universal lift `commWordLift f` on `CommWord α`. -/
theorem commWordLift_unique {α M : Type*} [CommSemigroup M] (f : α → M)
    {g : AddIdempSemiring.CommWord α →ₙ* M}
    (hg : ∀ a : α, g (AddIdempSemiring.CommWord.of a) = f a) :
    g = commWordLift f := by
  ext u
  obtain ⟨w, rfl⟩ := commWordOfFreeSemigroup_surjective u
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => rw [commWordOfFreeSemigroup_of, hg, commWordLift_of]
  | ih2 a w _ ih =>
    rw [map_mul, map_mul, map_mul, commWordOfFreeSemigroup_of, hg, commWordLift_of, ih]

/-- Composing `commWordLift f` with abelianization recovers `FreeSemigroup.lift f`. -/
theorem commWordLift_comp_commWordOfFreeSemigroup {α M : Type*} [CommSemigroup M] (f : α → M) :
    (commWordLift f).comp commWordOfFreeSemigroup = FreeSemigroup.lift f := by
  ext a; simp

/-- Applied form of `commWordLift_comp_commWordOfFreeSemigroup`. -/
@[simp]
theorem commWordLift_commWordOfFreeSemigroup {α M : Type*} [CommSemigroup M] (f : α → M)
    (w : FreeSemigroup α) :
    commWordLift f (commWordOfFreeSemigroup w) = FreeSemigroup.lift f w :=
  DFunLike.congr_fun (commWordLift_comp_commWordOfFreeSemigroup f) w

/-- Composing `commWordLift f` with `commWordMap g` equals `commWordLift (f ∘ g)`. -/
theorem commWordLift_comp_commWordMap {α β M : Type*} [CommSemigroup M] (f : β → M) (g : α → β) :
    (commWordLift f).comp (commWordMap g) = commWordLift (f ∘ g) :=
  commWordLift_unique (f ∘ g) fun a ↦ by simp

/-- Lifting `CommWord.of` yields the identity homomorphism on `CommWord α`. -/
@[simp]
theorem commWordLift_of_eq_id {α : Type*} :
    commWordLift (AddIdempSemiring.CommWord.of (α := α)) =
      MulHom.id (AddIdempSemiring.CommWord α) :=
  (commWordLift_unique AddIdempSemiring.CommWord.of fun _ ↦ rfl).symm

/-- Post-composing `commWordLift f` with a semigroup homomorphism `φ : M →ₙ* N`. -/
theorem commWordLift_hom_comp {α M N : Type*} [CommSemigroup M] [CommSemigroup N]
    (φ : M →ₙ* N) (f : α → M) :
    φ.comp (commWordLift f) = commWordLift (φ ∘ f) :=
  commWordLift_unique (φ ∘ f) fun a ↦ by simp

/-- Lifting singletons into `PowerSemigroup M` yields the singleton of the lifted element. -/
theorem commWordLift_singleton_powerSemigroup {α M : Type*} [CommSemigroup M] (f : α → M)
    (u : AddIdempSemiring.CommWord α) :
    commWordLift (fun a ↦ PowerSemigroup.singleton (f a)) u =
      PowerSemigroup.singleton (commWordLift f u) := by
  let sHom : M →ₙ* PowerSemigroup M :=
    { toFun := PowerSemigroup.singleton
      map_mul' := fun a b ↦ (PowerSemigroup.singleton_mul_singleton a b).symm }
  exact (DFunLike.congr_fun (commWordLift_hom_comp sHom f) u).symm

/-- `commWordLift` preserves positive powers into any `PNatPowAssoc` commutative semigroup. -/
theorem commWordLift_ppow {α M : Type*} [CommSemigroup M] [Pow M ℕ+] [PNatPowAssoc M]
    (f : α → M) (u : AddIdempSemiring.CommWord α) (n : ℕ+) :
    commWordLift f (u ^ n) = (commWordLift f u) ^ n := by
  induction n using PNat.recOn with
  | one => rw [ppow_one, ppow_one]
  | succ n ih => rw [ppow_add, map_mul, ih, ppow_one, ppow_add, ppow_one]

/-- `commWordLift` sends the `n`-th positive power of a letter `CommWord.of a` to `(f a) ^ n`. -/
theorem commWordLift_ppow_of {α M : Type*} [CommSemigroup M] [Pow M ℕ+] [PNatPowAssoc M]
    (f : α → M) (a : α) (n : ℕ+) :
    commWordLift f (AddIdempSemiring.CommWord.of a ^ n) = (f a) ^ n := by
  rw [commWordLift_ppow, commWordLift_of]

end CommWordUniversal

end PaperLib.Algebra.Semiring
