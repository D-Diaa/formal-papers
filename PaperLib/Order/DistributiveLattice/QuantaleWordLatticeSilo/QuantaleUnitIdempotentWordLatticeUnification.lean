/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Quantale.Nucleus
public import PaperLib.Algebra.Semiring.CommWordFlat

import PaperLib.Algebra.Order.InvolutiveQuantale

/-!
# Unital and Upward Power-Set Quantales over Commutative Words

This module unifies quantale unit uniqueness and surjective preservation, finite and arbitrary join
distributivity, full power-set quantales over `AddIdempSemiring.CommWord α` and
`WithOne (AddIdempSemiring.CommWord α)`, upward-closed subword quantales
(`UpwardCommWordQuantale`, `UnitalUpwardCommWordQuantale`), nucleus homomorphisms, idempotence
classification (`U * U = U ↔ U = ⊥ ∨ U = ⊤`), and the two-element Joyal–Tierney subquantale
`{⊥, ⊤}`, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Order.DistributiveLattice.UpwardCommWordQuantale`: upward-closed subsets of nonempty
  commutative words under `CommWord.IsSubword`, forming a non-unital completely distributive
  commutative quantale (and frame).
* `PaperLib.Order.DistributiveLattice.upwardClosureNucleus`,
  `PaperLib.Order.DistributiveLattice.upwardClosure`: the upward-closure quantale nucleus and
  surjective quantale homomorphism onto `UpwardCommWordQuantale α`.
* `PaperLib.Order.DistributiveLattice.WithOneSubword`: multiset-inclusion subword order on
  `WithOne (CommWord α)`.
* `PaperLib.Order.DistributiveLattice.UnitalUpwardCommWordQuantale`: unital upward-closed subsets
  of `WithOne (CommWord α)` with unit `1 = ⊤`, forming a unital completely distributive commutative
  quantale (and frame).
* `PaperLib.Order.DistributiveLattice.unitalUpwardClosureNucleus`,
  `PaperLib.Order.DistributiveLattice.unitalUpwardClosure`: the unital upward-closure nucleus and
  surjective quantale homomorphism onto `UnitalUpwardCommWordQuantale α`.
* `PaperLib.Order.DistributiveLattice.unitalUpwardIdempotentSubquantale`,
  `PaperLib.Order.DistributiveLattice.unitalUpwardIdempotentSubquantaleFrame`: the two-element
  idempotent subquantale `{⊥, ⊤}` equipped with its Joyal–Tierney frame structure.

## Main results

* `PaperLib.Order.DistributiveLattice.quantale_leftRightUnit_unique_eq`,
  `PaperLib.Order.DistributiveLattice.quantale_hom_map_isTwoSidedUnit_of_surjective`: uniqueness
  and surjective preservation of quantale units.
* `PaperLib.Order.DistributiveLattice.not_exists_isLeftUnit_set_commWord`,
  `PaperLib.Order.DistributiveLattice.not_exists_isLeftUnit_upwardCommWordQuantale`: non-unitality
  of `Set (CommWord α)` and `UpwardCommWordQuantale α` over nonempty alphabets.
* `PaperLib.Order.DistributiveLattice.unitalUpwardCommWordQuantale_isIdempotent_iff`:
  classification of idempotents in `UnitalUpwardCommWordQuantale α` as `{⊥, ⊤}`.
* `PaperLib.Order.DistributiveLattice.unitalUpwardIdempotentSubquantale_isSimple`: simplicity of
  the two-element idempotent subquantale `{⊥, ⊤}`.

## References

* K. I. Rosenthal, *Quantales and their Applications*, Pitman Research Notes in Mathematics
  Series, Longman Scientific & Technical, 1990, ISBN 0-582-06423-6, MR1088258.
* J. Picado and A. Pultr, *Frames and Locales: Topology without points*, Birkhäuser, 2012,
  doi:10.1007/978-3-0348-0154-6.
* A. Joyal and M. Tierney, *An extension of the Galois theory of Grothendieck*, Memoirs of the
  American Mathematical Society, 1984, doi:10.1090/memo/0309.
-/

public section

universe u

namespace PaperLib.Order.DistributiveLattice

open AddIdempSemiring
open scoped Pointwise

/-! ### Quantale unit uniqueness and surjective preservation -/

section UnitLaws

/-- Any left unit and any right unit in a multiplicative structure coincide. -/
theorem quantale_leftRightUnit_unique_eq {Q : Type*} [Mul Q] {e₁ e₂ : Q}
    (h₁ : Quantale.IsLeftUnit e₁) (h₂ : Quantale.IsRightUnit e₂) : e₁ = e₂ :=
  h₁.eq_of_isRightUnit h₂

/-- Two-sided units in a multiplicative structure are unique when they exist. -/
theorem quantale_isTwoSidedUnit_unique_eq {Q : Type*} [Mul Q] {e₁ e₂ : Q}
    (h₁ : Quantale.IsTwoSidedUnit e₁) (h₂ : Quantale.IsTwoSidedUnit e₂) : e₁ = e₂ :=
  h₁.eq_of_isTwoSidedUnit h₂

/-- Any surjective multiplicative map sends a left unit to a left unit. -/
theorem quantale_isLeftUnit_map_of_surjective {Q R : Type*} [Mul Q] [Mul R]
    {f : Q → R} (hf : Function.Surjective f) (hmul : ∀ a b : Q, f (a * b) = f a * f b)
    {e : Q} (he : Quantale.IsLeftUnit e) : Quantale.IsLeftUnit (f e) := fun r ↦ by
  obtain ⟨q, rfl⟩ := hf r; rw [← hmul e q, he q]

/-- Any surjective multiplicative map sends a right unit to a right unit. -/
theorem quantale_isRightUnit_map_of_surjective {Q R : Type*} [Mul Q] [Mul R]
    {f : Q → R} (hf : Function.Surjective f) (hmul : ∀ a b : Q, f (a * b) = f a * f b)
    {e : Q} (he : Quantale.IsRightUnit e) : Quantale.IsRightUnit (f e) := fun r ↦ by
  obtain ⟨q, rfl⟩ := hf r; rw [← hmul q e, he q]

/-- Any surjective multiplicative map sends a two-sided unit to a two-sided unit. -/
theorem quantale_isTwoSidedUnit_map_of_surjective {Q R : Type*} [Mul Q] [Mul R]
    {f : Q → R} (hf : Function.Surjective f) (hmul : ∀ a b : Q, f (a * b) = f a * f b)
    {e : Q} (he : Quantale.IsTwoSidedUnit e) : Quantale.IsTwoSidedUnit (f e) :=
  ⟨quantale_isLeftUnit_map_of_surjective hf hmul he.1,
    quantale_isRightUnit_map_of_surjective hf hmul he.2⟩

/-- Any surjective `Quantale.Hom` preserves left units. -/
theorem quantale_hom_map_isLeftUnit_of_surjective {Q R : Type*}
    [SupSet Q] [Mul Q] [SupSet R] [Mul R] (f : Quantale.Hom Q R) (hf : Function.Surjective f)
    {e : Q} (he : Quantale.IsLeftUnit e) : Quantale.IsLeftUnit (f e) :=
  quantale_isLeftUnit_map_of_surjective hf (map_mul f) he

/-- Any surjective `Quantale.Hom` preserves right units. -/
theorem quantale_hom_map_isRightUnit_of_surjective {Q R : Type*}
    [SupSet Q] [Mul Q] [SupSet R] [Mul R] (f : Quantale.Hom Q R) (hf : Function.Surjective f)
    {e : Q} (he : Quantale.IsRightUnit e) : Quantale.IsRightUnit (f e) :=
  quantale_isRightUnit_map_of_surjective hf (map_mul f) he

/-- Any surjective `Quantale.Hom` preserves two-sided units. -/
theorem quantale_hom_map_isTwoSidedUnit_of_surjective {Q R : Type*}
    [SupSet Q] [Mul Q] [SupSet R] [Mul R] (f : Quantale.Hom Q R) (hf : Function.Surjective f)
    {e : Q} (he : Quantale.IsTwoSidedUnit e) : Quantale.IsTwoSidedUnit (f e) :=
  quantale_isTwoSidedUnit_map_of_surjective hf (map_mul f) he

/-- In any `MulOneClass`, `Quantale.IsLeftUnit e` holds iff `e = 1`. -/
theorem quantale_isLeftUnit_iff_eq_one {Q : Type*} [MulOneClass Q] {e : Q} :
    Quantale.IsLeftUnit e ↔ e = 1 :=
  ⟨Quantale.IsLeftUnit.eq_one, fun h ↦ h ▸ Quantale.isLeftUnit_one⟩

/-- In any `MulOneClass`, `Quantale.IsRightUnit e` holds iff `e = 1`. -/
theorem quantale_isRightUnit_iff_eq_one {Q : Type*} [MulOneClass Q] {e : Q} :
    Quantale.IsRightUnit e ↔ e = 1 :=
  ⟨Quantale.IsRightUnit.eq_one, fun h ↦ h ▸ Quantale.isRightUnit_one⟩

/-- In any `MulOneClass`, `Quantale.IsTwoSidedUnit e` holds iff `e = 1`. -/
theorem quantale_isTwoSidedUnit_iff_eq_one {Q : Type*} [MulOneClass Q] {e : Q} :
    Quantale.IsTwoSidedUnit e ↔ e = 1 :=
  ⟨fun h ↦ h.1.eq_one, fun h ↦ h ▸ Quantale.isTwoSidedUnit_one⟩

end UnitLaws

/-! ### Join distributivity and full power-set quantales -/

section FullPowersetQuantales

/-- In any quantale, left multiplication distributes over finite suprema `Finset.sup`. -/
theorem quantale_mul_finsetSup {Q ι : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (s : Finset ι) (a : Q) (f : ι → Q) : a * s.sup f = s.sup (fun i ↦ a * f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sup_empty, Finset.sup_empty, Quantale.mul_bot]
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, Quantale.mul_sup_distrib, ih]

/-- In any quantale, right multiplication distributes over finite suprema `Finset.sup`. -/
theorem quantale_finsetSup_mul {Q ι : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (s : Finset ι) (f : ι → Q) (a : Q) : s.sup f * a = s.sup (fun i ↦ f i * a) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sup_empty, Finset.sup_empty, Quantale.bot_mul]
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, Quantale.sup_mul_distrib, ih]

/-- In any quantale, finite suprema distribute bilinearly across multiplication. -/
theorem quantale_finsetSup_mul_finsetSup {Q ι κ : Type*}
    [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (s : Finset ι) (t : Finset κ) (f : ι → Q) (g : κ → Q) :
    s.sup f * t.sup g = s.sup (fun i ↦ t.sup (fun j ↦ f i * g j)) := by
  rw [quantale_finsetSup_mul]
  exact Finset.sup_congr rfl fun i _ ↦ quantale_mul_finsetSup t (f i) g

/-- Full power-set quantale structure on `Set (CommWord α)`. -/
theorem commWord_set_isQuantale {α : Type*} : IsQuantale (Set (CommWord α)) := inferInstance

/-- Frame structure on `Set (CommWord α)`. -/
@[instance_reducible]
noncomputable def commWordSetFrame (α : Type*) : Order.Frame (Set (CommWord α)) := inferInstance

/-- Left multiplication in `Set (CommWord α)` distributes over `Finset.sup`. -/
theorem commWord_finsetSup_distributive_simp {α ι : Type*} (s : Finset ι)
    (A : Set (CommWord α)) (f : ι → Set (CommWord α)) :
    A * s.sup f = s.sup (fun i ↦ A * f i) :=
  quantale_mul_finsetSup s A f

/-- Right multiplication in `Set (CommWord α)` distributes over `Finset.sup`. -/
theorem commWord_finsetSup_mul_distributive_simp {α ι : Type*} (s : Finset ι)
    (f : ι → Set (CommWord α)) (A : Set (CommWord α)) :
    s.sup f * A = s.sup (fun i ↦ f i * A) :=
  quantale_finsetSup_mul s f A

/-- Bilinear `Finset.sup` distributivity in `Set (CommWord α)`. -/
theorem commWord_finsetSup_mul_finsetSup {α ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → Set (CommWord α)) (g : κ → Set (CommWord α)) :
    s.sup f * t.sup g = s.sup (fun i ↦ t.sup (fun j ↦ f i * g j)) :=
  quantale_finsetSup_mul_finsetSup s t f g

/-- `simpNF`-normal form of left multiplication distributing over finite unions in `Set`. -/
@[simp]
theorem commWord_mul_biUnion_simp {α ι : Type*} (s : Finset ι)
    (A : Set (CommWord α)) (f : ι → Set (CommWord α)) :
    A * (⋃ i ∈ s, f i) = ⋃ i ∈ s, A * f i :=
  Set.mul_iUnion₂ A fun i _ ↦ f i

/-- `simpNF`-normal form of right multiplication distributing over finite unions in `Set`. -/
@[simp]
theorem commWord_biUnion_mul_simp {α ι : Type*} (s : Finset ι)
    (f : ι → Set (CommWord α)) (A : Set (CommWord α)) :
    (⋃ i ∈ s, f i) * A = ⋃ i ∈ s, f i * A :=
  Set.iUnion₂_mul (fun i _ ↦ f i) A

/-- Right multiplication in `Set (CommWord α)` distributes over arbitrary suprema `sSup`. -/
theorem commWord_sSup_mul_distributive {α : Type*}
    (T : Set (Set (CommWord α))) (A : Set (CommWord α)) : sSup T * A = ⨆ B ∈ T, B * A :=
  sSup_mul_distrib

/-- Left multiplication in `Set (CommWord α)` distributes over arbitrary suprema `sSup`. -/
theorem commWord_mul_sSup_distributive {α : Type*}
    (A : Set (CommWord α)) (T : Set (Set (CommWord α))) : A * sSup T = ⨆ B ∈ T, A * B :=
  mul_sSup_distrib

/-- Right multiplication in `Set (CommWord α)` distributes over binary joins `⊔`. -/
theorem commWord_sup_mul_distributive {α : Type*} (A B C : Set (CommWord α)) :
    (A ⊔ B) * C = (A * C) ⊔ (B * C) := Quantale.sup_mul_distrib

/-- Left multiplication in `Set (CommWord α)` distributes over binary joins `⊔`. -/
theorem commWord_mul_sup_distributive {α : Type*} (A B C : Set (CommWord α)) :
    A * (B ⊔ C) = (A * B) ⊔ (A * C) := Quantale.mul_sup_distrib

/-- When `α` is nonempty, `Set (CommWord α)` has no left unit. -/
theorem not_exists_isLeftUnit_set_commWord {α : Type*} [Nonempty α] :
    ¬ ∃ E : Set (CommWord α), Quantale.IsLeftUnit E := by
  rintro ⟨E, hE⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  let w : CommWord α := CommWord.of a
  have hw : w ∈ E * ({w} : Set (CommWord α)) := by rw [hE {w}]; exact Set.mem_singleton w
  obtain ⟨e, _, v, hv, hev⟩ := Set.mem_mul.mp hw
  rw [Set.mem_singleton_iff.mp hv] at hev
  have hcard : Multiset.card e.toMultiset + Multiset.card w.toMultiset =
      Multiset.card w.toMultiset := by
    rw [← Multiset.card_add, ← CommWord.toMultiset_mul, hev]
  have hpos : 0 < Multiset.card e.toMultiset := e.card_toMultiset_pos
  omega

/-- When `α` is nonempty, `Set (CommWord α)` has no right unit. -/
theorem not_exists_isRightUnit_set_commWord {α : Type*} [Nonempty α] :
    ¬ ∃ E : Set (CommWord α), Quantale.IsRightUnit E := by
  rintro ⟨E, hE⟩
  exact not_exists_isLeftUnit_set_commWord ⟨E, fun A ↦ (mul_comm E A).trans (hE A)⟩

/-- When `α` is nonempty, `Set (CommWord α)` has no two-sided unit. -/
theorem not_exists_isTwoSidedUnit_set_commWord {α : Type*} [Nonempty α] :
    ¬ ∃ E : Set (CommWord α), Quantale.IsTwoSidedUnit E :=
  fun ⟨E, hE⟩ ↦ not_exists_isLeftUnit_set_commWord ⟨E, hE.1⟩

/-- Unital full power-set quantale structure on `Set (WithOne (CommWord α))`. -/
theorem commWord_withOne_isQuantale {α : Type*} :
    IsQuantale (Set (WithOne (CommWord α))) := inferInstance

/-- Frame structure on `Set (WithOne (CommWord α))`. -/
@[instance_reducible]
noncomputable def commWordWithOneFrame (α : Type*) :
    Order.Frame (Set (WithOne (CommWord α))) := inferInstance

/-- The unit `1 = {1}` is a left unit in `Set (WithOne (CommWord α))`. -/
theorem commWord_withOne_isLeftUnit_one {α : Type*} :
    Quantale.IsLeftUnit (1 : Set (WithOne (CommWord α))) := Quantale.isLeftUnit_one

/-- The unit `1 = {1}` is a right unit in `Set (WithOne (CommWord α))`. -/
theorem commWord_withOne_isRightUnit_one {α : Type*} :
    Quantale.IsRightUnit (1 : Set (WithOne (CommWord α))) := Quantale.isRightUnit_one

/-- The unit `1 = {1}` is a two-sided unit in `Set (WithOne (CommWord α))`. -/
theorem commWord_withOne_isTwoSidedUnit_one {α : Type*} :
    Quantale.IsTwoSidedUnit (1 : Set (WithOne (CommWord α))) := Quantale.isTwoSidedUnit_one

/-- An element `E : Set (WithOne (CommWord α))` is a left unit iff `E = 1`. -/
theorem commWord_withOne_isLeftUnit_iff {α : Type*} {E : Set (WithOne (CommWord α))} :
    Quantale.IsLeftUnit E ↔ E = 1 := quantale_isLeftUnit_iff_eq_one

/-- An element `E : Set (WithOne (CommWord α))` is a right unit iff `E = 1`. -/
theorem commWord_withOne_isRightUnit_iff {α : Type*} {E : Set (WithOne (CommWord α))} :
    Quantale.IsRightUnit E ↔ E = 1 := quantale_isRightUnit_iff_eq_one

/-- An element `E : Set (WithOne (CommWord α))` is a two-sided unit iff `E = 1`. -/
theorem commWord_withOne_isTwoSidedUnit_iff {α : Type*} {E : Set (WithOne (CommWord α))} :
    Quantale.IsTwoSidedUnit E ↔ E = 1 := quantale_isTwoSidedUnit_iff_eq_one

/-- Left multiplication in `Set (WithOne (CommWord α))` distributes over `Finset.sup`. -/
theorem commWord_withOne_finsetSup_distributive {α ι : Type*} (s : Finset ι)
    (A : Set (WithOne (CommWord α))) (f : ι → Set (WithOne (CommWord α))) :
    A * s.sup f = s.sup (fun i ↦ A * f i) := quantale_mul_finsetSup s A f

/-- Right multiplication in `Set (WithOne (CommWord α))` distributes over `Finset.sup`. -/
theorem commWord_withOne_finsetSup_mul_distributive {α ι : Type*} (s : Finset ι)
    (f : ι → Set (WithOne (CommWord α))) (A : Set (WithOne (CommWord α))) :
    s.sup f * A = s.sup (fun i ↦ f i * A) := quantale_finsetSup_mul s f A

/-- Right multiplication in `Set (WithOne (CommWord α))` distributes over `sSup`. -/
theorem commWord_withOne_sSup_mul_distributive {α : Type*}
    (T : Set (Set (WithOne (CommWord α)))) (A : Set (WithOne (CommWord α))) :
    sSup T * A = ⨆ B ∈ T, B * A := sSup_mul_distrib

/-- Left multiplication in `Set (WithOne (CommWord α))` distributes over `sSup`. -/
theorem commWord_withOne_mul_sSup_distributive {α : Type*}
    (A : Set (WithOne (CommWord α))) (T : Set (Set (WithOne (CommWord α)))) :
    A * sSup T = ⨆ B ∈ T, A * B := mul_sSup_distrib

end FullPowersetQuantales

/-! ### Non-unital upward power-set quantale `UpwardCommWordQuantale α` -/

/-- Upward-closed sets of nonempty commutative words over `α` under `CommWord.IsSubword`,
defined as a `Subtype` of `Set (CommWord α)`. -/
@[expose]
def UpwardCommWordQuantale (α : Type u) : Type u :=
  {U : Set (CommWord α) // ∀ ⦃u w : CommWord α⦄, u ∈ U → u.IsSubword w → w ∈ U}

/-- Definitional formula for `UpwardCommWordQuantale`. -/
theorem upwardCommWordQuantale_def (α : Type u) :
    UpwardCommWordQuantale α =
      {U : Set (CommWord α) // ∀ ⦃u w : CommWord α⦄, u ∈ U → u.IsSubword w → w ∈ U} := rfl

namespace UpwardCommWordQuantale

section OrderAndLattice

variable {α : Type u}

/-- Construct an element of `UpwardCommWordQuantale α`. -/
@[expose]
def ofSet (U : Set (CommWord α))
    (hU : ∀ ⦃u w : CommWord α⦄, u ∈ U → u.IsSubword w → w ∈ U) : UpwardCommWordQuantale α :=
  ⟨U, hU⟩

instance instSetLike : SetLike (UpwardCommWordQuantale α) (CommWord α) where
  coe := Subtype.val
  coe_injective := Subtype.coe_injective

instance instPartialOrder : PartialOrder (UpwardCommWordQuantale α) :=
  .ofSetLike (UpwardCommWordQuantale α)

/-- Extensionality for upward-closed sets of nonempty commutative words. -/
@[ext] theorem ext {U V : UpwardCommWordQuantale α}
    (h : ∀ w : CommWord α, w ∈ U ↔ w ∈ V) : U = V := SetLike.ext h

/-- Coercion to `Set (CommWord α)` is injective. -/
theorem coe_inj {U V : UpwardCommWordQuantale α} :
    (U : Set (CommWord α)) = V ↔ U = V := SetLike.coe_set_eq

/-- Coercion of `ofSet U hU` recovers `U`. -/
@[simp, norm_cast] theorem coe_ofSet (U : Set (CommWord α))
    (hU : ∀ ⦃u w : CommWord α⦄, u ∈ U → u.IsSubword w → w ∈ U) :
    (ofSet U hU : Set (CommWord α)) = U := rfl

/-- Membership in `ofSet U hU` reduces to membership in `U`. -/
@[simp, grind =] theorem mem_ofSet {U : Set (CommWord α)}
    {hU : ∀ ⦃u w : CommWord α⦄, u ∈ U → u.IsSubword w → w ∈ U} {w : CommWord α} :
    w ∈ ofSet U hU ↔ w ∈ U := Iff.rfl

/-- Elements of `UpwardCommWordQuantale α` are upward closed under `CommWord.IsSubword`. -/
theorem upward_closed (U : UpwardCommWordQuantale α) {u w : CommWord α}
    (hu : u ∈ U) (huw : u.IsSubword w) : w ∈ U := U.2 hu huw

instance instSupSet : SupSet (UpwardCommWordQuantale α) where
  sSup S := ⟨⋃ U ∈ S, (U : Set (CommWord α)), fun _ _ hu huw ↦
    let ⟨U, hU, huU⟩ := Set.mem_iUnion₂.mp hu
    Set.mem_iUnion₂.mpr ⟨U, hU, U.upward_closed huU huw⟩⟩

instance instInfSet : InfSet (UpwardCommWordQuantale α) where
  sInf S := ⟨⋂ U ∈ S, (U : Set (CommWord α)), fun _ _ hu huw ↦
    Set.mem_iInter₂.mpr fun U hU ↦ U.upward_closed (Set.mem_iInter₂.mp hu U hU) huw⟩

instance instTop : Top (UpwardCommWordQuantale α) := ⟨⟨Set.univ, fun _ _ _ _ ↦ trivial⟩⟩

instance instBot : Bot (UpwardCommWordQuantale α) := ⟨⟨∅, fun _ _ hu _ ↦ hu.elim⟩⟩

instance instMax : Max (UpwardCommWordQuantale α) where
  max U V := ⟨(U : Set (CommWord α)) ∪ V, fun _ _ h huw ↦
    h.elim (fun hu ↦ Or.inl (U.upward_closed hu huw)) (fun hu ↦ Or.inr (V.upward_closed hu huw))⟩

instance instMin : Min (UpwardCommWordQuantale α) where
  min U V := ⟨(U : Set (CommWord α)) ∩ V,
    fun _ _ ⟨huU, huV⟩ huw ↦ ⟨U.upward_closed huU huw, V.upward_closed huV huw⟩⟩

instance instInhabited : Inhabited (UpwardCommWordQuantale α) := ⟨⊥⟩

instance instCompleteLattice : CompleteLattice (UpwardCommWordQuantale α) where
  __ := instPartialOrder
  sup := (· ⊔ ·); le_sup_left _ _ _ := Or.inl; le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ h1 h2 _ h := h.elim (fun hx ↦ h1 hx) (fun hx ↦ h2 hx)
  inf := (· ⊓ ·); inf_le_left _ _ _ := And.left; inf_le_right _ _ _ := And.right
  le_inf _ _ _ h1 h2 _ hx := ⟨h1 hx, h2 hx⟩
  top := ⊤; le_top _ _ _ := trivial; bot := ⊥; bot_le _ _ hx := hx.elim
  sSup := sSup
  isLUB_sSup _ := ⟨fun U hU _ hw ↦ Set.mem_iUnion₂.mpr ⟨U, hU, hw⟩,
    fun _ hV _ hw ↦ let ⟨_, hU, hwU⟩ := Set.mem_iUnion₂.mp hw; hV hU hwU⟩
  sInf := sInf
  isGLB_sInf _ := ⟨fun U hU _ hw ↦ Set.mem_iInter₂.mp hw U hU,
    fun _ hV _ hw ↦ Set.mem_iInter₂.mpr fun _ hU ↦ hV hU hw⟩

/-- Underlying set of `sSup` in `UpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_sSup (S : Set (UpwardCommWordQuantale α)) :
    ((sSup S : UpwardCommWordQuantale α) : Set (CommWord α)) =
      ⋃ U ∈ S, (U : Set (CommWord α)) := rfl

/-- Underlying set of `iSup` in `UpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_iSup {ι : Sort*} (f : ι → UpwardCommWordQuantale α) :
    ((⨆ i, f i : UpwardCommWordQuantale α) : Set (CommWord α)) =
      ⋃ i, (f i : Set (CommWord α)) := by
  rw [iSup, val_sSup]; ext w; simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
  exact ⟨fun ⟨_, ⟨i, hi⟩, hw⟩ ↦ ⟨i, hi ▸ hw⟩, fun ⟨i, hw⟩ ↦ ⟨f i, ⟨i, rfl⟩, hw⟩⟩

/-- Underlying set of binary join `U ⊔ V` in `UpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_sup (U V : UpwardCommWordQuantale α) :
    ((U ⊔ V : UpwardCommWordQuantale α) : Set (CommWord α)) = (U : Set (CommWord α)) ∪ V := rfl

/-- Underlying set of `⊥` in `UpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_bot :
    ((⊥ : UpwardCommWordQuantale α) : Set (CommWord α)) = ∅ := rfl

/-- Underlying set of `sInf` in `UpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_sInf (S : Set (UpwardCommWordQuantale α)) :
    ((sInf S : UpwardCommWordQuantale α) : Set (CommWord α)) =
      ⋂ U ∈ S, (U : Set (CommWord α)) := rfl

/-- Underlying set of `iInf` in `UpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_iInf {ι : Sort*} (f : ι → UpwardCommWordQuantale α) :
    ((⨅ i, f i : UpwardCommWordQuantale α) : Set (CommWord α)) =
      ⋂ i, (f i : Set (CommWord α)) := by
  rw [iInf, val_sInf]; ext w; simp only [Set.mem_iInter, Set.mem_range, forall_exists_index]
  exact ⟨fun h i ↦ h (f i) i rfl, fun h _ i hi ↦ hi ▸ h i⟩

/-- Underlying set of binary meet `U ⊓ V` in `UpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_inf (U V : UpwardCommWordQuantale α) :
    ((U ⊓ V : UpwardCommWordQuantale α) : Set (CommWord α)) = (U : Set (CommWord α)) ∩ V := rfl

/-- Underlying set of `⊤` in `UpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_top :
    ((⊤ : UpwardCommWordQuantale α) : Set (CommWord α)) = Set.univ := rfl

noncomputable instance instCompletelyDistribLattice :
    CompletelyDistribLattice (UpwardCommWordQuantale α) :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun f ↦ SetLike.coe_injective <| by
        simp only [val_iInf, val_iSup, ← Set.iInf_eq_iInter, ← Set.iSup_eq_iUnion]
        exact iInf_iSup_eq }

end OrderAndLattice

section QuantaleAlgebra

variable {α : Type u}

instance instCommSemigroup : CommSemigroup (UpwardCommWordQuantale α) where
  mul U V := ⟨(U : Set (CommWord α)) * (V : Set (CommWord α)), fun _ _ hx hxw ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx
    rcases hxw.eq_or_exists_mul_right with rfl | ⟨z, hz⟩
    · exact Set.mem_mul.mpr ⟨u, hu, v, hv, rfl⟩
    · refine Set.mem_mul.mpr
        ⟨u, hu, v * z, V.upward_closed hv (CommWord.IsSubword.left_of_mul v z), ?_⟩
      rw [← mul_assoc, hz]⟩
  mul_assoc U V W := SetLike.coe_injective
    (mul_assoc (U : Set (CommWord α)) (V : Set (CommWord α)) (W : Set (CommWord α)))
  mul_comm U V := SetLike.coe_injective
    (mul_comm (U : Set (CommWord α)) (V : Set (CommWord α)))

/-- Underlying set of a product `U * V` in `UpwardCommWordQuantale α`. -/
@[simp, norm_cast, grind =] theorem val_mul (U V : UpwardCommWordQuantale α) :
    ((U * V : UpwardCommWordQuantale α) : Set (CommWord α)) =
      (U : Set (CommWord α)) * (V : Set (CommWord α)) := rfl

/-- Membership characterization for a product `U * V` in `UpwardCommWordQuantale α`. -/
@[grind =] theorem mem_mul {U V : UpwardCommWordQuantale α} {w : CommWord α} :
    w ∈ U * V ↔ ∃ u ∈ U, ∃ v ∈ V, u * v = w := Set.mem_mul

instance instIsQuantale : IsQuantale (UpwardCommWordQuantale α) where
  mul_sSup_distrib U S := SetLike.coe_injective <| by
    rw [val_mul, val_sSup, Set.mul_iUnion₂]; simp only [val_iSup, val_mul]
  sSup_mul_distrib S U := SetLike.coe_injective <| by
    rw [val_mul, val_sSup, Set.iUnion₂_mul]; simp only [val_iSup, val_mul]

instance instNontrivial [Nonempty α] : Nontrivial (UpwardCommWordQuantale α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨⟨⊥, ⊤, fun h ↦ let hmem : CommWord.of a ∈ (⊥ : UpwardCommWordQuantale α) := h ▸ trivial
    hmem⟩⟩

end QuantaleAlgebra

end UpwardCommWordQuantale

/-- Frame instance on `UpwardCommWordQuantale α`. -/
@[instance_reducible]
noncomputable def upwardCommWordQuantaleFrame (α : Type u) :
    Order.Frame (UpwardCommWordQuantale α) := inferInstance

section UpwardClosureAndNucleus

variable {α : Type u}

/-- Upward closure of `A : Set (CommWord α)` with respect to `CommWord.IsSubword`. -/
@[expose]
def upwardClosureSet (A : Set (CommWord α)) : Set (CommWord α) :=
  {w : CommWord α | ∃ u ∈ A, u.IsSubword w}

/-- Membership characterization for `upwardClosureSet A`. -/
@[grind =] theorem mem_upwardClosureSet_iff {A : Set (CommWord α)} {w : CommWord α} :
    w ∈ upwardClosureSet A ↔ ∃ u ∈ A, u.IsSubword w := Iff.rfl

/-- Every subset `A` is contained in its upward closure `upwardClosureSet A`. -/
theorem subset_upwardClosureSet (A : Set (CommWord α)) : A ⊆ upwardClosureSet A :=
  fun w hw ↦ ⟨w, hw, CommWord.IsSubword.refl w⟩

/-- `upwardClosureSet` is monotone under set inclusion. -/
theorem upwardClosureSet_mono : Monotone (upwardClosureSet (α := α)) :=
  fun _ _ h _ ⟨u, hu, huw⟩ ↦ ⟨u, h hu, huw⟩

/-- `upwardClosureSet` is idempotent. -/
@[simp] theorem upwardClosureSet_idem (A : Set (CommWord α)) :
    upwardClosureSet (upwardClosureSet A) = upwardClosureSet A :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨u, hu, huv⟩, hvw⟩ ↦ ⟨u, hu, huv.trans hvw⟩)
    (subset_upwardClosureSet _)

/-- `upwardClosureSet` preserves pointwise set multiplication on the nose. -/
theorem upwardClosureSet_mul (A B : Set (CommWord α)) :
    upwardClosureSet (A * B) = upwardClosureSet A * upwardClosureSet B := by
  refine Set.Subset.antisymm ?_ ?_
  · intro w ⟨x, hx, hxw⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx
    rcases hxw.eq_or_exists_mul_right with rfl | ⟨z, hz⟩
    · exact Set.mem_mul.mpr
        ⟨u, subset_upwardClosureSet A hu, v, subset_upwardClosureSet B hv, rfl⟩
    · refine Set.mem_mul.mpr ⟨u, subset_upwardClosureSet A hu, v * z,
        ⟨v, hv, CommWord.IsSubword.left_of_mul v z⟩, ?_⟩
      rw [← mul_assoc, hz]
  · intro w hw
    obtain ⟨_, ⟨u, hu, huu'⟩, _, ⟨v, hv, hvv'⟩, rfl⟩ := Set.mem_mul.mp hw
    refine ⟨u * v, Set.mem_mul.mpr ⟨u, hu, v, hv, rfl⟩, ?_⟩
    rw [CommWord.isSubword_iff, CommWord.toMultiset_mul, CommWord.toMultiset_mul]
    exact add_le_add huu' hvv'

/-- `upwardClosureSet` is a quantale nucleus on `Set (CommWord α)`. -/
theorem upwardClosureSet_isNucleus : Quantale.IsNucleus (upwardClosureSet (α := α)) :=
  ⟨subset_upwardClosureSet, upwardClosureSet_mono, upwardClosureSet_idem,
    fun A B ↦ (upwardClosureSet_mul A B).ge⟩

/-- Bundled quantale nucleus `upwardClosureNucleus` on `Set (CommWord α)`. -/
@[expose]
def upwardClosureNucleus (α : Type u) : Quantale.Nucleus (Set (CommWord α)) :=
  Quantale.Nucleus.ofIsNucleus upwardClosureSet upwardClosureSet_isNucleus

/-- The canonical surjective quantale homomorphism `upwardClosure` from `Set (CommWord α)` onto
`UpwardCommWordQuantale α`. -/
@[expose]
def upwardClosure : Quantale.Hom (Set (CommWord α)) (UpwardCommWordQuantale α) where
  toFun A := ⟨upwardClosureSet A, fun _ _ ⟨u, hu, huv⟩ hvw ↦ ⟨u, hu, huv.trans hvw⟩⟩
  map_sSup' S := SetLike.coe_injective <| by
    change upwardClosureSet (sSup S) =
      ((sSup ((fun A ↦ (⟨upwardClosureSet A, _⟩ : UpwardCommWordQuantale α)) '' S) :
        UpwardCommWordQuantale α) : Set (CommWord α))
    rw [UpwardCommWordQuantale.val_sSup, Set.sSup_eq_sUnion]; ext w
    simp only [mem_upwardClosureSet_iff, Set.mem_sUnion, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨u, ⟨A, hAS, huA⟩, huw⟩ ↦ ⟨_, ⟨A, hAS, rfl⟩, u, huA, huw⟩,
      fun ⟨_, ⟨A, hAS, rfl⟩, u, huA, huw⟩ ↦ ⟨u, ⟨A, hAS, huA⟩, huw⟩⟩
  map_mul' A B := SetLike.coe_injective (upwardClosureSet_mul A B)

/-- Underlying set of `upwardClosure A` equals `upwardClosureSet A`. -/
theorem upwardClosure_def (A : Set (CommWord α)) :
    (upwardClosure A : Set (CommWord α)) = upwardClosureSet A := rfl

/-- Coercion of `upwardClosure A` to `Set (CommWord α)` equals `upwardClosureSet A`. -/
@[simp, norm_cast, grind =] theorem coe_upwardClosure (A : Set (CommWord α)) :
    (upwardClosure A : Set (CommWord α)) = upwardClosureSet A := rfl

/-- Membership characterization for `upwardClosure A`. -/
@[grind =] theorem mem_upwardClosure_iff {A : Set (CommWord α)} {w : CommWord α} :
    w ∈ upwardClosure A ↔ ∃ u ∈ A, u.IsSubword w := Iff.rfl

/-- Applying `upwardClosure` to an already upward-closed set leaves it unchanged. -/
@[simp] theorem upwardClosure_eq_of_mem (U : UpwardCommWordQuantale α) :
    upwardClosure (U : Set (CommWord α)) = U :=
  UpwardCommWordQuantale.ext fun _ ↦
    ⟨fun ⟨_, hu, huw⟩ ↦ U.upward_closed hu huw, fun hw ↦ ⟨_, hw, CommWord.IsSubword.refl _⟩⟩

/-- `upwardClosure` is surjective onto `UpwardCommWordQuantale α`. -/
theorem upwardClosure_surjective : Function.Surjective (upwardClosure (α := α)) :=
  fun U ↦ ⟨U, upwardClosure_eq_of_mem U⟩

/-- `fun A ↦ (upwardClosure A : Set (CommWord α))` satisfies `Quantale.IsNucleus`. -/
theorem upwardClosure_isNucleus :
    Quantale.IsNucleus (fun A : Set (CommWord α) ↦ (upwardClosure A : Set (CommWord α))) :=
  upwardClosureSet_isNucleus

/-- When `α` is nonempty, `UpwardCommWordQuantale α` has no left unit. -/
theorem not_exists_isLeftUnit_upwardCommWordQuantale [Nonempty α] :
    ¬ ∃ E : UpwardCommWordQuantale α, Quantale.IsLeftUnit E := by
  rintro ⟨E, hE⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  let w : CommWord α := CommWord.of a
  have hwU : w ∈ upwardClosure ({w} : Set (CommWord α)) :=
    mem_upwardClosure_iff.mpr ⟨w, rfl, CommWord.IsSubword.refl w⟩
  have hwEU : w ∈ E * upwardClosure ({w} : Set (CommWord α)) := by rw [hE _]; exact hwU
  obtain ⟨e, _, u, _, heu⟩ := UpwardCommWordQuantale.mem_mul.mp hwEU
  have hcard : Multiset.card e.toMultiset + Multiset.card u.toMultiset =
      Multiset.card w.toMultiset := by
    rw [← Multiset.card_add, ← CommWord.toMultiset_mul, heu]
  have hw1 : Multiset.card w.toMultiset = 1 := Multiset.card_singleton a
  have hepos : 0 < Multiset.card e.toMultiset := e.card_toMultiset_pos
  have hupos : 0 < Multiset.card u.toMultiset := u.card_toMultiset_pos
  omega

/-- When `α` is nonempty, `UpwardCommWordQuantale α` has no right unit. -/
theorem not_exists_isRightUnit_upwardCommWordQuantale [Nonempty α] :
    ¬ ∃ E : UpwardCommWordQuantale α, Quantale.IsRightUnit E := by
  rintro ⟨E, hE⟩
  exact not_exists_isLeftUnit_upwardCommWordQuantale ⟨E, fun U ↦ (mul_comm E U).trans (hE U)⟩

/-- When `α` is nonempty, `UpwardCommWordQuantale α` has no two-sided unit. -/
theorem not_exists_isTwoSidedUnit_upwardCommWordQuantale [Nonempty α] :
    ¬ ∃ E : UpwardCommWordQuantale α, Quantale.IsTwoSidedUnit E :=
  fun ⟨E, hE⟩ ↦ not_exists_isLeftUnit_upwardCommWordQuantale ⟨E, hE.1⟩

end UpwardClosureAndNucleus

/-! ### Multiset inclusion on `WithOne (CommWord α)` and `UnitalUpwardCommWordQuantale α` -/

section WithOneSubword

variable {α : Type u}

/-- Underlying multiset of `WithOne (CommWord α)`, sending `1 ↦ 0` and `↑u ↦ u.toMultiset`. -/
@[expose]
def withOneToMultiset : WithOne (CommWord α) → Multiset α :=
  WithOne.recOneCoe (0 : Multiset α) CommWord.toMultiset

/-- The adjoined unit `1` maps to the empty multiset `0`. -/
@[simp, grind =] theorem withOneToMultiset_one :
    withOneToMultiset (1 : WithOne (CommWord α)) = 0 := rfl

/-- Coercing a nonempty commutative word `u` maps to `u.toMultiset`. -/
@[simp, grind =] theorem withOneToMultiset_coe (u : CommWord α) :
    withOneToMultiset (u : WithOne (CommWord α)) = u.toMultiset := rfl

/-- `withOneToMultiset` converts multiplication in `WithOne (CommWord α)` to multiset addition. -/
@[simp, grind =] theorem withOneToMultiset_mul (x y : WithOne (CommWord α)) :
    withOneToMultiset (x * y) = withOneToMultiset x + withOneToMultiset y := by
  induction x using WithOne.recOneCoe with
  | one => simp [one_mul]
  | coe u => induction y using WithOne.recOneCoe with
    | one => simp [mul_one]
    | coe v => rw [← WithOne.coe_mul, withOneToMultiset_coe, CommWord.toMultiset_mul,
        withOneToMultiset_coe, withOneToMultiset_coe]

/-- `withOneToMultiset` is injective. -/
theorem withOneToMultiset_injective : Function.Injective (withOneToMultiset (α := α)) := by
  intro x y hxy
  induction x using WithOne.recOneCoe with
  | one => induction y using WithOne.recOneCoe with
    | one => rfl
    | coe v => exact (v.ne_zero (by simpa only [withOneToMultiset_one,
        withOneToMultiset_coe] using hxy.symm)).elim
  | coe u => induction y using WithOne.recOneCoe with
    | one => exact (u.ne_zero (by simpa only [withOneToMultiset_coe,
        withOneToMultiset_one] using hxy)).elim
    | coe v => congr 1; exact CommWord.toMultiset_injective (by simpa using hxy)

/-- Equality of underlying multisets characterizes equality in `WithOne (CommWord α)`. -/
@[simp, grind =] theorem withOneToMultiset_inj {x y : WithOne (CommWord α)} :
    withOneToMultiset x = withOneToMultiset y ↔ x = y := withOneToMultiset_injective.eq_iff

/-- Multiset-inclusion subword order on `WithOne (CommWord α)`. -/
@[expose]
def WithOneSubword (x y : WithOne (CommWord α)) : Prop :=
  withOneToMultiset x ≤ withOneToMultiset y

/-- Definitional formula for `WithOneSubword`. -/
theorem withOneSubword_def (x y : WithOne (CommWord α)) :
    WithOneSubword x y = (withOneToMultiset x ≤ withOneToMultiset y) := rfl

/-- Characterization of `WithOneSubword` by multiset inclusion. -/
@[simp, grind =] theorem withOneSubword_iff {x y : WithOne (CommWord α)} :
    WithOneSubword x y ↔ withOneToMultiset x ≤ withOneToMultiset y := Iff.rfl

/-- Reflexivity of `WithOneSubword`. -/
theorem WithOneSubword.refl (x : WithOne (CommWord α)) : WithOneSubword x x := le_rfl

/-- Transitivity of `WithOneSubword`. -/
theorem WithOneSubword.trans {x y z : WithOne (CommWord α)}
    (h₁ : WithOneSubword x y) (h₂ : WithOneSubword y z) : WithOneSubword x z := le_trans h₁ h₂

/-- The adjoined unit `1` is a subword of every element of `WithOne (CommWord α)`. -/
theorem WithOneSubword.one_left (x : WithOne (CommWord α)) :
    WithOneSubword 1 x := Multiset.zero_le _

/-- Every left factor is a subword of a product in `WithOne (CommWord α)`. -/
theorem WithOneSubword.left_of_mul (x y : WithOne (CommWord α)) : WithOneSubword x (x * y) := by
  rw [withOneSubword_iff, withOneToMultiset_mul]; exact Multiset.le_add_right _ _

/-- Every right factor is a subword of a product in `WithOne (CommWord α)`. -/
theorem WithOneSubword.right_of_mul (x y : WithOne (CommWord α)) : WithOneSubword y (x * y) := by
  rw [withOneSubword_iff, withOneToMultiset_mul]; exact Multiset.le_add_left _ _

/-- `WithOneSubword x y` holds if and only if `y` factors as `x * z` for some `z`. -/
theorem WithOneSubword.iff_exists_mul_right {x y : WithOne (CommWord α)} :
    WithOneSubword x y ↔ ∃ z : WithOne (CommWord α), x * z = y := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Multiset.le_iff_exists_add.mp h
    by_cases hm0 : m = 0
    · refine ⟨1, withOneToMultiset_injective ?_⟩; rw [mul_one, hm, hm0, add_zero]
    · refine ⟨(⟨m, hm0⟩ : CommWord α), withOneToMultiset_injective ?_⟩
      rw [withOneToMultiset_mul, withOneToMultiset_coe, hm]
  · rintro ⟨z, rfl⟩; exact WithOneSubword.left_of_mul x z

end WithOneSubword

/-- Unital upward-closed sets in `WithOne (CommWord α)` under multiset inclusion, defined as a
`Subtype` of `Set (WithOne (CommWord α))`. -/
@[expose]
def UnitalUpwardCommWordQuantale (α : Type u) : Type u :=
  {U : Set (WithOne (CommWord α)) //
    ∀ ⦃x y : WithOne (CommWord α)⦄, x ∈ U → WithOneSubword x y → y ∈ U}

/-- Definitional formula for `UnitalUpwardCommWordQuantale`. -/
theorem unitalUpwardCommWordQuantale_def (α : Type u) :
    UnitalUpwardCommWordQuantale α =
      {U : Set (WithOne (CommWord α)) //
        ∀ ⦃x y : WithOne (CommWord α)⦄, x ∈ U → WithOneSubword x y → y ∈ U} := rfl

namespace UnitalUpwardCommWordQuantale

section OrderAndLattice

variable {α : Type u}

/-- Construct an element of `UnitalUpwardCommWordQuantale α` from an upward-closed subset. -/
@[expose]
def ofSet (U : Set (WithOne (CommWord α)))
    (hU : ∀ ⦃x y : WithOne (CommWord α)⦄, x ∈ U → WithOneSubword x y → y ∈ U) :
    UnitalUpwardCommWordQuantale α := ⟨U, hU⟩

instance instSetLike : SetLike (UnitalUpwardCommWordQuantale α) (WithOne (CommWord α)) where
  coe := Subtype.val
  coe_injective := Subtype.coe_injective

instance instPartialOrder : PartialOrder (UnitalUpwardCommWordQuantale α) :=
  .ofSetLike (UnitalUpwardCommWordQuantale α)

/-- Extensionality for upward-closed sets in `WithOne (CommWord α)`. -/
@[ext] theorem ext {U V : UnitalUpwardCommWordQuantale α}
    (h : ∀ x : WithOne (CommWord α), x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h

/-- Coercion of `ofSet U hU` recovers `U`. -/
@[simp, norm_cast] theorem coe_ofSet (U : Set (WithOne (CommWord α)))
    (hU : ∀ ⦃x y : WithOne (CommWord α)⦄, x ∈ U → WithOneSubword x y → y ∈ U) :
    (ofSet U hU : Set (WithOne (CommWord α))) = U := rfl

/-- Membership in `ofSet U hU` reduces to membership in `U`. -/
@[simp, grind =] theorem mem_ofSet {U : Set (WithOne (CommWord α))}
    {hU : ∀ ⦃x y : WithOne (CommWord α)⦄, x ∈ U → WithOneSubword x y → y ∈ U}
    {x : WithOne (CommWord α)} : x ∈ ofSet U hU ↔ x ∈ U := Iff.rfl

/-- Elements of `UnitalUpwardCommWordQuantale α` are upward closed under `WithOneSubword`. -/
theorem upward_closed (U : UnitalUpwardCommWordQuantale α) {x y : WithOne (CommWord α)}
    (hx : x ∈ U) (hxy : WithOneSubword x y) : y ∈ U := U.2 hx hxy

instance instSupSet : SupSet (UnitalUpwardCommWordQuantale α) where
  sSup S := ⟨⋃ U ∈ S, (U : Set (WithOne (CommWord α))), fun _ _ hx hxy ↦
    let ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp hx
    Set.mem_iUnion₂.mpr ⟨U, hU, U.upward_closed hxU hxy⟩⟩

instance instInfSet : InfSet (UnitalUpwardCommWordQuantale α) where
  sInf S := ⟨⋂ U ∈ S, (U : Set (WithOne (CommWord α))), fun _ _ hx hxy ↦
    Set.mem_iInter₂.mpr fun U hU ↦ U.upward_closed (Set.mem_iInter₂.mp hx U hU) hxy⟩

instance instTop : Top (UnitalUpwardCommWordQuantale α) := ⟨⟨Set.univ, fun _ _ _ _ ↦ trivial⟩⟩

instance instBot : Bot (UnitalUpwardCommWordQuantale α) := ⟨⟨∅, fun _ _ hx _ ↦ hx.elim⟩⟩

instance instMax : Max (UnitalUpwardCommWordQuantale α) where
  max U V := ⟨(U : Set (WithOne (CommWord α))) ∪ V, fun _ _ h hxy ↦
    h.elim (fun hx ↦ Or.inl (U.upward_closed hx hxy)) (fun hx ↦ Or.inr (V.upward_closed hx hxy))⟩

instance instMin : Min (UnitalUpwardCommWordQuantale α) where
  min U V := ⟨(U : Set (WithOne (CommWord α))) ∩ V,
    fun _ _ ⟨hxU, hxV⟩ hxy ↦ ⟨U.upward_closed hxU hxy, V.upward_closed hxV hxy⟩⟩

instance instInhabited : Inhabited (UnitalUpwardCommWordQuantale α) := ⟨⊥⟩

instance instCompleteLattice : CompleteLattice (UnitalUpwardCommWordQuantale α) where
  __ := instPartialOrder
  sup := (· ⊔ ·); le_sup_left _ _ _ := Or.inl; le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ h1 h2 _ h := h.elim (fun hx ↦ h1 hx) (fun hx ↦ h2 hx)
  inf := (· ⊓ ·); inf_le_left _ _ _ := And.left; inf_le_right _ _ _ := And.right
  le_inf _ _ _ h1 h2 _ hx := ⟨h1 hx, h2 hx⟩
  top := ⊤; le_top _ _ _ := trivial; bot := ⊥; bot_le _ _ hx := hx.elim
  sSup := sSup
  isLUB_sSup _ := ⟨fun U hU _ hx ↦ Set.mem_iUnion₂.mpr ⟨U, hU, hx⟩,
    fun _ hV _ hx ↦ let ⟨_, hU, hxU⟩ := Set.mem_iUnion₂.mp hx; hV hU hxU⟩
  sInf := sInf
  isGLB_sInf _ := ⟨fun U hU _ hx ↦ Set.mem_iInter₂.mp hx U hU,
    fun _ hV _ hx ↦ Set.mem_iInter₂.mpr fun _ hU ↦ hV hU hx⟩

/-- Underlying set of `sSup` in `UnitalUpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_sSup (S : Set (UnitalUpwardCommWordQuantale α)) :
    ((sSup S : UnitalUpwardCommWordQuantale α) : Set (WithOne (CommWord α))) =
      ⋃ U ∈ S, (U : Set (WithOne (CommWord α))) := rfl

/-- Underlying set of `iSup` in `UnitalUpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_iSup {ι : Sort*} (f : ι → UnitalUpwardCommWordQuantale α) :
    ((⨆ i, f i : UnitalUpwardCommWordQuantale α) : Set (WithOne (CommWord α))) =
      ⋃ i, (f i : Set (WithOne (CommWord α))) := by
  rw [iSup, val_sSup]; ext x; simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
  exact ⟨fun ⟨_, ⟨i, hi⟩, hx⟩ ↦ ⟨i, hi ▸ hx⟩, fun ⟨i, hx⟩ ↦ ⟨f i, ⟨i, rfl⟩, hx⟩⟩

/-- Underlying set of binary join `U ⊔ V` in `UnitalUpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_sup (U V : UnitalUpwardCommWordQuantale α) :
    ((U ⊔ V : UnitalUpwardCommWordQuantale α) : Set (WithOne (CommWord α))) =
      (U : Set (WithOne (CommWord α))) ∪ V := rfl

/-- Underlying set of `⊥` in `UnitalUpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_bot :
    ((⊥ : UnitalUpwardCommWordQuantale α) : Set (WithOne (CommWord α))) = ∅ := rfl

/-- Underlying set of `sInf` in `UnitalUpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_sInf (S : Set (UnitalUpwardCommWordQuantale α)) :
    ((sInf S : UnitalUpwardCommWordQuantale α) : Set (WithOne (CommWord α))) =
      ⋂ U ∈ S, (U : Set (WithOne (CommWord α))) := rfl

/-- Underlying set of `iInf` in `UnitalUpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_iInf {ι : Sort*} (f : ι → UnitalUpwardCommWordQuantale α) :
    ((⨅ i, f i : UnitalUpwardCommWordQuantale α) : Set (WithOne (CommWord α))) =
      ⋂ i, (f i : Set (WithOne (CommWord α))) := by
  rw [iInf, val_sInf]; ext x; simp only [Set.mem_iInter, Set.mem_range, forall_exists_index]
  exact ⟨fun h i ↦ h (f i) i rfl, fun h _ i hi ↦ hi ▸ h i⟩

/-- Underlying set of binary meet `U ⊓ V` in `UnitalUpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_inf (U V : UnitalUpwardCommWordQuantale α) :
    ((U ⊓ V : UnitalUpwardCommWordQuantale α) : Set (WithOne (CommWord α))) =
      (U : Set (WithOne (CommWord α))) ∩ V := rfl

/-- Underlying set of `⊤` in `UnitalUpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_top :
    ((⊤ : UnitalUpwardCommWordQuantale α) : Set (WithOne (CommWord α))) = Set.univ := rfl

noncomputable instance instCompletelyDistribLattice :
    CompletelyDistribLattice (UnitalUpwardCommWordQuantale α) :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun f ↦ SetLike.coe_injective <| by
        simp only [val_iInf, val_iSup, ← Set.iInf_eq_iInter, ← Set.iSup_eq_iUnion]
        exact iInf_iSup_eq }

end OrderAndLattice

section QuantaleAlgebra

variable {α : Type u}

instance instCommMonoid : CommMonoid (UnitalUpwardCommWordQuantale α) where
  one := ⊤
  mul U V := ⟨(U : Set (WithOne (CommWord α))) * (V : Set (WithOne (CommWord α))),
    fun _ _ hx hxy ↦ by
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx
      obtain ⟨z, hz⟩ := WithOneSubword.iff_exists_mul_right.mp hxy
      refine Set.mem_mul.mpr
        ⟨u, hu, v * z, V.upward_closed hv (WithOneSubword.left_of_mul v z), ?_⟩
      rw [← mul_assoc, hz]⟩
  mul_assoc U V W := SetLike.coe_injective (mul_assoc (U : Set (WithOne (CommWord α)))
    (V : Set (WithOne (CommWord α))) (W : Set (WithOne (CommWord α))))
  mul_comm U V := SetLike.coe_injective
    (mul_comm (U : Set (WithOne (CommWord α))) (V : Set (WithOne (CommWord α))))
  one_mul U := ext fun x ↦
    ⟨fun hx ↦ let ⟨u, _, v, hv, h⟩ := Set.mem_mul.mp hx
      h ▸ U.upward_closed hv (WithOneSubword.right_of_mul u v),
      fun hx ↦ Set.mem_mul.mpr ⟨1, trivial, x, hx, one_mul x⟩⟩
  mul_one U := ext fun x ↦
    ⟨fun hx ↦ let ⟨u, hu, v, _, h⟩ := Set.mem_mul.mp hx
      h ▸ U.upward_closed hu (WithOneSubword.left_of_mul u v),
      fun hx ↦ Set.mem_mul.mpr ⟨x, hx, 1, trivial, mul_one x⟩⟩

/-- Underlying set of a product `U * V` in `UnitalUpwardCommWordQuantale α`. -/
@[simp, norm_cast, grind =] theorem val_mul (U V : UnitalUpwardCommWordQuantale α) :
    ((U * V : UnitalUpwardCommWordQuantale α) : Set (WithOne (CommWord α))) =
      (U : Set (WithOne (CommWord α))) * (V : Set (WithOne (CommWord α))) := rfl

/-- Membership characterization for a product `U * V` in `UnitalUpwardCommWordQuantale α`. -/
@[grind =] theorem mem_mul {U V : UnitalUpwardCommWordQuantale α}
    {y : WithOne (CommWord α)} : y ∈ U * V ↔ ∃ u ∈ U, ∃ v ∈ V, u * v = y := Set.mem_mul

/-- Underlying set of the unit `1` in `UnitalUpwardCommWordQuantale α`. -/
@[simp, norm_cast] theorem val_one :
    ((1 : UnitalUpwardCommWordQuantale α) : Set (WithOne (CommWord α))) = Set.univ := rfl

/-- The multiplicative unit `1` coincides with `⊤` in `UnitalUpwardCommWordQuantale α`. -/
@[simp] theorem one_eq_top : (1 : UnitalUpwardCommWordQuantale α) = ⊤ := rfl

/-- Every element of `WithOne (CommWord α)` belongs to the unit `1`. -/
theorem mem_one (x : WithOne (CommWord α)) :
    x ∈ (1 : UnitalUpwardCommWordQuantale α) := trivial

instance instIsQuantale : IsQuantale (UnitalUpwardCommWordQuantale α) where
  mul_sSup_distrib U S := SetLike.coe_injective <| by
    rw [val_mul, val_sSup, Set.mul_iUnion₂]; simp only [val_iSup, val_mul]
  sSup_mul_distrib S U := SetLike.coe_injective <| by
    rw [val_mul, val_sSup, Set.iUnion₂_mul]; simp only [val_iSup, val_mul]

instance instNontrivial : Nontrivial (UnitalUpwardCommWordQuantale α) :=
  ⟨⟨⊥, ⊤, fun h ↦
    let hmem : (1 : WithOne (CommWord α)) ∈ (⊥ : UnitalUpwardCommWordQuantale α) := h ▸ trivial
    hmem⟩⟩

/-- An element of `UnitalUpwardCommWordQuantale α` equals `⊤` if and only if it contains `1`. -/
theorem eq_top_iff_one_mem {U : UnitalUpwardCommWordQuantale α} :
    U = ⊤ ↔ (1 : WithOne (CommWord α)) ∈ U :=
  ⟨fun h ↦ h ▸ trivial, fun h1 ↦ ext fun x ↦
    ⟨fun _ ↦ trivial, fun _ ↦ U.upward_closed h1 (WithOneSubword.one_left x)⟩⟩

/-- An element of `UnitalUpwardCommWordQuantale α` is nonzero iff its underlying set is nonempty. -/
theorem ne_bot_iff_nonempty {U : UnitalUpwardCommWordQuantale α} :
    U ≠ ⊥ ↔ (U : Set (WithOne (CommWord α))).Nonempty := by
  refine ⟨fun hne ↦ ?_, fun ⟨_, hx⟩ hbot ↦ by rw [hbot] at hx; exact hx⟩
  by_contra hne'
  rw [Set.not_nonempty_iff_eq_empty] at hne'
  exact hne (SetLike.coe_injective (hne'.trans val_bot.symm))

end QuantaleAlgebra

end UnitalUpwardCommWordQuantale

/-- Frame instance on `UnitalUpwardCommWordQuantale α`. -/
@[instance_reducible]
noncomputable def unitalUpwardCommWordQuantaleFrame (α : Type u) :
    Order.Frame (UnitalUpwardCommWordQuantale α) := inferInstance

section UnitalUnitsAndClosure

variable {α : Type u}

/-- `1` is a left quantale unit in `UnitalUpwardCommWordQuantale α`. -/
theorem unitalUpwardCommWordQuantale_isLeftUnit_one :
    Quantale.IsLeftUnit (1 : UnitalUpwardCommWordQuantale α) := Quantale.isLeftUnit_one

/-- `1` is a right quantale unit in `UnitalUpwardCommWordQuantale α`. -/
theorem unitalUpwardCommWordQuantale_isRightUnit_one :
    Quantale.IsRightUnit (1 : UnitalUpwardCommWordQuantale α) := Quantale.isRightUnit_one

/-- `1` is a two-sided quantale unit in `UnitalUpwardCommWordQuantale α`. -/
theorem unitalUpwardCommWordQuantale_isTwoSidedUnit_one :
    Quantale.IsTwoSidedUnit (1 : UnitalUpwardCommWordQuantale α) := Quantale.isTwoSidedUnit_one

/-- `⊤` is a two-sided quantale unit in `UnitalUpwardCommWordQuantale α`. -/
theorem unitalUpwardCommWordQuantale_isTwoSidedUnit_top :
    Quantale.IsTwoSidedUnit (⊤ : UnitalUpwardCommWordQuantale α) := by
  simpa only [UnitalUpwardCommWordQuantale.one_eq_top] using
    unitalUpwardCommWordQuantale_isTwoSidedUnit_one (α := α)

/-- An element of `UnitalUpwardCommWordQuantale α` is a left unit iff it equals `⊤`. -/
theorem unitalUpwardCommWordQuantale_isLeftUnit_iff
    {e : UnitalUpwardCommWordQuantale α} : Quantale.IsLeftUnit e ↔ e = ⊤ := by
  rw [quantale_isLeftUnit_iff_eq_one, UnitalUpwardCommWordQuantale.one_eq_top]

/-- An element of `UnitalUpwardCommWordQuantale α` is a right unit iff it equals `⊤`. -/
theorem unitalUpwardCommWordQuantale_isRightUnit_iff
    {e : UnitalUpwardCommWordQuantale α} : Quantale.IsRightUnit e ↔ e = ⊤ := by
  rw [quantale_isRightUnit_iff_eq_one, UnitalUpwardCommWordQuantale.one_eq_top]

/-- An element of `UnitalUpwardCommWordQuantale α` is a two-sided unit iff it equals `⊤`. -/
theorem unitalUpwardCommWordQuantale_isTwoSidedUnit_iff
    {e : UnitalUpwardCommWordQuantale α} : Quantale.IsTwoSidedUnit e ↔ e = ⊤ := by
  rw [quantale_isTwoSidedUnit_iff_eq_one, UnitalUpwardCommWordQuantale.one_eq_top]

/-- Upward closure of `A : Set (WithOne (CommWord α))` under `WithOneSubword`. -/
@[expose]
def unitalUpwardClosureSet (A : Set (WithOne (CommWord α))) : Set (WithOne (CommWord α)) :=
  {y : WithOne (CommWord α) | ∃ x ∈ A, WithOneSubword x y}

/-- Membership characterization for `unitalUpwardClosureSet A`. -/
@[grind =] theorem mem_unitalUpwardClosureSet_iff {A : Set (WithOne (CommWord α))}
    {y : WithOne (CommWord α)} :
    y ∈ unitalUpwardClosureSet A ↔ ∃ x ∈ A, WithOneSubword x y := Iff.rfl

/-- Every subset `A` is contained in `unitalUpwardClosureSet A`. -/
theorem subset_unitalUpwardClosureSet (A : Set (WithOne (CommWord α))) :
    A ⊆ unitalUpwardClosureSet A := fun x hx ↦ ⟨x, hx, WithOneSubword.refl x⟩

/-- `unitalUpwardClosureSet` is monotone under set inclusion. -/
theorem unitalUpwardClosureSet_mono : Monotone (unitalUpwardClosureSet (α := α)) :=
  fun _ _ h _ ⟨x, hx, hxy⟩ ↦ ⟨x, h hx, hxy⟩

/-- `unitalUpwardClosureSet` is idempotent. -/
@[simp] theorem unitalUpwardClosureSet_idem (A : Set (WithOne (CommWord α))) :
    unitalUpwardClosureSet (unitalUpwardClosureSet A) = unitalUpwardClosureSet A :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨x, hx, hxy⟩, hyz⟩ ↦ ⟨x, hx, hxy.trans hyz⟩)
    (subset_unitalUpwardClosureSet _)

/-- `unitalUpwardClosureSet` preserves pointwise multiplication on the nose. -/
theorem unitalUpwardClosureSet_mul (A B : Set (WithOne (CommWord α))) :
    unitalUpwardClosureSet (A * B) = unitalUpwardClosureSet A * unitalUpwardClosureSet B := by
  refine Set.Subset.antisymm ?_ ?_
  · intro y ⟨w, hw, hwy⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hw
    obtain ⟨z, hz⟩ := WithOneSubword.iff_exists_mul_right.mp hwy
    refine Set.mem_mul.mpr ⟨u, subset_unitalUpwardClosureSet A hu, v * z,
      ⟨v, hv, WithOneSubword.left_of_mul v z⟩, ?_⟩
    rw [← mul_assoc, hz]
  · intro y hy
    obtain ⟨_, ⟨u, hu, huu'⟩, _, ⟨v, hv, hvv'⟩, rfl⟩ := Set.mem_mul.mp hy
    refine ⟨u * v, Set.mem_mul.mpr ⟨u, hu, v, hv, rfl⟩, ?_⟩
    rw [withOneSubword_iff, withOneToMultiset_mul, withOneToMultiset_mul]
    exact add_le_add huu' hvv'

/-- The unital upward closure of `{1}` is `Set.univ`. -/
@[simp] theorem unitalUpwardClosureSet_one :
    unitalUpwardClosureSet (1 : Set (WithOne (CommWord α))) = Set.univ := by
  ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, Set.mem_one.mpr rfl, WithOneSubword.one_left y⟩⟩

/-- `unitalUpwardClosureSet` is a quantale nucleus on `Set (WithOne (CommWord α))`. -/
theorem unitalUpwardClosureSet_isNucleus :
    Quantale.IsNucleus (unitalUpwardClosureSet (α := α)) :=
  ⟨subset_unitalUpwardClosureSet, unitalUpwardClosureSet_mono, unitalUpwardClosureSet_idem,
    fun A B ↦ (unitalUpwardClosureSet_mul A B).ge⟩

/-- Bundled quantale nucleus `unitalUpwardClosureNucleus` on `Set (WithOne (CommWord α))`. -/
@[expose] def unitalUpwardClosureNucleus (α : Type u) :
    Quantale.Nucleus (Set (WithOne (CommWord α))) :=
  Quantale.Nucleus.ofIsNucleus unitalUpwardClosureSet unitalUpwardClosureSet_isNucleus

/-- The canonical surjective unital quantale homomorphism `unitalUpwardClosure`. -/
@[expose]
def unitalUpwardClosure :
    Quantale.Hom (Set (WithOne (CommWord α))) (UnitalUpwardCommWordQuantale α) where
  toFun A := ⟨unitalUpwardClosureSet A, fun _ _ ⟨x, hx, hxy⟩ hyz ↦ ⟨x, hx, hxy.trans hyz⟩⟩
  map_sSup' S := SetLike.coe_injective <| by
    change unitalUpwardClosureSet (sSup S) =
      ((sSup ((fun A ↦
          (⟨unitalUpwardClosureSet A, _⟩ : UnitalUpwardCommWordQuantale α)) '' S) :
        UnitalUpwardCommWordQuantale α) : Set (WithOne (CommWord α)))
    rw [UnitalUpwardCommWordQuantale.val_sSup, Set.sSup_eq_sUnion]; ext y
    simp only [mem_unitalUpwardClosureSet_iff, Set.mem_sUnion, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨x, ⟨A, hAS, hxA⟩, hxy⟩ ↦ ⟨_, ⟨A, hAS, rfl⟩, x, hxA, hxy⟩,
      fun ⟨_, ⟨A, hAS, rfl⟩, x, hxA, hxy⟩ ↦ ⟨x, ⟨A, hAS, hxA⟩, hxy⟩⟩
  map_mul' A B := SetLike.coe_injective (unitalUpwardClosureSet_mul A B)

/-- Underlying set of `unitalUpwardClosure A` equals `unitalUpwardClosureSet A`. -/
theorem unitalUpwardClosure_def (A : Set (WithOne (CommWord α))) :
    (unitalUpwardClosure A : Set (WithOne (CommWord α))) = unitalUpwardClosureSet A := rfl

/-- Coercion of `unitalUpwardClosure A` to `Set (WithOne (CommWord α))`. -/
@[simp, norm_cast, grind =] theorem coe_unitalUpwardClosure (A : Set (WithOne (CommWord α))) :
    (unitalUpwardClosure A : Set (WithOne (CommWord α))) = unitalUpwardClosureSet A := rfl

/-- Membership characterization for `unitalUpwardClosure A`. -/
@[grind =] theorem mem_unitalUpwardClosure_iff {A : Set (WithOne (CommWord α))}
    {y : WithOne (CommWord α)} :
    y ∈ unitalUpwardClosure A ↔ ∃ x ∈ A, WithOneSubword x y := Iff.rfl

/-- `unitalUpwardClosure` preserves the multiplicative unit `1`. -/
@[simp] theorem unitalUpwardClosure_one :
    unitalUpwardClosure (1 : Set (WithOne (CommWord α))) = 1 :=
  SetLike.coe_injective (unitalUpwardClosureSet_one.trans UnitalUpwardCommWordQuantale.val_one.symm)

/-- Applying `unitalUpwardClosure` to an already upward-closed set leaves it unchanged. -/
@[simp] theorem unitalUpwardClosure_eq_of_mem (U : UnitalUpwardCommWordQuantale α) :
    unitalUpwardClosure (U : Set (WithOne (CommWord α))) = U :=
  UnitalUpwardCommWordQuantale.ext fun _ ↦
    ⟨fun ⟨_, hx, hxy⟩ ↦ U.upward_closed hx hxy, fun hy ↦ ⟨_, hy, WithOneSubword.refl _⟩⟩

/-- `unitalUpwardClosure` is surjective onto `UnitalUpwardCommWordQuantale α`. -/
theorem unitalUpwardClosure_surjective :
    Function.Surjective (unitalUpwardClosure (α := α)) :=
  fun U ↦ ⟨U, unitalUpwardClosure_eq_of_mem U⟩

/-- `fun A ↦ (unitalUpwardClosure A : Set (WithOne (CommWord α)))` satisfies
`Quantale.IsNucleus`. -/
theorem unitalUpwardClosure_isNucleus :
    Quantale.IsNucleus
      (fun A : Set (WithOne (CommWord α)) ↦
        (unitalUpwardClosure A : Set (WithOne (CommWord α)))) :=
  unitalUpwardClosureSet_isNucleus

end UnitalUnitsAndClosure

/-! ### Idempotence classification and the Joyal–Tierney `{⊥, ⊤}` subquantale -/

section IdempotenceClassification

variable {α : Type u}

/-- **Idempotence Classification.** In `UnitalUpwardCommWordQuantale α`, `U * U = U` if and only
if `U = ⊥` or `U = ⊤`. -/
theorem unitalUpwardCommWordQuantale_isIdempotent_iff (U : UnitalUpwardCommWordQuantale α) :
    U * U = U ↔ U = ⊥ ∨ U = ⊤ := by
  classical
  constructor
  · intro hidem
    by_cases hbot : U = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      obtain ⟨x_init, hx_init⟩ := UnitalUpwardCommWordQuantale.ne_bot_iff_nonempty.mp hbot
      have hex : ∃ n : ℕ, ∃ x ∈ U, Multiset.card (withOneToMultiset x) = n :=
        ⟨Multiset.card (withOneToMultiset x_init), x_init, hx_init, rfl⟩
      let n : ℕ := Nat.find hex
      obtain ⟨x₀, hx₀U, hx₀card⟩ := Nat.find_spec hex
      have hn0 : n = 0 := by
        by_contra hnpos
        have hpos : 0 < n := Nat.pos_of_ne_zero hnpos
        have hx₀prod : x₀ ∈ U * U := by rwa [hidem]
        obtain ⟨u, huU, v, hvU, huv⟩ := UnitalUpwardCommWordQuantale.mem_mul.mp hx₀prod
        have hle_u : n ≤ Multiset.card (withOneToMultiset u) := Nat.find_min' hex ⟨u, huU, rfl⟩
        have hle_v : n ≤ Multiset.card (withOneToMultiset v) := Nat.find_min' hex ⟨v, hvU, rfl⟩
        have hsum : Multiset.card (withOneToMultiset u) +
            Multiset.card (withOneToMultiset v) = n := by
          rw [← Multiset.card_add, ← withOneToMultiset_mul, huv, hx₀card]
        omega
      have hm0 : withOneToMultiset x₀ = 0 := Multiset.card_eq_zero.mp (hx₀card.trans hn0)
      have hx₀1 : x₀ = 1 := withOneToMultiset_injective (hm0.trans withOneToMultiset_one.symm)
      exact UnitalUpwardCommWordQuantale.eq_top_iff_one_mem.mpr (hx₀1 ▸ hx₀U)
  · rintro (rfl | rfl)
    · exact Quantale.bot_mul
    · rw [← UnitalUpwardCommWordQuantale.one_eq_top, mul_one]

/-- The two-element idempotent subquantale `{⊥, ⊤}` of `UnitalUpwardCommWordQuantale α`. -/
@[expose]
def unitalUpwardIdempotentSubquantale (α : Type u) :
    Quantale.Subquantale (UnitalUpwardCommWordQuantale α) where
  carrier := {⊥, ⊤}
  sSup_mem' S hS := by
    classical
    by_cases htop : (⊤ : UnitalUpwardCommWordQuantale α) ∈ S
    · right; exact le_antisymm le_top (le_sSup htop)
    · left; refine le_bot_iff.mp (sSup_le fun U hU ↦ ?_)
      rcases hS hU with rfl | rfl
      · exact le_rfl
      · exact (htop hU).elim
  mul_mem' a b ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl Quantale.bot_mul
    · exact Or.inl Quantale.bot_mul
    · exact Or.inl Quantale.mul_bot
    · exact Or.inr (Set.mem_singleton_iff.mpr (by
        rw [← UnitalUpwardCommWordQuantale.one_eq_top, mul_one]))

/-- Underlying carrier set of `unitalUpwardIdempotentSubquantale α` is `{⊥, ⊤}`. -/
@[simp, norm_cast] theorem coe_unitalUpwardIdempotentSubquantale (α : Type u) :
    (unitalUpwardIdempotentSubquantale α : Set (UnitalUpwardCommWordQuantale α)) = {⊥, ⊤} := rfl

/-- Membership in `unitalUpwardIdempotentSubquantale α` characterizes idempotent elements. -/
theorem mem_unitalUpwardIdempotentSubquantale_iff {U : UnitalUpwardCommWordQuantale α} :
    U ∈ unitalUpwardIdempotentSubquantale α ↔ U * U = U := by
  rw [← SetLike.mem_coe, coe_unitalUpwardIdempotentSubquantale, Set.mem_insert_iff,
    Set.mem_singleton_iff, unitalUpwardCommWordQuantale_isIdempotent_iff]

private theorem val_top_idempotentSubquantale (α : Type u) :
    ((⊤ : unitalUpwardIdempotentSubquantale α) : UnitalUpwardCommWordQuantale α) = ⊤ :=
  le_antisymm le_top (Subtype.coe_le_coe.mpr (le_top : (⟨⊤, Or.inr rfl⟩ :
    unitalUpwardIdempotentSubquantale α) ≤ ⊤))

/-- Every element of `unitalUpwardIdempotentSubquantale α` is either `⊥` or `⊤`. -/
theorem unitalUpwardIdempotentSubquantale_eq_bot_or_top
    (x : unitalUpwardIdempotentSubquantale α) : x = ⊥ ∨ x = ⊤ := by
  rcases x.2 with h | h
  · exact Or.inl (Subtype.ext (h.trans (Quantale.Subquantale.val_bot _).symm))
  · exact Or.inr (Subtype.ext (h.trans (val_top_idempotentSubquantale α).symm))

/-- `unitalUpwardIdempotentSubquantale α` is nontrivial. -/
theorem unitalUpwardIdempotentSubquantale_nontrivial (α : Type u) :
    Nontrivial (unitalUpwardIdempotentSubquantale α) :=
  ⟨⟨⊥, ⟨⊤, Or.inr rfl⟩, fun h ↦
    bot_ne_top (α := UnitalUpwardCommWordQuantale α) (congrArg Subtype.val h)⟩⟩

/-- `unitalUpwardIdempotentSubquantale α` is a simple quantale. -/
theorem unitalUpwardIdempotentSubquantale_isSimple (α : Type u) :
    Quantale.IsSimple (unitalUpwardIdempotentSubquantale α) :=
  Quantale.isSimple_of_forall_eq_bot_or_top unitalUpwardIdempotentSubquantale_eq_bot_or_top

/-- Unital monoid structure on `unitalUpwardIdempotentSubquantale α` with `1 = ⊤`. -/
@[expose, instance_reducible]
noncomputable def unitalUpwardIdempotentSubquantaleMonoid (α : Type u) :
    Monoid (unitalUpwardIdempotentSubquantale α) where
  mul := (· * ·)
  mul_assoc := mul_assoc
  one := ⊤
  one_mul := fun x ↦ Subtype.ext <| by
    change (⊤ : unitalUpwardIdempotentSubquantale α).1 * x.1 = x.1
    rw [val_top_idempotentSubquantale, ← UnitalUpwardCommWordQuantale.one_eq_top, one_mul]
  mul_one := fun x ↦ Subtype.ext <| by
    change x.1 * (⊤ : unitalUpwardIdempotentSubquantale α).1 = x.1
    rw [val_top_idempotentSubquantale, ← UnitalUpwardCommWordQuantale.one_eq_top, mul_one]

/-- Every element of `unitalUpwardIdempotentSubquantale α` is idempotent. -/
theorem unitalUpwardIdempotentSubquantale_mul_self (x : unitalUpwardIdempotentSubquantale α) :
    x * x = x := by
  rcases unitalUpwardIdempotentSubquantale_eq_bot_or_top x with rfl | rfl
  · exact Quantale.bot_mul
  · exact Subtype.ext <| by
      rw [Quantale.Subquantale.val_mul, val_top_idempotentSubquantale,
        ← UnitalUpwardCommWordQuantale.one_eq_top, mul_one]

/-- **Joyal–Tierney Frame Structure** on the two-element idempotent subquantale `{⊥, ⊤}`. -/
@[instance_reducible]
noncomputable def unitalUpwardIdempotentSubquantaleFrame (α : Type u) :
    Order.Frame (unitalUpwardIdempotentSubquantale α) :=
  @Quantale.frameOfIdempotentUnitalQuantale (unitalUpwardIdempotentSubquantale α)
    (unitalUpwardIdempotentSubquantaleMonoid α) inferInstance
    { mul_sSup_distrib := fun _ _ ↦ mul_sSup_distrib,
      sSup_mul_distrib := fun _ _ ↦ sSup_mul_distrib }
    unitalUpwardIdempotentSubquantale_mul_self rfl

end IdempotenceClassification

/-! ### Two-generator commutative-word power quantale witness -/

section TwoLetterWitness

/-- Concrete two-generator (`0, 1 : Fin 2`) witness verifying commutativity, 3-element binomial
square, `Finset.sup` distributivity, non-unitality of `Set (CommWord (Fin 2))`, two-sided unit
laws on `Set (WithOne (CommWord (Fin 2)))` and `UnitalUpwardCommWordQuantale (Fin 2)`, and
nontrivial non-idempotence of `unitalUpwardClosure {↑a}`. -/
private theorem twoLetterCommWord_powerQuantale_witness :
    let a : CommWord (Fin 2) := CommWord.of 0
    let b : CommWord (Fin 2) := CommWord.of 1
    let S : Set (CommWord (Fin 2)) := ({a} : Set (CommWord (Fin 2))) ⊔ {b}
    let Ua : UnitalUpwardCommWordQuantale (Fin 2) :=
      unitalUpwardClosure ({(a : WithOne (CommWord (Fin 2)))} : Set (WithOne (CommWord (Fin 2))))
    ({a} : Set (CommWord (Fin 2))) * {b} = {b} * {a} ∧
      S * S = {a * a, a * b, b * b} ∧
      ({a * a, a * b, b * b} : Finset (CommWord (Fin 2))).card = 3 ∧
      ({a} : Set (CommWord (Fin 2))) *
          (Finset.univ : Finset (Fin 2)).sup (fun i ↦ ({CommWord.of i} : Set (CommWord (Fin 2)))) =
        (Finset.univ : Finset (Fin 2)).sup
          (fun i ↦ ({a} : Set (CommWord (Fin 2))) * {CommWord.of i}) ∧
      (¬ ∃ E : Set (CommWord (Fin 2)), Quantale.IsLeftUnit E) ∧
      Quantale.IsTwoSidedUnit (1 : Set (WithOne (CommWord (Fin 2)))) ∧
      Quantale.IsTwoSidedUnit (1 : UnitalUpwardCommWordQuantale (Fin 2)) ∧
      (1 : UnitalUpwardCommWordQuantale (Fin 2)) = ⊤ ∧
      Ua ≠ ⊥ ∧ Ua ≠ ⊤ ∧ Ua * Ua ≠ Ua := by
  intro a b S Ua
  have haa_cnt : Multiset.count (0 : Fin 2) (a * a).toMultiset = 2 := by
    simp [a, CommWord.toMultiset_mul]
  have hab_cnt : Multiset.count (0 : Fin 2) (a * b).toMultiset = 1 := by
    simp [a, b, CommWord.toMultiset_mul]
  have hbb_cnt : Multiset.count (0 : Fin 2) (b * b).toMultiset = 0 := by
    simp [b, CommWord.toMultiset_mul]
  have haa_ab : a * a ≠ a * b := fun h ↦ by
    have := congrArg (fun w : CommWord (Fin 2) ↦ Multiset.count 0 w.toMultiset) h; omega
  have haa_bb : a * a ≠ b * b := fun h ↦ by
    have := congrArg (fun w : CommWord (Fin 2) ↦ Multiset.count 0 w.toMultiset) h; omega
  have hab_bb : a * b ≠ b * b := fun h ↦ by
    have := congrArg (fun w : CommWord (Fin 2) ↦ Multiset.count 0 w.toMultiset) h; omega
  have hsq : S * S = {a * a, a * b, b * b} := by
    have hba : b * a = a * b := mul_comm b a
    dsimp only [S]
    rw [commWord_sup_mul_distributive, commWord_mul_sup_distributive,
      commWord_mul_sup_distributive, Set.singleton_mul_singleton, Set.singleton_mul_singleton,
      Set.singleton_mul_singleton, Set.singleton_mul_singleton, hba]
    ext w; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
  have hcard : ({a * a, a * b, b * b} : Finset (CommWord (Fin 2))).card = 3 := by
    have h1 : a * a ∉ ({a * b, b * b} : Finset (CommWord (Fin 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨haa_ab, haa_bb⟩
    have h2 : a * b ∉ ({b * b} : Finset (CommWord (Fin 2))) := by
      simp only [Finset.mem_singleton]; exact hab_bb
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hUa_ne_bot : Ua ≠ ⊥ := fun h ↦ by
    have hmem : (a : WithOne (CommWord (Fin 2))) ∈ Ua :=
      mem_unitalUpwardClosure_iff.mpr ⟨a, Set.mem_singleton _, WithOneSubword.refl _⟩
    rw [h] at hmem; exact hmem
  have hUa_ne_top : Ua ≠ ⊤ := fun h ↦ by
    have h1 : (1 : WithOne (CommWord (Fin 2))) ∈ Ua := h ▸ trivial
    obtain ⟨x, hx, hx1⟩ := mem_unitalUpwardClosure_iff.mp h1
    rw [Set.mem_singleton_iff.mp hx, withOneSubword_iff, withOneToMultiset_coe,
      withOneToMultiset_one] at hx1
    have hpos : 0 < Multiset.card a.toMultiset := a.card_toMultiset_pos
    have hle0 : Multiset.card a.toMultiset ≤ 0 := by simpa using Multiset.card_le_card hx1
    omega
  have hUa_not_idem : Ua * Ua ≠ Ua := by
    rw [ne_eq, unitalUpwardCommWordQuantale_isIdempotent_iff]
    rintro (h | h)
    · exact hUa_ne_bot h
    · exact hUa_ne_top h
  refine ⟨mul_comm _ _, hsq, hcard,
    commWord_finsetSup_distributive_simp Finset.univ {a} _,
    not_exists_isLeftUnit_set_commWord, commWord_withOne_isTwoSidedUnit_one,
    unitalUpwardCommWordQuantale_isTwoSidedUnit_one, UnitalUpwardCommWordQuantale.one_eq_top,
    hUa_ne_bot, hUa_ne_top, hUa_not_idem⟩

end TwoLetterWitness

end PaperLib.Order.DistributiveLattice
