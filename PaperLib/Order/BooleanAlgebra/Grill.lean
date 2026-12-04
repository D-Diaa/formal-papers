/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import Mathlib.Order.Atoms
public import Mathlib.Order.Irreducible

import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Inclusion-Ordered Stacks and Choquet–Thron Boolean Grills

This module develops inclusion-ordered upward-closed subsets (`Order.Stack`) on preorders and
partial orders, contrasting them with reverse-inclusion upper sets (`UpperSet`), together with
Choquet–Thron proper grills (`BooleanAlgebra.IsGrill`, `BooleanAlgebra.Grill`) on Boolean algebras,
their complement anti-isomorphism with proper order ideals, Vakarelov's Grill Lemma, Thron's
ultrafilter-union characterization, the characterization of grills as the non-bottom meet-prime
elements of `Order.Stack B`, and a concrete non-filter grill witness on `Bool × Bool`. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Order.Stack`, `Order.Stack.instCompleteLattice`, `Order.Stack.instCompletelyDistribLattice`,
  `Order.Stack.orderIsoUpperSetDual`: inclusion-ordered stacks on a preorder `P`, their completely
  distributive lattice structure under `⊆`, and `Order.Stack P ≃o (UpperSet P)ᵒᵈ`.
- `Order.Stack.principal`, `Order.Stack.ofSet`: principal and subset-generated stacks.
- `BooleanAlgebra.IsGrill`, `BooleanAlgebra.Grill`, `BooleanAlgebra.Grill.toStack`: Choquet–Thron
  proper grills on a Boolean algebra `B`, bundled poset `BooleanAlgebra.Grill B`, and forgetful
  embedding into `Order.Stack B`.
- `BooleanAlgebra.IsGrill.complIdeal`, `BooleanAlgebra.Grill.orderIsoProperIdealDual`: complement
  proper order ideal and Thron's anti-isomorphism `Grill B ≃o {I : Order.Ideal B // I.IsProper}ᵒᵈ`.

## Main results

- `Order.Stack.top_mem_of_ne_bot`, `Order.Stack.infPrime_bot`, `Order.Stack.isAtom_principal_top`,
  `Order.Stack.isAtom_iff`: top-element membership, meet-primality of `⊥`, and unique-atom
  characterization `{⊤}` on a partial order with top.
- `BooleanAlgebra.IsGrill.of_isUltrafilter`, `BooleanAlgebra.isGrill_iff_exists_proper_ideal`:
  inclusion of ultrafilters and complement characterization via proper ideals.
- `BooleanAlgebra.IsGrill.exists_ultrafilter_subset`,
  `BooleanAlgebra.IsGrill.exists_ultrafilter_mem`, `BooleanAlgebra.IsGrill.eq_biUnion_ultrafilters`,
  `BooleanAlgebra.isGrill_iUnion`, `BooleanAlgebra.isGrill_sUnion`,
  `BooleanAlgebra.isGrill_iUnion_of_isUltrafilter`,
  `BooleanAlgebra.isGrill_sUnion_of_isUltrafilter`: Vakarelov's Grill Lemma and Thron's
  ultrafilter-union theorem.
- `Order.Stack.infPrime_iff_eq_bot_or_isGrill`, `BooleanAlgebra.isGrill_iff_infPrime_and_ne_bot`:
  meet-prime characterization of grills in `Order.Stack B`.
- `BooleanAlgebra.not_isGrill_empty`, `BooleanAlgebra.not_isGrill_univ`,
  `BooleanAlgebra.isGrill_bool_prod_union_ici`, `BooleanAlgebra.inf_notMem_bool_prod_union_ici`,
  `BooleanAlgebra.not_isPFilter_bool_prod_union_ici`: boundary sharpness and non-filter grill
  witness on `Bool × Bool`.

## References

* G. Choquet, *Sur les notions de filtre et de grille*, C. R. Acad. Sci. Paris 224 (1947),
  171–173.
* W. J. Thron, *Proximity structures and grills*, Math. Ann. 206 (1973), 35–62,
  `doi:10.1007/bf01431527`.
* E. Harzheim, *Ordered Sets*, Advances in Mathematics 7, Springer (2005), Theorem 8.2.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley], 2nd ed.,
  Cambridge University Press (2002), `doi:10.1017/cbo9780511809088`, ISBN 0-521-78451-4, MR1902334.

## Tags

stack, upper set, Boolean algebra, grill, ultrafilter, order ideal, meet-prime
-/

public section

/-! ### Inclusion-ordered stacks on preorders and partial orders -/

namespace Order

/-- An inclusion-ordered *stack* on a preorder `P` is an upward-closed subset `carrier : Set P`,
ordered by set inclusion `U ≤ V ↔ (U : Set P) ⊆ V` (dual to `UpperSet P`, which is ordered by
reverse inclusion). -/
structure Stack (P : Type*) [Preorder P] where
  /-- The underlying subset of `P`. -/
  carrier : Set P
  /-- Upward closure of `carrier`. -/
  upper' : IsUpperSet carrier

namespace Stack

section Preorder

variable {P : Type*} [Preorder P]

/-- `SetLike` membership of elements of `P` in a stack `Order.Stack P`. -/
instance instSetLike : SetLike (Stack P) P where
  coe := Stack.carrier
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by congr

/-- Extensionality of stacks via pointwise membership. -/
@[ext]
theorem ext {U V : Stack P} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  SetLike.ext h

/-- The underlying `carrier` set of a stack equals its `SetLike` coercion. -/
@[simp]
theorem carrier_eq_coe (U : Stack P) : U.carrier = U := rfl

/-- Membership in `Stack.mk s hs` reduces to membership in `s`. -/
@[simp, grind =]
theorem mem_mk {s : Set P} {hs : IsUpperSet s} {x : P} :
    x ∈ (⟨s, hs⟩ : Stack P) ↔ x ∈ s := Iff.rfl

/-- Coercing `Stack.mk s hs` to `Set P` yields `s`. -/
@[simp, norm_cast]
theorem coe_mk (s : Set P) (hs : IsUpperSet s) : ((⟨s, hs⟩ : Stack P) : Set P) = s := rfl

/-- The underlying set of any `U : Order.Stack P` is upward-closed. -/
@[simp]
theorem upper (U : Stack P) : IsUpperSet (U : Set P) := U.upper'

/-- Coercion to `Set P` is injective on `Order.Stack P`. -/
theorem coe_inj {U V : Stack P} : (U : Set P) = V ↔ U = V := SetLike.coe_set_eq

/-- Upward closure of membership in `U : Order.Stack P`. -/
theorem mem_of_le {U : Stack P} {x y : P} (hxy : x ≤ y) (hx : x ∈ U) : y ∈ U :=
  U.upper hxy hx

/-- Binary join on `Order.Stack P` is set union. -/
instance instMax : Max (Stack P) :=
  ⟨fun U V ↦ ⟨U ∪ V, U.upper.union V.upper⟩⟩

/-- Binary meet on `Order.Stack P` is set intersection. -/
instance instMin : Min (Stack P) :=
  ⟨fun U V ↦ ⟨U ∩ V, U.upper.inter V.upper⟩⟩

/-- Least stack on `P` is the empty set `∅`. -/
instance instBot : Bot (Stack P) :=
  ⟨⟨∅, isUpperSet_empty⟩⟩

/-- Greatest stack on `P` is the whole carrier `Set.univ`. -/
instance instTop : Top (Stack P) :=
  ⟨⟨Set.univ, isUpperSet_univ⟩⟩

/-- Arbitrary supremum on `Order.Stack P` is set union. -/
instance instSupSet : SupSet (Stack P) :=
  ⟨fun S ↦ ⟨⋃ U ∈ S, (U : Set P), isUpperSet_iUnion₂ fun U _ ↦ U.upper⟩⟩

/-- Arbitrary infimum on `Order.Stack P` is set intersection. -/
instance instInfSet : InfSet (Stack P) :=
  ⟨fun S ↦ ⟨⋂ U ∈ S, (U : Set P), isUpperSet_iInter₂ fun U _ ↦ U.upper⟩⟩

/-- Inclusion-ordered partial order on `Order.Stack P`. -/
instance instPartialOrder : PartialOrder (Stack P) :=
  PartialOrder.lift (SetLike.coe : Stack P → Set P) SetLike.coe_injective

/-- `IsConcreteLE` instance identifying `≤` on `Order.Stack P` with subset inclusion. -/
instance instIsConcreteLE : IsConcreteLE (Stack P) P where
  le_iff := Iff.rfl

/-- Inclusion-ordered complete lattice structure on `Order.Stack P`. -/
instance instCompleteLattice : CompleteLattice (Stack P) :=
  SetLike.coe_injective.completeLattice _
    .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

/-- Complete distributivity of `Order.Stack P` inherited from `Set P` under inclusion. -/
instance instCompletelyDistribLattice : CompletelyDistribLattice (Stack P) :=
  .ofMinimalAxioms <|
    SetLike.coe_injective.completelyDistribLatticeMinimalAxioms .of _
      (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Default inhabitant `⊥ = ∅` of `Order.Stack P`. -/
instance instInhabited : Inhabited (Stack P) := ⟨⊥⟩

/-- Definitional characterization of the inclusion order `U ≤ V` on `Order.Stack P`. -/
theorem le_def {U V : Stack P} : U ≤ V ↔ (U : Set P) ⊆ V := Iff.rfl

/-- The underlying set of the bottom stack `⊥` is `∅`. -/
@[simp, norm_cast]
theorem coe_bot : ((⊥ : Stack P) : Set P) = ∅ := rfl

/-- The underlying set of the top stack `⊤` is `Set.univ`. -/
@[simp, norm_cast]
theorem coe_top : ((⊤ : Stack P) : Set P) = Set.univ := rfl

/-- The underlying set of a binary join `U ⊔ V` of stacks is `U ∪ V`. -/
@[simp, norm_cast]
theorem coe_sup (U V : Stack P) : (↑(U ⊔ V) : Set P) = (U : Set P) ∪ V := rfl

/-- The underlying set of a binary meet `U ⊓ V` of stacks is `U ∩ V`. -/
@[simp, norm_cast]
theorem coe_inf (U V : Stack P) : (↑(U ⊓ V) : Set P) = (U : Set P) ∩ V := rfl

/-- The underlying set of `sSup S` for a set of stacks is the union of its members. -/
@[simp, norm_cast]
theorem coe_sSup (S : Set (Stack P)) : (↑(sSup S) : Set P) = ⋃ U ∈ S, (U : Set P) := rfl

/-- The underlying set of `sInf S` for a set of stacks is the intersection of its members. -/
@[simp, norm_cast]
theorem coe_sInf (S : Set (Stack P)) : (↑(sInf S) : Set P) = ⋂ U ∈ S, (U : Set P) := rfl

/-- The underlying set of an indexed supremum `⨆ i, f i` of stacks is `⋃ i, f i`. -/
@[simp, norm_cast]
theorem coe_iSup {ι : Sort*} (f : ι → Stack P) :
    (↑(⨆ i, f i) : Set P) = ⋃ i, (f i : Set P) := by
  simp [iSup]

/-- The underlying set of an indexed infimum `⨅ i, f i` of stacks is `⋂ i, f i`. -/
@[simp, norm_cast]
theorem coe_iInf {ι : Sort*} (f : ι → Stack P) :
    (↑(⨅ i, f i) : Set P) = ⋂ i, (f i : Set P) := by
  simp [iInf]

/-- A stack has empty underlying set if and only if it equals `⊥`. -/
@[simp, norm_cast]
theorem coe_eq_empty {U : Stack P} : (U : Set P) = ∅ ↔ U = ⊥ := by
  simp [SetLike.ext'_iff]

/-- A stack has universal underlying set if and only if it equals `⊤`. -/
@[simp, norm_cast]
theorem coe_eq_univ {U : Stack P} : (U : Set P) = Set.univ ↔ U = ⊤ := by
  simp [SetLike.ext'_iff]

/-- Characterization of `U = ⊥` in `Order.Stack P` via emptiness of the underlying set. -/
theorem eq_bot_iff {U : Stack P} : U = ⊥ ↔ (U : Set P) = ∅ :=
  coe_eq_empty.symm

/-- Characterization of `U = ⊤` in `Order.Stack P` via universality of the underlying set. -/
theorem eq_top_iff {U : Stack P} : U = ⊤ ↔ (U : Set P) = Set.univ :=
  coe_eq_univ.symm

/-- A stack has nonempty underlying set if and only if it is distinct from `⊥`. -/
@[simp, norm_cast]
theorem coe_nonempty {U : Stack P} : (U : Set P).Nonempty ↔ U ≠ ⊥ :=
  Set.nonempty_iff_ne_empty.trans coe_eq_empty.not

/-- No element belongs to the bottom stack `⊥`. -/
@[simp]
theorem notMem_bot {x : P} : x ∉ (⊥ : Stack P) := id

/-- Every element belongs to the top stack `⊤`. -/
@[simp]
theorem mem_top {x : P} : x ∈ (⊤ : Stack P) := trivial

/-- Membership in the binary join `U ⊔ V` of two stacks. -/
@[simp, grind =]
theorem mem_sup_iff {U V : Stack P} {x : P} : x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl

/-- Membership in the binary meet `U ⊓ V` of two stacks. -/
@[simp, grind =]
theorem mem_inf_iff {U V : Stack P} {x : P} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

/-- Membership in the supremum `sSup S` of a set of stacks. -/
@[simp, grind =]
theorem mem_sSup_iff {S : Set (Stack P)} {x : P} : x ∈ sSup S ↔ ∃ U ∈ S, x ∈ U :=
  Set.mem_iUnion₂.trans <| by simp only [exists_prop, SetLike.mem_coe]

/-- Membership in the infimum `sInf S` of a set of stacks. -/
@[simp, grind =]
theorem mem_sInf_iff {S : Set (Stack P)} {x : P} : x ∈ sInf S ↔ ∀ U ∈ S, x ∈ U :=
  Set.mem_iInter₂

/-- Membership in an indexed supremum `⨆ i, f i` of stacks. -/
@[simp, grind =]
theorem mem_iSup_iff {ι : Sort*} {f : ι → Stack P} {x : P} :
    (x ∈ ⨆ i, f i) ↔ ∃ i, x ∈ f i := by
  rw [← SetLike.mem_coe, coe_iSup]
  exact Set.mem_iUnion

/-- Membership in an indexed infimum `⨅ i, f i` of stacks. -/
@[simp, grind =]
theorem mem_iInf_iff {ι : Sort*} {f : ι → Stack P} {x : P} :
    (x ∈ ⨅ i, f i) ↔ ∀ i, x ∈ f i := by
  rw [← SetLike.mem_coe, coe_iInf]
  exact Set.mem_iInter

variable (P) in
/-- Canonical order isomorphism `Order.Stack P ≃o (UpperSet P)ᵒᵈ` identifying inclusion-ordered
stacks with the order dual of reverse-inclusion upper sets. -/
@[expose]
def orderIsoUpperSetDual : Stack P ≃o (UpperSet P)ᵒᵈ where
  toFun U := OrderDual.toDual (⟨(U : Set P), U.upper⟩ : UpperSet P)
  invFun U := ⟨((OrderDual.ofDual U : UpperSet P) : Set P), (OrderDual.ofDual U).upper⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable (P) in
/-- Definitional unfolding of `Order.Stack.orderIsoUpperSetDual`. -/
theorem orderIsoUpperSetDual_def (U : Stack P) :
    orderIsoUpperSetDual P U = OrderDual.toDual (⟨(U : Set P), U.upper⟩ : UpperSet P) := rfl

/-- Evaluation of `Order.Stack.orderIsoUpperSetDual` on a stack `U`. -/
@[simp, grind =]
theorem orderIsoUpperSetDual_apply (U : Stack P) :
    orderIsoUpperSetDual P U = OrderDual.toDual (⟨(U : Set P), U.upper⟩ : UpperSet P) := rfl

/-- Evaluation of `(Order.Stack.orderIsoUpperSetDual P).symm` on an element of `(UpperSet P)ᵒᵈ`. -/
@[simp, grind =]
theorem orderIsoUpperSetDual_symm_apply (U : (UpperSet P)ᵒᵈ) :
    (orderIsoUpperSetDual P).symm U =
      ⟨((OrderDual.ofDual U : UpperSet P) : Set P), (OrderDual.ofDual U).upper⟩ := rfl

/-- The principal stack $[x) = \{y \in P \mid x \le y\}$ generated by `x : P`. -/
@[expose]
def principal (x : P) : Stack P :=
  ⟨Set.Ici x, IsUpperSet.Ici x⟩

/-- Definitional unfolding of `Order.Stack.principal`. -/
theorem principal_def (x : P) : principal x = ⟨Set.Ici x, IsUpperSet.Ici x⟩ := rfl

/-- The underlying set of the principal stack `Order.Stack.principal x` is `Set.Ici x`. -/
@[simp, norm_cast]
theorem coe_principal (x : P) : (principal x : Set P) = Set.Ici x := rfl

/-- Membership in `Order.Stack.principal x` is `x ≤ y`. -/
@[simp, grind =]
theorem mem_principal {x y : P} : y ∈ principal x ↔ x ≤ y := Iff.rfl

/-- `Order.Stack.principal x` is bounded above by `U` if and only if `x ∈ U`. -/
@[simp, grind =]
theorem principal_le_iff {x : P} {U : Stack P} : principal x ≤ U ↔ x ∈ U :=
  ⟨fun h ↦ h (le_refl x), fun hx _ hxy ↦ U.upper hxy hx⟩

/-- The stack ${\uparrow} M = \{y \in P \mid \exists x \in M,\; x \le y\}$ generated by an
arbitrary subset `M : Set P`. -/
@[expose]
def ofSet (M : Set P) : Stack P where
  carrier := {y : P | ∃ x ∈ M, x ≤ y}
  upper' _ _ hxy := fun ⟨z, hz, hzx⟩ ↦ ⟨z, hz, hzx.trans hxy⟩

/-- Definitional unfolding of `Order.Stack.ofSet`. -/
theorem ofSet_def (M : Set P) :
    ofSet M = ⟨{y : P | ∃ x ∈ M, x ≤ y},
      fun _ _ hxy ⟨z, hz, hzx⟩ ↦ ⟨z, hz, hzx.trans hxy⟩⟩ := rfl

/-- The underlying set of `Order.Stack.ofSet M` is `{y : P | ∃ x ∈ M, x ≤ y}`. -/
@[simp, norm_cast]
theorem coe_ofSet (M : Set P) : (ofSet M : Set P) = {y : P | ∃ x ∈ M, x ≤ y} := rfl

/-- Membership in `Order.Stack.ofSet M` means sitting above some element of `M`. -/
@[simp, grind =]
theorem mem_ofSet {M : Set P} {y : P} : y ∈ ofSet M ↔ ∃ x ∈ M, x ≤ y := Iff.rfl

/-- Every subset `M : Set P` is contained in the stack `Order.Stack.ofSet M` it generates. -/
theorem subset_ofSet (M : Set P) : M ⊆ (ofSet M : Set P) :=
  fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- `Order.Stack.ofSet M` is the least stack containing `M`. -/
@[simp, grind =]
theorem ofSet_le_iff {M : Set P} {U : Stack P} : ofSet M ≤ U ↔ M ⊆ (U : Set P) :=
  ⟨fun h ↦ (subset_ofSet M).trans h, fun h _ ⟨_, hz, hzy⟩ ↦ U.upper hzy (h hz)⟩

/-- `Order.Stack.ofSet M` has underlying set `M` if and only if `M` is upward-closed. -/
theorem ofSet_eq_self_iff {M : Set P} : (ofSet M : Set P) = M ↔ IsUpperSet M :=
  ⟨fun h ↦ h ▸ (ofSet M).upper,
    fun hM ↦ Set.Subset.antisymm (fun _ ⟨_, hz, hzy⟩ ↦ hM hzy hz) (subset_ofSet M)⟩

/-- The stack generated by a singleton `{x}` is `Order.Stack.principal x`. -/
@[simp]
theorem ofSet_singleton (x : P) : ofSet ({x} : Set P) = principal x := by
  ext y
  simp

end Preorder

section OrderTop

variable {P : Type*} [Preorder P] [OrderTop P]

/-- Every non-bottom stack on a preorder with top contains `⊤`. -/
theorem top_mem_of_ne_bot {U : Stack P} (hU : U ≠ ⊥) : (⊤ : P) ∈ U := by
  obtain ⟨x, hx⟩ := coe_nonempty.mpr hU
  exact U.upper (OrderTop.le_top x) hx

variable (P) in
/-- On any preorder with top, the empty stack `⊥` is meet-prime in `Order.Stack P`. -/
theorem infPrime_bot : InfPrime (⊥ : Stack P) := by
  refine ⟨fun hmax ↦ notMem_bot (hmax bot_le (mem_top (x := (⊤ : P)))), fun V W hVW ↦ ?_⟩
  rw [or_iff_not_imp_left]
  intro hV
  have hVne : V ≠ ⊥ := fun h ↦ hV (h ▸ le_rfl)
  by_contra hW
  have hWne : W ≠ ⊥ := fun h ↦ hW (h ▸ le_rfl)
  exact notMem_bot (hVW ⟨top_mem_of_ne_bot hVne, top_mem_of_ne_bot hWne⟩)

end OrderTop

section PartialOrderTop

variable {P : Type*} [PartialOrder P] [OrderTop P]

/-- On a partial order with top, `Order.Stack.principal ⊤` (`{⊤}`) is an atom of
`Order.Stack P`. -/
theorem isAtom_principal_top : IsAtom (principal (⊤ : P)) := by
  refine ⟨?_, fun V hV ↦ ?_⟩
  · intro h
    exact notMem_bot (h ▸ mem_principal.mpr (le_refl (⊤ : P)))
  · by_contra hVne
    exact hV.not_ge (principal_le_iff.mpr (top_mem_of_ne_bot hVne))

/-- Unique-atom theorem for stacks: on a partial order with top, `U : Order.Stack P` is an atom if
and only if its underlying set is `{⊤}`. -/
@[simp, grind =]
theorem isAtom_iff {U : Stack P} : IsAtom U ↔ (U : Set P) = {⊤} := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · have hle : principal (⊤ : P) ≤ U := principal_le_iff.mpr (top_mem_of_ne_bot hU.ne_bot)
    have heq : principal (⊤ : P) = U :=
      (hU.le_iff_eq isAtom_principal_top.ne_bot).mp hle
    rw [← heq, coe_principal, Set.Ici_top]
  · have heq : U = principal (⊤ : P) := by
      apply SetLike.ext'
      rw [hU, coe_principal, Set.Ici_top]
    exact heq ▸ isAtom_principal_top

end PartialOrderTop

end Stack

end Order

/-! ### Choquet–Thron Boolean grills -/

namespace BooleanAlgebra

section GrillBasic

variable {B : Type*} [BooleanAlgebra B]

/-- A *Choquet–Thron grill* (proper grill) on a Boolean algebra `B` is a nonempty upward-closed
subset `G : Set B` omitting `⊥` and satisfying join-primality
`a ⊔ b ∈ G → a ∈ G ∨ b ∈ G`. -/
class IsGrill (G : Set B) : Prop where
  /-- A grill is nonempty. -/
  nonempty : G.Nonempty
  /-- A grill omits the bottom element `⊥`. -/
  bot_notMem : (⊥ : B) ∉ G
  /-- A grill is upward-closed. -/
  isUpperSet : IsUpperSet G
  /-- Join-primality: if `a ⊔ b ∈ G`, then `a ∈ G` or `b ∈ G`. -/
  mem_or_mem_of_sup_mem : ∀ ⦃a b : B⦄, a ⊔ b ∈ G → a ∈ G ∨ b ∈ G

attribute [simp] IsGrill.bot_notMem

/-- Definitional characterization of `BooleanAlgebra.IsGrill`. -/
@[grind =]
theorem isGrill_iff {G : Set B} :
    IsGrill G ↔
      G.Nonempty ∧ (⊥ : B) ∉ G ∧ IsUpperSet G ∧ ∀ ⦃a b : B⦄, a ⊔ b ∈ G → a ∈ G ∨ b ∈ G :=
  ⟨fun h ↦ ⟨h.nonempty, h.bot_notMem, h.isUpperSet, h.mem_or_mem_of_sup_mem⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Characterization of `BooleanAlgebra.IsGrill` replacing `G.Nonempty` with `⊤ ∈ G`. -/
theorem isGrill_iff_top_mem {G : Set B} :
    IsGrill G ↔
      (⊤ : B) ∈ G ∧ (⊥ : B) ∉ G ∧ IsUpperSet G ∧ ∀ a b : B, a ⊔ b ∈ G → a ∈ G ∨ b ∈ G := by
  rw [isGrill_iff]
  refine ⟨fun ⟨⟨x, hx⟩, hbot, hup, hsup⟩ ↦
      ⟨hup (OrderTop.le_top x) hx, hbot, hup, fun a b ↦ @hsup a b⟩,
    fun ⟨htop, hbot, hup, hsup⟩ ↦ ⟨⟨⊤, htop⟩, hbot, hup, fun a b ↦ hsup a b⟩⟩

namespace IsGrill

/-- Every grill on a Boolean algebra contains `⊤`. -/
@[simp]
theorem top_mem {G : Set B} [IsGrill G] : (⊤ : B) ∈ G := by
  obtain ⟨x, hx⟩ := IsGrill.nonempty (G := G)
  exact IsGrill.isUpperSet (OrderTop.le_top x) hx

/-- Upward closure of membership in a grill. -/
theorem mem_of_le {G : Set B} [IsGrill G] {a b : B} (hab : a ≤ b) (ha : a ∈ G) : b ∈ G :=
  IsGrill.isUpperSet hab ha

/-- Every grill is distinct from `∅`. -/
theorem ne_empty {G : Set B} [IsGrill G] : G ≠ ∅ :=
  (IsGrill.nonempty (G := G)).ne_empty

/-- Every grill is distinct from `Set.univ`. -/
theorem ne_univ {G : Set B} [IsGrill G] : G ≠ Set.univ :=
  fun h ↦ IsGrill.bot_notMem (G := G) (h ▸ Set.mem_univ ⊥)

/-- Every element of a grill is nonzero (`≠ ⊥`). -/
theorem ne_bot_of_mem {G : Set B} [IsGrill G] {a : B} (ha : a ∈ G) : a ≠ ⊥ :=
  fun h ↦ IsGrill.bot_notMem (G := G) (h ▸ ha)

/-- Join-primality equivalence for a grill: `a ⊔ b ∈ G ↔ a ∈ G ∨ b ∈ G`. -/
@[simp, grind =]
theorem sup_mem_iff {G : Set B} [IsGrill G] {a b : B} : a ⊔ b ∈ G ↔ a ∈ G ∨ b ∈ G :=
  ⟨fun h ↦ IsGrill.mem_or_mem_of_sup_mem h,
    fun h ↦ h.elim (IsGrill.isUpperSet le_sup_left) (IsGrill.isUpperSet le_sup_right)⟩

/-- Finite-supremum membership equivalence for a grill: `s.sup f ∈ G ↔ ∃ i ∈ s, f i ∈ G`. -/
@[simp, grind =]
theorem finset_sup_mem_iff {G : Set B} [IsGrill G] {ι : Type*} {s : Finset ι} {f : ι → B} :
    s.sup f ∈ G ↔ ∃ i ∈ s, f i ∈ G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp [ih]

/-- Every Boolean ultrafilter `F : Order.PFilter B` is a Choquet–Thron grill. -/
theorem of_isUltrafilter {F : Order.PFilter B} (hF : F.IsUltrafilter) :
    IsGrill (F : Set B) := by
  have : F.IsPrime := hF.isPrime
  exact
    { nonempty := F.nonempty
      bot_notMem := F.bot_notMem
      isUpperSet := fun _ _ hab ha ↦ F.mem_of_le hab ha
      mem_or_mem_of_sup_mem := fun _ _ hab ↦ (Order.PFilter.sup_mem_iff (P := F)).mp hab }

end IsGrill

variable (B) in
/-- Sharpness: the empty subset `∅` is never a grill on any Boolean algebra `B`. -/
theorem not_isGrill_empty : ¬ IsGrill (∅ : Set B) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

variable (B) in
/-- Sharpness: the universal subset `Set.univ` is never a grill on any Boolean algebra `B`. -/
theorem not_isGrill_univ : ¬ IsGrill (Set.univ : Set B) :=
  fun h ↦ h.bot_notMem (Set.mem_univ ⊥)

end GrillBasic

/-- Bundled Choquet–Thron grill on a Boolean algebra `B`, ordered by set inclusion `⊆`. -/
structure Grill (B : Type*) [BooleanAlgebra B] where
  /-- The underlying subset of `B`. -/
  carrier : Set B
  /-- Proof that `carrier` satisfies `BooleanAlgebra.IsGrill`. -/
  isGrill' : IsGrill carrier

namespace Grill

section GrillAPI

variable {B : Type*} [BooleanAlgebra B]

/-- `SetLike` membership of elements of `B` in `BooleanAlgebra.Grill B`. -/
instance instSetLike : SetLike (Grill B) B where
  coe := Grill.carrier
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by congr

/-- Extensionality of bundled grills via pointwise membership. -/
@[ext]
theorem ext {G₁ G₂ : Grill B} (h : ∀ a, a ∈ G₁ ↔ a ∈ G₂) : G₁ = G₂ :=
  SetLike.ext h

/-- The underlying `carrier` set of a bundled grill equals its `SetLike` coercion. -/
@[simp]
theorem carrier_eq_coe (G : Grill B) : G.carrier = G := rfl

/-- Membership in `Grill.mk s hs` reduces to membership in `s`. -/
@[simp, grind =]
theorem mem_mk {s : Set B} {hs : IsGrill s} {a : B} :
    a ∈ (⟨s, hs⟩ : Grill B) ↔ a ∈ s := Iff.rfl

/-- Coercing `Grill.mk s hs` to `Set B` yields `s`. -/
@[simp, norm_cast]
theorem coe_mk (s : Set B) (hs : IsGrill s) : ((⟨s, hs⟩ : Grill B) : Set B) = s := rfl

/-- Inclusion partial order `G₁ ≤ G₂ ↔ (G₁ : Set B) ⊆ G₂` on `BooleanAlgebra.Grill B`. -/
instance instPartialOrder : PartialOrder (Grill B) :=
  PartialOrder.ofSetLike (Grill B)

/-- Definitional characterization of `G₁ ≤ G₂` on `BooleanAlgebra.Grill B`. -/
theorem le_def {G₁ G₂ : Grill B} : G₁ ≤ G₂ ↔ (G₁ : Set B) ⊆ G₂ := Iff.rfl

/-- Automatic `BooleanAlgebra.IsGrill` instance for the carrier of `G : BooleanAlgebra.Grill B`. -/
instance instIsGrill (G : Grill B) : IsGrill (G : Set B) := G.isGrill'

/-- Every bundled grill contains the top element `⊤`. -/
@[simp]
theorem top_mem (G : Grill B) : (⊤ : B) ∈ G := IsGrill.top_mem (G := (G : Set B))

/-- No bundled grill contains the bottom element `⊥`. -/
@[simp]
theorem bot_notMem (G : Grill B) : (⊥ : B) ∉ G := IsGrill.bot_notMem (G := (G : Set B))

/-- Upward closure of membership in `G : BooleanAlgebra.Grill B`. -/
theorem mem_of_le {G : Grill B} {a b : B} (hab : a ≤ b) (ha : a ∈ G) : b ∈ G :=
  IsGrill.mem_of_le (G := (G : Set B)) hab ha

/-- Join-primality equivalence for a bundled grill: `a ⊔ b ∈ G ↔ a ∈ G ∨ b ∈ G`. -/
@[simp, grind =]
theorem sup_mem_iff {G : Grill B} {a b : B} : a ⊔ b ∈ G ↔ a ∈ G ∨ b ∈ G :=
  IsGrill.sup_mem_iff (G := (G : Set B))

/-- Finite-supremum membership equivalence for a bundled grill. -/
@[simp, grind =]
theorem finset_sup_mem_iff {G : Grill B} {ι : Type*} {s : Finset ι} {f : ι → B} :
    s.sup f ∈ G ↔ ∃ i ∈ s, f i ∈ G :=
  IsGrill.finset_sup_mem_iff (G := (G : Set B))

/-- Forgetful embedding of `BooleanAlgebra.Grill B` into `Order.Stack B`. -/
@[expose]
def toStack (G : Grill B) : Order.Stack B :=
  ⟨G, G.isGrill'.isUpperSet⟩

/-- Definitional unfolding of `BooleanAlgebra.Grill.toStack`. -/
theorem toStack_def (G : Grill B) : G.toStack = ⟨G, G.isGrill'.isUpperSet⟩ := rfl

/-- The underlying set of `G.toStack` equals the underlying set of `G`. -/
@[simp]
theorem coe_toStack (G : Grill B) : (G.toStack : Set B) = G := rfl

/-- Membership in `G.toStack` coincides with membership in `G`. -/
@[simp, grind =]
theorem mem_toStack {G : Grill B} {a : B} : a ∈ G.toStack ↔ a ∈ G := Iff.rfl

/-- `BooleanAlgebra.Grill.toStack` reflects and preserves inclusion order. -/
@[simp, grind =]
theorem toStack_le_toStack {G₁ G₂ : Grill B} : G₁.toStack ≤ G₂.toStack ↔ G₁ ≤ G₂ := Iff.rfl

/-- `BooleanAlgebra.Grill.toStack` is injective. -/
theorem toStack_injective : Function.Injective (toStack (B := B)) :=
  fun _ _ h ↦ SetLike.ext' (congrArg (SetLike.coe : Order.Stack B → Set B) h)

/-- The image of a bundled grill in `Order.Stack B` is never `⊥`. -/
@[simp]
theorem toStack_ne_bot (G : Grill B) : G.toStack ≠ ⊥ := by
  rw [ne_eq, Order.Stack.eq_bot_iff, coe_toStack]
  exact IsGrill.ne_empty

end GrillAPI

end Grill

/-! ### Complement anti-isomorphism with proper order ideals -/

section ProperIdealDuality

variable {B : Type*} [BooleanAlgebra B]

namespace IsGrill

/-- The complement `Gᶜ` of a grill `G` on `B` as an order ideal `Order.Ideal B`. -/
@[expose]
def complIdeal (G : Set B) [IsGrill G] : Order.Ideal B where
  carrier := Gᶜ
  lower' := (IsGrill.isUpperSet (G := G)).compl
  nonempty' := ⟨⊥, IsGrill.bot_notMem (G := G)⟩
  directed' a ha b hb :=
    ⟨a ⊔ b, fun hab ↦ (IsGrill.mem_or_mem_of_sup_mem hab).elim ha hb, le_sup_left, le_sup_right⟩

/-- Definitional unfolding of `BooleanAlgebra.IsGrill.complIdeal` via its carrier. -/
theorem complIdeal_def (G : Set B) [IsGrill G] : (complIdeal G : Set B) = Gᶜ := rfl

/-- Coercing `IsGrill.complIdeal G` to `Set B` yields `Gᶜ`. -/
@[simp, norm_cast]
theorem coe_complIdeal (G : Set B) [IsGrill G] : (complIdeal G : Set B) = Gᶜ := rfl

/-- Membership in `IsGrill.complIdeal G` means non-membership in `G`. -/
@[simp, grind =]
theorem mem_complIdeal {G : Set B} [IsGrill G] {a : B} : a ∈ complIdeal G ↔ a ∉ G := Iff.rfl

/-- For every grill `G` on `B`, its complement ideal `IsGrill.complIdeal G` is proper. -/
instance isProper_complIdeal {G : Set B} [IsGrill G] : (complIdeal G).IsProper :=
  Order.Ideal.isProper_of_notMem (show (⊤ : B) ∉ complIdeal G from not_not.mpr IsGrill.top_mem)

/-- For every proper order ideal `I` of `B`, its complement `(I : Set B)ᶜ` is a grill on `B`. -/
theorem of_isProper_ideal {I : Order.Ideal B} (hI : I.IsProper) : IsGrill (I : Set B)ᶜ where
  nonempty := Set.nonempty_compl.mpr hI.ne_univ
  bot_notMem := not_not.mpr (Order.Ideal.bot_mem I)
  isUpperSet := I.lower.compl
  mem_or_mem_of_sup_mem _ _ hab := by
    by_contra! h
    exact hab (I.sup_mem (not_not.mp h.1) (not_not.mp h.2))

end IsGrill

/-- Thron's complement characterization: a subset `G : Set B` is a grill if and only if `Gᶜ` is
the carrier of a proper order ideal of `B`. -/
theorem isGrill_iff_exists_proper_ideal {G : Set B} :
    IsGrill G ↔ ∃ I : Order.Ideal B, I.IsProper ∧ (I : Set B) = Gᶜ :=
  ⟨fun _ ↦ ⟨IsGrill.complIdeal G, IsGrill.isProper_complIdeal, rfl⟩,
    fun ⟨I, hI, hIG⟩ ↦ by
      rw [← compl_compl G, ← hIG]
      exact IsGrill.of_isProper_ideal hI⟩

namespace Grill

variable (B) in
/-- Thron's complement order isomorphism `Grill B ≃o {I : Order.Ideal B // I.IsProper}ᵒᵈ`
sending `G ↦ Gᶜ` and `I ↦ Iᶜ`. -/
@[expose]
def orderIsoProperIdealDual : Grill B ≃o {I : Order.Ideal B // I.IsProper}ᵒᵈ where
  toFun G := OrderDual.toDual ⟨IsGrill.complIdeal (G : Set B), IsGrill.isProper_complIdeal⟩
  invFun I := ⟨((OrderDual.ofDual I).1 : Set B)ᶜ, IsGrill.of_isProper_ideal (OrderDual.ofDual I).2⟩
  left_inv G := SetLike.ext' (compl_compl (G : Set B))
  right_inv I :=
    OrderDual.toDual.injective <|
      Subtype.ext <| Order.Ideal.ext (compl_compl ((OrderDual.ofDual I).1 : Set B))
  map_rel_iff' {G₁ G₂} := by
    change IsGrill.complIdeal (G₂ : Set B) ≤ IsGrill.complIdeal (G₁ : Set B) ↔ G₁ ≤ G₂
    rw [← Order.Ideal.coe_subset_coe, IsGrill.coe_complIdeal, IsGrill.coe_complIdeal,
      Set.compl_subset_compl, SetLike.coe_subset_coe]

variable (B) in
/-- Definitional unfolding of `BooleanAlgebra.Grill.orderIsoProperIdealDual`. -/
theorem orderIsoProperIdealDual_def :
    (orderIsoProperIdealDual B : Grill B → {I : Order.Ideal B // I.IsProper}ᵒᵈ) =
      fun G ↦ OrderDual.toDual ⟨IsGrill.complIdeal (G : Set B), IsGrill.isProper_complIdeal⟩ := rfl

/-- Evaluation of `BooleanAlgebra.Grill.orderIsoProperIdealDual` on a grill `G`. -/
@[simp, grind =]
theorem orderIsoProperIdealDual_apply (G : Grill B) :
    orderIsoProperIdealDual B G =
      OrderDual.toDual ⟨IsGrill.complIdeal (G : Set B), IsGrill.isProper_complIdeal⟩ := rfl

/-- Evaluation of `(BooleanAlgebra.Grill.orderIsoProperIdealDual B).symm` on a proper ideal. -/
@[simp, grind =]
theorem orderIsoProperIdealDual_symm_apply (I : {I : Order.Ideal B // I.IsProper}ᵒᵈ) :
    (orderIsoProperIdealDual B).symm I =
      ⟨((OrderDual.ofDual I).1 : Set B)ᶜ, IsGrill.of_isProper_ideal (OrderDual.ofDual I).2⟩ := rfl

end Grill

end ProperIdealDuality

/-! ### Vakarelov's Grill Lemma and Thron's Ultrafilter-Union Theorem -/

section GrillLemmaAndUltrafilterUnion

variable {B : Type*} [BooleanAlgebra B]

namespace IsGrill

/-- **Vakarelov's Grill Lemma**: every order filter `F` contained in a grill `G` on a Boolean
algebra `B` extends to a Boolean ultrafilter `U` with `F ⊆ U ⊆ G`. -/
theorem exists_ultrafilter_subset {G : Set B} [IsGrill G] (F : Order.PFilter B)
    (hFG : (F : Set B) ⊆ G) :
    ∃ U : Order.PFilter B, U.IsUltrafilter ∧ (F : Set B) ⊆ U ∧ (U : Set B) ⊆ G := by
  have hdisj : Disjoint (F : Set B) (complIdeal G : Set B) :=
    Set.disjoint_compl_right_iff_subset.mpr hFG
  obtain ⟨U, hUprime, hFU, hUdisj⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact ⟨U, hUprime.isUltrafilter, hFU, Set.disjoint_compl_right_iff_subset.mp hUdisj⟩

/-- Element form of Vakarelov's Grill Lemma: every element `a ∈ G` of a grill on `B` belongs to a
Boolean ultrafilter `U` contained in `G`. -/
theorem exists_ultrafilter_mem {G : Set B} [IsGrill G] {a : B} (ha : a ∈ G) :
    ∃ U : Order.PFilter B, U.IsUltrafilter ∧ a ∈ U ∧ (U : Set B) ⊆ G := by
  have hprin : (Order.PFilter.principal a : Set B) ⊆ G :=
    fun _ hx ↦ IsGrill.mem_of_le (Order.PFilter.mem_principal.mp hx) ha
  obtain ⟨U, hU, haU, hUG⟩ := exists_ultrafilter_subset (Order.PFilter.principal a) hprin
  exact ⟨U, hU, haU (Order.PFilter.mem_principal.mpr le_rfl), hUG⟩

/-- Every grill `G` on a Boolean algebra `B` contains at least one Boolean ultrafilter. -/
theorem exists_ultrafilter_subset_self (G : Set B) [IsGrill G] :
    ∃ U : Order.PFilter B, U.IsUltrafilter ∧ (U : Set B) ⊆ G := by
  obtain ⟨U, hU, -, hUG⟩ := exists_ultrafilter_mem (IsGrill.top_mem (G := G))
  exact ⟨U, hU, hUG⟩

/-- **Thron's Ultrafilter-Union Theorem** (decomposition direction): every grill `G` on a Boolean
algebra `B` equals the union of all Boolean ultrafilters contained in `G`. -/
theorem eq_biUnion_ultrafilters (G : Set B) [IsGrill G] :
    G = ⋃ (U : Order.PFilter B) (_ : U.IsUltrafilter ∧ (U : Set B) ⊆ G), (U : Set B) := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_) (Set.iUnion₂_subset fun _ h ↦ h.2)
  obtain ⟨U, hU, haU, hUG⟩ := exists_ultrafilter_mem ha
  exact Set.mem_iUnion₂.mpr ⟨U, ⟨hU, hUG⟩, haU⟩

end IsGrill

/-- Any nonempty indexed union of grills on a Boolean algebra `B` is a grill. -/
theorem isGrill_iUnion {ι : Sort*} [Nonempty ι] {G : ι → Set B} (hG : ∀ i, IsGrill (G i)) :
    IsGrill (⋃ i, G i) where
  nonempty :=
    let ⟨i₀⟩ := ‹Nonempty ι›
    (hG i₀).nonempty.mono (Set.subset_iUnion G i₀)
  bot_notMem h := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact (hG i).bot_notMem hi
  isUpperSet := isUpperSet_iUnion fun i ↦ (hG i).isUpperSet
  mem_or_mem_of_sup_mem _ _ hab := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hab
    exact ((hG i).mem_or_mem_of_sup_mem hi).imp
      (fun ha ↦ Set.mem_iUnion.mpr ⟨i, ha⟩)
      (fun hb ↦ Set.mem_iUnion.mpr ⟨i, hb⟩)

/-- Any nonempty set-indexed union of grills on a Boolean algebra `B` is a grill. -/
theorem isGrill_sUnion {𝒢 : Set (Set B)} (h𝒢 : 𝒢.Nonempty) (hG : ∀ G ∈ 𝒢, IsGrill G) :
    IsGrill (⋃₀ 𝒢) := by
  have : Nonempty 𝒢 := h𝒢.coe_sort
  rw [Set.sUnion_eq_iUnion]
  exact isGrill_iUnion fun G ↦ hG G.1 G.2

/-- **Thron's Ultrafilter-Union Theorem** (indexed synthesis direction): the union of any nonempty
indexed family of Boolean ultrafilters on `B` is a grill. -/
theorem isGrill_iUnion_of_isUltrafilter {ι : Sort*} [Nonempty ι] {U : ι → Order.PFilter B}
    (hU : ∀ i, (U i).IsUltrafilter) :
    IsGrill (⋃ i, (U i : Set B)) :=
  isGrill_iUnion fun i ↦ IsGrill.of_isUltrafilter (hU i)

/-- **Thron's Ultrafilter-Union Theorem** (set-family synthesis direction): the union of any
nonempty set of Boolean ultrafilters on `B` is a grill. -/
theorem isGrill_sUnion_of_isUltrafilter {𝒰 : Set (Order.PFilter B)} (h𝒰 : 𝒰.Nonempty)
    (hU : ∀ U ∈ 𝒰, U.IsUltrafilter) :
    IsGrill (⋃ U ∈ 𝒰, (U : Set B)) := by
  have : Nonempty 𝒰 := h𝒰.coe_sort
  rw [Set.biUnion_eq_iUnion]
  exact isGrill_iUnion_of_isUltrafilter fun U ↦ hU U.1 U.2

end GrillLemmaAndUltrafilterUnion

end BooleanAlgebra

/-! ### Meet-prime characterization of grills in `Order.Stack B` and `Bool × Bool` witness -/

section MeetPrimeAndWitness

/-- Meet-prime characterization in `Order.Stack B`: on any Boolean algebra `B`, a stack
`U : Order.Stack B` is meet-prime (`InfPrime U`) if and only if `U = ⊥` (`∅`) or `U` is a
Choquet–Thron grill (`BooleanAlgebra.IsGrill (U : Set B)`). -/
theorem Order.Stack.infPrime_iff_eq_bot_or_isGrill {B : Type*} [BooleanAlgebra B]
    {U : Order.Stack B} :
    InfPrime U ↔ U = ⊥ ∨ BooleanAlgebra.IsGrill (U : Set B) := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · rw [or_iff_not_imp_left]
    intro hne
    refine
      { nonempty := Order.Stack.coe_nonempty.mpr hne
        bot_notMem := fun hbot ↦ hU.not_isMax <| by
          have htop : U = ⊤ :=
            Order.Stack.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ U.upper bot_le hbot⟩
          exact htop ▸ isMax_top
        isUpperSet := U.upper
        mem_or_mem_of_sup_mem := fun a b hab ↦ by
          have hle : Order.Stack.principal a ⊓ Order.Stack.principal b ≤ U := by
            intro x ⟨hax, hbx⟩
            exact U.upper (sup_le hax hbx) hab
          exact (hU.inf_le.mp hle).imp
            Order.Stack.principal_le_iff.mp Order.Stack.principal_le_iff.mp }
  · rcases hU with rfl | hG
    · exact Order.Stack.infPrime_bot B
    · refine ⟨fun hmax ↦ hG.bot_notMem (hmax le_top (Order.Stack.mem_top (x := (⊥ : B)))),
        fun V W hVW ↦ ?_⟩
      by_contra! hnot
      obtain ⟨a, haV, haU⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
      obtain ⟨b, hbW, hbU⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
      have hab : a ⊔ b ∈ U := hVW ⟨V.upper le_sup_left haV, W.upper le_sup_right hbW⟩
      exact (hG.mem_or_mem_of_sup_mem hab).elim haU hbU

namespace BooleanAlgebra

/-- Grills on a Boolean algebra `B` are precisely the non-bottom meet-prime elements of
`Order.Stack B`. -/
theorem isGrill_iff_infPrime_and_ne_bot {B : Type*} [BooleanAlgebra B] {U : Order.Stack B} :
    IsGrill (U : Set B) ↔ InfPrime U ∧ U ≠ ⊥ := by
  rw [Order.Stack.infPrime_iff_eq_bot_or_isGrill]
  refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩, fun ⟨h, hne⟩ ↦ h.resolve_left hne⟩
  rw [ne_eq, Order.Stack.eq_bot_iff]
  exact h.ne_empty

/-- Concrete witness on the four-element Boolean algebra `Bool × Bool`: the union
`Set.Ici (true, false) ∪ Set.Ici (false, true)` of the two principal atom ultrafilters is a
Choquet–Thron grill. -/
theorem isGrill_bool_prod_union_ici :
    IsGrill (Set.Ici ((true, false) : Bool × Bool) ∪ Set.Ici (false, true)) where
  nonempty := ⟨(true, false), Or.inl (Set.mem_Ici.mpr le_rfl)⟩
  bot_notMem := by
    rintro (h | h)
    · exact Bool.false_ne_true (le_bot_iff.mp h.1).symm
    · exact Bool.false_ne_true (le_bot_iff.mp h.2).symm
  isUpperSet := (IsUpperSet.Ici (true, false)).union (IsUpperSet.Ici (false, true))
  mem_or_mem_of_sup_mem a b hab := by
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    rcases hab with ⟨h₁, _⟩ | ⟨_, h₂⟩
    · cases a₁
      · cases b₁
        · exact (Bool.false_ne_true (le_bot_iff.mp h₁).symm).elim
        · exact Or.inr (Or.inl ⟨le_rfl, Bool.false_le b₂⟩)
      · exact Or.inl (Or.inl ⟨le_rfl, Bool.false_le a₂⟩)
    · cases a₂
      · cases b₂
        · exact (Bool.false_ne_true (le_bot_iff.mp h₂).symm).elim
        · exact Or.inr (Or.inr ⟨Bool.false_le b₁, le_rfl⟩)
      · exact Or.inl (Or.inr ⟨Bool.false_le a₁, le_rfl⟩)

/-- Concrete separation witness on `Bool × Bool`: the grill
`Set.Ici (true, false) ∪ Set.Ici (false, true)` contains both `(true, false)` and `(false, true)`
yet omits their meet `(true, false) ⊓ (false, true) = (false, false)`. -/
theorem inf_notMem_bool_prod_union_ici :
    ((true, false) : Bool × Bool) ⊓ (false, true) ∉
      (Set.Ici ((true, false) : Bool × Bool) ∪ Set.Ici (false, true)) := by
  have hbot : ((true, false) : Bool × Bool) ⊓ (false, true) = ⊥ := rfl
  rw [hbot]
  exact isGrill_bool_prod_union_ici.bot_notMem

/-- The grill `Set.Ici (true, false) ∪ Set.Ici (false, true)` on `Bool × Bool` is not an order
filter (`¬ Order.IsPFilter`). -/
theorem not_isPFilter_bool_prod_union_ici :
    ¬ Order.IsPFilter (Set.Ici ((true, false) : Bool × Bool) ∪ Set.Ici (false, true)) := by
  intro hF
  exact inf_notMem_bool_prod_union_ici
    (hF.toPFilter.inf_mem (Or.inl (Set.mem_Ici.mpr le_rfl)) (Or.inr (Set.mem_Ici.mpr le_rfl)))

end BooleanAlgebra

end MeetPrimeAndWitness
