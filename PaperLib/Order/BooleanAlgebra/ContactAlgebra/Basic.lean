module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.Atoms

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Hom.CompleteLattice

/-!
# Boolean Contact Algebras, Morphisms, and First-Order Padoa Invariance

This module develops the axiomatic foundation of **Boolean contact algebras** (BCAs), their
extremal contact relations, connectedness properties, strong infinitary extensionality `(C4*)`,
contact isomorphisms, and first-order Padoa invariance in the signature
`PaperLib.FirstOrder.Language.booleanContact` ($\mathcal{L}_{\mathrm{BCA}}$).

Following the project convention against bundling `Prop`-valued relations inside data structures,
contact algebras are represented unbundled via the predicate typeclass
`PaperLib.BooleanContactAlgebra.IsContactRelation` on a Boolean algebra `B` equipped with a binary
relation `C : B → B → Prop`.

## Main declarations

- `PaperLib.BooleanContactAlgebra.IsContactRelation`,
  `PaperLib.BooleanContactAlgebra.isContactRelation_iff`:
  axiomatic characterization `(C0)`–`(C4)` and basic contact calculus (`not_contact_bot_left`,
  `not_contact_bot_right`, `ne_bot_of_contact`, `contact_mono`, `contact_sup_right_iff`,
  `contact_sup_left_iff`, `contact_finset_sup_right_iff`, `contact_of_inf_ne_bot`).
- `PaperLib.BooleanContactAlgebra.overlapContact`, `PaperLib.BooleanContactAlgebra.maxContact`,
  `PaperLib.BooleanContactAlgebra.IsOverlapContact`,
  `PaperLib.BooleanContactAlgebra.IsMaxContact`,
  `PaperLib.BooleanContactAlgebra.overlapContact_le`,
  `PaperLib.BooleanContactAlgebra.le_maxContact`,
  `PaperLib.BooleanContactAlgebra.exists_maxContact_not_overlapContact`,
  `PaperLib.BooleanContactAlgebra.overlapContact_lt_maxContact`,
  `PaperLib.BooleanContactAlgebra.overlapContact_lt_maxContact_of_four_le_card`,
  `PaperLib.BooleanContactAlgebra.exists_strict_overlap_lt_max_bool_prod`:
  extremal sandwich $\mathsf{C}_{\mathrm{min}} \le \mathsf{C} \le \mathsf{C}_{\mathrm{max}}$ and
  strict separation whenever $B$ has an element outside $\{\bot, \top\}$ (including $|B| \ge 4$ and
  $\mathrm{Bool} \times \mathrm{Bool}$).
- `PaperLib.BooleanContactAlgebra.IsBCAConnected`,
  `PaperLib.BooleanContactAlgebra.SatisfiesConnectednessAxiom`,
  `PaperLib.BooleanContactAlgebra.IsStrongContact`,
  `PaperLib.BooleanContactAlgebra.satisfiesConnectednessAxiom_iff_isBCAConnected_top`,
  `PaperLib.BooleanContactAlgebra.satisfiesConnectednessAxiom_maxContact`,
  `PaperLib.BooleanContactAlgebra.isBCAConnected_of_isAtom`,
  `PaperLib.BooleanContactAlgebra.isStrongContact_of_finite`:
  contact-connectedness, the connectedness axiom, and strong infinitary extensionality `(C4*)`.
- `PaperLib.BooleanContactAlgebra.ContactIso`: bundled contact isomorphisms extending `B₁ ≃o B₂`
  with `EquivLike`, `OrderIsoClass`, `refl`, `symm`, `trans`, and preservation of
  `IsContactRelation`, `IsOverlapContact`, `IsMaxContact`, `IsBCAConnected`,
  `SatisfiesConnectednessAxiom`, and `IsStrongContact`.
- `PaperLib.FirstOrder.Language.BooleanContactFunc`,
  `PaperLib.FirstOrder.Language.BooleanContactRel`,
  `PaperLib.FirstOrder.Language.booleanContact`,
  `PaperLib.FirstOrder.Language.booleanContactStructure`,
  `PaperLib.BooleanContactAlgebra.ContactIso.toLanguageEquiv`,
  `PaperLib.BooleanContactAlgebra.ContactIso.realize_formula_iff`,
  `PaperLib.BooleanContactAlgebra.ContactIso.realize_formula_fin_one_iff`,
  `PaperLib.BooleanContactAlgebra.ContactIso.not_firstOrder_definable_of_separating`:
  first-order language $\mathcal{L}_{\mathrm{BCA}}$, canonical structures, and Padoa invariance.
-/

public section

namespace PaperLib.BooleanContactAlgebra

/-! ### Axioms and basic calculus of Boolean contact algebras -/

section Axioms

/-- A binary relation `C` on a Boolean algebra `B` is a **contact relation** if it satisfies the
five axioms of a Boolean contact algebra:
- `(C0)` `¬ C ⊥ x`;
- `(C1)` `x ≠ ⊥ → C x x`;
- `(C2)` `C x y → C y x`;
- `(C3)` `C x y → y ≤ z → C x z`;
- `(C4)` `C x (y ⊔ z) → C x y ∨ C x z`. -/
class IsContactRelation {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop where
  /-- `(C0)`: `⊥` is not in contact with any element. -/
  contact_bot_left : ∀ x : B, ¬ C ⊥ x
  /-- `(C1)`: every nonzero element is in contact with itself. -/
  contact_self_of_ne_bot : ∀ {x : B}, x ≠ ⊥ → C x x
  /-- `(C2)`: contact is symmetric. -/
  contact_symm : ∀ {x y : B}, C x y → C y x
  /-- `(C3)`: contact is upward-monotone in the second argument. -/
  contact_mono_right : ∀ {x y z : B}, C x y → y ≤ z → C x z
  /-- `(C4)`: contact distributes over binary joins in the second argument. -/
  contact_sup_right : ∀ {x y z : B}, C x (y ⊔ z) → C x y ∨ C x z

/-- Explicit characterization of `IsContactRelation C` via the five axioms `(C0)`–`(C4)`. -/
theorem isContactRelation_iff {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} :
    IsContactRelation C ↔
      (∀ x : B, ¬ C ⊥ x) ∧
      (∀ x : B, x ≠ ⊥ → C x x) ∧
      (∀ x y : B, C x y → C y x) ∧
      (∀ x y z : B, C x y → y ≤ z → C x z) ∧
      (∀ x y z : B, C x (y ⊔ z) → C x y ∨ C x z) :=
  ⟨fun h ↦ ⟨h.contact_bot_left, fun _ hx ↦ h.contact_self_of_ne_bot hx,
      fun _ _ hxy ↦ h.contact_symm hxy, fun _ _ _ hxy hyz ↦ h.contact_mono_right hxy hyz,
      fun _ _ _ hxyz ↦ h.contact_sup_right hxyz⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨h0, @h1, @h2, @h3, @h4⟩⟩

end Axioms

section Calculus

variable {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} [IsContactRelation C]

/-- `(C0)` left form: `⊥` is not in contact with any element. -/
theorem not_contact_bot_left (x : B) : ¬ C ⊥ x := IsContactRelation.contact_bot_left x

/-- Symmetry `(C2)`: `C x y` implies `C y x`. -/
theorem contact_symm {x y : B} (h : C x y) : C y x := IsContactRelation.contact_symm h

/-- `(C0)` right form: no element is in contact with `⊥`. -/
theorem not_contact_bot_right (x : B) : ¬ C x ⊥ := fun h ↦ not_contact_bot_left x (contact_symm h)

/-- Reflexivity on nonzero elements `(C1)`: if `x ≠ ⊥`, then `C x x`. -/
theorem contact_self_of_ne_bot {x : B} (hx : x ≠ ⊥) : C x x :=
  IsContactRelation.contact_self_of_ne_bot hx

/-- Contact is symmetric as a logical equivalence: `C x y ↔ C y x`. -/
theorem contact_comm {x y : B} : C x y ↔ C y x := ⟨contact_symm, contact_symm⟩

/-- If `C x y`, then `x ≠ ⊥`. -/
theorem ne_bot_left_of_contact {x y : B} (h : C x y) : x ≠ ⊥ := by
  rintro rfl; exact not_contact_bot_left y h

/-- If `C x y`, then `y ≠ ⊥`. -/
theorem ne_bot_right_of_contact {x y : B} (h : C x y) : y ≠ ⊥ := by
  rintro rfl; exact not_contact_bot_right x h

/-- If `C x y`, then both `x ≠ ⊥` and `y ≠ ⊥`. -/
theorem ne_bot_of_contact {x y : B} (h : C x y) : x ≠ ⊥ ∧ y ≠ ⊥ :=
  ⟨ne_bot_left_of_contact h, ne_bot_right_of_contact h⟩

/-- Right monotonicity `(C3)`: if `C x y` and `y ≤ z`, then `C x z`. -/
theorem contact_mono_right {x y z : B} (h : C x y) (hyz : y ≤ z) : C x z :=
  IsContactRelation.contact_mono_right h hyz

/-- Left monotonicity: if `C x y` and `x ≤ z`, then `C z y`. -/
theorem contact_mono_left {x y z : B} (h : C x y) (hxz : x ≤ z) : C z y :=
  contact_symm (contact_mono_right (contact_symm h) hxz)

/-- Bimonotonicity: if `C x y`, `x ≤ z`, and `y ≤ w`, then `C z w`. -/
theorem contact_mono {x y z w : B} (h : C x y) (hxz : x ≤ z) (hyw : y ≤ w) : C z w :=
  contact_mono_right (contact_mono_left h hxz) hyw

/-- Join distributivity on the right: `C x (y ⊔ z) ↔ C x y ∨ C x z`. -/
theorem contact_sup_right_iff {x y z : B} : C x (y ⊔ z) ↔ C x y ∨ C x z :=
  ⟨IsContactRelation.contact_sup_right,
   fun h ↦ h.elim (fun hy ↦ contact_mono_right hy le_sup_left)
     (fun hz ↦ contact_mono_right hz le_sup_right)⟩

/-- Join distributivity on the left: `C (x ⊔ y) z ↔ C x z ∨ C y z`. -/
theorem contact_sup_left_iff {x y z : B} : C (x ⊔ y) z ↔ C x z ∨ C y z :=
  contact_comm.trans <| contact_sup_right_iff.trans <| or_congr contact_comm contact_comm

/-- Finite join distributivity on the right: `C x (s.sup f) ↔ ∃ i ∈ s, C x (f i)`. -/
theorem contact_finset_sup_right_iff {ι : Type*} {s : Finset ι} {f : ι → B} {x : B} :
    C x (s.sup f) ↔ ∃ i ∈ s, C x (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sup_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact not_contact_bot_right x
  | insert i s his ih =>
    rw [Finset.sup_insert, contact_sup_right_iff (C := C), ih]
    constructor
    · rintro (hi | ⟨j, hj, hxj⟩)
      · exact ⟨i, Finset.mem_insert_self i s, hi⟩
      · exact ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
    · rintro ⟨j, hj, hxj⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Or.inl hxj
      · exact Or.inr ⟨j, hj', hxj⟩

/-- Finite join distributivity on the left: `C (s.sup f) z ↔ ∃ i ∈ s, C (f i) z`. -/
theorem contact_finset_sup_left_iff {ι : Type*} {s : Finset ι} {f : ι → B} {z : B} :
    C (s.sup f) z ↔ ∃ i ∈ s, C (f i) z := by
  simp_rw [contact_comm (x := s.sup f), contact_comm (y := z)]
  exact contact_finset_sup_right_iff

/-- Contact with `⊤` on the right holds iff the left argument is nonzero. -/
theorem contact_top_right_iff {x : B} : C x ⊤ ↔ x ≠ ⊥ :=
  ⟨ne_bot_left_of_contact, fun hx ↦ contact_mono_right (contact_self_of_ne_bot hx) le_top⟩

/-- Contact with `⊤` on the left holds iff the right argument is nonzero. -/
theorem contact_top_left_iff {x : B} : C ⊤ x ↔ x ≠ ⊥ := contact_comm.trans contact_top_right_iff

/-- Elements with a nonzero meet are in contact: `x ⊓ y ≠ ⊥ → C x y`. -/
theorem contact_of_inf_ne_bot {x y : B} (h : x ⊓ y ≠ ⊥) : C x y :=
  contact_mono (contact_self_of_ne_bot h) inf_le_left inf_le_right

/-- Non-disjoint elements are in contact: `¬ Disjoint x y → C x y`. -/
theorem contact_of_not_disjoint {x y : B} (h : ¬ Disjoint x y) : C x y :=
  contact_of_inf_ne_bot (disjoint_iff.not.mp h)

end Calculus

/-! ### Extremal contact relations and separation -/

section Extremal

/-- The **overlap** (minimal) contact relation on a Boolean algebra `B`: `x ⊓ y ≠ ⊥`. -/
@[expose] def overlapContact (B : Type*) [BooleanAlgebra B] (x y : B) : Prop := x ⊓ y ≠ ⊥

/-- Definitional equality for `PaperLib.BooleanContactAlgebra.overlapContact`. -/
lemma overlapContact_def (B : Type*) [BooleanAlgebra B] (x y : B) :
    overlapContact B x y = (x ⊓ y ≠ ⊥) := rfl

/-- Characterization of `overlapContact B x y` as nonzero meet `x ⊓ y ≠ ⊥`. -/
@[simp, grind =] theorem overlapContact_iff {B : Type*} [BooleanAlgebra B] {x y : B} :
    overlapContact B x y ↔ x ⊓ y ≠ ⊥ := Iff.rfl

/-- Characterization of `overlapContact B x y` as `¬ Disjoint x y`. -/
theorem overlapContact_iff_not_disjoint {B : Type*} [BooleanAlgebra B] {x y : B} :
    overlapContact B x y ↔ ¬ Disjoint x y := disjoint_iff.not.symm

/-- The **maximal** contact relation on a Boolean algebra `B`: `x ≠ ⊥ ∧ y ≠ ⊥`. -/
@[expose] def maxContact (B : Type*) [BooleanAlgebra B] (x y : B) : Prop := x ≠ ⊥ ∧ y ≠ ⊥

/-- Definitional equality for `PaperLib.BooleanContactAlgebra.maxContact`. -/
lemma maxContact_def (B : Type*) [BooleanAlgebra B] (x y : B) :
    maxContact B x y = (x ≠ ⊥ ∧ y ≠ ⊥) := rfl

/-- Characterization of `maxContact B x y` as `x ≠ ⊥ ∧ y ≠ ⊥`. -/
@[simp, grind =] theorem maxContact_iff {B : Type*} [BooleanAlgebra B] {x y : B} :
    maxContact B x y ↔ x ≠ ⊥ ∧ y ≠ ⊥ := Iff.rfl

/-- Predicate typeclass asserting that `C` coincides with the overlap (minimal) contact relation
`overlapContact B`. -/
class IsOverlapContact {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop where
  /-- Pointwise equivalence between `C` and `overlapContact B`. -/
  contact_iff_overlap : ∀ x y : B, C x y ↔ overlapContact B x y

/-- Characterization of `IsOverlapContact C` via `x ⊓ y ≠ ⊥`. -/
@[grind =] theorem isOverlapContact_iff {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} :
    IsOverlapContact C ↔ ∀ x y : B, C x y ↔ x ⊓ y ≠ ⊥ :=
  ⟨fun h x y ↦ (h.contact_iff_overlap x y).trans overlapContact_iff,
   fun h ↦ ⟨fun x y ↦ (h x y).trans overlapContact_iff.symm⟩⟩

/-- Equality characterization of `IsOverlapContact C`: `C = overlapContact B`. -/
theorem isOverlapContact_iff_eq {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} :
    IsOverlapContact C ↔ C = overlapContact B := by
  rw [isOverlapContact_iff]
  exact ⟨fun h ↦ funext fun x ↦ funext fun y ↦ propext ((h x y).trans overlapContact_iff.symm),
    fun h x y ↦ h ▸ overlapContact_iff⟩

/-- Pointwise equivalence for `[IsOverlapContact C]`. -/
theorem IsOverlapContact.iff {B : Type*} [BooleanAlgebra B] {C : B → B → Prop}
    [IsOverlapContact C] (x y : B) : C x y ↔ x ⊓ y ≠ ⊥ := isOverlapContact_iff.mp ‹_› x y

/-- Function equality `C = overlapContact B` for `[IsOverlapContact C]`. -/
theorem IsOverlapContact.eq {B : Type*} [BooleanAlgebra B] {C : B → B → Prop}
    [IsOverlapContact C] : C = overlapContact B := isOverlapContact_iff_eq.mp ‹_›

/-- `overlapContact B` satisfies `IsOverlapContact`. -/
instance instIsOverlapContactOverlapContact (B : Type*) [BooleanAlgebra B] :
    IsOverlapContact (overlapContact B) := ⟨fun _ _ ↦ Iff.rfl⟩

/-- Predicate typeclass asserting that `C` coincides with the maximal contact relation
`maxContact B`. -/
class IsMaxContact {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop where
  /-- Pointwise equivalence between `C` and `maxContact B`. -/
  contact_iff_max : ∀ x y : B, C x y ↔ maxContact B x y

/-- Characterization of `IsMaxContact C` via `x ≠ ⊥ ∧ y ≠ ⊥`. -/
@[grind =] theorem isMaxContact_iff {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} :
    IsMaxContact C ↔ ∀ x y : B, C x y ↔ x ≠ ⊥ ∧ y ≠ ⊥ :=
  ⟨fun h x y ↦ (h.contact_iff_max x y).trans maxContact_iff,
   fun h ↦ ⟨fun x y ↦ (h x y).trans maxContact_iff.symm⟩⟩

/-- Equality characterization of `IsMaxContact C`: `C = maxContact B`. -/
theorem isMaxContact_iff_eq {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} :
    IsMaxContact C ↔ C = maxContact B := by
  rw [isMaxContact_iff]
  exact ⟨fun h ↦ funext fun x ↦ funext fun y ↦ propext ((h x y).trans maxContact_iff.symm),
    fun h x y ↦ h ▸ maxContact_iff⟩

/-- Pointwise equivalence for `[IsMaxContact C]`. -/
theorem IsMaxContact.iff {B : Type*} [BooleanAlgebra B] {C : B → B → Prop}
    [IsMaxContact C] (x y : B) : C x y ↔ x ≠ ⊥ ∧ y ≠ ⊥ := isMaxContact_iff.mp ‹_› x y

/-- Function equality `C = maxContact B` for `[IsMaxContact C]`. -/
theorem IsMaxContact.eq {B : Type*} [BooleanAlgebra B] {C : B → B → Prop}
    [IsMaxContact C] : C = maxContact B := isMaxContact_iff_eq.mp ‹_›

/-- `maxContact B` satisfies `IsMaxContact`. -/
instance instIsMaxContactMaxContact (B : Type*) [BooleanAlgebra B] :
    IsMaxContact (maxContact B) := ⟨fun _ _ ↦ Iff.rfl⟩

/-- The overlap relation `overlapContact B` is a contact relation on any Boolean algebra `B`. -/
theorem isContactRelation_overlapContact (B : Type*) [BooleanAlgebra B] :
    IsContactRelation (overlapContact B) where
  contact_bot_left x := by simp
  contact_self_of_ne_bot {x} hx := by simpa using hx
  contact_symm {x y} h := by simpa [inf_comm] using h
  contact_mono_right {x y z} h hyz := by
    simp only [overlapContact_iff, ne_eq] at h ⊢
    exact fun hbot ↦ h <| le_bot_iff.mp <| hbot ▸ inf_le_inf_left x hyz
  contact_sup_right {x y z} h := by
    simp only [overlapContact_iff, inf_sup_left, ne_eq, sup_eq_bot_iff, not_and_or] at h ⊢; exact h

/-- Global `IsContactRelation` instance for `overlapContact B`. -/
instance instIsContactRelationOverlapContact (B : Type*) [BooleanAlgebra B] :
    IsContactRelation (overlapContact B) := isContactRelation_overlapContact B

/-- The maximal relation `maxContact B` is a contact relation on any Boolean algebra `B`. -/
theorem isContactRelation_maxContact (B : Type*) [BooleanAlgebra B] :
    IsContactRelation (maxContact B) where
  contact_bot_left x := by simp
  contact_self_of_ne_bot {x} hx := ⟨hx, hx⟩
  contact_symm {x y} h := ⟨h.2, h.1⟩
  contact_mono_right {x y z} h hyz := ⟨h.1, fun hzbot ↦ h.2 <| le_bot_iff.mp <| hzbot ▸ hyz⟩
  contact_sup_right {x y z} h := by
    rcases h with ⟨hx, hyz⟩
    rw [ne_eq, sup_eq_bot_iff, not_and_or] at hyz
    exact hyz.elim (fun hy ↦ Or.inl ⟨hx, hy⟩) (fun hz ↦ Or.inr ⟨hx, hz⟩)

/-- Global `IsContactRelation` instance for `maxContact B`. -/
instance instIsContactRelationMaxContact (B : Type*) [BooleanAlgebra B] :
    IsContactRelation (maxContact B) := isContactRelation_maxContact B

/-- Lower extremal bound: `overlapContact B ≤ C` for every contact relation `C` on `B`. -/
theorem overlapContact_le {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} [IsContactRelation C] :
    overlapContact B ≤ C := fun _ _ h ↦ contact_of_inf_ne_bot (overlapContact_iff.mp h)

/-- Upper extremal bound: `C ≤ maxContact B` for every contact relation `C` on `B`. -/
theorem le_maxContact {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} [IsContactRelation C] :
    C ≤ maxContact B := fun _ _ h ↦ maxContact_iff.mpr (ne_bot_of_contact h)

/-- General separation of extremal contact relations: whenever `B` contains an element `x ∉ {⊥, ⊤}`,
`maxContact B` holds on `(x, xᶜ)` whereas `overlapContact B` fails. -/
theorem exists_maxContact_not_overlapContact {B : Type*} [BooleanAlgebra B]
    (h : ∃ x : B, x ≠ ⊥ ∧ x ≠ ⊤) : ∃ x y : B, maxContact B x y ∧ ¬ overlapContact B x y := by
  obtain ⟨x, hxbot, hxtop⟩ := h
  refine ⟨x, xᶜ, ⟨hxbot, compl_eq_bot.not.mpr hxtop⟩, by simp⟩

/-- Strict relation inequality `overlapContact B < maxContact B` whenever `B` contains an element
outside `{⊥, ⊤}`. -/
theorem overlapContact_lt_maxContact {B : Type*} [BooleanAlgebra B]
    (h : ∃ x : B, x ≠ ⊥ ∧ x ≠ ⊤) :
    overlapContact B < maxContact B := by
  refine lt_of_le_not_ge overlapContact_le fun hle ↦ ?_
  obtain ⟨x, y, hmax, hnover⟩ := exists_maxContact_not_overlapContact h
  exact hnover (hle x y hmax)

section CardinalitySeparation

open scoped Cardinal

/-- Strict relation inequality `overlapContact B < maxContact B` whenever `#B ≥ 4`. -/
theorem overlapContact_lt_maxContact_of_four_le_card {B : Type*} [BooleanAlgebra B]
    (h : 4 ≤ #B) : overlapContact B < maxContact B := by
  apply overlapContact_lt_maxContact
  by_contra hnone
  push Not at hnone
  have hsub : (Set.univ : Set B) ⊆ ({⊥, ⊤} : Set B) := fun x _ ↦
    or_iff_not_imp_left.mpr fun hxbot ↦ hnone x hxbot
  have hle2 : #B ≤ (2 : Cardinal) := by
    calc #B = #(Set.univ : Set B) := Cardinal.mk_univ.symm
      _ ≤ #({⊥, ⊤} : Set B) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #({⊤} : Set B) + 1 := Cardinal.mk_insert_le
      _ = (1 : Cardinal) + 1 := by simp
      _ = 2 := one_add_one_eq_two
  have hlt : (2 : Cardinal) < 4 := (Nat.cast_lt (α := Cardinal)).mpr (by decide)
  exact absurd (h.trans hle2) (not_le_of_gt hlt)

end CardinalitySeparation

/-- Concrete separation witness on the four-element Boolean algebra `Bool × Bool`:
`overlapContact (Bool × Bool) < maxContact (Bool × Bool)`, separated explicitly by `(true, false)`
and `(false, true)`. -/
theorem exists_strict_overlap_lt_max_bool_prod :
    overlapContact (Bool × Bool) < maxContact (Bool × Bool) ∧
      ∃ x y : Bool × Bool, maxContact (Bool × Bool) x y ∧ ¬ overlapContact (Bool × Bool) x y := by
  have hsep : ∃ x : Bool × Bool, x ≠ ⊥ ∧ x ≠ ⊤ :=
    ⟨(true, false), by decide, by decide⟩
  exact ⟨overlapContact_lt_maxContact hsep, exists_maxContact_not_overlapContact hsep⟩

end Extremal

/-! ### BCA connectedness and strong infinitary extensionality `(C4*)` -/

section Connectedness

/-- An element `x` of a Boolean algebra `B` is **contact-connected** with respect to `C` if
whenever `x = y ⊔ z` with `y ≠ ⊥` and `z ≠ ⊥`, one has `C y z`. -/
@[expose] def IsBCAConnected {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (x : B) : Prop :=
  ∀ y z : B, x = y ⊔ z → y ≠ ⊥ → z ≠ ⊥ → C y z

/-- Definitional equality for `PaperLib.BooleanContactAlgebra.IsBCAConnected`. -/
lemma isBCAConnected_def {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (x : B) :
    IsBCAConnected C x = (∀ y z : B, x = y ⊔ z → y ≠ ⊥ → z ≠ ⊥ → C y z) := rfl

/-- Characterization of `IsBCAConnected C x`. -/
@[grind =] theorem isBCAConnected_iff {B : Type*} [BooleanAlgebra B]
    {C : B → B → Prop} {x : B} :
    IsBCAConnected C x ↔ ∀ y z : B, x = y ⊔ z → y ≠ ⊥ → z ≠ ⊥ → C y z := Iff.rfl

/-- `⊥` is vacuously contact-connected with respect to any relation `C`. -/
theorem isBCAConnected_bot {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) :
    IsBCAConnected C ⊥ := fun _ _ hbot hy _ ↦ (hy (sup_eq_bot_iff.mp hbot.symm).1).elim

/-- Every atom of a Boolean algebra `B` is contact-connected for any contact relation `C`. -/
theorem isBCAConnected_of_isAtom {B : Type*} [BooleanAlgebra B] {C : B → B → Prop}
    [IsContactRelation C] {a : B} (ha : IsAtom a) : IsBCAConnected C a := by
  intro y z hxyz hy hz
  rw [(ha.le_iff_eq hy).mp (hxyz ▸ le_sup_left), (ha.le_iff_eq hz).mp (hxyz ▸ le_sup_right)]
  exact contact_self_of_ne_bot ha.ne_bot

/-- A Boolean algebra `B` with binary relation `C` satisfies the **connectedness axiom** if
`C x xᶜ` holds for every `x ∈ B \ {⊥, ⊤}`. -/
@[expose] def SatisfiesConnectednessAxiom {B : Type*} [BooleanAlgebra B]
    (C : B → B → Prop) : Prop :=
  ∀ x : B, x ≠ ⊥ → x ≠ ⊤ → C x xᶜ

/-- Definitional equality for `PaperLib.BooleanContactAlgebra.SatisfiesConnectednessAxiom`. -/
lemma satisfiesConnectednessAxiom_def {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) :
    SatisfiesConnectednessAxiom C = (∀ x : B, x ≠ ⊥ → x ≠ ⊤ → C x xᶜ) := rfl

/-- Characterization of `SatisfiesConnectednessAxiom C`. -/
@[grind =] theorem satisfiesConnectednessAxiom_iff {B : Type*} [BooleanAlgebra B]
    {C : B → B → Prop} :
    SatisfiesConnectednessAxiom C ↔ ∀ x : B, x ≠ ⊥ → x ≠ ⊤ → C x xᶜ := Iff.rfl

/-- For any contact relation `C` on `B`, the connectedness axiom holds iff `⊤` is
contact-connected. -/
theorem satisfiesConnectednessAxiom_iff_isBCAConnected_top {B : Type*} [BooleanAlgebra B]
    {C : B → B → Prop} [IsContactRelation C] :
    SatisfiesConnectednessAxiom C ↔ IsBCAConnected C ⊤ := by
  refine ⟨fun h y z htop hy hz ↦ ?_, fun h x hxbot hxtop ↦ ?_⟩
  · by_cases hy_top : y = ⊤
    · subst hy_top; exact contact_mono_left (contact_self_of_ne_bot hz) le_top
    · have hyc_le_z : yᶜ ≤ z := by
        calc yᶜ = yᶜ ⊓ (y ⊔ z) := by rw [← htop, inf_top_eq]
          _ = (yᶜ ⊓ y) ⊔ (yᶜ ⊓ z) := inf_sup_left _ _ _
          _ ≤ z := by rw [compl_inf_self, bot_sup_eq]; exact inf_le_right
      exact contact_mono_right (h y hy hy_top) hyc_le_z
  · exact h x xᶜ sup_compl_eq_top.symm hxbot (compl_eq_bot.not.mpr hxtop)

/-- The maximal contact relation `maxContact B` satisfies the connectedness axiom. -/
theorem satisfiesConnectednessAxiom_maxContact (B : Type*) [BooleanAlgebra B] :
    SatisfiesConnectednessAxiom (maxContact B) :=
  fun _ hxbot hxtop ↦ ⟨hxbot, compl_eq_bot.not.mpr hxtop⟩

/-- The overlap contact relation `overlapContact B` fails the connectedness axiom whenever `B`
contains an element outside `{⊥, ⊤}`. -/
theorem not_satisfiesConnectednessAxiom_overlapContact {B : Type*} [BooleanAlgebra B]
    (h : ∃ x : B, x ≠ ⊥ ∧ x ≠ ⊤) : ¬ SatisfiesConnectednessAxiom (overlapContact B) := by
  obtain ⟨x, hxbot, hxtop⟩ := h
  exact fun hconn ↦ by have hbot := hconn x hxbot hxtop; simp at hbot

/-- Predicate typeclass asserting **strong infinitary extensionality** `(C4*)` on a complete
Boolean algebra `B`: `C x (sSup S) → ∃ b ∈ S, C x b`. -/
class IsStrongContact {B : Type*} [CompleteBooleanAlgebra B] (C : B → B → Prop) : Prop where
  /-- Strong infinitary extensionality `(C4*)`. -/
  contact_sSup_right : ∀ {x : B} {S : Set B}, C x (sSup S) → ∃ b ∈ S, C x b

/-- Characterization of `IsStrongContact C`. -/
@[grind =] theorem isStrongContact_iff {B : Type*} [CompleteBooleanAlgebra B]
    {C : B → B → Prop} :
    IsStrongContact C ↔ ∀ (x : B) (S : Set B), C x (sSup S) → ∃ b ∈ S, C x b :=
  ⟨fun h _ _ hs ↦ h.contact_sSup_right hs, fun h ↦ ⟨fun hs ↦ h _ _ hs⟩⟩

/-- Indexed supremum form of `(C4*)`: `C x (⨆ i, f i) → ∃ i, C x (f i)`. -/
theorem IsStrongContact.contact_iSup_right {B : Type*} [CompleteBooleanAlgebra B]
    {C : B → B → Prop} [IsStrongContact C] {ι : Type*} {f : ι → B} {x : B}
    (h : C x (⨆ i, f i)) : ∃ i : ι, C x (f i) := by
  obtain ⟨b, ⟨i, rfl⟩, hxb⟩ := IsStrongContact.contact_sSup_right (C := C) h; exact ⟨i, hxb⟩

/-- Every contact relation on a finite complete Boolean algebra satisfies `(C4*)`. -/
theorem isStrongContact_of_finite {B : Type*} [CompleteBooleanAlgebra B] [Finite B]
    {C : B → B → Prop} [IsContactRelation C] : IsStrongContact C := by
  classical
  refine ⟨fun {x S} hx ↦ ?_⟩
  let T : Finset B := S.toFinite.toFinset
  have hsup : sSup S = T.sup id := by rw [Finset.sup_id_eq_sSup, Set.Finite.coe_toFinset]
  rw [hsup, contact_finset_sup_right_iff (C := C)] at hx
  obtain ⟨b, hbT, hxb⟩ := hx
  exact ⟨b, (Set.Finite.mem_toFinset _).mp hbT, hxb⟩

/-- On any complete Boolean algebra, `overlapContact B` satisfies `(C4*)`. -/
theorem isStrongContact_overlapContact (B : Type*) [CompleteBooleanAlgebra B] :
    IsStrongContact (overlapContact B) := by
  refine ⟨fun {x S} hx ↦ ?_⟩
  by_contra hnone; push Not at hnone
  apply overlapContact_iff.mp hx
  rw [inf_sSup_eq]
  exact iSup₂_eq_bot.mpr fun b hb ↦ by simpa using hnone b hb

/-- On any complete Boolean algebra, `maxContact B` satisfies `(C4*)`. -/
theorem isStrongContact_maxContact (B : Type*) [CompleteBooleanAlgebra B] :
    IsStrongContact (maxContact B) := by
  refine ⟨fun {x S} hx ↦ ?_⟩
  rcases maxContact_iff.mp hx with ⟨hxbot, hsup⟩
  by_contra hnone; push Not at hnone
  apply hsup; rw [← le_bot_iff]
  exact sSup_le fun b hb ↦ by_contra fun hb_ne ↦ hnone b hb ⟨hxbot, fun h0 ↦ hb_ne (le_of_eq h0)⟩

end Connectedness

/-! ### Contact isomorphisms and preservation -/

/-- A **contact isomorphism** between `(B₁, C₁)` and `(B₂, C₂)` is an order isomorphism
`B₁ ≃o B₂` between Boolean algebras that preserves and reflects the contact relation. -/
structure ContactIso {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (C₁ : B₁ → B₁ → Prop) (C₂ : B₂ → B₂ → Prop) extends B₁ ≃o B₂ where
  /-- Contact preservation and reflection. -/
  map_contact_iff' : ∀ {x y : B₁}, C₂ (toFun x) (toFun y) ↔ C₁ x y

namespace ContactIso

section Core

variable {B₁ B₂ B₃ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂] [BooleanAlgebra B₃]
  {C₁ : B₁ → B₁ → Prop} {C₂ : B₂ → B₂ → Prop} {C₃ : B₃ → B₃ → Prop}

/-- Forgetting `map_contact_iff'` from `ContactIso C₁ C₂` to `B₁ ≃o B₂` is injective. -/
lemma toRelIso_injective : Function.Injective (toRelIso : ContactIso C₁ C₂ → (B₁ ≃o B₂))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `EquivLike` instance for contact isomorphisms. -/
instance instEquivLike : EquivLike (ContactIso C₁ C₂) B₁ B₂ where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.toRelIso.left_inv
  right_inv e := e.toRelIso.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- `OrderIsoClass` instance for contact isomorphisms. -/
instance instOrderIsoClass : OrderIsoClass (ContactIso C₁ C₂) B₁ B₂ where
  map_le_map_iff e := e.toRelIso.map_rel_iff

/-- Extensionality for contact isomorphisms: equality holds iff pointwise evaluations agree. -/
@[ext] theorem ext {e₁ e₂ : ContactIso C₁ C₂} (h : ∀ x : B₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying order isomorphism `B₁ ≃o B₂` of a contact isomorphism. -/
@[expose] def toOrderIso (e : ContactIso C₁ C₂) : B₁ ≃o B₂ := e.toRelIso

/-- Definitional equality for `ContactIso.toOrderIso`. -/
lemma toOrderIso_def (e : ContactIso C₁ C₂) : e.toOrderIso = e.toRelIso := rfl

/-- Coercion of `e.toRelIso` agrees with `⇑e`. -/
@[simp, grind =] lemma coe_toRelIso (e : ContactIso C₁ C₂) : ⇑e.toRelIso = e := rfl

/-- Coercion of `e.toOrderIso` agrees with `⇑e`. -/
@[simp, grind =] lemma coe_toOrderIso (e : ContactIso C₁ C₂) : ⇑e.toOrderIso = e := rfl

/-- Evaluation of `ContactIso.mk e he` agrees with `e`. -/
@[simp, grind =] lemma coe_mk (e : B₁ ≃o B₂)
    (he : ∀ {x y : B₁}, C₂ (e x) (e y) ↔ C₁ x y) : ⇑(ContactIso.mk e he) = e := rfl

/-- A contact isomorphism preserves and reflects the contact relation: `C₂ (e x) (e y) ↔ C₁ x y`. -/
theorem map_contact_iff (e : ContactIso C₁ C₂) (x y : B₁) : C₂ (e x) (e y) ↔ C₁ x y :=
  e.map_contact_iff'

/-- Every contact isomorphism preserves `⊥`. -/
@[grind =] theorem map_bot (e : ContactIso C₁ C₂) : e ⊥ = ⊥ := BotHomClass.map_bot e

/-- Every contact isomorphism preserves `⊤`. -/
@[grind =] theorem map_top (e : ContactIso C₁ C₂) : e ⊤ = ⊤ := TopHomClass.map_top e

/-- Every contact isomorphism preserves binary joins `⊔`. -/
@[grind =] theorem map_sup (e : ContactIso C₁ C₂) (x y : B₁) : e (x ⊔ y) = e x ⊔ e y :=
  SupHomClass.map_sup e x y

/-- Every contact isomorphism preserves binary meets `⊓`. -/
@[grind =] theorem map_inf (e : ContactIso C₁ C₂) (x y : B₁) : e (x ⊓ y) = e x ⊓ e y :=
  InfHomClass.map_inf e x y

/-- Every contact isomorphism preserves complements `ᶜ`. -/
@[grind =] theorem map_compl (e : ContactIso C₁ C₂) (x : B₁) : e xᶜ = (e x)ᶜ :=
  map_compl' e x

/-- Identity contact isomorphism on `(B₁, C)`. -/
@[expose] def refl (C : B₁ → B₁ → Prop) : ContactIso C C := ⟨OrderIso.refl B₁, Iff.rfl⟩

/-- Definitional equality for `ContactIso.refl`. -/
lemma refl_def (C : B₁ → B₁ → Prop) : refl C = ⟨OrderIso.refl B₁, Iff.rfl⟩ := rfl

/-- Applying `ContactIso.refl C` returns its argument unchanged. -/
@[simp, grind =] theorem refl_apply (C : B₁ → B₁ → Prop) (x : B₁) : refl C x = x := rfl

/-- Inverse of a contact isomorphism. -/
@[expose] def symm (e : ContactIso C₁ C₂) : ContactIso C₂ C₁ where
  toRelIso := e.toRelIso.symm
  map_contact_iff' {y₁ y₂} := by
    have h₁ : e (e.toRelIso.symm y₁) = y₁ := e.toRelIso.apply_symm_apply y₁
    have h₂ : e (e.toRelIso.symm y₂) = y₂ := e.toRelIso.apply_symm_apply y₂
    calc C₁ (e.toRelIso.symm y₁) (e.toRelIso.symm y₂)
        ↔ C₂ (e (e.toRelIso.symm y₁)) (e (e.toRelIso.symm y₂)) :=
          (e.map_contact_iff (e.toRelIso.symm y₁) (e.toRelIso.symm y₂)).symm
      _ ↔ C₂ y₁ y₂ := by rw [h₁, h₂]

/-- Underlying order isomorphism of `e.symm` is `e.toRelIso.symm`. -/
lemma symm_toRelIso (e : ContactIso C₁ C₂) : e.symm.toRelIso = e.toRelIso.symm := rfl

/-- Left inverse law `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : ContactIso C₁ C₂) (x : B₁) : e.symm (e x) = x :=
  e.toRelIso.symm_apply_apply x

/-- Right inverse law `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : ContactIso C₁ C₂) (y : B₂) : e (e.symm y) = y :=
  e.toRelIso.apply_symm_apply y

/-- Involution law `e.symm.symm = e`. -/
@[simp, grind =] theorem symm_symm (e : ContactIso C₁ C₂) : e.symm.symm = e := rfl

/-- Contact preservation for `e.symm`: `C₁ (e.symm y₁) (e.symm y₂) ↔ C₂ y₁ y₂`. -/
theorem symm_map_contact_iff (e : ContactIso C₁ C₂) (y₁ y₂ : B₂) :
    C₁ (e.symm y₁) (e.symm y₂) ↔ C₂ y₁ y₂ := e.symm.map_contact_iff y₁ y₂

/-- Composition of contact isomorphisms. -/
@[expose] def trans (e₁ : ContactIso C₁ C₂) (e₂ : ContactIso C₂ C₃) : ContactIso C₁ C₃ where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_contact_iff' {x y} := by
    change C₃ (e₂ (e₁ x)) (e₂ (e₁ y)) ↔ C₁ x y
    rw [e₂.map_contact_iff, e₁.map_contact_iff]

/-- Definitional equality for `ContactIso.trans`. -/
lemma trans_def (e₁ : ContactIso C₁ C₂) (e₂ : ContactIso C₂ C₃) :
    e₁.trans e₂ = ⟨e₁.toRelIso.trans e₂.toRelIso, fun {x y} ↦
      (e₂.map_contact_iff (e₁ x) (e₁ y)).trans (e₁.map_contact_iff x y)⟩ := rfl

/-- Applying `e₁.trans e₂` equals `e₂ (e₁ x)`. -/
@[simp, grind =] theorem trans_apply (e₁ : ContactIso C₁ C₂) (e₂ : ContactIso C₂ C₃) (x : B₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

end Core

section Preservation

variable {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
  {C₁ : B₁ → B₁ → Prop} {C₂ : B₂ → B₂ → Prop}

private lemma map_ne_bot_iff (e : ContactIso C₁ C₂) {x : B₁} : e x ≠ ⊥ ↔ x ≠ ⊥ :=
  ⟨fun h0 hx ↦ h0 (hx ▸ map_bot e),
   fun hx h0 ↦ hx ((EquivLike.injective e) (h0.trans (map_bot e).symm))⟩

private lemma map_ne_top_iff (e : ContactIso C₁ C₂) {x : B₁} : e x ≠ ⊤ ↔ x ≠ ⊤ :=
  ⟨fun h1 hx ↦ h1 (hx ▸ map_top e),
   fun hx h1 ↦ hx ((EquivLike.injective e) (h1.trans (map_top e).symm))⟩

private theorem isContactRelation_of_iso (e : ContactIso C₁ C₂)
    (h : IsContactRelation C₂) : IsContactRelation C₁ := by
  refine ⟨fun x ↦ ?_, fun {x} hx ↦ ?_, fun {x y} hxy ↦ ?_,
    fun {x y z} hxy hyz ↦ ?_, fun {x y z} hxyz ↦ ?_⟩
  · rw [← e.map_contact_iff, map_bot]
    exact h.contact_bot_left (e x)
  · exact (e.map_contact_iff _ _).mp
      (h.contact_self_of_ne_bot ((map_ne_bot_iff e).mpr hx))
  · exact (e.map_contact_iff _ _).mp (h.contact_symm ((e.map_contact_iff _ _).mpr hxy))
  · exact (e.map_contact_iff _ _).mp
      (h.contact_mono_right ((e.map_contact_iff _ _).mpr hxy) ((map_le_map_iff e).mpr hyz))
  · rw [← e.map_contact_iff, map_sup] at hxyz
    exact (h.contact_sup_right hxyz).elim
      (fun hy ↦ Or.inl ((e.map_contact_iff _ _).mp hy))
      (fun hz ↦ Or.inr ((e.map_contact_iff _ _).mp hz))

/-- A contact isomorphism preserves and reflects `IsContactRelation`. -/
theorem isContactRelation_iff (e : ContactIso C₁ C₂) :
    IsContactRelation C₂ ↔ IsContactRelation C₁ :=
  ⟨isContactRelation_of_iso e, isContactRelation_of_iso e.symm⟩

private theorem isOverlapContact_of_iso (e : ContactIso C₁ C₂)
    (h : IsOverlapContact C₂) : IsOverlapContact C₁ := by
  refine ⟨fun x y ↦ ?_⟩
  rw [← e.map_contact_iff, h.contact_iff_overlap, overlapContact_iff, overlapContact_iff,
    ← map_inf]
  exact map_ne_bot_iff e

/-- A contact isomorphism preserves and reflects `IsOverlapContact`. -/
theorem isOverlapContact_iff (e : ContactIso C₁ C₂) :
    IsOverlapContact C₂ ↔ IsOverlapContact C₁ :=
  ⟨isOverlapContact_of_iso e, isOverlapContact_of_iso e.symm⟩

private theorem isMaxContact_of_iso (e : ContactIso C₁ C₂)
    (h : IsMaxContact C₂) : IsMaxContact C₁ := by
  refine ⟨fun x y ↦ ?_⟩
  rw [← e.map_contact_iff, h.contact_iff_max, maxContact_iff, maxContact_iff]
  exact and_congr (map_ne_bot_iff e) (map_ne_bot_iff e)

/-- A contact isomorphism preserves and reflects `IsMaxContact`. -/
theorem isMaxContact_iff (e : ContactIso C₁ C₂) :
    IsMaxContact C₂ ↔ IsMaxContact C₁ :=
  ⟨isMaxContact_of_iso e, isMaxContact_of_iso e.symm⟩

private theorem isBCAConnected_of_iso (e : ContactIso C₁ C₂) {x : B₁}
    (h : IsBCAConnected C₂ (e x)) : IsBCAConnected C₁ x := by
  intro y z hxyz hy hz
  exact (e.map_contact_iff y z).mp (h (e y) (e z) (by rw [hxyz, map_sup])
    ((map_ne_bot_iff e).mpr hy) ((map_ne_bot_iff e).mpr hz))

/-- A contact isomorphism preserves and reflects contact-connectedness of elements. -/
theorem isBCAConnected_iff (e : ContactIso C₁ C₂) (x : B₁) :
    IsBCAConnected C₂ (e x) ↔ IsBCAConnected C₁ x := by
  refine ⟨isBCAConnected_of_iso e, fun h ↦ ?_⟩
  have h' : IsBCAConnected C₂ (e.symm.symm x) := by
    simpa using isBCAConnected_of_iso e.symm (by simpa using h)
  simpa using h'

private theorem satisfiesConnectednessAxiom_of_iso (e : ContactIso C₁ C₂)
    (h : SatisfiesConnectednessAxiom C₂) : SatisfiesConnectednessAxiom C₁ := by
  intro x hxbot hxtop
  rw [← e.map_contact_iff, map_compl]
  exact h (e x) ((map_ne_bot_iff e).mpr hxbot) ((map_ne_top_iff e).mpr hxtop)

/-- A contact isomorphism preserves and reflects `SatisfiesConnectednessAxiom`. -/
theorem satisfiesConnectednessAxiom_iff (e : ContactIso C₁ C₂) :
    SatisfiesConnectednessAxiom C₂ ↔ SatisfiesConnectednessAxiom C₁ :=
  ⟨satisfiesConnectednessAxiom_of_iso e, satisfiesConnectednessAxiom_of_iso e.symm⟩

private theorem isStrongContact_of_iso {B₁ B₂ : Type*}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    {C₁ : B₁ → B₁ → Prop} {C₂ : B₂ → B₂ → Prop} (e : ContactIso C₁ C₂)
    (h : IsStrongContact C₂) : IsStrongContact C₁ := by
  refine ⟨fun {x S} hx ↦ ?_⟩
  rw [← e.map_contact_iff, map_sSup] at hx
  obtain ⟨b', ⟨b, hbS, rfl⟩, hxb⟩ := h.contact_sSup_right hx
  exact ⟨b, hbS, (e.map_contact_iff x b).mp hxb⟩

/-- On complete Boolean algebras, a contact isomorphism preserves and reflects `IsStrongContact`
`(C4*)`. -/
theorem isStrongContact_iff {B₁ B₂ : Type*}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    {C₁ : B₁ → B₁ → Prop} {C₂ : B₂ → B₂ → Prop} (e : ContactIso C₁ C₂) :
    IsStrongContact C₂ ↔ IsStrongContact C₁ :=
  ⟨isStrongContact_of_iso e, isStrongContact_of_iso e.symm⟩

end Preservation

end ContactIso

end PaperLib.BooleanContactAlgebra

/-! ### First-order language of BCAs and Padoa invariance -/

namespace PaperLib.FirstOrder.Language

open PaperLib.BooleanContactAlgebra

/-- Function symbols for the first-order language `PaperLib.FirstOrder.Language.booleanContact` of
Boolean contact algebras: constants `bot` and `top`, unary complement `compl`, and binary join
`sup` and meet `inf`. -/
inductive BooleanContactFunc : ℕ → Type
  | bot : BooleanContactFunc 0
  | top : BooleanContactFunc 0
  | compl : BooleanContactFunc 1
  | sup : BooleanContactFunc 2
  | inf : BooleanContactFunc 2
  deriving DecidableEq

/-- Relation symbols for the first-order language `PaperLib.FirstOrder.Language.booleanContact` of
Boolean contact algebras: the binary contact relation symbol `contact`. -/
inductive BooleanContactRel : ℕ → Type
  | contact : BooleanContactRel 2
  deriving DecidableEq

/-- The first-order language $\mathcal{L}_{\mathrm{BCA}}$ of Boolean contact algebras,
consisting of function symbols `⊥, ⊤, (·)ᶜ, ⊔, ⊓` and a binary relation symbol `C`. -/
@[expose] def booleanContact : _root_.FirstOrder.Language :=
  { Functions := BooleanContactFunc
    Relations := BooleanContactRel }

/-- Definitional equality for `PaperLib.FirstOrder.Language.booleanContact`. -/
lemma booleanContact_def :
    booleanContact = { Functions := BooleanContactFunc, Relations := BooleanContactRel } := rfl

/-- Function symbols of `PaperLib.FirstOrder.Language.booleanContact` are `BooleanContactFunc`. -/
@[simp, grind =] lemma booleanContact_functions :
    booleanContact.Functions = BooleanContactFunc := rfl

/-- Relation symbols of `PaperLib.FirstOrder.Language.booleanContact` are `BooleanContactRel`. -/
@[simp, grind =] lemma booleanContact_relations :
    booleanContact.Relations = BooleanContactRel := rfl

/-- Canonical `booleanContact`-structure on a Boolean algebra `B` equipped with a binary
relation `C : B → B → Prop`. -/
@[expose, instance_reducible]
def booleanContactStructure (B : Type*) [BooleanAlgebra B] (C : B → B → Prop) :
    booleanContact.Structure B where
  funMap
    | .bot => fun _ ↦ ⊥
    | .top => fun _ ↦ ⊤
    | .compl => fun x ↦ (x 0)ᶜ
    | .sup => fun x ↦ x 0 ⊔ x 1
    | .inf => fun x ↦ x 0 ⊓ x 1
  RelMap
    | .contact => fun x ↦ C (x 0) (x 1)

/-- Evaluation of `BooleanContactFunc.bot` in `booleanContactStructure B C`. -/
@[simp] theorem booleanContactStructure_funMap_bot {B : Type*} [BooleanAlgebra B]
    (C : B → B → Prop) (x : Fin 0 → B) :
    @_root_.FirstOrder.Language.Structure.funMap booleanContact B (booleanContactStructure B C) 0
      BooleanContactFunc.bot x = ⊥ := rfl

/-- Evaluation of `BooleanContactFunc.top` in `booleanContactStructure B C`. -/
@[simp] theorem booleanContactStructure_funMap_top {B : Type*} [BooleanAlgebra B]
    (C : B → B → Prop) (x : Fin 0 → B) :
    @_root_.FirstOrder.Language.Structure.funMap booleanContact B (booleanContactStructure B C) 0
      BooleanContactFunc.top x = ⊤ := rfl

/-- Evaluation of `BooleanContactFunc.compl` in `booleanContactStructure B C`. -/
@[simp] theorem booleanContactStructure_funMap_compl {B : Type*} [BooleanAlgebra B]
    (C : B → B → Prop) (x : Fin 1 → B) :
    @_root_.FirstOrder.Language.Structure.funMap booleanContact B (booleanContactStructure B C) 1
      BooleanContactFunc.compl x = (x 0)ᶜ := rfl

/-- Evaluation of `BooleanContactFunc.sup` in `booleanContactStructure B C`. -/
@[simp] theorem booleanContactStructure_funMap_sup {B : Type*} [BooleanAlgebra B]
    (C : B → B → Prop) (x : Fin 2 → B) :
    @_root_.FirstOrder.Language.Structure.funMap booleanContact B (booleanContactStructure B C) 2
      BooleanContactFunc.sup x = x 0 ⊔ x 1 := rfl

/-- Evaluation of `BooleanContactFunc.inf` in `booleanContactStructure B C`. -/
@[simp] theorem booleanContactStructure_funMap_inf {B : Type*} [BooleanAlgebra B]
    (C : B → B → Prop) (x : Fin 2 → B) :
    @_root_.FirstOrder.Language.Structure.funMap booleanContact B (booleanContactStructure B C) 2
      BooleanContactFunc.inf x = x 0 ⊓ x 1 := rfl

/-- Evaluation of `BooleanContactRel.contact` in `booleanContactStructure B C`. -/
@[simp] theorem booleanContactStructure_relMap_contact {B : Type*} [BooleanAlgebra B]
    (C : B → B → Prop) (x : Fin 2 → B) :
    @_root_.FirstOrder.Language.Structure.RelMap booleanContact B (booleanContactStructure B C) 2
      BooleanContactRel.contact x ↔ C (x 0) (x 1) := Iff.rfl

end PaperLib.FirstOrder.Language

namespace PaperLib.BooleanContactAlgebra.ContactIso

section Padoa

open PaperLib.FirstOrder.Language

variable {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
  {C₁ : B₁ → B₁ → Prop} {C₂ : B₂ → B₂ → Prop}

/-- Lift a contact isomorphism `e : ContactIso C₁ C₂` to a first-order
`booleanContact`-isomorphism between `(B₁, booleanContactStructure B₁ C₁)` and
`(B₂, booleanContactStructure B₂ C₂)`. -/
@[expose] def toLanguageEquiv (e : ContactIso C₁ C₂) :
    @_root_.FirstOrder.Language.Equiv booleanContact B₁ B₂
      (booleanContactStructure B₁ C₁) (booleanContactStructure B₂ C₂) := by
  let _ := booleanContactStructure B₁ C₁
  let _ := booleanContactStructure B₂ C₂
  exact
    { toEquiv := e.toOrderIso.toEquiv
      map_fun' := @fun _ f x ↦ by
        cases f with
        | bot => exact e.map_bot
        | top => exact e.map_top
        | compl => exact e.map_compl (x 0)
        | sup => exact e.map_sup (x 0) (x 1)
        | inf => exact e.map_inf (x 0) (x 1)
      map_rel' := @fun _ r x ↦ by
        cases r with
        | contact => exact e.map_contact_iff (x 0) (x 1) }

/-- Underlying equivalence of `e.toLanguageEquiv` coincides with `e.toOrderIso.toEquiv`. -/
lemma toLanguageEquiv_def (e : ContactIso C₁ C₂) :
    @_root_.FirstOrder.Language.Equiv.toEquiv booleanContact B₁ B₂
        (booleanContactStructure B₁ C₁) (booleanContactStructure B₂ C₂) e.toLanguageEquiv =
      e.toOrderIso.toEquiv := rfl

/-- Evaluating `e.toLanguageEquiv` at `x` returns `e x`. -/
@[simp] lemma toLanguageEquiv_apply (e : ContactIso C₁ C₂) (x : B₁) :
    @DFunLike.coe (@_root_.FirstOrder.Language.Equiv booleanContact B₁ B₂
        (booleanContactStructure B₁ C₁) (booleanContactStructure B₂ C₂)) B₁ (fun _ ↦ B₂)
      (@EquivLike.toFunLike _ B₁ B₂
        (@_root_.FirstOrder.Language.Equiv.instEquivLike booleanContact B₁ B₂
          (booleanContactStructure B₁ C₁) (booleanContactStructure B₂ C₂)))
      e.toLanguageEquiv x = e x := rfl

/-- Bounded-formula invariance along a contact isomorphism `e : ContactIso C₁ C₂`. -/
theorem realize_boundedFormula_iff (e : ContactIso C₁ C₂) {α : Type*} {n : ℕ}
    (φ : booleanContact.BoundedFormula α n) (v : α → B₁) (xs : Fin n → B₁) :
    @_root_.FirstOrder.Language.BoundedFormula.Realize booleanContact B₂
        (booleanContactStructure B₂ C₂) α n φ (e ∘ v) (e ∘ xs) ↔
      @_root_.FirstOrder.Language.BoundedFormula.Realize booleanContact B₁
        (booleanContactStructure B₁ C₁) α n φ v xs := by
  let _ := booleanContactStructure B₁ C₁
  let _ := booleanContactStructure B₂ C₂
  exact _root_.FirstOrder.Language.StrongHomClass.realize_boundedFormula e.toLanguageEquiv φ

/-- First-order formula invariance along a contact isomorphism `e : ContactIso C₁ C₂` for any
variable type `α`. -/
theorem realize_formula_iff (e : ContactIso C₁ C₂) {α : Type*} (φ : booleanContact.Formula α)
    (v : α → B₁) :
    @_root_.FirstOrder.Language.Formula.Realize booleanContact B₂
        (booleanContactStructure B₂ C₂) α φ (e ∘ v) ↔
      @_root_.FirstOrder.Language.Formula.Realize booleanContact B₁
        (booleanContactStructure B₁ C₁) α φ v := by
  let _ := booleanContactStructure B₁ C₁
  let _ := booleanContactStructure B₂ C₂
  exact _root_.FirstOrder.Language.StrongHomClass.realize_formula e.toLanguageEquiv φ

/-- Unary first-order formula invariance along a contact isomorphism `e : ContactIso C₁ C₂`:
`(B₂, C₂) ⊨ φ(e a) ↔ (B₁, C₁) ⊨ φ(a)`. -/
theorem realize_formula_fin_one_iff (e : ContactIso C₁ C₂) (φ : booleanContact.Formula (Fin 1))
    (a : B₁) :
    @_root_.FirstOrder.Language.Formula.Realize booleanContact B₂
        (booleanContactStructure B₂ C₂) (Fin 1) φ ![e a] ↔
      @_root_.FirstOrder.Language.Formula.Realize booleanContact B₁
        (booleanContactStructure B₁ C₁) (Fin 1) φ ![a] := by
  have hcomp : (fun i : Fin 1 ↦ e ((![a] : Fin 1 → B₁) i)) = ![e a] := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  simpa only [Function.comp_def, hcomp] using e.realize_formula_iff φ ![a]

/-- **Padoa invariance for Boolean contact algebras**: if a contact isomorphism
`e : ContactIso C₁ C₂` separates two predicates `P₁ : B₁ → Prop` and `P₂ : B₂ → Prop` at some
element `a : B₁` (i.e., `¬ (P₁ a ↔ P₂ (e a))`), then no unary `booleanContact`-formula
`φ : booleanContact.Formula (Fin 1)` simultaneously defines `P₁` in `(B₁, C₁)` and `P₂` in
`(B₂, C₂)`. -/
theorem not_firstOrder_definable_of_separating (e : ContactIso C₁ C₂) {P₁ : B₁ → Prop}
    {P₂ : B₂ → Prop} {a : B₁} (hsep : ¬ (P₁ a ↔ P₂ (e a))) :
    ¬ ∃ φ : booleanContact.Formula (Fin 1),
      (∀ x : B₁,
        @_root_.FirstOrder.Language.Formula.Realize booleanContact B₁
          (booleanContactStructure B₁ C₁) (Fin 1) φ ![x] ↔ P₁ x) ∧
      (∀ y : B₂,
        @_root_.FirstOrder.Language.Formula.Realize booleanContact B₂
          (booleanContactStructure B₂ C₂) (Fin 1) φ ![y] ↔ P₂ y) := by
  rintro ⟨φ, hφ₁, hφ₂⟩
  exact hsep (((hφ₁ a).symm.trans (e.realize_formula_fin_one_iff φ a).symm).trans (hφ₂ (e a)))

end Padoa

end PaperLib.BooleanContactAlgebra.ContactIso

namespace PaperLib.FirstOrder.Language

section Witnesses

open PaperLib.BooleanContactAlgebra

/-- Positive and negative witness for `IsContactRelation` on `Bool × Bool`: `overlapContact` is a
contact relation, whereas equality `(· = ·)` fails `(C0)` and `(C3)`. -/
theorem exists_nontrivial_isContactRelation_not_isContactRelation_bool_prod :
    IsContactRelation (overlapContact (Bool × Bool)) ∧
      ¬ IsContactRelation (fun x y : Bool × Bool ↦ x = y) := by
  refine ⟨isContactRelation_overlapContact (Bool × Bool), fun h ↦ ?_⟩
  exact h.contact_bot_left (false, false) rfl

/-- Non-vacuous concrete witness for `ContactIso.not_firstOrder_definable_of_separating` on
`(Bool × Bool, overlapContact (Bool × Bool))`: the coordinate-swap contact automorphism moves
`(true, false)`, so the predicate `· = (true, false)` is not unary first-order definable in
`booleanContact`. -/
theorem exists_nontrivial_padoa_nondefinable_bool_prod :
    ∃ e : ContactIso (overlapContact (Bool × Bool)) (overlapContact (Bool × Bool)),
      e (true, false) ≠ (true, false) ∧
      ¬ ∃ φ : booleanContact.Formula (Fin 1),
        ∀ x : Bool × Bool,
          @_root_.FirstOrder.Language.Formula.Realize booleanContact (Bool × Bool)
            (booleanContactStructure (Bool × Bool) (overlapContact (Bool × Bool)))
            (Fin 1) φ ![x] ↔ x = (true, false) := by
  let swapOrder : (Bool × Bool) ≃o (Bool × Bool) :=
    { toFun := Prod.swap
      invFun := Prod.swap
      left_inv := Prod.swap_swap
      right_inv := Prod.swap_swap
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide }
  let e : ContactIso (overlapContact (Bool × Bool)) (overlapContact (Bool × Bool)) :=
    { toRelIso := swapOrder
      map_contact_iff' := fun {a b} ↦ by
        rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
        simp only [overlapContact_iff]
        change (a₂, a₁) ⊓ (b₂, b₁) ≠ ⊥ ↔ (a₁, a₂) ⊓ (b₁, b₂) ≠ ⊥
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide }
  refine ⟨e, by decide, fun ⟨φ, hφ⟩ ↦ ?_⟩
  exact e.not_firstOrder_definable_of_separating (a := (true, false)) (by decide) ⟨φ, hφ, hφ⟩

end Witnesses

end PaperLib.FirstOrder.Language
