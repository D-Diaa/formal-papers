module

public import PaperLib.Order.DoubleBooleanAlgebra.KripkeContext

/-!
# Rough Approximations of Classical Semiconcepts

This module develops Pawlak rough set approximations for classical Wille semiconcepts
`_root_.Concept.Semiconcept G M I` over a formal context `I : G → M → Prop`:

1. **Context indiscernibility spaces (`PaperLib.Concept.objIndiscernibility`,
   `PaperLib.Concept.propIndiscernibility`)**: equivalence relations on objects `G` and
   attributes `M` identifying elements with identical incidence profiles (equivalently, equal
   singleton polars), together with `PaperLib.RoughSet.IsCategory` and approximation fixed-point
   theorems for `upperPolar` and `lowerPolar`.
2. **Definable semiconcepts (`PaperLib.Concept.Semiconcept.IsDefinable`)**: semiconcepts whose
   extent and intent are unions of object and attribute indiscernibility classes, embedding of
   formal concepts (`PaperLib.Concept.toSemiconcept_isDefinable`), and single-component criteria
   for left (`s ⊓ s = s`) and right (`s ⊔ s = s`) semiconcepts.
3. **Rough lower and upper semiconcept approximations (`PaperLib.Concept.Semiconcept.roughLower`,
   `PaperLib.Concept.Semiconcept.roughUpper`)**: piecewise construction via `complexOpI`, `dualI`,
   `dualC`, and `complexOpC` from `Order.DoubleBooleanAlgebra.complexOperators`, concept-fixpoint
   equations, relational operator identities for all left and right semiconcepts, and explicit
   extent/intent formulas.
4. **Algebraic and order-theoretic properties**: definability of rough approximations, fixpoint
   characterization on definable semiconcepts, idempotence, Wille quasi-order sandwiching
   `roughLower I s ⊑ s` and `s ⊑ roughUpper I s`, extent/intent approximation inclusions,
   set-complement inclusions, and double-Boolean negation/opposition dualities.

## Main definitions

- `PaperLib.Concept.objIndiscernibility`, `PaperLib.Concept.propIndiscernibility`
- `PaperLib.Concept.Semiconcept.IsDefinable`
- `PaperLib.Concept.Semiconcept.roughLower`, `PaperLib.Concept.Semiconcept.roughUpper`

## Main results

- `PaperLib.Concept.objIndiscernibility_iff_upperPolar_eq`,
  `PaperLib.Concept.propIndiscernibility_iff_lowerPolar_eq`,
  `PaperLib.Concept.isCategory_upperPolar`, `PaperLib.Concept.isCategory_lowerPolar`
- `PaperLib.Concept.toSemiconcept_isDefinable`,
  `PaperLib.Concept.Semiconcept.isDefinable_iff_isCategory_extent_of_inf_self`,
  `PaperLib.Concept.Semiconcept.isDefinable_iff_isCategory_intent_of_sup_self`
- `PaperLib.Concept.Semiconcept.roughLower_of_isConcept`,
  `PaperLib.Concept.Semiconcept.roughUpper_of_isConcept`,
  `PaperLib.Concept.Semiconcept.roughLower_eq_complexOpI_of_inf_self`,
  `PaperLib.Concept.Semiconcept.roughUpper_eq_dualI_of_inf_self`,
  `PaperLib.Concept.Semiconcept.roughLower_eq_dualC_of_sup_self`,
  `PaperLib.Concept.Semiconcept.roughUpper_eq_complexOpC_of_sup_self`
- `PaperLib.Concept.Semiconcept.isDefinable_roughLower`,
  `PaperLib.Concept.Semiconcept.isDefinable_roughUpper`,
  `PaperLib.Concept.Semiconcept.roughLower_eq_self_of_isDefinable`,
  `PaperLib.Concept.Semiconcept.roughUpper_eq_self_of_isDefinable`,
  `PaperLib.Concept.Semiconcept.roughLower_roughLower`,
  `PaperLib.Concept.Semiconcept.roughUpper_roughUpper`,
  `PaperLib.Concept.Semiconcept.roughLower_dbaLE`,
  `PaperLib.Concept.Semiconcept.dbaLE_roughUpper`,
  `PaperLib.Concept.Semiconcept.roughLower_extent_subset_lowerApprox`,
  `PaperLib.Concept.Semiconcept.upperApprox_intent_subset_roughLower_intent`,
  `PaperLib.Concept.Semiconcept.lowerApprox_extent_subset_roughUpper_extent`,
  `PaperLib.Concept.Semiconcept.roughUpper_intent_subset_upperApprox`

## References

- R. E. Kent, *Rough concept analysis*, in *Rough Sets, Fuzzy Sets and Knowledge Discovery*
  (Springer, 1994), 248–255, DOI `10.1007/978-1-4471-3238-7_30`.
- B. Vormbrock, *The Structure of Double Boolean Algebras* (Shaker Verlag, 2006),
  ISBN `978-3-8322-4890-1`.
- P. Balbiani, *Deciding the word problem in pure double Boolean algebras*,
  J. Appl. Log. **10** (2012), no. 3, 260–273, DOI `10.1016/j.jal.2012.04.003`.
- R. Wille, *Restructuring lattice theory: an approach based on hierarchies of concepts*,
  in *Formal Concept Analysis*, LNCS **5548** (Springer, 2009),
  DOI `10.1007/978-3-642-01815-2_23`.
- Z. Pawlak, *Rough sets*, Internat. J. Comput. Inform. Sci. **11** (1982), no. 5, 341–356,
  DOI `10.1007/bf01001956`.
-/

public section

namespace PaperLib.Concept

open Set PaperLib.RoughSet Order.DoubleBooleanAlgebra
open _root_.Concept
open scoped Order.DoubleBooleanAlgebra

/-! ### 1. Context indiscernibility setoids -/

section ContextIndiscernibility

variable {G M : Type*}

/-- The object indiscernibility equivalence relation (`Setoid G`) induced by a formal context
`I : G → M → Prop`: two objects are indiscernible iff they share the same attributes. -/
@[expose] def objIndiscernibility (I : G → M → Prop) : Setoid G where
  r g₁ g₂ := ∀ m : M, I g₁ m ↔ I g₂ m
  iseqv :=
    { refl := fun _ _ ↦ Iff.rfl
      symm := fun h m ↦ (h m).symm
      trans := fun h₁₂ h₂₃ m ↦ (h₁₂ m).trans (h₂₃ m) }

/-- Definitional unfolding of `PaperLib.Concept.objIndiscernibility`. -/
theorem objIndiscernibility_def (I : G → M → Prop) :
    objIndiscernibility I =
      { r := fun g₁ g₂ ↦ ∀ m : M, I g₁ m ↔ I g₂ m
        iseqv :=
          { refl := fun _ _ ↦ Iff.rfl
            symm := fun h m ↦ (h m).symm
            trans := fun h₁₂ h₂₃ m ↦ (h₁₂ m).trans (h₂₃ m) } } := rfl

/-- Membership characterization of `PaperLib.Concept.objIndiscernibility`. -/
theorem objIndiscernibility_iff (I : G → M → Prop) (g₁ g₂ : G) :
    (objIndiscernibility I).r g₁ g₂ ↔ ∀ m : M, I g₁ m ↔ I g₂ m := Iff.rfl

/-- Two objects are `objIndiscernibility I`-equivalent iff their singleton upper polars
coincide. -/
theorem objIndiscernibility_iff_upperPolar_eq (I : G → M → Prop) (g₁ g₂ : G) :
    (objIndiscernibility I).r g₁ g₂ ↔ upperPolar I {g₁} = upperPolar I {g₂} := by
  simp only [objIndiscernibility_iff, Set.ext_iff, mem_upperPolar_iff, Set.mem_singleton_iff,
    forall_eq]

/-- The property (attribute) indiscernibility equivalence relation (`Setoid M`) induced by a
formal context `I : G → M → Prop`: two attributes are indiscernible iff they apply to the same
objects. -/
@[expose] def propIndiscernibility (I : G → M → Prop) : Setoid M where
  r m₁ m₂ := ∀ g : G, I g m₁ ↔ I g m₂
  iseqv :=
    { refl := fun _ _ ↦ Iff.rfl
      symm := fun h g ↦ (h g).symm
      trans := fun h₁₂ h₂₃ g ↦ (h₁₂ g).trans (h₂₃ g) }

/-- Definitional unfolding of `PaperLib.Concept.propIndiscernibility`. -/
theorem propIndiscernibility_def (I : G → M → Prop) :
    propIndiscernibility I =
      { r := fun m₁ m₂ ↦ ∀ g : G, I g m₁ ↔ I g m₂
        iseqv :=
          { refl := fun _ _ ↦ Iff.rfl
            symm := fun h g ↦ (h g).symm
            trans := fun h₁₂ h₂₃ g ↦ (h₁₂ g).trans (h₂₃ g) } } := rfl

/-- Membership characterization of `PaperLib.Concept.propIndiscernibility`. -/
theorem propIndiscernibility_iff (I : G → M → Prop) (m₁ m₂ : M) :
    (propIndiscernibility I).r m₁ m₂ ↔ ∀ g : G, I g m₁ ↔ I g m₂ := Iff.rfl

/-- Two attributes are `propIndiscernibility I`-equivalent iff their singleton lower polars
coincide. -/
theorem propIndiscernibility_iff_lowerPolar_eq (I : G → M → Prop) (m₁ m₂ : M) :
    (propIndiscernibility I).r m₁ m₂ ↔ lowerPolar I {m₁} = lowerPolar I {m₂} := by
  simp only [propIndiscernibility_iff, Set.ext_iff, mem_lowerPolar_iff, Set.mem_singleton_iff,
    forall_eq]

/-- Every upper polar `upperPolar I A` is a `propIndiscernibility I`-category (union of
attribute indiscernibility classes). -/
theorem isCategory_upperPolar (I : G → M → Prop) (A : Set G) :
    PaperLib.RoughSet.IsCategory (propIndiscernibility I) (upperPolar I A) := by
  rw [PaperLib.RoughSet.isCategory_iff_isCrisp]
  intro m₁ m₂ hm
  simp only [mem_upperPolar_iff]
  exact ⟨fun h g hg ↦ (hm g).mp (h hg), fun h g hg ↦ (hm g).mpr (h hg)⟩

/-- Every lower polar `lowerPolar I B` is an `objIndiscernibility I`-category (union of
object indiscernibility classes). -/
theorem isCategory_lowerPolar (I : G → M → Prop) (B : Set M) :
    PaperLib.RoughSet.IsCategory (objIndiscernibility I) (lowerPolar I B) := by
  rw [PaperLib.RoughSet.isCategory_iff_isCrisp]
  intro g₁ g₂ hg
  simp only [mem_lowerPolar_iff]
  exact ⟨fun h m hm ↦ (hg m).mp (h hm), fun h m hm ↦ (hg m).mpr (h hm)⟩

/-- Every upper polar is fixed by the attribute-indiscernibility lower approximation. -/
@[simp, grind =]
theorem lowerApprox_upperPolar_eq (I : G → M → Prop) (A : Set G) :
    PaperLib.RoughSet.lowerApprox (propIndiscernibility I).r (upperPolar I A) =
      upperPolar I A := by
  rw [PaperLib.RoughSet.lowerApprox_setoid_eq]
  exact (PaperLib.Setoid.isCrisp_iff_lowerApprox_eq (propIndiscernibility I) _).mp
    ((PaperLib.RoughSet.isCategory_iff_isCrisp _ _).mp (isCategory_upperPolar I A))

/-- Every upper polar is fixed by the attribute-indiscernibility upper approximation. -/
@[simp, grind =]
theorem upperApprox_upperPolar_eq (I : G → M → Prop) (A : Set G) :
    PaperLib.RoughSet.upperApprox (propIndiscernibility I).r (upperPolar I A) =
      upperPolar I A := by
  rw [PaperLib.RoughSet.upperApprox_setoid_eq]
  exact (PaperLib.Setoid.isCrisp_iff_upperApprox_eq (propIndiscernibility I) _).mp
    ((PaperLib.RoughSet.isCategory_iff_isCrisp _ _).mp (isCategory_upperPolar I A))

/-- Every lower polar is fixed by the object-indiscernibility lower approximation. -/
@[simp, grind =]
theorem lowerApprox_lowerPolar_eq (I : G → M → Prop) (B : Set M) :
    PaperLib.RoughSet.lowerApprox (objIndiscernibility I).r (lowerPolar I B) =
      lowerPolar I B := by
  rw [PaperLib.RoughSet.lowerApprox_setoid_eq]
  exact (PaperLib.Setoid.isCrisp_iff_lowerApprox_eq (objIndiscernibility I) _).mp
    ((PaperLib.RoughSet.isCategory_iff_isCrisp _ _).mp (isCategory_lowerPolar I B))

/-- Every lower polar is fixed by the object-indiscernibility upper approximation. -/
@[simp, grind =]
theorem upperApprox_lowerPolar_eq (I : G → M → Prop) (B : Set M) :
    PaperLib.RoughSet.upperApprox (objIndiscernibility I).r (lowerPolar I B) =
      lowerPolar I B := by
  rw [PaperLib.RoughSet.upperApprox_setoid_eq]
  exact (PaperLib.Setoid.isCrisp_iff_upperApprox_eq (objIndiscernibility I) _).mp
    ((PaperLib.RoughSet.isCategory_iff_isCrisp _ _).mp (isCategory_lowerPolar I B))

end ContextIndiscernibility

/-! ### 2. Definable semiconcepts -/

section DefinableSemiconcepts

variable {G M : Type*}

namespace Semiconcept

/-- A classical semiconcept `s : _root_.Concept.Semiconcept G M I` is definable if its extent is
an `objIndiscernibility I`-category and its intent is a `propIndiscernibility I`-category. -/
@[expose] def IsDefinable (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) : Prop :=
  PaperLib.RoughSet.IsCategory (objIndiscernibility I) s.extent ∧
    PaperLib.RoughSet.IsCategory (propIndiscernibility I) s.intent

/-- Definitional unfolding of `PaperLib.Concept.Semiconcept.IsDefinable`. -/
theorem isDefinable_def (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    IsDefinable I s =
      (PaperLib.RoughSet.IsCategory (objIndiscernibility I) s.extent ∧
        PaperLib.RoughSet.IsCategory (propIndiscernibility I) s.intent) := rfl

/-- Characterization of `PaperLib.Concept.Semiconcept.IsDefinable`. -/
@[simp, grind =]
theorem isDefinable_iff (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    IsDefinable I s ↔
      PaperLib.RoughSet.IsCategory (objIndiscernibility I) s.extent ∧
        PaperLib.RoughSet.IsCategory (propIndiscernibility I) s.intent := Iff.rfl

/-- For a left semiconcept (`s ⊓ s = s`), definability reduces to its extent being an
`objIndiscernibility I`-category. -/
theorem isDefinable_iff_isCategory_extent_of_inf_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊓ s = s) :
    IsDefinable I s ↔ PaperLib.RoughSet.IsCategory (objIndiscernibility I) s.extent := by
  have hi : s.intent = upperPolar I s.extent :=
    ((_root_.Concept.Semiconcept.inf_self_eq_iff s).mp h).symm
  rw [isDefinable_iff, hi]
  exact and_iff_left (isCategory_upperPolar I s.extent)

/-- For a right semiconcept (`s ⊔ s = s`), definability reduces to its intent being a
`propIndiscernibility I`-category. -/
theorem isDefinable_iff_isCategory_intent_of_sup_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊔ s = s) :
    IsDefinable I s ↔ PaperLib.RoughSet.IsCategory (propIndiscernibility I) s.intent := by
  have he : s.extent = lowerPolar I s.intent :=
    ((_root_.Concept.Semiconcept.sup_self_eq_iff s).mp h).symm
  rw [isDefinable_iff, he]
  exact and_iff_right (isCategory_lowerPolar I s.intent)

end Semiconcept

/-- Every formal concept embeds into `_root_.Concept.Semiconcept G M I` as a definable
semiconcept. -/
theorem toSemiconcept_isDefinable {I : G → M → Prop} (c : _root_.Concept G M I) :
    Semiconcept.IsDefinable I c.toSemiconcept := by
  rw [Semiconcept.isDefinable_iff, toSemiconcept_extent, toSemiconcept_intent]
  exact ⟨c.lowerPolar_intent ▸ isCategory_lowerPolar I c.intent,
    c.upperPolar_extent ▸ isCategory_upperPolar I c.extent⟩

end DefinableSemiconcepts

/-! ### 3. Rough lower and upper approximations of semiconcepts -/

namespace Semiconcept

section RoughApproximations

variable {G M : Type*}

/-- Rough lower approximation of a classical semiconcept
`s : _root_.Concept.Semiconcept G M I`.
- On formal concepts (`s ⊓ s = s ∧ s ⊔ s = s`), it returns `s`.
- On proper left semiconcepts (`s ⊓ s = s`), it applies `complexOpI I (objIndiscernibility I).r`.
- On proper right semiconcepts (`s ⊔ s = s`), it applies the dual closure operator `dualC`
  of `complexOperators I (objIndiscernibility I).r (propIndiscernibility I).r`. -/
noncomputable def roughLower (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    _root_.Concept.Semiconcept G M I :=
  let _ := Classical.propDecidable
  if s ⊓ s = s ∧ s ⊔ s = s then s
  else if s ⊓ s = s then complexOpI I (objIndiscernibility I).r s
  else @dualC _ _ (complexOperators I (objIndiscernibility I).r (propIndiscernibility I).r) s

/-- Definitional unfolding of `PaperLib.Concept.Semiconcept.roughLower`. -/
theorem roughLower_def (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    roughLower I s =
      (let _ := Classical.propDecidable
      if s ⊓ s = s ∧ s ⊔ s = s then s
      else if s ⊓ s = s then complexOpI I (objIndiscernibility I).r s
      else @dualC _ _
        (complexOperators I (objIndiscernibility I).r (propIndiscernibility I).r) s) := by
  rfl

/-- Rough upper approximation of a classical semiconcept
`s : _root_.Concept.Semiconcept G M I`.
- On formal concepts (`s ⊓ s = s ∧ s ⊔ s = s`), it returns `s`.
- On proper left semiconcepts (`s ⊓ s = s`), it applies the dual interior operator `dualI`
  of `complexOperators I (objIndiscernibility I).r (propIndiscernibility I).r`.
- On proper right semiconcepts (`s ⊔ s = s`), it applies
  `complexOpC I (propIndiscernibility I).r`. -/
noncomputable def roughUpper (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    _root_.Concept.Semiconcept G M I :=
  let _ := Classical.propDecidable
  if s ⊓ s = s ∧ s ⊔ s = s then s
  else if s ⊓ s = s then
    @dualI _ _ (complexOperators I (objIndiscernibility I).r (propIndiscernibility I).r) s
  else complexOpC I (propIndiscernibility I).r s

/-- Definitional unfolding of `PaperLib.Concept.Semiconcept.roughUpper`. -/
theorem roughUpper_def (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    roughUpper I s =
      (let _ := Classical.propDecidable
      if s ⊓ s = s ∧ s ⊔ s = s then s
      else if s ⊓ s = s then
        @dualI _ _ (complexOperators I (objIndiscernibility I).r (propIndiscernibility I).r) s
      else complexOpC I (propIndiscernibility I).r s) := by
  rfl

/-- On formal concepts (`s ⊓ s = s ∧ s ⊔ s = s`), `roughLower` is the identity. -/
@[simp, grind =]
theorem roughLower_of_isConcept {I : G → M → Prop} {s : _root_.Concept.Semiconcept G M I}
    (h : s ⊓ s = s ∧ s ⊔ s = s) :
    roughLower I s = s := by
  rw [roughLower_def]
  dsimp only
  split_ifs
  rfl

/-- On formal concepts (`s ⊓ s = s ∧ s ⊔ s = s`), `roughUpper` is the identity. -/
@[simp, grind =]
theorem roughUpper_of_isConcept {I : G → M → Prop} {s : _root_.Concept.Semiconcept G M I}
    (h : s ⊓ s = s ∧ s ⊔ s = s) :
    roughUpper I s = s := by
  rw [roughUpper_def]
  dsimp only
  split_ifs
  rfl

/-- For every left semiconcept (`s ⊓ s = s`), including formal concepts, `roughLower I s`
coincides with `complexOpI I (objIndiscernibility I).r s`. -/
theorem roughLower_eq_complexOpI_of_inf_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊓ s = s) :
    roughLower I s = complexOpI I (objIndiscernibility I).r s := by
  by_cases hsup : s ⊔ s = s
  · rw [roughLower_of_isConcept ⟨h, hsup⟩]
    have he : s.extent = lowerPolar I s.intent :=
      ((_root_.Concept.Semiconcept.sup_self_eq_iff s).mp hsup).symm
    have hi : upperPolar I s.extent = s.intent :=
      (_root_.Concept.Semiconcept.inf_self_eq_iff s).mp h
    apply _root_.Concept.Semiconcept.ext
    · rw [complexOpI_extent, he, lowerApprox_lowerPolar_eq]
    · rw [complexOpI_intent, he, lowerApprox_lowerPolar_eq, ← he, hi]
  · rw [roughLower_def]
    dsimp only
    split_ifs with hc
    · exact absurd hc.2 hsup
    · rfl

/-- For every left semiconcept (`s ⊓ s = s`), including formal concepts, `roughUpper I s`
coincides with `dualI` under `complexOperators`. -/
theorem roughUpper_eq_dualI_of_inf_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊓ s = s) :
    roughUpper I s =
      @dualI _ _ (complexOperators I (objIndiscernibility I).r (propIndiscernibility I).r)
        s := by
  by_cases hsup : s ⊔ s = s
  · rw [roughUpper_of_isConcept ⟨h, hsup⟩, complexOperators_dualI]
    have he : s.extent = lowerPolar I s.intent :=
      ((_root_.Concept.Semiconcept.sup_self_eq_iff s).mp hsup).symm
    have hi : upperPolar I s.extent = s.intent :=
      (_root_.Concept.Semiconcept.inf_self_eq_iff s).mp h
    apply _root_.Concept.Semiconcept.ext
    · dsimp; rw [he, upperApprox_lowerPolar_eq]
    · dsimp; rw [he, upperApprox_lowerPolar_eq, ← he, hi]
  · rw [roughUpper_def]
    dsimp only
    split_ifs with hc
    · exact absurd hc.2 hsup
    · rfl

/-- For every right semiconcept (`s ⊔ s = s`), including formal concepts, `roughLower I s`
coincides with `dualC` under `complexOperators`. -/
theorem roughLower_eq_dualC_of_sup_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊔ s = s) :
    roughLower I s =
      @dualC _ _ (complexOperators I (objIndiscernibility I).r (propIndiscernibility I).r)
        s := by
  by_cases hinf : s ⊓ s = s
  · rw [roughLower_of_isConcept ⟨hinf, h⟩, complexOperators_dualC]
    have he : lowerPolar I s.intent = s.extent :=
      (_root_.Concept.Semiconcept.sup_self_eq_iff s).mp h
    have hi : s.intent = upperPolar I s.extent :=
      ((_root_.Concept.Semiconcept.inf_self_eq_iff s).mp hinf).symm
    apply _root_.Concept.Semiconcept.ext
    · dsimp; rw [hi, upperApprox_upperPolar_eq, ← hi, he]
    · dsimp; rw [hi, upperApprox_upperPolar_eq]
  · rw [roughLower_def]
    dsimp only
    split_ifs with h1
    · exact absurd h1.1 hinf
    · rfl

/-- For every right semiconcept (`s ⊔ s = s`), including formal concepts, `roughUpper I s`
coincides with `complexOpC I (propIndiscernibility I).r s`. -/
theorem roughUpper_eq_complexOpC_of_sup_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊔ s = s) :
    roughUpper I s = complexOpC I (propIndiscernibility I).r s := by
  by_cases hinf : s ⊓ s = s
  · rw [roughUpper_of_isConcept ⟨hinf, h⟩]
    have he : lowerPolar I s.intent = s.extent :=
      (_root_.Concept.Semiconcept.sup_self_eq_iff s).mp h
    have hi : s.intent = upperPolar I s.extent :=
      ((_root_.Concept.Semiconcept.inf_self_eq_iff s).mp hinf).symm
    apply _root_.Concept.Semiconcept.ext
    · rw [complexOpC_extent, hi, lowerApprox_upperPolar_eq, ← hi, he]
    · rw [complexOpC_intent, hi, lowerApprox_upperPolar_eq]
  · rw [roughUpper_def]
    dsimp only
    split_ifs with h1
    · exact absurd h1.1 hinf
    · rfl

/-- Extent of `roughLower I s` for a left semiconcept (`s ⊓ s = s`). -/
@[simp, grind =]
theorem roughLower_extent_of_inf_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊓ s = s) :
    (roughLower I s).extent = PaperLib.RoughSet.lowerApprox (objIndiscernibility I).r s.extent := by
  rw [roughLower_eq_complexOpI_of_inf_self h, complexOpI_extent]

/-- Intent of `roughLower I s` for a left semiconcept (`s ⊓ s = s`). -/
@[simp, grind =]
theorem roughLower_intent_of_inf_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊓ s = s) :
    (roughLower I s).intent =
      upperPolar I (PaperLib.RoughSet.lowerApprox (objIndiscernibility I).r s.extent) := by
  rw [roughLower_eq_complexOpI_of_inf_self h, complexOpI_intent]

/-- Extent of `roughUpper I s` for a left semiconcept (`s ⊓ s = s`). -/
@[simp, grind =]
theorem roughUpper_extent_of_inf_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊓ s = s) :
    (roughUpper I s).extent = PaperLib.RoughSet.upperApprox (objIndiscernibility I).r s.extent := by
  rw [roughUpper_eq_dualI_of_inf_self h, complexOperators_dualI]

/-- Intent of `roughUpper I s` for a left semiconcept (`s ⊓ s = s`). -/
@[simp, grind =]
theorem roughUpper_intent_of_inf_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊓ s = s) :
    (roughUpper I s).intent =
      upperPolar I (PaperLib.RoughSet.upperApprox (objIndiscernibility I).r s.extent) := by
  rw [roughUpper_eq_dualI_of_inf_self h, complexOperators_dualI]

/-- Extent of `roughLower I s` for a right semiconcept (`s ⊔ s = s`). -/
@[simp, grind =]
theorem roughLower_extent_of_sup_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊔ s = s) :
    (roughLower I s).extent =
      lowerPolar I (PaperLib.RoughSet.upperApprox (propIndiscernibility I).r s.intent) := by
  rw [roughLower_eq_dualC_of_sup_self h, complexOperators_dualC]

/-- Intent of `roughLower I s` for a right semiconcept (`s ⊔ s = s`). -/
@[simp, grind =]
theorem roughLower_intent_of_sup_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊔ s = s) :
    (roughLower I s).intent =
      PaperLib.RoughSet.upperApprox (propIndiscernibility I).r s.intent := by
  rw [roughLower_eq_dualC_of_sup_self h, complexOperators_dualC]

/-- Extent of `roughUpper I s` for a right semiconcept (`s ⊔ s = s`). -/
@[simp, grind =]
theorem roughUpper_extent_of_sup_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊔ s = s) :
    (roughUpper I s).extent =
      lowerPolar I (PaperLib.RoughSet.lowerApprox (propIndiscernibility I).r s.intent) := by
  rw [roughUpper_eq_complexOpC_of_sup_self h, complexOpC_extent]

/-- Intent of `roughUpper I s` for a right semiconcept (`s ⊔ s = s`). -/
@[simp, grind =]
theorem roughUpper_intent_of_sup_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊔ s = s) :
    (roughUpper I s).intent =
      PaperLib.RoughSet.lowerApprox (propIndiscernibility I).r s.intent := by
  rw [roughUpper_eq_complexOpC_of_sup_self h, complexOpC_intent]

end RoughApproximations

/-! ### 4. Fundamental properties of rough semiconcept approximations -/

section FundamentalProperties

variable {G M : Type*}

private lemma setoid_refl_inst {W : Type*} (s : Setoid W) : Std.Refl s.r :=
  ⟨s.refl⟩

/-- The rough lower approximation `roughLower I s` of any semiconcept `s` is definable. -/
theorem isDefinable_roughLower (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    IsDefinable I (roughLower I s) := by
  rw [isDefinable_iff]
  rcases IsPure.inf_self_or_sup_self s with h | h
  · rw [roughLower_extent_of_inf_self h, roughLower_intent_of_inf_self h,
      PaperLib.RoughSet.lowerApprox_setoid_eq]
    exact ⟨PaperLib.RoughSet.isCategory_lowerApprox (objIndiscernibility I) s.extent,
      isCategory_upperPolar I _⟩
  · rw [roughLower_extent_of_sup_self h, roughLower_intent_of_sup_self h,
      PaperLib.RoughSet.upperApprox_setoid_eq]
    exact ⟨isCategory_lowerPolar I _,
      PaperLib.RoughSet.isCategory_upperApprox (propIndiscernibility I) s.intent⟩

/-- The rough upper approximation `roughUpper I s` of any semiconcept `s` is definable. -/
theorem isDefinable_roughUpper (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    IsDefinable I (roughUpper I s) := by
  rw [isDefinable_iff]
  rcases IsPure.inf_self_or_sup_self s with h | h
  · rw [roughUpper_extent_of_inf_self h, roughUpper_intent_of_inf_self h,
      PaperLib.RoughSet.upperApprox_setoid_eq]
    exact ⟨PaperLib.RoughSet.isCategory_upperApprox (objIndiscernibility I) s.extent,
      isCategory_upperPolar I _⟩
  · rw [roughUpper_extent_of_sup_self h, roughUpper_intent_of_sup_self h,
      PaperLib.RoughSet.lowerApprox_setoid_eq]
    exact ⟨isCategory_lowerPolar I _,
      PaperLib.RoughSet.isCategory_lowerApprox (propIndiscernibility I) s.intent⟩

/-- Every definable semiconcept is fixed by `roughLower I`. -/
theorem roughLower_eq_self_of_isDefinable {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : IsDefinable I s) :
    roughLower I s = s := by
  rw [isDefinable_iff, PaperLib.RoughSet.isCategory_iff_isCrisp,
    PaperLib.RoughSet.isCategory_iff_isCrisp] at h
  rcases IsPure.inf_self_or_sup_self s with hs | hs
  · have he : PaperLib.RoughSet.lowerApprox (objIndiscernibility I).r s.extent = s.extent := by
      rw [PaperLib.RoughSet.lowerApprox_setoid_eq]
      exact (PaperLib.Setoid.isCrisp_iff_lowerApprox_eq (objIndiscernibility I) _).mp h.1
    apply _root_.Concept.Semiconcept.ext
    · rw [roughLower_extent_of_inf_self hs, he]
    · rw [roughLower_intent_of_inf_self hs, he,
        (_root_.Concept.Semiconcept.inf_self_eq_iff s).mp hs]
  · have hi : PaperLib.RoughSet.upperApprox (propIndiscernibility I).r s.intent = s.intent := by
      rw [PaperLib.RoughSet.upperApprox_setoid_eq]
      exact (PaperLib.Setoid.isCrisp_iff_upperApprox_eq (propIndiscernibility I) _).mp h.2
    apply _root_.Concept.Semiconcept.ext
    · rw [roughLower_extent_of_sup_self hs, hi,
        (_root_.Concept.Semiconcept.sup_self_eq_iff s).mp hs]
    · rw [roughLower_intent_of_sup_self hs, hi]

/-- Every definable semiconcept is fixed by `roughUpper I`. -/
theorem roughUpper_eq_self_of_isDefinable {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : IsDefinable I s) :
    roughUpper I s = s := by
  rw [isDefinable_iff, PaperLib.RoughSet.isCategory_iff_isCrisp,
    PaperLib.RoughSet.isCategory_iff_isCrisp] at h
  rcases IsPure.inf_self_or_sup_self s with hs | hs
  · have he : PaperLib.RoughSet.upperApprox (objIndiscernibility I).r s.extent = s.extent := by
      rw [PaperLib.RoughSet.upperApprox_setoid_eq]
      exact (PaperLib.Setoid.isCrisp_iff_upperApprox_eq (objIndiscernibility I) _).mp h.1
    apply _root_.Concept.Semiconcept.ext
    · rw [roughUpper_extent_of_inf_self hs, he]
    · rw [roughUpper_intent_of_inf_self hs, he,
        (_root_.Concept.Semiconcept.inf_self_eq_iff s).mp hs]
  · have hi : PaperLib.RoughSet.lowerApprox (propIndiscernibility I).r s.intent = s.intent := by
      rw [PaperLib.RoughSet.lowerApprox_setoid_eq]
      exact (PaperLib.Setoid.isCrisp_iff_lowerApprox_eq (propIndiscernibility I) _).mp h.2
    apply _root_.Concept.Semiconcept.ext
    · rw [roughUpper_extent_of_sup_self hs, hi,
        (_root_.Concept.Semiconcept.sup_self_eq_iff s).mp hs]
    · rw [roughUpper_intent_of_sup_self hs, hi]

/-- A semiconcept is definable iff it is a fixed point of `roughLower I`. -/
theorem roughLower_eq_self_iff_isDefinable (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    roughLower I s = s ↔ IsDefinable I s :=
  ⟨fun h ↦ h ▸ isDefinable_roughLower I s, roughLower_eq_self_of_isDefinable⟩

/-- A semiconcept is definable iff it is a fixed point of `roughUpper I`. -/
theorem roughUpper_eq_self_iff_isDefinable (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    roughUpper I s = s ↔ IsDefinable I s :=
  ⟨fun h ↦ h ▸ isDefinable_roughUpper I s, roughUpper_eq_self_of_isDefinable⟩

/-- Idempotence of the rough lower semiconcept approximation. -/
@[simp, grind =]
theorem roughLower_roughLower (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    roughLower I (roughLower I s) = roughLower I s :=
  roughLower_eq_self_of_isDefinable (isDefinable_roughLower I s)

/-- Idempotence of the rough upper semiconcept approximation. -/
@[simp, grind =]
theorem roughUpper_roughUpper (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    roughUpper I (roughUpper I s) = roughUpper I s :=
  roughUpper_eq_self_of_isDefinable (isDefinable_roughUpper I s)

/-- Deflationarity of `roughLower I` in Wille's quasi-order: `roughLower I s ⊑ s`. -/
theorem roughLower_dbaLE (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    roughLower I s ⊑ s := by
  have _ : Std.Refl (objIndiscernibility I).r := setoid_refl_inst _
  have _ : Std.Refl (propIndiscernibility I).r := setoid_refl_inst _
  rw [_root_.Concept.Semiconcept.dbaLE_iff]
  rcases IsPure.inf_self_or_sup_self s with h | h
  · rw [roughLower_extent_of_inf_self h, roughLower_intent_of_inf_self h]
    have hsub : PaperLib.RoughSet.lowerApprox (objIndiscernibility I).r s.extent ⊆ s.extent :=
      PaperLib.RoughSet.lowerApprox_subset (objIndiscernibility I).r s.extent
    refine ⟨hsub, ?_⟩
    rw [← (_root_.Concept.Semiconcept.inf_self_eq_iff s).mp h]
    exact upperPolar_anti I hsub
  · rw [roughLower_extent_of_sup_self h, roughLower_intent_of_sup_self h]
    have hsub : s.intent ⊆ PaperLib.RoughSet.upperApprox (propIndiscernibility I).r s.intent :=
      PaperLib.RoughSet.subset_upperApprox (propIndiscernibility I).r s.intent
    refine ⟨?_, hsub⟩
    rw [← (_root_.Concept.Semiconcept.sup_self_eq_iff s).mp h]
    exact lowerPolar_anti I hsub

/-- Inflationarity of `roughUpper I` in Wille's quasi-order: `s ⊑ roughUpper I s`. -/
theorem dbaLE_roughUpper (I : G → M → Prop) (s : _root_.Concept.Semiconcept G M I) :
    s ⊑ roughUpper I s := by
  have _ : Std.Refl (objIndiscernibility I).r := setoid_refl_inst _
  have _ : Std.Refl (propIndiscernibility I).r := setoid_refl_inst _
  rw [_root_.Concept.Semiconcept.dbaLE_iff]
  rcases IsPure.inf_self_or_sup_self s with h | h
  · rw [roughUpper_extent_of_inf_self h, roughUpper_intent_of_inf_self h]
    have hsub : s.extent ⊆ PaperLib.RoughSet.upperApprox (objIndiscernibility I).r s.extent :=
      PaperLib.RoughSet.subset_upperApprox (objIndiscernibility I).r s.extent
    refine ⟨hsub, ?_⟩
    rw [← (_root_.Concept.Semiconcept.inf_self_eq_iff s).mp h]
    exact upperPolar_anti I hsub
  · rw [roughUpper_extent_of_sup_self h, roughUpper_intent_of_sup_self h]
    have hsub : PaperLib.RoughSet.lowerApprox (propIndiscernibility I).r s.intent ⊆ s.intent :=
      PaperLib.RoughSet.lowerApprox_subset (propIndiscernibility I).r s.intent
    refine ⟨?_, hsub⟩
    rw [← (_root_.Concept.Semiconcept.sup_self_eq_iff s).mp h]
    exact lowerPolar_anti I hsub

/-- The extent of `roughLower I s` is contained in the object lower approximation of
`s.extent`. -/
theorem roughLower_extent_subset_lowerApprox (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    (roughLower I s).extent ⊆ PaperLib.RoughSet.lowerApprox (objIndiscernibility I).r s.extent := by
  have _ : Std.Refl (propIndiscernibility I).r := setoid_refl_inst _
  rcases IsPure.inf_self_or_sup_self s with h | h
  · rw [roughLower_extent_of_inf_self h]
  · rw [roughLower_extent_of_sup_self h]
    have he : lowerPolar I s.intent = s.extent :=
      (_root_.Concept.Semiconcept.sup_self_eq_iff s).mp h
    rw [← he, lowerApprox_lowerPolar_eq]
    exact lowerPolar_anti I
      (PaperLib.RoughSet.subset_upperApprox (propIndiscernibility I).r s.intent)

/-- The attribute upper approximation of `s.intent` is contained in the intent of
`roughLower I s`. -/
theorem upperApprox_intent_subset_roughLower_intent (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    PaperLib.RoughSet.upperApprox (propIndiscernibility I).r s.intent ⊆
      (roughLower I s).intent := by
  have _ : Std.Refl (objIndiscernibility I).r := setoid_refl_inst _
  rcases IsPure.inf_self_or_sup_self s with h | h
  · rw [roughLower_intent_of_inf_self h]
    have hi : upperPolar I s.extent = s.intent :=
      (_root_.Concept.Semiconcept.inf_self_eq_iff s).mp h
    rw [← hi, upperApprox_upperPolar_eq]
    exact upperPolar_anti I
      (PaperLib.RoughSet.lowerApprox_subset (objIndiscernibility I).r s.extent)
  · rw [roughLower_intent_of_sup_self h]

/-- The object upper approximation of `s.extent` is contained in the extent of
`roughUpper I s`. -/
theorem upperApprox_extent_subset_roughUpper_extent (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    PaperLib.RoughSet.upperApprox (objIndiscernibility I).r s.extent ⊆ (roughUpper I s).extent := by
  have _ : Std.Refl (propIndiscernibility I).r := setoid_refl_inst _
  rcases IsPure.inf_self_or_sup_self s with h | h
  · rw [roughUpper_extent_of_inf_self h]
  · rw [roughUpper_extent_of_sup_self h]
    have he : lowerPolar I s.intent = s.extent :=
      (_root_.Concept.Semiconcept.sup_self_eq_iff s).mp h
    rw [← he, upperApprox_lowerPolar_eq]
    exact lowerPolar_anti I
      (PaperLib.RoughSet.lowerApprox_subset (propIndiscernibility I).r s.intent)

/-- The object lower approximation of `s.extent` is contained in the extent of
`roughUpper I s`. -/
theorem lowerApprox_extent_subset_roughUpper_extent (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    PaperLib.RoughSet.lowerApprox (objIndiscernibility I).r s.extent ⊆ (roughUpper I s).extent := by
  have _ : Std.Refl (objIndiscernibility I).r := setoid_refl_inst _
  exact (PaperLib.RoughSet.lowerApprox_subset_upperApprox (objIndiscernibility I).r s.extent).trans
    (upperApprox_extent_subset_roughUpper_extent I s)

/-- The intent of `roughUpper I s` is contained in the attribute lower approximation of
`s.intent`. -/
theorem roughUpper_intent_subset_lowerApprox (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    (roughUpper I s).intent ⊆
      PaperLib.RoughSet.lowerApprox (propIndiscernibility I).r s.intent := by
  have _ : Std.Refl (objIndiscernibility I).r := setoid_refl_inst _
  rcases IsPure.inf_self_or_sup_self s with h | h
  · rw [roughUpper_intent_of_inf_self h]
    have hi : upperPolar I s.extent = s.intent :=
      (_root_.Concept.Semiconcept.inf_self_eq_iff s).mp h
    rw [← hi, lowerApprox_upperPolar_eq]
    exact upperPolar_anti I
      (PaperLib.RoughSet.subset_upperApprox (objIndiscernibility I).r s.extent)
  · rw [roughUpper_intent_of_sup_self h]

/-- The intent of `roughUpper I s` is contained in the attribute upper approximation of
`s.intent`. -/
theorem roughUpper_intent_subset_upperApprox (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    (roughUpper I s).intent ⊆
      PaperLib.RoughSet.upperApprox (propIndiscernibility I).r s.intent := by
  have _ : Std.Refl (propIndiscernibility I).r := setoid_refl_inst _
  exact (roughUpper_intent_subset_lowerApprox I s).trans
    (PaperLib.RoughSet.lowerApprox_subset_upperApprox (propIndiscernibility I).r s.intent)

/-- Set-complement inclusion for `roughUpper` extents:
`(roughUpper I s).extentᶜ ⊆ lowerApprox (objIndiscernibility I).r s.extentᶜ`. -/
theorem compl_roughUpper_extent_subset_lowerApprox_compl (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    (roughUpper I s).extentᶜ ⊆
      PaperLib.RoughSet.lowerApprox (objIndiscernibility I).r s.extentᶜ := by
  rw [PaperLib.RoughSet.lowerApprox_compl]
  exact Set.compl_subset_compl.mpr (upperApprox_extent_subset_roughUpper_extent I s)

/-- Set-complement inclusion for `roughLower` extents:
`upperApprox (objIndiscernibility I).r s.extentᶜ ⊆ (roughLower I s).extentᶜ`. -/
theorem upperApprox_compl_extent_subset_compl_roughLower_extent (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    PaperLib.RoughSet.upperApprox (objIndiscernibility I).r s.extentᶜ ⊆
      (roughLower I s).extentᶜ := by
  rw [PaperLib.RoughSet.upperApprox_compl]
  exact Set.compl_subset_compl.mpr (roughLower_extent_subset_lowerApprox I s)

/-- Set-complement inclusion for `roughLower` intents:
`(roughLower I s).intentᶜ ⊆ lowerApprox (propIndiscernibility I).r s.intentᶜ`. -/
theorem compl_roughLower_intent_subset_lowerApprox_compl (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    (roughLower I s).intentᶜ ⊆
      PaperLib.RoughSet.lowerApprox (propIndiscernibility I).r s.intentᶜ := by
  rw [PaperLib.RoughSet.lowerApprox_compl]
  exact Set.compl_subset_compl.mpr (upperApprox_intent_subset_roughLower_intent I s)

/-- Set-complement inclusion for `roughUpper` intents:
`upperApprox (propIndiscernibility I).r s.intentᶜ ⊆ (roughUpper I s).intentᶜ`. -/
theorem upperApprox_compl_intent_subset_compl_roughUpper_intent (I : G → M → Prop)
    (s : _root_.Concept.Semiconcept G M I) :
    PaperLib.RoughSet.upperApprox (propIndiscernibility I).r s.intentᶜ ⊆
      (roughUpper I s).intentᶜ := by
  rw [PaperLib.RoughSet.upperApprox_compl]
  exact Set.compl_subset_compl.mpr (roughUpper_intent_subset_lowerApprox I s)

/-- Negation duality for left semiconcepts (`s ⊓ s = s`):
`roughUpper I s = neg (roughLower I (neg s))`. -/
theorem roughUpper_eq_neg_roughLower_neg_of_inf_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊓ s = s) :
    roughUpper I s = neg (roughLower I (neg s)) := by
  have hneg : neg s ⊓ neg s = neg s := neg_inf_neg_self s
  apply _root_.Concept.Semiconcept.ext
  · rw [roughUpper_extent_of_inf_self h, _root_.Concept.Semiconcept.neg_extent,
      roughLower_extent_of_inf_self hneg, _root_.Concept.Semiconcept.neg_extent,
      ← PaperLib.RoughSet.upperApprox_eq_compl_lowerApprox_compl]
  · rw [roughUpper_intent_of_inf_self h, _root_.Concept.Semiconcept.neg_intent,
      roughLower_extent_of_inf_self hneg, _root_.Concept.Semiconcept.neg_extent,
      ← PaperLib.RoughSet.upperApprox_eq_compl_lowerApprox_compl]

/-- Negation duality for left semiconcepts (`s ⊓ s = s`):
`roughLower I s = neg (roughUpper I (neg s))`. -/
theorem roughLower_eq_neg_roughUpper_neg_of_inf_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊓ s = s) :
    roughLower I s = neg (roughUpper I (neg s)) := by
  have hneg : neg s ⊓ neg s = neg s := neg_inf_neg_self s
  apply _root_.Concept.Semiconcept.ext
  · rw [roughLower_extent_of_inf_self h, _root_.Concept.Semiconcept.neg_extent,
      roughUpper_extent_of_inf_self hneg, _root_.Concept.Semiconcept.neg_extent,
      PaperLib.RoughSet.upperApprox_compl, compl_compl]
  · rw [roughLower_intent_of_inf_self h, _root_.Concept.Semiconcept.neg_intent,
      roughUpper_extent_of_inf_self hneg, _root_.Concept.Semiconcept.neg_extent,
      PaperLib.RoughSet.upperApprox_compl, compl_compl]

/-- Opposition duality for right semiconcepts (`s ⊔ s = s`):
`roughLower I s = opp (roughUpper I (opp s))`. -/
theorem roughLower_eq_opp_roughUpper_opp_of_sup_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊔ s = s) :
    roughLower I s = opp (roughUpper I (opp s)) := by
  have hopp : opp s ⊔ opp s = opp s := opp_sup_opp_self s
  apply _root_.Concept.Semiconcept.ext
  · rw [roughLower_extent_of_sup_self h, _root_.Concept.Semiconcept.opp_extent,
      roughUpper_intent_of_sup_self hopp, _root_.Concept.Semiconcept.opp_intent,
      ← PaperLib.RoughSet.upperApprox_eq_compl_lowerApprox_compl]
  · rw [roughLower_intent_of_sup_self h, _root_.Concept.Semiconcept.opp_intent,
      roughUpper_intent_of_sup_self hopp, _root_.Concept.Semiconcept.opp_intent,
      ← PaperLib.RoughSet.upperApprox_eq_compl_lowerApprox_compl]

/-- Opposition duality for right semiconcepts (`s ⊔ s = s`):
`roughUpper I s = opp (roughLower I (opp s))`. -/
theorem roughUpper_eq_opp_roughLower_opp_of_sup_self {I : G → M → Prop}
    {s : _root_.Concept.Semiconcept G M I} (h : s ⊔ s = s) :
    roughUpper I s = opp (roughLower I (opp s)) := by
  have hopp : opp s ⊔ opp s = opp s := opp_sup_opp_self s
  apply _root_.Concept.Semiconcept.ext
  · rw [roughUpper_extent_of_sup_self h, _root_.Concept.Semiconcept.opp_extent,
      roughLower_intent_of_sup_self hopp, _root_.Concept.Semiconcept.opp_intent,
      PaperLib.RoughSet.upperApprox_compl, compl_compl]
  · rw [roughUpper_intent_of_sup_self h, _root_.Concept.Semiconcept.opp_intent,
      roughLower_intent_of_sup_self hopp, _root_.Concept.Semiconcept.opp_intent,
      PaperLib.RoughSet.upperApprox_compl, compl_compl]

end FundamentalProperties

end Semiconcept

/-! ### 5. Non-degenerate finite witness -/

section FiniteWitness

private def finThreeTwoRel (g : Fin 3) (m : Fin 2) : Prop :=
  m = 0 ∨ g = 2

private theorem finThreeTwoRel_iff (g : Fin 3) (m : Fin 2) :
    finThreeTwoRel g m ↔ m = 0 ∨ g = 2 := Iff.rfl

private theorem finThreeTwo_roughSemiconcept_witness :
    let I := finThreeTwoRel
    ∃ s : _root_.Concept.Semiconcept (Fin 3) (Fin 2) I,
      ¬ Semiconcept.IsDefinable I s ∧
      Semiconcept.roughLower I s ≠ s ∧
      Semiconcept.roughUpper I s ≠ s ∧
      Semiconcept.IsDefinable I (Semiconcept.roughLower I s) ∧
      Semiconcept.roughLower I s ⊔ Semiconcept.roughLower I s ≠ Semiconcept.roughLower I s := by
  intro I
  let s : _root_.Concept.Semiconcept (Fin 3) (Fin 2) I := _root_.Concept.Semiconcept.ofObj I 0
  have hinf : s ⊓ s = s := _root_.Concept.Semiconcept.ofObj_inf_self I 0
  have h01 : (objIndiscernibility I).r 0 1 := by
    intro m
    simp [I, finThreeTwoRel_iff]
  have hnot_def : ¬ Semiconcept.IsDefinable I s := by
    intro hdef
    have hcrisp : PaperLib.Setoid.IsCrisp (objIndiscernibility I) s.extent :=
      (PaperLib.RoughSet.isCategory_iff_isCrisp _ _).mp hdef.1
    have hmem1 : (1 : Fin 3) ∈ s.extent :=
      (hcrisp h01).mp (by simp [s, _root_.Concept.Semiconcept.ofObj_extent])
    simp [s, _root_.Concept.Semiconcept.ofObj_extent] at hmem1
  have hlow_ne : Semiconcept.roughLower I s ≠ s := by
    intro heq
    have hmem0 : (0 : Fin 3) ∈ (Semiconcept.roughLower I s).extent := by
      rw [heq]
      simp [s, _root_.Concept.Semiconcept.ofObj_extent]
    rw [Semiconcept.roughLower_extent_of_inf_self hinf, PaperLib.RoughSet.mem_lowerApprox] at hmem0
    have hmem1 : (1 : Fin 3) ∈ s.extent := hmem0 1 h01
    simp [s, _root_.Concept.Semiconcept.ofObj_extent] at hmem1
  have hupp_ne : Semiconcept.roughUpper I s ≠ s := by
    intro heq
    have hmem1 : (1 : Fin 3) ∈ (Semiconcept.roughUpper I s).extent := by
      rw [Semiconcept.roughUpper_extent_of_inf_self hinf, PaperLib.RoughSet.mem_upperApprox]
      exact ⟨0, ((objIndiscernibility I).symm h01),
        by simp [s, _root_.Concept.Semiconcept.ofObj_extent]⟩
    rw [heq] at hmem1
    simp [s, _root_.Concept.Semiconcept.ofObj_extent] at hmem1
  have hlow_not_concept :
      Semiconcept.roughLower I s ⊔ Semiconcept.roughLower I s ≠ Semiconcept.roughLower I s := by
    intro heq
    have hmem2 : (2 : Fin 3) ∈ (Semiconcept.roughLower I s).extent := by
      rw [← heq, _root_.Concept.Semiconcept.sup_extent, mem_lowerPolar_iff]
      intro m _
      exact Or.inr rfl
    rw [Semiconcept.roughLower_extent_of_inf_self hinf, PaperLib.RoughSet.mem_lowerApprox] at hmem2
    have h20 : (2 : Fin 3) ∈ s.extent := hmem2 2 ((objIndiscernibility I).refl 2)
    simp [s, _root_.Concept.Semiconcept.ofObj_extent] at h20
  exact ⟨s, hnot_def, hlow_ne, hupp_ne, Semiconcept.isDefinable_roughLower I s, hlow_not_concept⟩

end FiniteWitness

end PaperLib.Concept
