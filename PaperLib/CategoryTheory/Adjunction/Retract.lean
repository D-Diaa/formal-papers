/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.ObjectProperty.Retract

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# Semi-Split Adjunctions, Retract Partners, Object Properties, and Discrete Pullbacks

Even when an adjunction `F ⊣ U : D ⥤ C` is neither an equivalence nor idempotent, one-sided
splittings of its counit or unit control conservativity and retract generation: if every counit
component `ε_Y : F(U(Y)) ⟶ Y` is a split epimorphism, then `U` is both faithful and conservative
(reflects isomorphisms) while `F` exhibits every object of `D` as a retract of an image object
`F(U(Y))`. Dually, if every unit component `η_X : X ⟶ U(F(X))` is a split monomorphism, then `F`
is faithful and reflects isomorphisms while `U` admits `F` as a split partner. All results are
proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Functor.HasSplitPartner`: predicate expressing that a functor `F : C ⥤ D`
  admits a functor `G : D ⥤ C` realizing every object `V : D` as a retract of `F.obj (G.obj V)`.
- `PaperLib.CategoryTheory.ObjectProperty.Preserves`: functorial preservation predicate between
  object properties `P_C : ObjectProperty C` and `P_D : ObjectProperty D`.
- `PaperLib.CategoryTheory.Discrete.pullback`,
  `PaperLib.CategoryTheory.Discrete.postcompEquivalence`: contravariant precomposition pullbacks
  on discrete functor categories and postcomposition equivalences.
- `PaperLib.CategoryTheory.Adjunction.retractRightObj`,
  `PaperLib.CategoryTheory.Adjunction.retractLeftObj`: canonical image retracts of any adjunction
  coming from the right and left triangle identities.

## Main results

- `PaperLib.CategoryTheory.Adjunction.faithful_right_of_isSplitEpi_counit`,
  `PaperLib.CategoryTheory.Adjunction.reflectsIsomorphisms_right_of_isSplitEpi_counit`,
  `PaperLib.CategoryTheory.Adjunction.hasSplitPartner_left_of_isSplitEpi_counit`,
  `PaperLib.CategoryTheory.Adjunction.faithful_left_of_isSplitMono_unit`,
  `PaperLib.CategoryTheory.Adjunction.reflectsIsomorphisms_left_of_isSplitMono_unit`,
  `PaperLib.CategoryTheory.Adjunction.hasSplitPartner_right_of_isSplitMono_unit`:
  faithfulness, isomorphism reflection, and split retract partner existence for semi-split counits
  and units.
- `PaperLib.CategoryTheory.Functor.hasSplitPartner_id`,
  `PaperLib.CategoryTheory.Equivalence.hasSplitPartner_functor`,
  `PaperLib.CategoryTheory.Equivalence.hasSplitPartner_inverse`,
  `PaperLib.CategoryTheory.hasSplitPartner_reflector`,
  `PaperLib.CategoryTheory.hasSplitPartner_coreflector`,
  `PaperLib.CategoryTheory.Functor.HasSplitPartner.comp`,
  `PaperLib.CategoryTheory.Functor.HasSplitPartner.of_iso`,
  `PaperLib.CategoryTheory.Functor.hasSplitPartner_iff_of_iso`,
  `PaperLib.CategoryTheory.Functor.HasSplitPartner.forall_of_isStableUnderRetracts`,
  `PaperLib.CategoryTheory.Functor.HasSplitPartner.eq_top_of_isStableUnderRetracts`,
  `PaperLib.CategoryTheory.Functor.not_hasSplitPartner_const_of_isEmpty_retract`,
  `PaperLib.CategoryTheory.Functor.not_hasSplitPartner_const_zero`:
  closure rules, retract-stable object-property generation, and constant-functor obstructions for
  `Functor.HasSplitPartner`.
- `PaperLib.CategoryTheory.ObjectProperty.preserves_iff_le_inverseImage`,
  `PaperLib.CategoryTheory.ObjectProperty.preserves_iff_map_le`,
  `PaperLib.CategoryTheory.ObjectProperty.preserves_id`,
  `PaperLib.CategoryTheory.ObjectProperty.Preserves.mono_left`,
  `PaperLib.CategoryTheory.ObjectProperty.Preserves.mono_right`,
  `PaperLib.CategoryTheory.ObjectProperty.Preserves.mono`,
  `PaperLib.CategoryTheory.ObjectProperty.Preserves.comp`,
  `PaperLib.CategoryTheory.ObjectProperty.Preserves.of_iso`,
  `PaperLib.CategoryTheory.ObjectProperty.preserves_iff_of_iso`,
  `PaperLib.CategoryTheory.ObjectProperty.Preserves.of_iso_comp`,
  `PaperLib.CategoryTheory.ObjectProperty.not_preserves_const`:
  order, composition, natural-isomorphism, and constant-functor calculus of
  `ObjectProperty.Preserves`.
- `PaperLib.CategoryTheory.Discrete.pullbackCompIso`,
  `PaperLib.CategoryTheory.Discrete.hasSplitPartner_pullback_of_leftInverse`,
  `PaperLib.CategoryTheory.Discrete.reflectsIsomorphisms_pullback_of_surjective`,
  `PaperLib.CategoryTheory.Discrete.surjective_of_reflectsIsomorphisms_pullback`,
  `PaperLib.CategoryTheory.Discrete.reflectsIsomorphisms_pullback_iff_surjective`,
  `PaperLib.CategoryTheory.Discrete.not_reflectsIsomorphisms_pullback_of_not_surjective`:
  composition coherence, left-invertible split partners, and exact surjective conservativity
  criterion for discrete pullbacks.

## References

* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics 50, Ch. 1 and Ch. 3, Sections 3.1, 3.4, ISBN 0-521-44178-1.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), Graduate Texts in Mathematics 5,
  Ch. IV, Sections 1, 3, 4, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 4, Sections
  4.2 and 4.5, ISBN 048680903X.

## Tags

adjunction, split epimorphism, split monomorphism, retract, conservative functor,
discrete category
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor Opposite CategoryTheory.Limits
open scoped ZeroObject

namespace PaperLib.CategoryTheory

/-! ### 1. Split retract partners, object-property preservation, and discrete pullbacks -/

section Definitions

/-- A functor `F : C ⥤ D` *admits a split partner* if there exists a functor `G : D ⥤ C` such that
every object `V : D` is a categorical retract of `F.obj (G.obj V)`. -/
def Functor.HasSplitPartner {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) : Prop :=
  ∃ G : D ⥤ C, ∀ V : D, Nonempty (Retract V (F.obj (G.obj V)))

/-- Characterization of `PaperLib.CategoryTheory.Functor.HasSplitPartner` as existence of a
functor exhibiting every target object as a categorical retract. -/
@[grind =]
lemma Functor.hasSplitPartner_iff {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    Functor.HasSplitPartner F ↔
      ∃ G : D ⥤ C, ∀ V : D, Nonempty (Retract V (F.obj (G.obj V))) := by
  exact Iff.rfl

/-- Given object properties `P_C : ObjectProperty C` and `P_D : ObjectProperty D`, a functor
`F : C ⥤ D` *preserves* the property from `P_C` to `P_D` if `P_C X → P_D (F.obj X)` for every
`X : C`. -/
def ObjectProperty.Preserves {C D : Type*} [Category* C] [Category* D]
    (P_C : _root_.CategoryTheory.ObjectProperty C)
    (P_D : _root_.CategoryTheory.ObjectProperty D) (F : C ⥤ D) : Prop :=
  ∀ X : C, P_C X → P_D (F.obj X)

/-- Characterization of `PaperLib.CategoryTheory.ObjectProperty.Preserves` as pointwise implication
along `F`. -/
@[grind =]
lemma ObjectProperty.preserves_iff {C D : Type*} [Category* C] [Category* D]
    (P_C : _root_.CategoryTheory.ObjectProperty C)
    (P_D : _root_.CategoryTheory.ObjectProperty D) (F : C ⥤ D) :
    ObjectProperty.Preserves P_C P_D F ↔ ∀ X : C, P_C X → P_D (F.obj X) := by
  exact Iff.rfl

/-- Contravariant discrete pullback functor `(Discrete Y ⥤ C) ⥤ (Discrete X ⥤ C)` acting by
precomposition along a map `f : X → Y`. -/
@[expose]
def Discrete.pullback {X Y C : Type*} [Category* C] (f : X → Y) :
    (_root_.CategoryTheory.Discrete Y ⥤ C) ⥤ (_root_.CategoryTheory.Discrete X ⥤ C) :=
  (whiskeringLeft (_root_.CategoryTheory.Discrete X)
    (_root_.CategoryTheory.Discrete Y) C).obj
    (_root_.CategoryTheory.Discrete.functor (_root_.CategoryTheory.Discrete.mk ∘ f))

/-- Explicit characterization of `PaperLib.CategoryTheory.Discrete.pullback` via
`Functor.whiskeringLeft`. -/
lemma Discrete.pullback_def {X Y C : Type*} [Category* C] (f : X → Y) :
    Discrete.pullback (C := C) f =
      (whiskeringLeft (_root_.CategoryTheory.Discrete X)
        (_root_.CategoryTheory.Discrete Y) C).obj
        (_root_.CategoryTheory.Discrete.functor (_root_.CategoryTheory.Discrete.mk ∘ f)) :=
  rfl

/-- Object evaluation of `PaperLib.CategoryTheory.Discrete.pullback f` on a discrete diagram `F`
at `x`. -/
@[simp, grind =]
lemma Discrete.pullback_obj_obj {X Y C : Type*} [Category* C] (f : X → Y)
    (F : _root_.CategoryTheory.Discrete Y ⥤ C) (x : X) :
    ((Discrete.pullback f).obj F).obj ⟨x⟩ = F.obj ⟨f x⟩ :=
  rfl

/-- Morphism component of `PaperLib.CategoryTheory.Discrete.pullback f` on a natural
transformation `α` at `x`. -/
@[simp, grind =]
lemma Discrete.pullback_map_app {X Y C : Type*} [Category* C] (f : X → Y)
    {F G : _root_.CategoryTheory.Discrete Y ⥤ C} (α : F ⟶ G) (x : X) :
    ((Discrete.pullback f).map α).app ⟨x⟩ = α.app ⟨f x⟩ :=
  rfl

/-- Postcomposition equivalence `(Discrete X ⥤ C₁) ≌ (Discrete X ⥤ C₂)` induced by an equivalence
of target categories `e : C₁ ≌ C₂`. -/
@[expose]
def Discrete.postcompEquivalence (X : Type*) {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (e : C₁ ≌ C₂) :
    (_root_.CategoryTheory.Discrete X ⥤ C₁) ≌ (_root_.CategoryTheory.Discrete X ⥤ C₂) :=
  e.congrRight

/-- Explicit characterization of `PaperLib.CategoryTheory.Discrete.postcompEquivalence` as
`e.congrRight`. -/
lemma Discrete.postcompEquivalence_def (X : Type*) {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (e : C₁ ≌ C₂) :
    Discrete.postcompEquivalence X e = e.congrRight :=
  rfl

/-- Object evaluation of the forward functor of
`PaperLib.CategoryTheory.Discrete.postcompEquivalence`. -/
@[simp, grind =]
lemma Discrete.postcompEquivalence_functor_obj_obj (X : Type*) {C₁ C₂ : Type*}
    [Category* C₁] [Category* C₂] (e : C₁ ≌ C₂)
    (F : _root_.CategoryTheory.Discrete X ⥤ C₁) (x : X) :
    ((Discrete.postcompEquivalence X e).functor.obj F).obj ⟨x⟩ = e.functor.obj (F.obj ⟨x⟩) :=
  rfl

/-- Object evaluation of the inverse functor of
`PaperLib.CategoryTheory.Discrete.postcompEquivalence`. -/
@[simp, grind =]
lemma Discrete.postcompEquivalence_inverse_obj_obj (X : Type*) {C₁ C₂ : Type*}
    [Category* C₁] [Category* C₂] (e : C₁ ≌ C₂)
    (G : _root_.CategoryTheory.Discrete X ⥤ C₂) (x : X) :
    ((Discrete.postcompEquivalence X e).inverse.obj G).obj ⟨x⟩ = e.inverse.obj (G.obj ⟨x⟩) :=
  rfl

end Definitions

/-! ### 2. Semi-split adjunctions, split-partner closure, and object-property calculus -/

section SemiSplitAdjunctions

namespace Adjunction

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)

/-- For any adjunction `adj : F ⊣ U` and `Y : D`, the right-triangle identity exhibits `U.obj Y`
as a canonical retract of `U.obj (F.obj (U.obj Y))` via `(adj.unit.app (U.obj Y),
U.map (adj.counit.app Y))`. -/
@[expose, simps]
def retractRightObj (Y : D) : Retract (U.obj Y) (U.obj (F.obj (U.obj Y))) where
  i := adj.unit.app (U.obj Y)
  r := U.map (adj.counit.app Y)
  retract := adj.right_triangle_components Y

/-- For any adjunction `adj : F ⊣ U` and `X : C`, the left-triangle identity exhibits `F.obj X`
as a canonical retract of `F.obj (U.obj (F.obj X))` via `(F.map (adj.unit.app X),
adj.counit.app (F.obj X))`. -/
@[expose, simps]
def retractLeftObj (X : C) : Retract (F.obj X) (F.obj (U.obj (F.obj X))) where
  i := F.map (adj.unit.app X)
  r := adj.counit.app (F.obj X)
  retract := adj.left_triangle_components X

/-- If every counit component `adj.counit.app Y` of `adj : F ⊣ U` is a split epimorphism, then the
right adjoint `U` is faithful. -/
theorem faithful_right_of_isSplitEpi_counit [∀ Y : D, IsSplitEpi (adj.counit.app Y)] :
    U.Faithful :=
  adj.faithful_R_of_epi_counit_app

/-- If every counit component `adj.counit.app Y` of `adj : F ⊣ U` is a split epimorphism, then the
right adjoint `U` reflects isomorphisms. -/
theorem reflectsIsomorphisms_right_of_isSplitEpi_counit [∀ Y : D, IsSplitEpi (adj.counit.app Y)] :
    U.ReflectsIsomorphisms where
  reflects {Y₁ Y₂} f [IsIso (U.map f)] := by
    have : U.Faithful := faithful_right_of_isSplitEpi_counit adj
    let g : Y₂ ⟶ Y₁ := section_ (adj.counit.app Y₂) ≫ F.map (inv (U.map f)) ≫ adj.counit.app Y₁
    have hfg : g ≫ f = 𝟙 Y₂ := by
      dsimp only [g]
      rw [assoc, assoc, ← adj.counit_naturality f, ← F.map_comp_assoc, IsIso.inv_hom_id,
        F.map_id, id_comp, IsSplitEpi.id]
    have hgf : f ≫ g = 𝟙 Y₁ := U.map_injective <| (cancel_mono (U.map f)).mp <| by
      rw [U.map_comp, assoc, ← U.map_comp, hfg, U.map_id, U.map_id, comp_id, id_comp]
    exact ⟨⟨g, hgf, hfg⟩⟩

/-- If every counit component `adj.counit.app Y` of `adj : F ⊣ U` is a split epimorphism, then `F`
admits `U` as a split partner. -/
theorem hasSplitPartner_left_of_isSplitEpi_counit [∀ Y : D, IsSplitEpi (adj.counit.app Y)] :
    Functor.HasSplitPartner F :=
  ⟨U, fun Y ↦ ⟨{ i := section_ (adj.counit.app Y), r := adj.counit.app Y,
                 retract := IsSplitEpi.id (adj.counit.app Y) }⟩⟩

/-- Dual semi-split unit faithfulness: if every unit component `adj.unit.app X` of `adj : F ⊣ U`
is a split monomorphism, then the left adjoint `F` is faithful. -/
theorem faithful_left_of_isSplitMono_unit [∀ X : C, IsSplitMono (adj.unit.app X)] :
    F.Faithful :=
  adj.faithful_L_of_mono_unit_app

/-- Dual semi-split unit conservativity: if every unit component `adj.unit.app X` of `adj : F ⊣ U`
is a split monomorphism, then the left adjoint `F` reflects isomorphisms. -/
theorem reflectsIsomorphisms_left_of_isSplitMono_unit [∀ X : C, IsSplitMono (adj.unit.app X)] :
    F.ReflectsIsomorphisms where
  reflects {X₁ X₂} f [IsIso (F.map f)] := by
    have : ∀ X : Cᵒᵖ, IsSplitEpi (adj.op.counit.app X) := fun X ↦ by
      rw [_root_.CategoryTheory.Adjunction.op_counit_app]; infer_instance
    have : F.op.ReflectsIsomorphisms := reflectsIsomorphisms_right_of_isSplitEpi_counit adj.op
    have : IsIso (F.op.map f.op) := inferInstanceAs (IsIso (F.map f).op)
    have : IsIso f.op := isIso_of_reflects_iso f.op F.op
    exact isIso_of_op f

/-- Dual semi-split unit partner: if every unit component `adj.unit.app X` of `adj : F ⊣ U` is a
split monomorphism, then `U` admits `F` as a split partner. -/
theorem hasSplitPartner_right_of_isSplitMono_unit [∀ X : C, IsSplitMono (adj.unit.app X)] :
    Functor.HasSplitPartner U :=
  ⟨F, fun X ↦ ⟨{ i := adj.unit.app X, r := retraction (adj.unit.app X),
                 retract := IsSplitMono.id (adj.unit.app X) }⟩⟩

end Adjunction

end SemiSplitAdjunctions

section SplitPartnerClosure

/-- The identity functor on any category admits itself as a split partner. -/
theorem Functor.hasSplitPartner_id (C : Type*) [Category* C] :
    Functor.HasSplitPartner (𝟭 C) :=
  ⟨𝟭 C, fun V ↦ ⟨Retract.refl V⟩⟩

/-- The forward functor of any equivalence of categories admits a split partner. -/
theorem Equivalence.hasSplitPartner_functor {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) : Functor.HasSplitPartner e.functor :=
  Adjunction.hasSplitPartner_left_of_isSplitEpi_counit e.toAdjunction

/-- The inverse functor of any equivalence of categories admits a split partner. -/
theorem Equivalence.hasSplitPartner_inverse {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) : Functor.HasSplitPartner e.inverse :=
  Equivalence.hasSplitPartner_functor e.symm

/-- The reflector `reflector i : C ⥤ D` of any reflective functor `i : D ⥤ C` admits `i` as a split
partner. -/
theorem hasSplitPartner_reflector {C D : Type*} [Category* C] [Category* D]
    (i : D ⥤ C) [Reflective i] : Functor.HasSplitPartner (reflector i) :=
  Adjunction.hasSplitPartner_left_of_isSplitEpi_counit (reflectorAdjunction i)

/-- The coreflector `coreflector j : D ⥤ C` of any coreflective functor `j : C ⥤ D` admits `j` as a
split partner. -/
theorem hasSplitPartner_coreflector {C D : Type*} [Category* C] [Category* D]
    (j : C ⥤ D) [Coreflective j] : Functor.HasSplitPartner (coreflector j) :=
  Adjunction.hasSplitPartner_right_of_isSplitMono_unit (coreflectorAdjunction j)

/-- Functors admitting a split partner are closed under composition. -/
theorem Functor.HasSplitPartner.comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {F' : D ⥤ E} (hF : Functor.HasSplitPartner F) (hF' : Functor.HasSplitPartner F') :
    Functor.HasSplitPartner (F ⋙ F') := by
  obtain ⟨G, hG⟩ := hF; obtain ⟨G', hG'⟩ := hF'
  refine ⟨G' ⋙ G, fun W ↦ ?_⟩
  obtain ⟨r₁⟩ := hG' W; obtain ⟨r₂⟩ := hG (G'.obj W)
  exact ⟨r₁.trans (r₂.map F')⟩

/-- Transport of `PaperLib.CategoryTheory.Functor.HasSplitPartner` along a natural isomorphism. -/
theorem Functor.HasSplitPartner.of_iso {C D : Type*} [Category* C] [Category* D]
    {F₁ F₂ : C ⥤ D} (h : Functor.HasSplitPartner F₁) (e : F₁ ≅ F₂) :
    Functor.HasSplitPartner F₂ := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun V ↦ (hG V).map fun r ↦ r.trans (e.app (G.obj V)).retract⟩

/-- Equivalence of `PaperLib.CategoryTheory.Functor.HasSplitPartner` across a natural
isomorphism. -/
theorem Functor.hasSplitPartner_iff_of_iso {C D : Type*} [Category* C] [Category* D]
    {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) :
    Functor.HasSplitPartner F₁ ↔ Functor.HasSplitPartner F₂ :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Retract-closure generation: if `F : C ⥤ D` admits a split partner and `P : ObjectProperty D` is
closed under retracts (`[P.IsStableUnderRetracts]`) and holds on `F.obj X` for every `X : C`, then
`P V` holds for every `V : D`. -/
theorem Functor.HasSplitPartner.forall_of_isStableUnderRetracts
    {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} (hF : Functor.HasSplitPartner F)
    (P : _root_.CategoryTheory.ObjectProperty D) [P.IsStableUnderRetracts]
    (hP : ∀ X : C, P (F.obj X)) (V : D) :
    P V := by
  obtain ⟨G, hG⟩ := hF; obtain ⟨r⟩ := hG V
  exact P.prop_of_retract r (hP (G.obj V))

/-- Lattice form of retract-closure generation: if `F : C ⥤ D` admits a split partner and
`P : ObjectProperty D` satisfies `[P.IsStableUnderRetracts]` and holds on every `F.obj X`, then
`P = ⊤`. -/
theorem Functor.HasSplitPartner.eq_top_of_isStableUnderRetracts
    {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} (hF : Functor.HasSplitPartner F)
    (P : _root_.CategoryTheory.ObjectProperty D) [P.IsStableUnderRetracts]
    (hP : ∀ X : C, P (F.obj X)) :
    P = ⊤ := by
  ext V
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  exact hF.forall_of_isStableUnderRetracts P hP V

/-- If `V : D` admits no retract into `Z : D`, then the constant functor `(Functor.const C).obj Z`
does not admit a split partner. -/
theorem Functor.not_hasSplitPartner_const_of_isEmpty_retract
    {C D : Type*} [Category* C] [Category* D] {Z V : D} (h : IsEmpty (Retract V Z)) :
    ¬ Functor.HasSplitPartner ((Functor.const C).obj Z) := by
  rintro ⟨_, hG⟩
  obtain ⟨r⟩ := hG V
  exact h.false r

/-- In any category `D` with a zero object, if `V : D` is not a zero object, then the constant
zero functor `(Functor.const C).obj (0 : D)` does not admit a split partner. -/
theorem Functor.not_hasSplitPartner_const_zero
    {C D : Type*} [Category* C] [Category* D] [HasZeroObject D] {V : D} (hV : ¬ IsZero V) :
    ¬ Functor.HasSplitPartner ((Functor.const C).obj (0 : D)) := by
  refine Functor.not_hasSplitPartner_const_of_isEmpty_retract (V := V) ⟨fun r ↦ hV ?_⟩
  refine ⟨fun _ ↦ ⟨{
    default := r.i ≫ (Limits.isZero_zero D).to_ _
    uniq := fun f ↦ by
      rw [← id_comp f, ← r.retract, assoc, (Limits.isZero_zero D).eq_of_src (r.r ≫ f)
        ((Limits.isZero_zero D).to_ _)] }⟩, fun _ ↦ ⟨{
    default := (Limits.isZero_zero D).from_ _ ≫ r.r
    uniq := fun f ↦ by
      rw [← comp_id f, ← r.retract, ← assoc, (Limits.isZero_zero D).eq_of_tgt (f ≫ r.i)
        ((Limits.isZero_zero D).from_ _)] }⟩⟩

end SplitPartnerClosure

section ObjectPropertyCalculus

namespace ObjectProperty

/-- `ObjectProperty.Preserves P_C P_D F` holds if and only if `P_C ≤ P_D.inverseImage F`. -/
theorem preserves_iff_le_inverseImage {C D : Type*} [Category* C] [Category* D]
    (P_C : _root_.CategoryTheory.ObjectProperty C)
    (P_D : _root_.CategoryTheory.ObjectProperty D) (F : C ⥤ D) :
    Preserves P_C P_D F ↔ P_C ≤ P_D.inverseImage F := by
  exact Iff.rfl

/-- When `P_D` is closed under isomorphisms, `ObjectProperty.Preserves P_C P_D F` holds if and
only if the essential image `P_C.map F` satisfies `P_C.map F ≤ P_D`. -/
theorem preserves_iff_map_le {C D : Type*} [Category* C] [Category* D]
    (P_C : _root_.CategoryTheory.ObjectProperty C)
    (P_D : _root_.CategoryTheory.ObjectProperty D) [P_D.IsClosedUnderIsomorphisms]
    (F : C ⥤ D) :
    Preserves P_C P_D F ↔ P_C.map F ≤ P_D :=
  ⟨fun h _ ⟨X, hX, ⟨e⟩⟩ ↦ P_D.prop_of_iso e (h X hX),
    fun h X hX ↦ h (F.obj X) (P_C.prop_map_obj F hX)⟩

/-- The identity functor preserves every object property. -/
theorem preserves_id {C : Type*} [Category* C]
    (P : _root_.CategoryTheory.ObjectProperty C) :
    Preserves P P (𝟭 C) :=
  fun _ hX ↦ hX

/-- Contravariance of `PaperLib.CategoryTheory.ObjectProperty.Preserves` in the source object
property. -/
theorem Preserves.mono_left {C D : Type*} [Category* C] [Category* D]
    {P_C P_C' : _root_.CategoryTheory.ObjectProperty C}
    {P_D : _root_.CategoryTheory.ObjectProperty D} {F : C ⥤ D}
    (hF : Preserves P_C P_D F) (hC : P_C' ≤ P_C) :
    Preserves P_C' P_D F :=
  fun X hX ↦ hF X (hC X hX)

/-- Covariance of `PaperLib.CategoryTheory.ObjectProperty.Preserves` in the target object
property. -/
theorem Preserves.mono_right {C D : Type*} [Category* C] [Category* D]
    {P_C : _root_.CategoryTheory.ObjectProperty C}
    {P_D P_D' : _root_.CategoryTheory.ObjectProperty D} {F : C ⥤ D}
    (hF : Preserves P_C P_D F) (hD : P_D ≤ P_D') :
    Preserves P_C P_D' F :=
  fun X hX ↦ hD (F.obj X) (hF X hX)

/-- Simultaneous variance of `PaperLib.CategoryTheory.ObjectProperty.Preserves` in both object
properties. -/
theorem Preserves.mono {C D : Type*} [Category* C] [Category* D]
    {P_C P_C' : _root_.CategoryTheory.ObjectProperty C}
    {P_D P_D' : _root_.CategoryTheory.ObjectProperty D} {F : C ⥤ D}
    (hF : Preserves P_C P_D F) (hC : P_C' ≤ P_C) (hD : P_D ≤ P_D') :
    Preserves P_C' P_D' F :=
  (hF.mono_left hC).mono_right hD

/-- Closure of `PaperLib.CategoryTheory.ObjectProperty.Preserves` under functor composition. -/
theorem Preserves.comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {P_C : _root_.CategoryTheory.ObjectProperty C}
    {P_D : _root_.CategoryTheory.ObjectProperty D}
    {P_E : _root_.CategoryTheory.ObjectProperty E}
    {F : C ⥤ D} {G : D ⥤ E} (hF : Preserves P_C P_D F) (hG : Preserves P_D P_E G) :
    Preserves P_C P_E (F ⋙ G) :=
  fun X hX ↦ hG (F.obj X) (hF X hX)

/-- Transport of `PaperLib.CategoryTheory.ObjectProperty.Preserves` along a natural isomorphism
`e : F₁ ≅ F₂` when `P_D` is closed under isomorphisms. -/
theorem Preserves.of_iso {C D : Type*} [Category* C] [Category* D]
    {P_C : _root_.CategoryTheory.ObjectProperty C}
    {P_D : _root_.CategoryTheory.ObjectProperty D} [P_D.IsClosedUnderIsomorphisms]
    {F₁ F₂ : C ⥤ D} (h : Preserves P_C P_D F₁) (e : F₁ ≅ F₂) :
    Preserves P_C P_D F₂ :=
  fun X hX ↦ P_D.prop_of_iso (e.app X) (h X hX)

/-- Invariance of `PaperLib.CategoryTheory.ObjectProperty.Preserves` under natural isomorphism when
`P_D` is closed under isomorphisms. -/
theorem preserves_iff_of_iso {C D : Type*} [Category* C] [Category* D]
    {P_C : _root_.CategoryTheory.ObjectProperty C}
    {P_D : _root_.CategoryTheory.ObjectProperty D} [P_D.IsClosedUnderIsomorphisms]
    {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) :
    Preserves P_C P_D F₁ ↔ Preserves P_C P_D F₂ :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Twisted endofunctor factorization: if `F` preserves `(P_C, P_D)`, `L : D ⥤ D` preserves `P_D`,
`P_D` is closed under isomorphisms, and `e : F' ≅ F ⋙ L`, then `F'` preserves `(P_C, P_D)`. -/
theorem Preserves.of_iso_comp {C D : Type*} [Category* C] [Category* D]
    {P_C : _root_.CategoryTheory.ObjectProperty C}
    {P_D : _root_.CategoryTheory.ObjectProperty D} [P_D.IsClosedUnderIsomorphisms]
    {F F' : C ⥤ D} {L : D ⥤ D}
    (hF : Preserves P_C P_D F) (hL : Preserves P_D P_D L) (e : F' ≅ F ⋙ L) :
    Preserves P_C P_D F' :=
  (hF.comp hL).of_iso e.symm

/-- If `P_C : ObjectProperty C` is nonempty and `P_D Z` fails at `Z : D`, then the constant functor
`(Functor.const C).obj Z` does not preserve `(P_C, P_D)`. -/
theorem not_preserves_const {C D : Type*} [Category* C] [Category* D]
    {P_C : _root_.CategoryTheory.ObjectProperty C}
    {P_D : _root_.CategoryTheory.ObjectProperty D} {Z : D}
    (hC : P_C.Nonempty) (hZ : ¬ P_D Z) :
    ¬ Preserves P_C P_D ((Functor.const C).obj Z) :=
  fun h ↦ let ⟨X, hX⟩ := hC; hZ (h X hX)

end ObjectProperty

end ObjectPropertyCalculus

/-! ### 3. Discrete pullback coherence, conservativity, and obstructions -/

section DiscretePullbackTheory

/-- Canonical natural isomorphism `Discrete.pullback g ⋙ Discrete.pullback f ≅
Discrete.pullback (g ∘ f)` for composable maps `f : X → Y` and `g : Y → Z`. -/
@[expose]
def Discrete.pullbackCompIso {X Y Z C : Type*} [Category* C] (f : X → Y) (g : Y → Z) :
    Discrete.pullback (C := C) g ⋙ Discrete.pullback f ≅ Discrete.pullback (g ∘ f) :=
  NatIso.ofComponents
    (fun F ↦ _root_.CategoryTheory.Discrete.natIso fun x ↦ Iso.refl (F.obj ⟨g (f x.as)⟩))
    (fun α ↦ by ext ⟨x⟩; simp [Discrete.pullback])

/-- Forward component of `PaperLib.CategoryTheory.Discrete.pullbackCompIso f g` on `F` at `x`. -/
@[simp, grind =]
lemma Discrete.pullbackCompIso_hom_app_app {X Y Z C : Type*} [Category* C]
    (f : X → Y) (g : Y → Z) (F : _root_.CategoryTheory.Discrete Z ⥤ C) (x : X) :
    ((Discrete.pullbackCompIso f g).hom.app F).app ⟨x⟩ = 𝟙 (F.obj ⟨g (f x)⟩) :=
  rfl

/-- Inverse component of `PaperLib.CategoryTheory.Discrete.pullbackCompIso f g` on `F` at `x`. -/
@[simp, grind =]
lemma Discrete.pullbackCompIso_inv_app_app {X Y Z C : Type*} [Category* C]
    (f : X → Y) (g : Y → Z) (F : _root_.CategoryTheory.Discrete Z ⥤ C) (x : X) :
    ((Discrete.pullbackCompIso f g).inv.app F).app ⟨x⟩ = 𝟙 (F.obj ⟨g (f x)⟩) :=
  rfl

/-- If `g : Y → X` is a left inverse to `f : X → Y` (`g (f x) = x` for all `x`), then
`Discrete.pullback f` admits `Discrete.pullback g` as a split partner. -/
theorem Discrete.hasSplitPartner_pullback_of_leftInverse {X Y C : Type*} [Category* C]
    {f : X → Y} {g : Y → X} (hfg : Function.LeftInverse g f) :
    Functor.HasSplitPartner (Discrete.pullback (C := C) f) :=
  ⟨Discrete.pullback g,
    fun V ↦ ⟨(_root_.CategoryTheory.Discrete.natIso fun ⟨x⟩ ↦ eqToIso (by simp [hfg x])).retract⟩⟩

/-- For any surjective function `f : X → Y`, `Discrete.pullback f` reflects isomorphisms. -/
theorem Discrete.reflectsIsomorphisms_pullback_of_surjective {X Y C : Type*} [Category* C]
    {f : X → Y} (hf : Function.Surjective f) :
    (Discrete.pullback (C := C) f).ReflectsIsomorphisms where
  reflects {F G} α _ := by
    have hApp : ∀ y : _root_.CategoryTheory.Discrete Y, IsIso (α.app y) := fun ⟨y⟩ ↦ by
      obtain ⟨x, rfl⟩ := hf y
      exact NatIso.isIso_app_of_isIso ((Discrete.pullback f).map α) ⟨x⟩
    exact NatIso.isIso_of_isIso_app α

/-- Converse conservativity implication: if `C` admits a non-isomorphism endomorphism `u : M ⟶ M`
and `Discrete.pullback f` reflects isomorphisms, then `f : X → Y` is surjective. -/
theorem Discrete.surjective_of_reflectsIsomorphisms_pullback {X Y C : Type*} [Category* C]
    (f : X → Y) [(Discrete.pullback (C := C) f).ReflectsIsomorphisms]
    {M : C} {u : M ⟶ M} (hu : ¬ IsIso u) :
    Function.Surjective f := by
  classical
  intro y₀; by_contra hy₀
  let F₀ : _root_.CategoryTheory.Discrete Y ⥤ C :=
    (Functor.const (_root_.CategoryTheory.Discrete Y)).obj M
  let α : F₀ ⟶ F₀ :=
    _root_.CategoryTheory.Discrete.natTrans fun y ↦ if y.as = y₀ then u else 𝟙 M
  have hMap : (Discrete.pullback f).map α = 𝟙 _ := by
    ext ⟨x⟩ : 2
    have hne : f x ≠ y₀ := fun hEq ↦ hy₀ ⟨x, hEq⟩
    simp [α, F₀, hne]
  have : IsIso ((Discrete.pullback f).map α) := hMap ▸ inferInstance
  have : IsIso α := isIso_of_reflects_iso α (Discrete.pullback f)
  have hApp : IsIso (α.app ⟨y₀⟩) := NatIso.isIso_app_of_isIso α ⟨y₀⟩
  simp only [α, _root_.CategoryTheory.Discrete.natTrans_app, ↓reduceIte] at hApp
  exact hu hApp

/-- Sharp conservativity equivalence: whenever `C` admits a non-isomorphism endomorphism
`u : M ⟶ M`, `Discrete.pullback (C := C) f` reflects isomorphisms if and only if `f : X → Y` is
surjective. -/
theorem Discrete.reflectsIsomorphisms_pullback_iff_surjective {X Y C : Type*} [Category* C]
    (f : X → Y) (hC : ∃ (M : C) (u : M ⟶ M), ¬ IsIso u) :
    (Discrete.pullback (C := C) f).ReflectsIsomorphisms ↔ Function.Surjective f := by
  obtain ⟨M, u, hu⟩ := hC
  exact ⟨fun _ ↦ Discrete.surjective_of_reflectsIsomorphisms_pullback f hu,
    fun hf ↦ Discrete.reflectsIsomorphisms_pullback_of_surjective hf⟩

/-- If `f : X → Y` is not surjective and `C` admits a non-isomorphism endomorphism `u : M ⟶ M`,
then `Discrete.pullback (C := C) f` does not reflect isomorphisms. -/
theorem Discrete.not_reflectsIsomorphisms_pullback_of_not_surjective {X Y C : Type*} [Category* C]
    {f : X → Y} (hf : ¬ Function.Surjective f) (hC : ∃ (M : C) (u : M ⟶ M), ¬ IsIso u) :
    ¬ (Discrete.pullback (C := C) f).ReflectsIsomorphisms := by
  rwa [Discrete.reflectsIsomorphisms_pullback_iff_surjective f hC]

end DiscretePullbackTheory

/-! ### Private non-vacuity and sharpness witnesses on `ModuleCat ℤ` -/

section ModuleSeparationWitnesses

-- Positive witness on `ModuleCat ℤ`: discrete pullback along `Fin.castLE (2 ≤ 3)` admits a
-- split partner.
example :
    Functor.HasSplitPartner
      (Discrete.pullback (C := ModuleCat.{0} ℤ) (Fin.castLE (by decide : 2 ≤ 3))) := by
  refine Discrete.hasSplitPartner_pullback_of_leftInverse
    (g := fun i : Fin 3 ↦ if h : i.val < 2 then ⟨i.val, h⟩ else ⟨1, by decide⟩) ?_
  rintro ⟨_ | _ | n, hn⟩ <;> [rfl; rfl; omega]

-- Negative witness on `ModuleCat ℤ`: the constant zero endofunctor does not admit a split
-- partner.
example :
    ¬ Functor.HasSplitPartner ((Functor.const (ModuleCat.{0} ℤ)).obj (0 : ModuleCat.{0} ℤ)) := by
  refine Functor.not_hasSplitPartner_const_zero (V := ModuleCat.of ℤ ℤ) fun hZero ↦ ?_
  have hId : 𝟙 (ModuleCat.of ℤ ℤ) = 0 := hZero.eq_of_src _ _
  exact one_ne_zero (ConcreteCategory.congr_hom hId (1 : ℤ))

-- Positive witness for `ObjectProperty.Preserves`: discrete pullback along `Fin.castLE (2 ≤ 3)`
-- on `ModuleCat.{0} ℤ`-valued diagrams preserves stalkwise nontriviality, and the domain predicate
-- is inhabited by a diagram with nontrivial endomorphisms.
example :
    ObjectProperty.Preserves
        (fun F : _root_.CategoryTheory.Discrete (Fin 3) ⥤ ModuleCat.{0} ℤ ↦
          ∀ i : Fin 3, Nontrivial (F.obj ⟨i⟩))
        (fun G : _root_.CategoryTheory.Discrete (Fin 2) ⥤ ModuleCat.{0} ℤ ↦
          ∀ j : Fin 2, Nontrivial (G.obj ⟨j⟩))
        (Discrete.pullback (Fin.castLE (by decide : 2 ≤ 3))) ∧
      ∃ (F : _root_.CategoryTheory.Discrete (Fin 3) ⥤ ModuleCat.{0} ℤ),
        Nontrivial (F ⟶ F) ∧ ∀ i : Fin 3, Nontrivial (F.obj ⟨i⟩) := by
  refine ⟨fun _ hF j ↦ hF (Fin.castLE (by decide : 2 ≤ 3) j), ?_⟩
  let F : _root_.CategoryTheory.Discrete (Fin 3) ⥤ ModuleCat.{0} ℤ :=
    (Functor.const (_root_.CategoryTheory.Discrete (Fin 3))).obj (ModuleCat.of ℤ ℤ)
  refine ⟨F, ⟨⟨𝟙 F, 0, fun h ↦ ?_⟩⟩, fun _ ↦ inferInstanceAs (Nontrivial ℤ)⟩
  have h0 : 𝟙 (ModuleCat.of ℤ ℤ) = 0 := NatTrans.congr_app h ⟨0⟩
  exact one_ne_zero (ConcreteCategory.congr_hom h0 (1 : ℤ))

-- Negative witness for `ObjectProperty.Preserves` on `ModuleCat ℤ`: the constant zero endofunctor
-- does not preserve carrier nontriviality.
example :
    ¬ ObjectProperty.Preserves
      (fun M : ModuleCat.{0} ℤ ↦ Nontrivial M)
      (fun M : ModuleCat.{0} ℤ ↦ Nontrivial M)
      ((Functor.const (ModuleCat.{0} ℤ)).obj (0 : ModuleCat.{0} ℤ)) := by
  refine ObjectProperty.not_preserves_const
    (P_C := fun M : ModuleCat.{0} ℤ ↦ Nontrivial M)
    (P_D := fun M : ModuleCat.{0} ℤ ↦ Nontrivial M)
    (Z := (0 : ModuleCat.{0} ℤ))
    (_root_.CategoryTheory.ObjectProperty.nonempty_of_prop
      (X := ModuleCat.of ℤ ℤ) (inferInstanceAs (Nontrivial ℤ)))
    fun ⟨x, y, hxy⟩ ↦ ?_
  have hId : 𝟙 (0 : ModuleCat.{0} ℤ) = 0 := (Limits.isZero_zero (ModuleCat.{0} ℤ)).eq_of_src _ _
  exact hxy ((ConcreteCategory.congr_hom hId x).trans (ConcreteCategory.congr_hom hId y).symm)

-- Positive and negative witnesses for `ReflectsIsomorphisms` of `Discrete.pullback` on
-- `ModuleCat ℤ`: surjective `Prod.fst` reflects isomorphisms while constant `0` does not.
example :
    (Discrete.pullback (C := ModuleCat.{0} ℤ) (_root_.Prod.fst : ℤ × ℤ → ℤ)).ReflectsIsomorphisms ∧
      ¬ (Discrete.pullback (C := ModuleCat.{0} ℤ) (fun _ : ℤ ↦ (0 : ℤ))).ReflectsIsomorphisms := by
  refine ⟨Discrete.reflectsIsomorphisms_pullback_of_surjective (fun y ↦ ⟨(y, 0), rfl⟩), ?_⟩
  have hZeroNotIso : ¬ IsIso (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) := fun hIso ↦ by
    have hId : 𝟙 (ModuleCat.of ℤ ℤ) = 0 :=
      (IsIso.inv_hom_id (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)).symm.trans Limits.comp_zero
    exact one_ne_zero (ConcreteCategory.congr_hom hId (1 : ℤ))
  exact Discrete.not_reflectsIsomorphisms_pullback_of_not_surjective
    (fun hSurj ↦ let ⟨_, hx⟩ := hSurj 1; zero_ne_one hx)
    ⟨ModuleCat.of ℤ ℤ, 0, hZeroNotIso⟩

end ModuleSeparationWitnesses

end PaperLib.CategoryTheory
