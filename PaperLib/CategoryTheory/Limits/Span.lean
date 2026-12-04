module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Types.Products

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The Span Category and Semiadditive Comparison Morphisms

This module constructs the 1-category of spans `CategoryTheory.SpanCat C` on any category `C` with
pullbacks, its canonical covariant and contravariant embeddings `forward` and `backward`,
pullback-preserving functorial pushforward `mapFunctor`, and the Segal comparison and scalar
endomorphism structures for functors out of `SpanCat C`.

## Main declarations

- `CategoryTheory.SpanRoof`, `SpanRoof.Equiv`, `SpanRoof.setoid`, `CategoryTheory.SpanHom`: raw
  spans $X \leftarrow S \rightarrow Y$, apex isomorphism equivalence, and quotient hom-types.
- `CategoryTheory.SpanCat`, `SpanCat.instCategory`, `SpanCat.homMk`: the 1-category of spans
  $\mathrm{Span}(C)$ with composition by pullback.
- `SpanCat.ofForward`, `SpanCat.ofBackward`, `SpanCat.forward`, `SpanCat.backward`,
  `SpanCat.hom_eq_backward_comp_forward`, `SpanCat.forward_comp_backward`, `SpanCat.mapFunctor`,
  `SpanCat.forward_comp_mapFunctor`, `SpanCat.backward_comp_mapFunctor`: embeddings, factorization,
  pullback base-change, and functorial pushforward.
- `SpanCat.pointSpan`, `SpanCat.scalarSpan`, `SpanCat.scalarSpan_comp`, `SpanCat.segalComparison`,
  `SpanCat.scalarEndo`, `SpanCat.scalarEndo_comp_functor`, `SpanCat.segalComparison_comp_functor`,
  `SpanCat.isIso_segalComparison_comp_functor_of_isIso_piComparison`,
  `SpanCat.isIso_segalComparison_comp_functor`, `SpanCat.segalComparisonTerminalIso`,
  `SpanCat.isIso_segalComparison_terminal`, `SpanCat.isIso_segalComparison_of_iso`,
  `SpanCat.isIso_segalComparison_coprod`, `SpanCat.isIso_segalComparison_of_iso_coprod`: Segal
  comparisons, scalar endomorphisms, postcomposition transport, terminal isomorphism, and binary
  coproduct splitting.
- `SpanCat.exists_ne_hom_bool_finTwo`, `SpanCat.scalarSpan_bool_ne_id`,
  `SpanCat.scalarSpan_bool_comp_bool`, `SpanCat.powerSetFunctor`,
  `SpanCat.isIso_segalComparison_powerSetFunctor`, `SpanCat.scalarEndo_powerSetFunctor_bool`,
  `SpanCat.not_isIso_segalComparison_const_bool`,
  `SpanCat.exists_nontrivial_isIso_segalComparison_bool`,
  `SpanCat.exists_nontrivial_not_isIso_segalComparison_bool`: concrete `[Nontrivial]` witnesses in
  `Type 0`.
-/

@[expose] public section

namespace CategoryTheory

open Limits

section SpanRoofAndHom

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A raw span $X \leftarrow S \rightarrow Y$ in `C` with apex `apex` and legs `fst`, `snd`. -/
structure SpanRoof (C : Type u) [Category.{v} C] (X Y : C) : Type (max u v) where
  /-- The apex object $S$ of the span $X \leftarrow S \rightarrow Y$. -/
  apex : C
  /-- The left leg $S \to X$ of the span. -/
  fst : apex ⟶ X
  /-- The right leg $S \to Y$ of the span. -/
  snd : apex ⟶ Y

namespace SpanRoof

/-- Two raw spans are equivalent if an apex isomorphism commutes with both legs. -/
def Equiv {X Y : C} (s₁ s₂ : SpanRoof C X Y) : Prop :=
  ∃ e : s₁.apex ≅ s₂.apex, e.hom ≫ s₂.fst = s₁.fst ∧ e.hom ≫ s₂.snd = s₁.snd

/-- Untagged definitional unfolding of `CategoryTheory.SpanRoof.Equiv`. -/
lemma equiv_def {X Y : C} (s₁ s₂ : SpanRoof C X Y) :
    s₁.Equiv s₂ =
      (∃ e : s₁.apex ≅ s₂.apex, e.hom ≫ s₂.fst = s₁.fst ∧ e.hom ≫ s₂.snd = s₁.snd) := rfl

@[simp, grind =]
lemma equiv_iff {X Y : C} (s₁ s₂ : SpanRoof C X Y) :
    s₁.Equiv s₂ ↔
      ∃ e : s₁.apex ≅ s₂.apex, e.hom ≫ s₂.fst = s₁.fst ∧ e.hom ≫ s₂.snd = s₁.snd := Iff.rfl

/-- Reflexivity of span equivalence. -/
lemma Equiv.refl {X Y : C} (s : SpanRoof C X Y) : s.Equiv s :=
  ⟨Iso.refl s.apex, Category.id_comp s.fst, Category.id_comp s.snd⟩

/-- Symmetry of span equivalence. -/
lemma Equiv.symm {X Y : C} {s₁ s₂ : SpanRoof C X Y} (h : s₁.Equiv s₂) : s₂.Equiv s₁ := by
  obtain ⟨e, hfst, hsnd⟩ := h
  exact ⟨e.symm, by rw [Iso.symm_hom, Iso.inv_comp_eq, hfst],
    by rw [Iso.symm_hom, Iso.inv_comp_eq, hsnd]⟩

/-- Transitivity of span equivalence. -/
lemma Equiv.trans {X Y : C} {s₁ s₂ s₃ : SpanRoof C X Y}
    (h₁ : s₁.Equiv s₂) (h₂ : s₂.Equiv s₃) : s₁.Equiv s₃ := by
  obtain ⟨e₁, hf₁, hs₁⟩ := h₁; obtain ⟨e₂, hf₂, hs₂⟩ := h₂
  exact ⟨e₁.trans e₂, by rw [Iso.trans_hom, Category.assoc, hf₂, hf₁],
    by rw [Iso.trans_hom, Category.assoc, hs₂, hs₁]⟩

/-- Span isomorphism is an equivalence relation on `SpanRoof C X Y`. -/
lemma equivalence (C : Type u) [Category.{v} C] (X Y : C) :
    _root_.Equivalence (Equiv (C := C) (X := X) (Y := Y)) :=
  ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- The `Setoid` of raw spans `SpanRoof C X Y` under apex isomorphism. -/
def setoid (C : Type u) [Category.{v} C] (X Y : C) : Setoid (SpanRoof C X Y) where
  r := Equiv
  iseqv := equivalence C X Y

/-- The identity raw span $(X, \mathrm{id}_X, \mathrm{id}_X)$ on `X : C`. -/
@[simps] def id (X : C) : SpanRoof C X X := ⟨X, 𝟙 X, 𝟙 X⟩

/-- Untagged definitional unfolding of `CategoryTheory.SpanRoof.id`. -/
lemma id_def (X : C) : id X = ⟨X, 𝟙 X, 𝟙 X⟩ := rfl

/-- Composition of raw spans `s₁` and `s₂` via the pullback of `s₁.snd` and `s₂.fst`. -/
@[simps]
noncomputable def comp {X Y Z : C} (s₁ : SpanRoof C X Y) (s₂ : SpanRoof C Y Z)
    [HasPullback s₁.snd s₂.fst] : SpanRoof C X Z :=
  ⟨pullback s₁.snd s₂.fst, pullback.fst _ _ ≫ s₁.fst, pullback.snd _ _ ≫ s₂.snd⟩

/-- Untagged definitional unfolding of `CategoryTheory.SpanRoof.comp`. -/
lemma comp_def {X Y Z : C} (s₁ : SpanRoof C X Y) (s₂ : SpanRoof C Y Z)
    [HasPullback s₁.snd s₂.fst] :
    s₁.comp s₂ = ⟨pullback s₁.snd s₂.fst,
      pullback.fst s₁.snd s₂.fst ≫ s₁.fst, pullback.snd s₁.snd s₂.fst ≫ s₂.snd⟩ := rfl

/-- Any pullback square `(p, q, s₁.snd, s₂.fst)` computes `s₁.comp s₂` up to span equivalence. -/
lemma equiv_comp_of_isPullback {X Y Z P : C} (s₁ : SpanRoof C X Y) (s₂ : SpanRoof C Y Z)
    [HasPullback s₁.snd s₂.fst] {p : P ⟶ s₁.apex} {q : P ⟶ s₂.apex}
    (hpb : IsPullback p q s₁.snd s₂.fst) : (s₁.comp s₂).Equiv ⟨P, p ≫ s₁.fst, q ≫ s₂.snd⟩ :=
  ⟨hpb.isoPullback.symm, by simp [comp, ← Category.assoc], by simp [comp, ← Category.assoc]⟩

/-- Pullback composition of spans respects apex isomorphism equivalence. -/
lemma Equiv.comp {X Y Z : C} {s₁ s₁' : SpanRoof C X Y} {s₂ s₂' : SpanRoof C Y Z}
    [HasPullback s₁.snd s₂.fst] [HasPullback s₁'.snd s₂'.fst]
    (h₁ : s₁.Equiv s₁') (h₂ : s₂.Equiv s₂') : (s₁.comp s₂).Equiv (s₁'.comp s₂') := by
  obtain ⟨e₁, hf₁, hs₁⟩ := h₁; obtain ⟨e₂, hf₂, hs₂⟩ := h₂
  have hhom : (pullback.fst s₁.snd s₂.fst ≫ e₁.hom) ≫ s₁'.snd =
      (pullback.snd s₁.snd s₂.fst ≫ e₂.hom) ≫ s₂'.fst := by
    rw [Category.assoc, hs₁, Category.assoc, hf₂, pullback.condition]
  have hinv : (pullback.fst s₁'.snd s₂'.fst ≫ e₁.inv) ≫ s₁.snd =
      (pullback.snd s₁'.snd s₂'.fst ≫ e₂.inv) ≫ s₂.fst := by
    rw [Category.assoc, ← hs₁, Iso.inv_hom_id_assoc,
      Category.assoc, ← hf₂, Iso.inv_hom_id_assoc, pullback.condition]
  let e : pullback s₁.snd s₂.fst ≅ pullback s₁'.snd s₂'.fst :=
    { hom := pullback.lift (pullback.fst _ _ ≫ e₁.hom) (pullback.snd _ _ ≫ e₂.hom) hhom
      inv := pullback.lift (pullback.fst _ _ ≫ e₁.inv) (pullback.snd _ _ ≫ e₂.inv) hinv
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  exact ⟨e, by simp [SpanRoof.comp, e, hf₁], by simp [SpanRoof.comp, e, hs₂]⟩

/-- Covariant action of a functor `F : C ⥤ D` on raw spans. -/
@[simps]
def map (F : C ⥤ D) {X Y : C} (s : SpanRoof C X Y) : SpanRoof D (F.obj X) (F.obj Y) :=
  ⟨F.obj s.apex, F.map s.fst, F.map s.snd⟩

/-- Untagged definitional unfolding of `CategoryTheory.SpanRoof.map`. -/
lemma map_def (F : C ⥤ D) {X Y : C} (s : SpanRoof C X Y) :
    s.map F = ⟨F.obj s.apex, F.map s.fst, F.map s.snd⟩ := rfl

/-- Applying a functor `F : C ⥤ D` preserves span equivalence. -/
lemma Equiv.map (F : C ⥤ D) {X Y : C} {s₁ s₂ : SpanRoof C X Y} (h : s₁.Equiv s₂) :
    (s₁.map F).Equiv (s₂.map F) := by
  obtain ⟨e, hfst, hsnd⟩ := h
  exact ⟨F.mapIso e, by simp [SpanRoof.map, ← F.map_comp, hfst],
    by simp [SpanRoof.map, ← F.map_comp, hsnd]⟩

end SpanRoof

/-- Isomorphism classes of spans from `X` to `Y` in `C`, forming the hom-types of `SpanCat C`. -/
def SpanHom (C : Type u) [Category.{v} C] (X Y : C) : Type (max u v) :=
  Quotient (SpanRoof.setoid C X Y)

namespace SpanHom

/-- The equivalence class in `SpanHom C X Y` represented by `s : SpanRoof C X Y`. -/
def mk {X Y : C} (s : SpanRoof C X Y) : SpanHom C X Y := Quotient.mk (SpanRoof.setoid C X Y) s

/-- Untagged definitional unfolding of `CategoryTheory.SpanHom.mk`. -/
lemma mk_def {X Y : C} (s : SpanRoof C X Y) : mk s = Quotient.mk (SpanRoof.setoid C X Y) s := rfl

/-- Equivalent raw spans represent the same morphism in `SpanHom C X Y`. -/
lemma sound {X Y : C} {s₁ s₂ : SpanRoof C X Y} (h : s₁.Equiv s₂) : mk s₁ = mk s₂ :=
  Quotient.sound h

@[simp, grind =]
lemma mk_eq_mk_iff {X Y : C} {s₁ s₂ : SpanRoof C X Y} : mk s₁ = mk s₂ ↔ s₁.Equiv s₂ :=
  Quotient.eq (r := SpanRoof.setoid C X Y)

/-- Induction principle for span classes in `SpanHom C X Y`. -/
@[elab_as_elim]
lemma ind {X Y : C} {motive : SpanHom C X Y → Prop}
    (h : ∀ s : SpanRoof C X Y, motive (mk s)) (f : SpanHom C X Y) : motive f := Quotient.ind h f

/-- Composition of span equivalence classes via pullbacks. -/
noncomputable def comp [HasPullbacks C] {X Y Z : C} :
    SpanHom C X Y → SpanHom C Y Z → SpanHom C X Z :=
  Quotient.lift₂ (fun s₁ s₂ ↦ mk (s₁.comp s₂))
    (fun _ _ _ _ h₁ h₂ ↦ sound (SpanRoof.Equiv.comp h₁ h₂))

/-- Untagged definitional unfolding of `CategoryTheory.SpanHom.comp`. -/
lemma comp_def [HasPullbacks C] {X Y Z : C} (f : SpanHom C X Y) (g : SpanHom C Y Z) :
    comp f g = Quotient.lift₂ (fun s₁ s₂ ↦ mk (s₁.comp s₂))
      (fun _ _ _ _ h₁ h₂ ↦ sound (SpanRoof.Equiv.comp h₁ h₂)) f g := rfl

@[simp, grind =]
lemma comp_mk [HasPullbacks C] {X Y Z : C} (s₁ : SpanRoof C X Y) (s₂ : SpanRoof C Y Z) :
    comp (mk s₁) (mk s₂) = mk (s₁.comp s₂) := rfl

/-- Pushforward of span equivalence classes along any functor `F : C ⥤ D`. -/
def map (F : C ⥤ D) {X Y : C} : SpanHom C X Y → SpanHom D (F.obj X) (F.obj Y) :=
  Quotient.lift (fun s ↦ mk (s.map F)) (fun _ _ h ↦ sound (SpanRoof.Equiv.map F h))

/-- Untagged definitional unfolding of `CategoryTheory.SpanHom.map`. -/
lemma map_def (F : C ⥤ D) {X Y : C} (f : SpanHom C X Y) :
    map F f =
      Quotient.lift (fun s ↦ mk (s.map F)) (fun _ _ h ↦ sound (SpanRoof.Equiv.map F h)) f := rfl

@[simp, grind =]
lemma map_mk (F : C ⥤ D) {X Y : C} (s : SpanRoof C X Y) : map F (mk s) = mk (s.map F) := rfl

end SpanHom

end SpanRoofAndHom

section SpanCatObject

universe u

/-- The 1-category of spans $\mathrm{Span}(C)$ on a category `C`, whose objects wrap objects of `C`
via `SpanCat.of` and whose morphisms (when `[HasPullbacks C]`) are isomorphism classes of spans
`SpanHom C X.obj Y.obj`. -/
@[ext]
structure SpanCat (C : Type u) : Type u where
  /-- Wraps an object of `C` as an object of `SpanCat C`. -/
  of ::
  /-- Extracts the underlying object of `C`. -/
  obj : C

@[simp]
lemma SpanCat.obj_of {C : Type u} (X : C) : (SpanCat.of X).obj = X := rfl

end SpanCatObject

section SpanCategory

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace SpanCat

section CategoryStructure

variable [HasPullbacks C]

private lemma id_comp_roof {X Y : C} (s : SpanRoof C X Y) : ((SpanRoof.id X).comp s).Equiv s := by
  have hpb : IsPullback s.fst (𝟙 s.apex) (𝟙 X) s.fst :=
    (IsPullback.of_horiz_isIso (sq := ⟨by simp⟩)).flip
  simpa [SpanRoof.id, Category.comp_id, Category.id_comp] using
    SpanRoof.equiv_comp_of_isPullback (SpanRoof.id X) s hpb

private lemma comp_id_roof {X Y : C} (s : SpanRoof C X Y) : (s.comp (SpanRoof.id Y)).Equiv s := by
  have hpb : IsPullback (𝟙 s.apex) s.snd s.snd (𝟙 Y) := IsPullback.of_horiz_isIso (sq := ⟨by simp⟩)
  simpa [SpanRoof.id, Category.comp_id, Category.id_comp] using
    SpanRoof.equiv_comp_of_isPullback s (SpanRoof.id Y) hpb

private lemma assoc_roof {W X Y Z : C}
    (s₁ : SpanRoof C W X) (s₂ : SpanRoof C X Y) (s₃ : SpanRoof C Y Z) :
    ((s₁.comp s₂).comp s₃).Equiv (s₁.comp (s₂.comp s₃)) :=
  ⟨pullbackAssoc s₁.snd s₂.fst s₂.snd s₃.fst, by simp [SpanRoof.comp], by simp [SpanRoof.comp]⟩

/-- The 1-category structure on `SpanCat C` for a category `C` with pullbacks. -/
noncomputable instance instCategory : Category.{max u v} (SpanCat C) where
  Hom X Y := SpanHom C X.obj Y.obj
  id X := SpanHom.mk (SpanRoof.id X.obj)
  comp f g := SpanHom.comp f g
  id_comp {X Y} f := by
    induction f using SpanHom.ind with | h s => exact SpanHom.sound (id_comp_roof s)
  comp_id {X Y} f := by
    induction f using SpanHom.ind with | h s => exact SpanHom.sound (comp_id_roof s)
  assoc {W X Y Z} f g h := by
    induction f using SpanHom.ind with
    | h s₁ => induction g using SpanHom.ind with
      | h s₂ => induction h using SpanHom.ind with
        | h s₃ => exact SpanHom.sound (assoc_roof s₁ s₂ s₃)

/-- Constructor for morphisms `of X ⟶ of Y` in `SpanCat C` from a raw span `SpanRoof C X Y`. -/
def homMk {X Y : C} (s : SpanRoof C X Y) : of X ⟶ of Y := SpanHom.mk s

/-- Untagged definitional unfolding of `CategoryTheory.SpanCat.homMk`. -/
lemma homMk_def {X Y : C} (s : SpanRoof C X Y) : homMk s = (SpanHom.mk s : of X ⟶ of Y) := rfl

@[simp, grind =]
lemma homMk_eq_homMk_iff {X Y : C} {s₁ s₂ : SpanRoof C X Y} :
    homMk s₁ = homMk s₂ ↔ s₁.Equiv s₂ := SpanHom.mk_eq_mk_iff

@[simp, grind =]
lemma homMk_id (X : C) : homMk (SpanRoof.id X) = 𝟙 (of X) := rfl

/-- Untagged unfolding of `𝟙 (of X)` as the equivalence class of `SpanRoof.id X`. -/
lemma id_eq (X : C) : 𝟙 (of X) = homMk (SpanRoof.id X) := rfl

@[simp, grind =]
lemma comp_homMk {X Y Z : C} (s₁ : SpanRoof C X Y) (s₂ : SpanRoof C Y Z) :
    homMk s₁ ≫ homMk s₂ = homMk (s₁.comp s₂) := rfl

/-- Computes a composite morphism in `SpanCat C` from any pullback square `(p, q, s₁.snd, s₂.fst)`.
-/
lemma comp_eq_of_isPullback {X Y Z P : C}
    (s₁ : SpanRoof C X Y) (s₂ : SpanRoof C Y Z) {p : P ⟶ s₁.apex} {q : P ⟶ s₂.apex}
    (hpb : IsPullback p q s₁.snd s₂.fst) :
    homMk s₁ ≫ homMk s₂ = homMk ⟨P, p ≫ s₁.fst, q ≫ s₂.snd⟩ :=
  SpanHom.sound (SpanRoof.equiv_comp_of_isPullback s₁ s₂ hpb)

/-- The forward span $[(X, \mathrm{id}_X, f)] : \mathrm{of}\;X \to \mathrm{of}\;Y$ of `f : X ⟶ Y`.
-/
def ofForward {X Y : C} (f : X ⟶ Y) : of X ⟶ of Y := homMk ⟨X, 𝟙 X, f⟩

/-- Untagged definitional unfolding of `CategoryTheory.SpanCat.ofForward`. -/
lemma ofForward_def {X Y : C} (f : X ⟶ Y) : ofForward f = homMk ⟨X, 𝟙 X, f⟩ := rfl

@[simp, grind =]
lemma ofForward_id (X : C) : ofForward (𝟙 X) = 𝟙 (of X) := rfl

@[simp, grind =]
lemma ofForward_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ofForward (f ≫ g) = ofForward f ≫ ofForward g := by
  have hpb : IsPullback (𝟙 X) f f (𝟙 Y) := IsPullback.of_horiz_isIso (sq := ⟨by simp⟩)
  rw [ofForward_def, ofForward_def, ofForward_def,
    comp_eq_of_isPullback ⟨X, 𝟙 X, f⟩ ⟨Y, 𝟙 Y, g⟩ hpb]; simp

/-- The backward span $[(X, f, \mathrm{id}_X)] : \mathrm{of}\;Y \to \mathrm{of}\;X$ of
`f : X ⟶ Y`. -/
def ofBackward {X Y : C} (f : X ⟶ Y) : of Y ⟶ of X := homMk ⟨X, f, 𝟙 X⟩

/-- Untagged definitional unfolding of `CategoryTheory.SpanCat.ofBackward`. -/
lemma ofBackward_def {X Y : C} (f : X ⟶ Y) : ofBackward f = homMk ⟨X, f, 𝟙 X⟩ := rfl

@[simp, grind =]
lemma ofBackward_id (X : C) : ofBackward (𝟙 X) = 𝟙 (of X) := rfl

@[simp, grind =]
lemma ofBackward_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ofBackward (f ≫ g) = ofBackward g ≫ ofBackward f := by
  have hpb : IsPullback f (𝟙 X) (𝟙 Y) f := (IsPullback.of_horiz_isIso (sq := ⟨by simp⟩)).flip
  rw [ofBackward_def, ofBackward_def, ofBackward_def,
    comp_eq_of_isPullback ⟨Y, g, 𝟙 Y⟩ ⟨X, f, 𝟙 X⟩ hpb]; simp

/-- Backward spans of isomorphisms are isomorphisms in `SpanCat C`. -/
instance isIso_ofBackward {X Y : C} (f : X ⟶ Y) [IsIso f] : IsIso (ofBackward f) :=
  ⟨⟨ofBackward (inv f), by rw [← ofBackward_comp, IsIso.inv_hom_id, ofBackward_id],
    by rw [← ofBackward_comp, IsIso.hom_inv_id, ofBackward_id]⟩⟩

/-- The canonical covariant embedding `C ⥤ SpanCat C`, sending `f : X ⟶ Y` to `ofForward f`. -/
noncomputable def forward : C ⥤ SpanCat C where
  obj X := of X
  map f := ofForward f
  map_id X := ofForward_id X
  map_comp f g := ofForward_comp f g

@[simp, grind =]
lemma forward_obj (X : C) : forward.obj X = of X := rfl

/-- Untagged definitional unfolding of `CategoryTheory.SpanCat.forward` on morphisms. -/
lemma forward_map_def {X Y : C} (f : X ⟶ Y) : forward.map f = ofForward f := rfl

/-- Explicit span representative of `forward.map f`. -/
lemma forward_map {X Y : C} (f : X ⟶ Y) : forward.map f = homMk ⟨X, 𝟙 X, f⟩ := rfl

/-- The canonical contravariant embedding `Cᵒᵖ ⥤ SpanCat C`, sending `op f : op Y ⟶ op X` (for
`f : X ⟶ Y`) to `ofBackward f`. -/
noncomputable def backward : Cᵒᵖ ⥤ SpanCat C where
  obj X := of X.unop
  map f := ofBackward f.unop
  map_id X := ofBackward_id X.unop
  map_comp f g := ofBackward_comp g.unop f.unop

@[simp, grind =]
lemma backward_obj (X : Cᵒᵖ) : backward.obj X = of X.unop := rfl

/-- Untagged definitional unfolding of `CategoryTheory.SpanCat.backward` on morphisms. -/
lemma backward_map_def {X Y : Cᵒᵖ} (f : X ⟶ Y) : backward.map f = ofBackward f.unop := rfl

/-- Explicit span representative of `backward.map f`. -/
lemma backward_map {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    backward.map f = homMk ⟨Y.unop, f.unop, 𝟙 Y.unop⟩ := rfl

/-- Every morphism $[(S, f, g)] : X \to Y$ in `SpanCat C` factors canonically as the backward span
of `f` followed by the forward span of `g`. -/
theorem hom_eq_backward_comp_forward {X Y S : C} (f : S ⟶ X) (g : S ⟶ Y) :
    homMk ⟨S, f, g⟩ = backward.map f.op ≫ forward.map g := by
  have hpb : IsPullback (𝟙 S) (𝟙 S) (𝟙 S) (𝟙 S) := IsPullback.of_horiz_isIso (sq := ⟨by simp⟩)
  change homMk ⟨S, f, g⟩ = homMk ⟨S, f, 𝟙 S⟩ ≫ homMk ⟨S, 𝟙 S, g⟩
  rw [comp_eq_of_isPullback ⟨S, f, 𝟙 S⟩ ⟨S, 𝟙 S, g⟩ hpb]; simp

/-- Composing a forward span `f : X ⟶ Z` with a backward span `g : Y ⟶ Z` computes the pullback
span $[(X \times_Z Y, \pi_1, \pi_2)]$. -/
theorem forward_comp_backward {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    forward.map f ≫ backward.map g.op =
      homMk ⟨pullback f g, pullback.fst f g, pullback.snd f g⟩ := by
  change homMk ⟨X, 𝟙 X, f⟩ ≫ homMk ⟨Y, g, 𝟙 Y⟩ = _
  rw [comp_homMk]; simp [SpanRoof.comp]

/-- A pullback-preserving functor `F : C ⥤ D` induces `SpanCat C ⥤ SpanCat D`. -/
noncomputable def mapFunctor [HasPullbacks D] (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F] : SpanCat C ⥤ SpanCat D where
  obj X := of (F.obj X.obj)
  map f := SpanHom.map F f
  map_id X := by
    change homMk ⟨F.obj X.obj, F.map (𝟙 X.obj), F.map (𝟙 X.obj)⟩ = homMk (SpanRoof.id (F.obj X.obj))
    simp [SpanRoof.id]
  map_comp {X Y Z} f g := by
    induction f using SpanHom.ind with | h s₁ =>
    induction g using SpanHom.ind with | h s₂ =>
    change homMk ((s₁.comp s₂).map F) = homMk ((s₁.map F).comp (s₂.map F))
    rw [homMk_eq_homMk_iff]
    exact ⟨PreservesPullback.iso F s₁.snd s₂.fst,
      by simp [SpanRoof.comp, SpanRoof.map], by simp [SpanRoof.comp, SpanRoof.map]⟩

section MapFunctorAPI

variable [HasPullbacks D] (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]

@[simp, grind =]
lemma mapFunctor_obj (X : SpanCat C) : (mapFunctor F).obj X = of (F.obj X.obj) := rfl

/-- Untagged definitional unfolding of `CategoryTheory.SpanCat.mapFunctor` on morphisms. -/
lemma mapFunctor_map_def {X Y : SpanCat C} (f : X ⟶ Y) :
    (mapFunctor F).map f = SpanHom.map F f := rfl

@[simp, grind =]
lemma mapFunctor_map_homMk {X Y : C} (s : SpanRoof C X Y) :
    (mapFunctor F).map (homMk s) = homMk (s.map F) := rfl

@[simp, grind =]
lemma mapFunctor_map_forward {X Y : C} (f : X ⟶ Y) :
    (mapFunctor F).map (forward.map f) = forward.map (F.map f) := by
  change homMk (SpanRoof.map F ⟨X, 𝟙 X, f⟩) = homMk ⟨F.obj X, 𝟙 (F.obj X), F.map f⟩
  simp [SpanRoof.map]

@[simp, grind =]
lemma mapFunctor_map_backward {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (mapFunctor F).map (backward.map f) = backward.map (F.op.map f) := by
  change homMk (SpanRoof.map F ⟨Y.unop, f.unop, 𝟙 Y.unop⟩) =
    homMk ⟨F.obj Y.unop, F.map f.unop, 𝟙 (F.obj Y.unop)⟩
  simp [SpanRoof.map]

/-- Pushforward along a pullback-preserving functor commutes strictly with `SpanCat.forward`. -/
theorem forward_comp_mapFunctor : forward ⋙ mapFunctor F = F ⋙ forward := by
  refine Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ ?_)
  change (mapFunctor F).map (forward.map f) =
    𝟙 (forward.obj (F.obj X)) ≫ forward.map (F.map f) ≫ 𝟙 (forward.obj (F.obj Y))
  rw [Category.id_comp, Category.comp_id, mapFunctor_map_forward]

/-- Pushforward along a pullback-preserving functor commutes strictly with `SpanCat.backward`. -/
theorem backward_comp_mapFunctor : backward ⋙ mapFunctor F = F.op ⋙ backward := by
  refine Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ ?_)
  change (mapFunctor F).map (backward.map f) =
    𝟙 (backward.obj (F.op.obj X)) ≫ backward.map (F.op.map f) ≫ 𝟙 (backward.obj (F.op.obj Y))
  rw [Category.id_comp, Category.comp_id, mapFunctor_map_backward]

end MapFunctorAPI

end CategoryStructure

end SpanCat

end SpanCategory

section SegalAndScalar

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] [HasTerminal C]
variable {E : Type u₂} [Category.{v₂} E] {E' : Type u₃} [Category.{v₃} E']

namespace SpanCat

/-- The point-span $(A \xleftarrow{a} \top \xrightarrow{\mathrm{id}} \top)$ in `SpanCat C`
associated to a global element `a : ⊤_ C ⟶ A`. -/
noncomputable def pointSpan {A : C} (a : ⊤_ C ⟶ A) : of A ⟶ of (⊤_ C) := ofBackward a

/-- Untagged definitional unfolding of `CategoryTheory.SpanCat.pointSpan`. -/
lemma pointSpan_def {A : C} (a : ⊤_ C ⟶ A) : pointSpan a = ofBackward a := rfl

lemma pointSpan_eq_backward {A : C} (a : ⊤_ C ⟶ A) : pointSpan a = backward.map a.op := rfl

@[simp, grind =]
lemma ofBackward_comp_pointSpan {A B : C} (f : A ⟶ B) (a : ⊤_ C ⟶ A) :
    ofBackward f ≫ pointSpan a = pointSpan (a ≫ f) := (ofBackward_comp a f).symm

@[simp, grind =]
lemma pointSpan_terminal (a : ⊤_ C ⟶ ⊤_ C) : pointSpan a = 𝟙 (of (⊤_ C)) := by
  rw [pointSpan_def, terminal.hom_ext a (𝟙 (⊤_ C)), ofBackward_id]

/-- The scalar endospan $(\top \leftarrow B \rightarrow \top)$ on `⊤_ C` associated to `B : C`. -/
noncomputable def scalarSpan (B : C) : of (⊤_ C) ⟶ of (⊤_ C) :=
  homMk ⟨B, terminal.from B, terminal.from B⟩

/-- Untagged definitional unfolding of `CategoryTheory.SpanCat.scalarSpan`. -/
lemma scalarSpan_def (B : C) : scalarSpan B = homMk ⟨B, terminal.from B, terminal.from B⟩ := rfl

@[simp, grind =]
lemma scalarSpan_terminal : scalarSpan (⊤_ C) = 𝟙 (of (⊤_ C)) := by
  rw [scalarSpan_def, id_eq, homMk_eq_homMk_iff]
  exact ⟨Iso.refl (⊤_ C), terminal.hom_ext _ _, terminal.hom_ext _ _⟩

/-- Isomorphic objects in `C` induce identical scalar endospans in `SpanCat C`. -/
lemma scalarSpan_congr {B₁ B₂ : C} (e : B₁ ≅ B₂) : scalarSpan B₁ = scalarSpan B₂ := by
  rw [scalarSpan_def, scalarSpan_def, homMk_eq_homMk_iff]
  exact ⟨e, terminal.hom_ext _ _, terminal.hom_ext _ _⟩

/-- Composition of scalar endospans corresponds to binary product of their apices. -/
theorem scalarSpan_comp (B₁ B₂ : C) [HasBinaryProduct B₁ B₂] :
    scalarSpan B₁ ≫ scalarSpan B₂ = scalarSpan (B₁ ⨯ B₂) := by
  have hpb := IsPullback.of_hasBinaryProduct' B₁ B₂
  rw [scalarSpan_def, scalarSpan_def, comp_eq_of_isPullback _ _ hpb, scalarSpan_def]; simp

section FunctorSegal

variable (M : SpanCat C ⥤ E)

/-- The Segal comparison morphism $M(A) \to \prod_{a : \top \to A} M(\top)$ of a functor
`M : SpanCat C ⥤ E`, whose projection at `a : ⊤_ C ⟶ A` is `M.map (pointSpan a)`. -/
noncomputable def segalComparison (A : C)
    [HasProduct (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))] :
    M.obj (.of A) ⟶ ∏ᶜ (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C))) :=
  Pi.lift fun a ↦ M.map (pointSpan a)

/-- Untagged definitional unfolding of `CategoryTheory.SpanCat.segalComparison`. -/
lemma segalComparison_def (A : C) [HasProduct (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))] :
    segalComparison M A = Pi.lift fun a ↦ M.map (pointSpan a) := rfl

@[reassoc (attr := simp), grind =]
lemma segalComparison_comp_π (A : C) [HasProduct (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))]
    (a : ⊤_ C ⟶ A) :
    segalComparison M A ≫ Pi.π (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C))) a =
      M.map (pointSpan a) := by
  rw [segalComparison_def, Pi.lift_comp_π]

/-- The scalar endomorphism $|B|_M : M(\top) \to M(\top)$ induced by `scalarSpan B`. -/
noncomputable def scalarEndo (B : C) :
    M.obj (.of (⊤_ C)) ⟶ M.obj (.of (⊤_ C)) := M.map (scalarSpan B)

/-- Untagged definitional unfolding of `CategoryTheory.SpanCat.scalarEndo`. -/
lemma scalarEndo_def (B : C) : scalarEndo M B = M.map (scalarSpan B) := rfl

@[simp, grind =]
lemma scalarEndo_terminal : scalarEndo M (⊤_ C) = 𝟙 (M.obj (.of (⊤_ C))) := by
  rw [scalarEndo_def, scalarSpan_terminal, M.map_id]

/-- Isomorphic objects in `C` induce identical scalar endomorphisms on `M.obj (.of (⊤_ C))`. -/
lemma scalarEndo_congr {B₁ B₂ : C} (e : B₁ ≅ B₂) : scalarEndo M B₁ = scalarEndo M B₂ := by
  rw [scalarEndo_def, scalarSpan_congr e, scalarEndo_def]

/-- Scalar endomorphisms compose multiplicatively under binary products. -/
theorem scalarEndo_comp (B₁ B₂ : C) [HasBinaryProduct B₁ B₂] :
    scalarEndo M B₁ ≫ scalarEndo M B₂ = scalarEndo M (B₁ ⨯ B₂) := by
  rw [scalarEndo_def, scalarEndo_def, ← M.map_comp, scalarSpan_comp, scalarEndo_def]

@[simp, grind =]
lemma scalarEndo_comp_functor (G : E ⥤ E') (B : C) :
    scalarEndo (M ⋙ G) B = G.map (scalarEndo M B) := rfl

/-- Postcomposition preserves the triviality of a scalar endomorphism. -/
theorem scalarEndo_comp_functor_eq_id (G : E ⥤ E') (B : C)
    (h : scalarEndo M B = 𝟙 (M.obj (.of (⊤_ C)))) :
    scalarEndo (M ⋙ G) B = 𝟙 ((M ⋙ G).obj (.of (⊤_ C))) := by
  rw [scalarEndo_comp_functor, h, G.map_id]; rfl

/-- Postcomposition preserves invertibility of a scalar endomorphism. -/
theorem isIso_scalarEndo_comp_functor (G : E ⥤ E') (B : C)
    [IsIso (scalarEndo M B)] : IsIso (scalarEndo (M ⋙ G) B) := by
  rw [scalarEndo_comp_functor]; infer_instance

/-- Postcomposing `M : SpanCat C ⥤ E` with `G : E ⥤ E'` factors the Segal comparison morphism
through `G.map (segalComparison M A)` followed by `piComparison`. -/
theorem segalComparison_comp_functor (G : E ⥤ E') (A : C)
    [HasProduct (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))]
    [HasProductsOfShape (⊤_ C ⟶ A) E'] :
    segalComparison (M ⋙ G) A =
      G.map (segalComparison M A) ≫
        piComparison G (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C))) :=
  (map_lift_piComparison G (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))
    (M.obj (.of A)) (fun a ↦ M.map (pointSpan a))).symm

/-- If both `segalComparison M A` and `piComparison G _` are isomorphisms, then
`segalComparison (M ⋙ G) A` is an isomorphism. -/
theorem isIso_segalComparison_comp_functor_of_isIso_piComparison (G : E ⥤ E') (A : C)
    [HasProduct (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))]
    [HasProductsOfShape (⊤_ C ⟶ A) E'] [IsIso (segalComparison M A)]
    [IsIso (piComparison G (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C))))] :
    IsIso (segalComparison (M ⋙ G) A) := by
  rw [segalComparison_comp_functor]; infer_instance

/-- If `segalComparison M A` is an isomorphism and `G : E ⥤ E'` preserves the `(⊤_ C ⟶ A)`-indexed
power product of `M.obj (.of (⊤_ C))`, then `segalComparison (M ⋙ G) A` is an isomorphism. -/
theorem isIso_segalComparison_comp_functor (G : E ⥤ E') (A : C)
    [HasProduct (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))]
    [HasProductsOfShape (⊤_ C ⟶ A) E'] [IsIso (segalComparison M A)]
    [PreservesLimit (Discrete.functor (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))) G] :
    IsIso (segalComparison (M ⋙ G) A) :=
  isIso_segalComparison_comp_functor_of_isIso_piComparison M G A

/-- The Segal comparison isomorphism at `⊤_ C`, with inverse given by `Pi.π _ (𝟙 (⊤_ C))`. -/
noncomputable def segalComparisonTerminalIso
    [HasProduct (fun _ : (⊤_ C ⟶ ⊤_ C) ↦ M.obj (.of (⊤_ C)))] :
    M.obj (.of (⊤_ C)) ≅ ∏ᶜ (fun _ : (⊤_ C ⟶ ⊤_ C) ↦ M.obj (.of (⊤_ C))) where
  hom := segalComparison M (⊤_ C)
  inv := Pi.π (fun _ : (⊤_ C ⟶ ⊤_ C) ↦ M.obj (.of (⊤_ C))) (𝟙 (⊤_ C))
  hom_inv_id := by rw [segalComparison_comp_π, pointSpan_terminal, M.map_id]
  inv_hom_id := by
    apply Pi.hom_ext; intro a
    rw [Category.assoc, segalComparison_comp_π, pointSpan_terminal, M.map_id,
      Category.comp_id, Category.id_comp, terminal.hom_ext a (𝟙 (⊤_ C))]

@[simp, grind =]
lemma segalComparisonTerminalIso_hom [HasProduct (fun _ : (⊤_ C ⟶ ⊤_ C) ↦ M.obj (.of (⊤_ C)))] :
    (segalComparisonTerminalIso M).hom = segalComparison M (⊤_ C) := rfl

@[simp, grind =]
lemma segalComparisonTerminalIso_inv [HasProduct (fun _ : (⊤_ C ⟶ ⊤_ C) ↦ M.obj (.of (⊤_ C)))] :
    (segalComparisonTerminalIso M).inv =
      Pi.π (fun _ : (⊤_ C ⟶ ⊤_ C) ↦ M.obj (.of (⊤_ C))) (𝟙 (⊤_ C)) := rfl

/-- The Segal comparison morphism at `⊤_ C` is unconditionally an isomorphism. -/
theorem isIso_segalComparison_terminal [HasProduct (fun _ : (⊤_ C ⟶ ⊤_ C) ↦ M.obj (.of (⊤_ C)))] :
    IsIso (segalComparison M (⊤_ C)) :=
  inferInstanceAs (IsIso (segalComparisonTerminalIso M).hom)

end FunctorSegal

/-- Invertibility of the Segal comparison morphism transfers across isomorphisms in `C`. -/
theorem isIso_segalComparison_of_iso (M : SpanCat C ⥤ E) {A B : C} (e : A ≅ B)
    [HasProduct (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))]
    [hB : HasProduct (fun _ : (⊤_ C ⟶ B) ↦ M.obj (.of (⊤_ C)))]
    [IsIso (segalComparison M A)] : IsIso (segalComparison M B) := by
  let ε : (⊤_ C ⟶ B) ≃ (⊤_ C ⟶ A) :=
    ⟨fun b ↦ b ≫ e.inv, fun a ↦ a ≫ e.hom, fun _ ↦ by simp, fun _ ↦ by simp⟩
  have : HasProduct ((fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C))) ∘ ε) := hB
  have hfac : segalComparison M B =
      M.map (ofBackward e.hom) ≫ segalComparison M A ≫
        (Pi.reindex ε (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))).inv := by
    apply Pi.hom_ext; intro b
    have hπ : (Pi.reindex ε (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))).inv ≫
        Pi.π (fun _ : (⊤_ C ⟶ B) ↦ M.obj (.of (⊤_ C))) b =
        Pi.π (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C))) (ε b) :=
      Pi.reindex_inv_π ε (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C))) b
    rw [segalComparison_comp_π, Category.assoc, Category.assoc, hπ,
      segalComparison_comp_π, ← M.map_comp, ofBackward_comp_pointSpan]
    simp [ε]
  rw [hfac]; infer_instance

/-- Invertibility of the Segal comparison morphism is invariant under isomorphism in `C`. -/
theorem isIso_segalComparison_iff_of_iso (M : SpanCat C ⥤ E) {A B : C} (e : A ≅ B)
    [HasProduct (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))]
    [HasProduct (fun _ : (⊤_ C ⟶ B) ↦ M.obj (.of (⊤_ C)))] :
    IsIso (segalComparison M A) ↔ IsIso (segalComparison M B) :=
  ⟨fun _ ↦ isIso_segalComparison_of_iso M e, fun _ ↦ isIso_segalComparison_of_iso M e.symm⟩

/-- Binary coproduct splitting for the Segal comparison morphism: if points of `A₁ ⨿ A₂` split as
the disjoint union of points of `A₁` and `A₂` and `M` carries the coproduct backward spans to a
binary product fan in `E`, then invertibility of `segalComparison M A₁` and `segalComparison M A₂`
implies invertibility of `segalComparison M (A₁ ⨿ A₂)`. -/
theorem isIso_segalComparison_coprod (M : SpanCat C ⥤ E) {A₁ A₂ : C} [HasBinaryCoproduct A₁ A₂]
    [HasProduct (fun _ : (⊤_ C ⟶ A₁) ↦ M.obj (.of (⊤_ C)))]
    [HasProduct (fun _ : (⊤_ C ⟶ A₂) ↦ M.obj (.of (⊤_ C)))]
    [HasProduct (fun _ : (⊤_ C ⟶ A₁ ⨿ A₂) ↦ M.obj (.of (⊤_ C)))]
    (h_bij : Function.Bijective
      (Sum.elim (fun a₁ : ⊤_ C ⟶ A₁ ↦ a₁ ≫ coprod.inl)
        (fun a₂ : ⊤_ C ⟶ A₂ ↦ a₂ ≫ coprod.inr)))
    (hM : IsLimit (BinaryFan.mk
      (M.map (ofBackward (coprod.inl : A₁ ⟶ A₁ ⨿ A₂)))
      (M.map (ofBackward (coprod.inr : A₂ ⟶ A₁ ⨿ A₂)))))
    [IsIso (segalComparison M A₁)] [IsIso (segalComparison M A₂)] :
    IsIso (segalComparison M (A₁ ⨿ A₂)) := by
  let e : (⊤_ C ⟶ A₁) ⊕ (⊤_ C ⟶ A₂) ≃ (⊤_ C ⟶ A₁ ⨿ A₂) := Equiv.ofBijective _ h_bij
  let p₁ : (∏ᶜ fun _ : (⊤_ C ⟶ A₁ ⨿ A₂) ↦ M.obj (.of (⊤_ C))) ⟶
      (∏ᶜ fun _ : (⊤_ C ⟶ A₁) ↦ M.obj (.of (⊤_ C))) :=
    Pi.lift fun a₁ ↦ Pi.π (fun _ : (⊤_ C ⟶ A₁ ⨿ A₂) ↦ M.obj (.of (⊤_ C))) (a₁ ≫ coprod.inl)
  let p₂ : (∏ᶜ fun _ : (⊤_ C ⟶ A₁ ⨿ A₂) ↦ M.obj (.of (⊤_ C))) ⟶
      (∏ᶜ fun _ : (⊤_ C ⟶ A₂) ↦ M.obj (.of (⊤_ C))) :=
    Pi.lift fun a₂ ↦ Pi.π (fun _ : (⊤_ C ⟶ A₁ ⨿ A₂) ↦ M.obj (.of (⊤_ C))) (a₂ ≫ coprod.inr)
  let invHom :=
    BinaryFan.IsLimit.lift hM (p₁ ≫ inv (segalComparison M A₁)) (p₂ ≫ inv (segalComparison M A₂))
  have hfst : invHom ≫ M.map (ofBackward (coprod.inl : A₁ ⟶ A₁ ⨿ A₂)) =
      p₁ ≫ inv (segalComparison M A₁) := BinaryFan.IsLimit.lift_fst hM _ _
  have hsnd : invHom ≫ M.map (ofBackward (coprod.inr : A₂ ⟶ A₁ ⨿ A₂)) =
      p₂ ≫ inv (segalComparison M A₂) := BinaryFan.IsLimit.lift_snd hM _ _
  have hcomp₁ : segalComparison M (A₁ ⨿ A₂) ≫ p₁ =
      M.map (ofBackward (coprod.inl : A₁ ⟶ A₁ ⨿ A₂)) ≫ segalComparison M A₁ := by
    apply Pi.hom_ext; intro a₁
    rw [Category.assoc, Pi.lift_comp_π, segalComparison_comp_π, Category.assoc,
      segalComparison_comp_π, ← M.map_comp, ofBackward_comp_pointSpan]
  have hcomp₂ : segalComparison M (A₁ ⨿ A₂) ≫ p₂ =
      M.map (ofBackward (coprod.inr : A₂ ⟶ A₁ ⨿ A₂)) ≫ segalComparison M A₂ := by
    apply Pi.hom_ext; intro a₂
    rw [Category.assoc, Pi.lift_comp_π, segalComparison_comp_π, Category.assoc,
      segalComparison_comp_π, ← M.map_comp, ofBackward_comp_pointSpan]
  refine ⟨⟨invHom, BinaryFan.IsLimit.hom_ext hM ?_ ?_, ?_⟩⟩
  · change (segalComparison M (A₁ ⨿ A₂) ≫ invHom) ≫
      M.map (ofBackward (coprod.inl : A₁ ⟶ A₁ ⨿ A₂)) =
      𝟙 (M.obj (.of (A₁ ⨿ A₂))) ≫ M.map (ofBackward (coprod.inl : A₁ ⟶ A₁ ⨿ A₂))
    rw [Category.assoc, Category.id_comp, hfst, ← Category.assoc, hcomp₁,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · change (segalComparison M (A₁ ⨿ A₂) ≫ invHom) ≫
      M.map (ofBackward (coprod.inr : A₂ ⟶ A₁ ⨿ A₂)) =
      𝟙 (M.obj (.of (A₁ ⨿ A₂))) ≫ M.map (ofBackward (coprod.inr : A₂ ⟶ A₁ ⨿ A₂))
    rw [Category.assoc, Category.id_comp, hsnd, ← Category.assoc, hcomp₂,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · apply Pi.hom_ext; intro a
    rw [Category.assoc, Category.id_comp, segalComparison_comp_π]
    obtain ⟨s, rfl⟩ := e.surjective a
    cases s with
    | inl a₁ =>
      change invHom ≫ M.map (pointSpan (a₁ ≫ coprod.inl)) =
        Pi.π (fun _ : (⊤_ C ⟶ A₁ ⨿ A₂) ↦ M.obj (.of (⊤_ C))) (a₁ ≫ coprod.inl)
      rw [← ofBackward_comp_pointSpan, M.map_comp, ← Category.assoc, hfst,
        Category.assoc, ← segalComparison_comp_π M A₁ a₁, IsIso.inv_hom_id_assoc]
      exact Pi.lift_comp_π _ a₁
    | inr a₂ =>
      change invHom ≫ M.map (pointSpan (a₂ ≫ coprod.inr)) =
        Pi.π (fun _ : (⊤_ C ⟶ A₁ ⨿ A₂) ↦ M.obj (.of (⊤_ C))) (a₂ ≫ coprod.inr)
      rw [← ofBackward_comp_pointSpan, M.map_comp, ← Category.assoc, hsnd,
        Category.assoc, ← segalComparison_comp_π M A₂ a₂, IsIso.inv_hom_id_assoc]
      exact Pi.lift_comp_π _ a₂

/-- Coproduct splitting transferred along an isomorphism `A ≅ A₁ ⨿ A₂`. -/
theorem isIso_segalComparison_of_iso_coprod (M : SpanCat C ⥤ E) {A A₁ A₂ : C}
    [HasBinaryCoproduct A₁ A₂] (e : A ≅ A₁ ⨿ A₂)
    [HasProduct (fun _ : (⊤_ C ⟶ A) ↦ M.obj (.of (⊤_ C)))]
    [HasProduct (fun _ : (⊤_ C ⟶ A₁) ↦ M.obj (.of (⊤_ C)))]
    [HasProduct (fun _ : (⊤_ C ⟶ A₂) ↦ M.obj (.of (⊤_ C)))]
    [HasProduct (fun _ : (⊤_ C ⟶ A₁ ⨿ A₂) ↦ M.obj (.of (⊤_ C)))]
    (h_bij : Function.Bijective
      (Sum.elim (fun a₁ : ⊤_ C ⟶ A₁ ↦ a₁ ≫ coprod.inl)
        (fun a₂ : ⊤_ C ⟶ A₂ ↦ a₂ ≫ coprod.inr)))
    (hM : IsLimit (BinaryFan.mk
      (M.map (ofBackward (coprod.inl : A₁ ⟶ A₁ ⨿ A₂)))
      (M.map (ofBackward (coprod.inr : A₂ ⟶ A₁ ⨿ A₂)))))
    [IsIso (segalComparison M A₁)] [IsIso (segalComparison M A₂)] :
    IsIso (segalComparison M A) := by
  have : IsIso (segalComparison M (A₁ ⨿ A₂)) := isIso_segalComparison_coprod M h_bij hM
  exact isIso_segalComparison_of_iso M e.symm

end SpanCat

end SegalAndScalar

section ConcreteWitnesses

namespace SpanCat

open ConcreteCategory

/-- There exist two distinct morphisms in `SpanCat (Type 0)` from `of Bool` to `of (Fin 2)`. -/
theorem exists_ne_hom_bool_finTwo :
    ∃ f g : SpanCat.of Bool ⟶ SpanCat.of (Fin 2), f ≠ g := by
  let f₀ : (Bool : Type 0) ⟶ Fin 2 := ↾fun _ ↦ (0 : Fin 2)
  let f₁ : (Bool : Type 0) ⟶ Fin 2 := ↾fun _ ↦ (1 : Fin 2)
  refine ⟨forward.map f₀, forward.map f₁, fun h ↦ ?_⟩
  rw [forward_map, forward_map, homMk_eq_homMk_iff] at h
  obtain ⟨e, hfst, hsnd⟩ := h
  have he : e.hom = 𝟙 Bool := by simpa using hfst
  have hf : f₁ = f₀ := by simpa [he] using hsnd
  exact absurd (ConcreteCategory.congr_hom hf false : (1 : Fin 2) = 0) (by decide)

/-- The scalar endospan of `Bool` in `SpanCat (Type 0)` is distinct from the identity endospan. -/
theorem scalarSpan_bool_ne_id : scalarSpan Bool ≠ 𝟙 (of (⊤_ (Type 0))) := by
  intro h; rw [scalarSpan_def, id_eq, homMk_eq_homMk_iff] at h
  obtain ⟨e, _, _⟩ := h
  have hft : e.hom false = e.hom true := Subsingleton.elim (α := ⊤_ (Type 0)) _ _
  have hfalse : e.inv (e.hom false) = false := ConcreteCategory.congr_hom e.hom_inv_id false
  have htrue : e.inv (e.hom true) = true := ConcreteCategory.congr_hom e.hom_inv_id true
  exact Bool.false_ne_true (hfalse.symm.trans ((congrArg e.inv hft).trans htrue))

/-- Composing `scalarSpan Bool` with itself in `SpanCat (Type 0)` yields `scalarSpan (Bool × Bool)`.
-/
theorem scalarSpan_bool_comp_bool :
    scalarSpan Bool ≫ scalarSpan Bool = scalarSpan (Bool × Bool) := by
  rw [scalarSpan_comp]; exact scalarSpan_congr (Types.binaryProductIso Bool Bool)

/-- The power-set span functor `SpanCat (Type 0) ⥤ Type 0`, sending `X` to `Set X` and a span
$X \xleftarrow{f} S \xrightarrow{g} Y$ to the existential image $U \mapsto g(f^{-1}(U))$. -/
def powerSetFunctor : SpanCat (Type 0) ⥤ Type 0 where
  obj X := Set X.obj
  map {X Y} f :=
    Quotient.lift
      (fun s : SpanRoof (Type 0) X.obj Y.obj ↦
        (↾fun U : Set X.obj ↦ { y : Y.obj | ∃ a : s.apex, s.fst a ∈ U ∧ s.snd a = y }))
      (fun s₁ s₂ h ↦ by
        obtain ⟨e, hfst, hsnd⟩ := h
        ext U y; constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨e.hom a, by simpa [← ConcreteCategory.congr_hom hfst a] using ha,
            ConcreteCategory.congr_hom hsnd a⟩
        · rintro ⟨b, hb, rfl⟩
          have h1 : s₁.fst (e.inv b) = s₂.fst b := by
            simpa [ConcreteCategory.congr_hom e.inv_hom_id b] using
              (ConcreteCategory.congr_hom hfst (e.inv b)).symm
          exact ⟨e.inv b, by simpa [h1] using hb, by
            simpa [ConcreteCategory.congr_hom e.inv_hom_id b] using
              (ConcreteCategory.congr_hom hsnd (e.inv b)).symm⟩) f
  map_id X := by ext U x; change (∃ a : X.obj, a ∈ U ∧ a = x) ↔ x ∈ U; simp
  map_comp {X Y Z} f g := by
    induction f using SpanHom.ind with | h s₁ =>
    induction g using SpanHom.ind with | h s₂ =>
    ext U z
    change (∃ p : pullback s₁.snd s₂.fst, s₁.fst (pullback.fst s₁.snd s₂.fst p) ∈ U ∧
        s₂.snd (pullback.snd s₁.snd s₂.fst p) = z) ↔
      ∃ b : s₂.apex, (∃ a : s₁.apex, s₁.fst a ∈ U ∧ s₁.snd a = s₂.fst b) ∧ s₂.snd b = z
    constructor
    · rintro ⟨p, hpU, hpz⟩
      have hcond : s₁.snd (pullback.fst s₁.snd s₂.fst p) =
          s₂.fst (pullback.snd s₁.snd s₂.fst p) := by
        simpa using ConcreteCategory.congr_hom (pullback.condition (f := s₁.snd) (g := s₂.fst)) p
      exact ⟨pullback.snd s₁.snd s₂.fst p, ⟨pullback.fst s₁.snd s₂.fst p, hpU, hcond⟩, hpz⟩
    · rintro ⟨b, ⟨a, haU, hab⟩, hbz⟩
      let e := PullbackCone.IsLimit.equivPullbackObj (pullbackIsPullback s₁.snd s₂.fst)
      have h1 : pullback.fst s₁.snd s₂.fst (e.symm ⟨(a, b), hab⟩) = a :=
        PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst _ ⟨(a, b), hab⟩
      have h2 : pullback.snd s₁.snd s₂.fst (e.symm ⟨(a, b), hab⟩) = b :=
        PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd _ ⟨(a, b), hab⟩
      exact ⟨e.symm ⟨(a, b), hab⟩, by simpa [h1] using haU, by simpa [h2] using hbz⟩

@[simp, grind =]
lemma powerSetFunctor_obj (X : SpanCat (Type 0)) : powerSetFunctor.obj X = Set X.obj := rfl

/-- Evaluation of `powerSetFunctor` on a morphism `homMk s : of X ⟶ of Y`. -/
lemma powerSetFunctor_map_homMk {X Y : Type 0} (s : SpanRoof (Type 0) X Y) (U : Set X) :
    powerSetFunctor.map (homMk s) U = { y : Y | ∃ a : s.apex, s.fst a ∈ U ∧ s.snd a = y } := rfl

/-- For every `A : Type 0`, `segalComparison powerSetFunctor A` is an isomorphism. -/
theorem isIso_segalComparison_powerSetFunctor (A : Type 0) :
    IsIso (segalComparison powerSetFunctor A) := by
  let pt : ⊤_ (Type 0) := default
  let evalPt : (∏ᶜ fun _ : (⊤_ (Type 0) ⟶ A) ↦ powerSetFunctor.obj (.of (⊤_ (Type 0)))) →
      (⊤_ (Type 0) ⟶ A) → Set (⊤_ (Type 0)) :=
    fun F a ↦ Pi.π (fun _ : (⊤_ (Type 0) ⟶ A) ↦ powerSetFunctor.obj (.of (⊤_ (Type 0)))) a F
  let invHom : (∏ᶜ fun _ : (⊤_ (Type 0) ⟶ A) ↦ powerSetFunctor.obj (.of (⊤_ (Type 0)))) ⟶
      powerSetFunctor.obj (.of A) :=
    ↾fun F ↦ ({ x : A | pt ∈ evalPt F (↾fun _ ↦ x) } : Set A)
  refine ⟨⟨invHom, ?_, ?_⟩⟩
  · refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun (U : Set A) ↦ Set.ext fun x ↦ ?_))
    have hπ : evalPt (segalComparison powerSetFunctor A U) (↾fun _ ↦ x) =
        powerSetFunctor.map (pointSpan (↾fun _ ↦ x)) U :=
      ConcreteCategory.congr_hom (segalComparison_comp_π powerSetFunctor A (↾fun _ ↦ x)) U
    change pt ∈ evalPt (segalComparison powerSetFunctor A U) (↾fun _ ↦ x) ↔ x ∈ U
    rw [hπ]
    change (∃ a : ⊤_ (Type 0), (↾fun _ : ⊤_ (Type 0) ↦ x) a ∈ U ∧ a = pt) ↔ x ∈ U
    exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun hx ↦ ⟨pt, hx, rfl⟩⟩
  · apply Pi.hom_ext; intro a
    rw [Category.assoc, Category.id_comp, segalComparison_comp_π]
    refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun F ↦ Set.ext fun u ↦ ?_))
    have hu : u = pt := Subsingleton.elim u pt
    have ha : (↾fun _ : ⊤_ (Type 0) ↦ a pt) = a := by
      ext v; exact congrArg a (Subsingleton.elim pt v)
    change (∃ v : ⊤_ (Type 0), pt ∈ evalPt F (↾fun _ ↦ a v) ∧ v = u) ↔ u ∈ evalPt F a
    subst hu
    exact ⟨fun ⟨_, hv, rfl⟩ ↦ by simpa [ha] using hv, fun hF ↦ ⟨pt, by simpa [ha] using hF, rfl⟩⟩

/-- The scalar endomorphism of `powerSetFunctor` at `Bool` is the identity. -/
theorem scalarEndo_powerSetFunctor_bool :
    scalarEndo powerSetFunctor Bool = 𝟙 (powerSetFunctor.obj (.of (⊤_ (Type 0)))) := by
  refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun (U : Set (⊤_ (Type 0))) ↦
    Set.ext fun u ↦ ?_))
  change (∃ b : Bool, terminal.from Bool b ∈ U ∧ terminal.from Bool b = u) ↔ u ∈ U
  exact ⟨fun ⟨_, hb, hbu⟩ ↦ by simpa [hbu] using hb, fun hu ↦
    ⟨false, by simpa [Subsingleton.elim (terminal.from Bool false) u] using hu,
      Subsingleton.elim _ _⟩⟩

/-- For the constant functor `const Bool : SpanCat (Type 0) ⥤ Type 0`, the Segal comparison
morphism at `Bool` is not an isomorphism. -/
theorem not_isIso_segalComparison_const_bool :
    ¬ IsIso (segalComparison ((Functor.const (SpanCat (Type 0))).obj Bool) Bool) := by
  intro hIso
  let M : SpanCat (Type 0) ⥤ Type 0 := (Functor.const (SpanCat (Type 0))).obj Bool
  let u : PUnit ⟶ ∏ᶜ (fun _ : (⊤_ (Type 0) ⟶ Bool) ↦ M.obj (.of (⊤_ (Type 0)))) :=
    Pi.lift fun a ↦ Types.terminalIso.inv ≫ a
  let v : PUnit ⟶ Bool := u ≫ inv (segalComparison M Bool)
  have hcomp : v ≫ segalComparison M Bool = u := by simp [v]
  have hproj : ∀ a : ⊤_ (Type 0) ⟶ Bool, v = Types.terminalIso.inv ≫ a := fun a ↦ by
    have h := congrArg
      (· ≫ Pi.π (fun _ : (⊤_ (Type 0) ⟶ Bool) ↦ M.obj (.of (⊤_ (Type 0)))) a) hcomp
    rw [Category.assoc, segalComparison_comp_π] at h; simpa [u, M] using h
  have h01 := (hproj (↾fun _ ↦ false)).symm.trans (hproj (↾fun _ ↦ true))
  exact Bool.false_ne_true (ConcreteCategory.congr_hom h01 PUnit.unit)

/-- Positive `[Nontrivial]` witness for `IsIso (segalComparison M Bool)` in `Type 0`. -/
theorem exists_nontrivial_isIso_segalComparison_bool :
    ∃ M : SpanCat (Type 0) ⥤ Type 0,
      Nontrivial (M.obj (.of (⊤_ (Type 0)))) ∧ Nontrivial (M.obj (.of Bool)) ∧
      IsIso (segalComparison M Bool) :=
  ⟨powerSetFunctor,
    ⟨⟨(∅ : Set (⊤_ (Type 0))), Set.univ, fun h ↦ by simpa using Set.ext_iff.mp h default⟩⟩,
    ⟨⟨(∅ : Set Bool), Set.univ, fun h ↦ by simpa using Set.ext_iff.mp h false⟩⟩,
    isIso_segalComparison_powerSetFunctor Bool⟩

/-- Negative `[Nontrivial]` witness for `IsIso (segalComparison M Bool)` in `Type 0`. -/
theorem exists_nontrivial_not_isIso_segalComparison_bool :
    ∃ M : SpanCat (Type 0) ⥤ Type 0,
      Nontrivial (M.obj (.of (⊤_ (Type 0)))) ∧ Nontrivial (M.obj (.of Bool)) ∧
      ¬ IsIso (segalComparison M Bool) :=
  ⟨(Functor.const (SpanCat (Type 0))).obj Bool,
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    not_isIso_segalComparison_const_bool⟩

end SpanCat

end ConcreteWitnesses

end CategoryTheory
