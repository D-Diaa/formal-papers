module

public import Mathlib.CategoryTheory.Dialectica.Basic

/-!
# Uncoupled Dialectica Category

Given a category `C` with finite products and pullbacks, this module defines Valeria de Paiva's
uncoupled ($GC$) Dialectica category `PaperLib.CategoryTheory.SimpleDial C`, complementing Mathlib's
coupled ($DC$) Dialectica category `CategoryTheory.Dial C`
(`Mathlib.CategoryTheory.Dialectica.Basic`).

An object of `SimpleDial C` is a triple `(U, X, α)` where `U, X : C` and `α : Subobject (U ⨯ X)`.
Whereas a morphism `(U, X, α) ⟶ (V, Y, β)` in `Dial C` has contravariant component `F : U ⨯ Y ⟶ X`
depending on `U`, a morphism in `SimpleDial C` consists of an uncoupled pair
`(f : U ⟶ V, F : Y ⟶ X)` satisfying `(𝟙 U ⨯ F)⁻¹(α) ≤ (f ⨯ 𝟙 Y)⁻¹(β)` in `Subobject (U ⨯ Y)`.

We construct the wide functor `SimpleDial.toDial C : SimpleDial C ⥤ Dial C`, prove that it is
bijective on objects and essentially surjective, and establish that its action on `X ⟶ Y` is
injective whenever `Limits.prod.snd : X.src ⨯ Y.tgt ⟶ Y.tgt` is an epimorphism (in particular
whenever `X.src` admits a global element `⊤_ C ⟶ X.src`, making `toDial C` faithful on the full
subcategory `(SimpleDial.hasGlobalSrc C).FullSubcategory`).

## Main declarations

- `PaperLib.CategoryTheory.SimpleDial`: objects `(src, tgt, rel)` of the uncoupled Dialectica
  category over `C`.
- `PaperLib.CategoryTheory.SimpleDial.Hom`, `PaperLib.CategoryTheory.SimpleDial.instCategory`,
  `PaperLib.CategoryTheory.SimpleDial.hom_ext`, `PaperLib.CategoryTheory.SimpleDial.isoMk`:
  morphisms, category instance, extensionality, and isomorphism constructor.
- `PaperLib.CategoryTheory.SimpleDial.toDial`: wide functor `SimpleDial C ⥤ Dial C`, together with
  `PaperLib.CategoryTheory.SimpleDial.objEquivDial`,
  `PaperLib.CategoryTheory.SimpleDial.toDial_obj_bijective`, and
  `PaperLib.CategoryTheory.SimpleDial.instEssSurjToDial`.
- `PaperLib.CategoryTheory.SimpleDial.toDial_map_injective_of_epi`,
  `PaperLib.CategoryTheory.SimpleDial.toDial_map_injective_of_from_terminal`,
  `PaperLib.CategoryTheory.SimpleDial.hasGlobalSrc`,
  `PaperLib.CategoryTheory.SimpleDial.instFaithfulHasGlobalSrcToDial`: sharp faithfulness criteria
  for `PaperLib.CategoryTheory.SimpleDial.toDial C`.

## References

- Valeria C. V. de Paiva, *A Dialectica-like model of linear logic*, Category Theory and Computer
  Science, LNCS 389, pp. 341–356, Springer-Verlag, 1989 (DOI `10.1007/BFb0018360`).
- Valeria de Paiva, *The Dialectica categories*, Categories in Computer Science and Logic,
  Contemporary Mathematics 92, American Mathematical Society, 1989
  (DOI `10.1090/conm/092/1003194`).
- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Cambridge
  University Press, 1994 (DOI `10.1017/cbo9780511525858`).
-/

public section

noncomputable section

open CategoryTheory Limits

namespace PaperLib.CategoryTheory

universe v u

section SimpleDial

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] [HasPullbacks C]

variable (C) in
/-- De Paiva's uncoupled ($GC$) Dialectica category over `C`. An object is a triple `(U, X, α)`
with `U, X : C` and `α : Subobject (U ⨯ X)`, and a morphism `(U, X, α) ⟶ (V, Y, β)` is a pair of
morphisms `(f : U ⟶ V, F : Y ⟶ X)` satisfying `(𝟙 U ⨯ F)⁻¹(α) ≤ (f ⨯ 𝟙 Y)⁻¹(β)` as subobjects of
`U ⨯ Y`. -/
structure SimpleDial where
  /-- The covariant source object. -/
  src : C
  /-- The contravariant target object. -/
  tgt : C
  /-- A subobject of `src ⨯ tgt`, interpreted as an internal binary relation. -/
  rel : Subobject (src ⨯ tgt)

namespace SimpleDial

/-- A morphism in `SimpleDial C` from `(U, X, α)` to `(V, Y, β)` consists of `f : U ⟶ V` and an
uncoupled contravariant morphism `F : Y ⟶ X` such that `(𝟙 U ⨯ F)⁻¹(α) ≤ (f ⨯ 𝟙 Y)⁻¹(β)`. -/
@[ext]
structure Hom (X Y : SimpleDial C) where
  /-- The covariant morphism on source objects. -/
  f : X.src ⟶ Y.src
  /-- The contravariant morphism on target objects. -/
  F : Y.tgt ⟶ X.tgt
  /-- Pullback inclusion expressing `α(u, F(y)) → β(f(u), y)` internally in `C`. -/
  le :
    (Subobject.pullback (prod.map (𝟙 _) F)).obj X.rel ≤
      (Subobject.pullback (prod.map f (𝟙 _))).obj Y.rel

/-- Pullback compatibility for composition of morphisms in `SimpleDial C`. -/
theorem comp_le_lemma {X Y Z : SimpleDial C} (φ : Hom X Y) (ψ : Hom Y Z) :
    (Subobject.pullback (prod.map (𝟙 _) (ψ.F ≫ φ.F))).obj X.rel ≤
      (Subobject.pullback (prod.map (φ.f ≫ ψ.f) (𝟙 _))).obj Z.rel := by
  calc
    (Subobject.pullback (prod.map (𝟙 X.src) (ψ.F ≫ φ.F))).obj X.rel
      = (Subobject.pullback (prod.map (𝟙 X.src) ψ.F)).obj
          ((Subobject.pullback (prod.map (𝟙 X.src) φ.F)).obj X.rel) := by
        rw [← Subobject.pullback_comp]
        simp
    _ ≤ (Subobject.pullback (prod.map (𝟙 X.src) ψ.F)).obj
          ((Subobject.pullback (prod.map φ.f (𝟙 Y.tgt))).obj Y.rel) :=
        (Subobject.pullback (prod.map (𝟙 X.src) ψ.F)).monotone φ.le
    _ = (Subobject.pullback (prod.map φ.f (𝟙 Z.tgt))).obj
          ((Subobject.pullback (prod.map (𝟙 Y.src) ψ.F)).obj Y.rel) := by
        rw [← Subobject.pullback_comp, ← Subobject.pullback_comp]
        simp
    _ ≤ (Subobject.pullback (prod.map φ.f (𝟙 Z.tgt))).obj
          ((Subobject.pullback (prod.map ψ.f (𝟙 Z.tgt))).obj Z.rel) :=
        (Subobject.pullback (prod.map φ.f (𝟙 Z.tgt))).monotone ψ.le
    _ = (Subobject.pullback (prod.map (φ.f ≫ ψ.f) (𝟙 Z.tgt))).obj Z.rel := by
        rw [← Subobject.pullback_comp]
        simp

/-- Category structure on the uncoupled Dialectica category `SimpleDial C`. -/
@[simps]
instance instCategory : Category (SimpleDial C) where
  Hom := Hom
  id X := {
    f := 𝟙 _
    F := 𝟙 _
    le := by simp
  }
  comp φ ψ := {
    f := φ.f ≫ ψ.f
    F := ψ.F ≫ φ.F
    le := comp_le_lemma φ ψ
  }

/-- Morphisms in `SimpleDial C` are determined by their covariant and contravariant components. -/
@[ext]
theorem hom_ext {X Y : SimpleDial C} {φ ψ : X ⟶ Y} (hf : φ.f = ψ.f) (hF : φ.F = ψ.F) :
    φ = ψ :=
  Hom.ext hf hF

/-- Isomorphisms on source and target objects that preserve the subobject relation under pullback
induce an isomorphism in `SimpleDial C`. -/
@[expose, simps]
def isoMk {X Y : SimpleDial C} (e₁ : X.src ≅ Y.src) (e₂ : X.tgt ≅ Y.tgt)
    (eq : X.rel = (Subobject.pullback (prod.map e₁.hom e₂.hom)).obj Y.rel) : X ≅ Y where
  hom := {
    f := e₁.hom
    F := e₂.inv
    le := by
      rw [eq, ← Subobject.pullback_comp]
      apply le_of_eq
      congr 2
      ext <;> simp
  }
  inv := {
    f := e₁.inv
    F := e₂.hom
    le := by
      rw [eq, ← Subobject.pullback_comp]
      apply le_of_eq
      congr 2
      ext <;> simp
  }
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

variable (C) in
/-- The canonical wide functor from the uncoupled Dialectica category `SimpleDial C` to the coupled
Dialectica category `Dial C`, acting as the identity on object triples and sending `(f, F)` to
`(f, π₂ ≫ F)`. -/
@[expose, simps]
def toDial : SimpleDial C ⥤ Dial C where
  obj X := ⟨X.src, X.tgt, X.rel⟩
  map {X Y} φ := {
    f := φ.f
    F := prod.snd ≫ φ.F
    le := by
      have hlift : prod.lift (prod.fst : X.src ⨯ Y.tgt ⟶ X.src) (prod.snd ≫ φ.F) =
          prod.map (𝟙 X.src) φ.F := by
        ext <;> simp
      rw [hlift]
      exact Hom.le φ
  }
  map_id X := by ext <;> simp
  map_comp φ ψ := by ext <;> simp

variable (C) in
/-- Equivalence between the object types of `SimpleDial C` and `Dial C` induced by
`SimpleDial.toDial C`. -/
@[expose, simps]
def objEquivDial : SimpleDial C ≃ Dial C where
  toFun X := ⟨X.src, X.tgt, X.rel⟩
  invFun X := ⟨X.src, X.tgt, X.rel⟩
  left_inv X := by cases X; rfl
  right_inv X := by cases X; rfl

/-- The object map of `SimpleDial.toDial C` is bijective. -/
theorem toDial_obj_bijective : Function.Bijective (toDial C).obj :=
  (objEquivDial C).bijective

/-- The wide functor `SimpleDial.toDial C` is essentially surjective. -/
instance instEssSurjToDial : (toDial C).EssSurj where
  mem_essImage Y := ⟨⟨Y.src, Y.tgt, Y.rel⟩, ⟨by cases Y; exact Iso.refl _⟩⟩

/-- When the second product projection `X.src ⨯ Y.tgt ⟶ Y.tgt` is an epimorphism, the wide functor
`SimpleDial.toDial C` is injective on morphisms `X ⟶ Y`. -/
theorem toDial_map_injective_of_epi (X Y : SimpleDial C)
    [Epi (prod.snd : X.src ⨯ Y.tgt ⟶ Y.tgt)] :
    Function.Injective ((toDial C).map (X := X) (Y := Y)) := by
  intro φ₁ φ₂ h
  have hf : φ₁.f = φ₂.f := congr_arg Dial.Hom.f h
  have hF : prod.snd ≫ φ₁.F = prod.snd ≫ φ₂.F := congr_arg Dial.Hom.F h
  exact hom_ext hf ((cancel_epi (prod.snd : X.src ⨯ Y.tgt ⟶ Y.tgt)).mp hF)

/-- When `X.src` admits a global element `⊤_ C ⟶ X.src`, the second projection
`X.src ⨯ Y.tgt ⟶ Y.tgt` is a split epimorphism, so `SimpleDial.toDial C` is injective on
morphisms `X ⟶ Y`. -/
theorem toDial_map_injective_of_from_terminal {X Y : SimpleDial C} (g : ⊤_ C ⟶ X.src) :
    Function.Injective ((toDial C).map (X := X) (Y := Y)) := by
  have hsplit : SplitEpi (prod.snd : X.src ⨯ Y.tgt ⟶ Y.tgt) :=
    ⟨prod.lift (terminal.from Y.tgt ≫ g) (𝟙 Y.tgt), by simp⟩
  have instEpi : Epi (prod.snd : X.src ⨯ Y.tgt ⟶ Y.tgt) := hsplit.epi
  exact toDial_map_injective_of_epi X Y

variable (C) in
/-- The object property on `SimpleDial C` selecting objects whose source admits a global element
`⊤_ C ⟶ X.src`. -/
@[expose]
def hasGlobalSrc : ObjectProperty (SimpleDial C) :=
  fun X ↦ Nonempty (⊤_ C ⟶ X.src)

lemma hasGlobalSrc_def (X : SimpleDial C) :
    hasGlobalSrc C X = Nonempty (⊤_ C ⟶ X.src) := rfl

@[simp, grind =]
theorem hasGlobalSrc_iff (X : SimpleDial C) :
    hasGlobalSrc C X ↔ Nonempty (⊤_ C ⟶ X.src) := Iff.rfl

/-- Restricted to the full subcategory of objects in `SimpleDial C` whose source admits a global
element, the inclusion into `Dial C` is faithful. -/
instance instFaithfulHasGlobalSrcToDial : ((hasGlobalSrc C).ι ⋙ toDial C).Faithful where
  map_injective {X Y} φ₁ φ₂ h := by
    obtain ⟨g⟩ := X.property
    exact (hasGlobalSrc C).hom_ext (toDial_map_injective_of_from_terminal g h)

end SimpleDial

end SimpleDial

end PaperLib.CategoryTheory
