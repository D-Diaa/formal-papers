/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Limits.RelTwistedArrow.Basic
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Lax Surjective Functors and Twisted-Arrow Posetal Lifting

This module develops lax surjective functors, the functoriality and lax surjectivity of
`CategoryTheory.TwistedArrow`, limit invariance along lax surjective functors for subsingleton-
and poset-valued diagrams, the twisted-arrow posetal limit criterion, and lifting natural
transformations along functors with posetal fibers, together with walking-arrow separation
witnesses.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.CategoryTheory.Functor.IsLaxSurjective`: predicate asserting that every object `d : D`
  admits a morphism `F.obj c ⟶ d`.
- `PaperLib.CategoryTheory.TwistedArrow.map`, `PaperLib.CategoryTheory.TwistedArrow.idObj`,
  `PaperLib.CategoryTheory.TwistedArrow.fromIdLeft`,
  `PaperLib.CategoryTheory.TwistedArrow.fromIdRight`,
  `PaperLib.CategoryTheory.TwistedArrow.diagFunctor`: functorial action of `F : C ⥤ D` on twisted
  arrow categories and the diagonal inclusion `Discrete C ⥤ CategoryTheory.TwistedArrow C`.
- `PaperLib.CategoryTheory.Functor.sectionsWhiskerLeft`,
  `PaperLib.CategoryTheory.Functor.sectionsEquivOfIsLaxSurjectiveSubsingleton`: section restriction
  along `α : I ⥤ J` and its canonical bijection for subsingleton-valued diagrams.
- `PaperLib.CategoryTheory.IsPosetalCat`, `PaperLib.CategoryTheory.Functor.SectionsCat`,
  `PaperLib.CategoryTheory.Functor.sectionsWhiskerLeftFunctor`,
  `PaperLib.CategoryTheory.Functor.sectionsWhiskerLeftFunctorFullyFaithful`,
  `PaperLib.CategoryTheory.Functor.sectionsCatDiscreteEquiv`: posetal (thin and skeletal)
  categories, the strict category of sections of a `Cat`-valued diagram, and its restriction
  functor.
- `PaperLib.CategoryTheory.twistedArrowEvalFunctor`,
  `PaperLib.CategoryTheory.twistedArrowEvalFunctorFullyFaithful`: evaluation of sections over
  `CategoryTheory.TwistedArrow C` at identity arrows.
- `PaperLib.CategoryTheory.FunctorFiber`, `PaperLib.CategoryTheory.Functor.HasPosetalFibers`,
  `PaperLib.CategoryTheory.twistedArrowFiberDiagram`, `PaperLib.CategoryTheory.NatTransFiber`,
  `PaperLib.CategoryTheory.natTransFiberEvalFunctor`,
  `PaperLib.CategoryTheory.natTransFiberEvalFunctorFullyFaithful`,
  `PaperLib.CategoryTheory.natTransFiberEquivSectionsCat`: strict functor and
  natural-transformation fibers, functors with posetal fibers, and the twisted-arrow fiber diagram.

## Main results

- `PaperLib.CategoryTheory.Functor.IsLaxSurjective.id`,
  `PaperLib.CategoryTheory.Functor.IsLaxSurjective.comp`,
  `PaperLib.CategoryTheory.Functor.IsLaxSurjective.of_essSurj`,
  `PaperLib.CategoryTheory.Functor.IsLaxSurjective.of_natIso`,
  `PaperLib.CategoryTheory.Functor.isLaxSurjective_congr`: closure and invariance of lax
  surjectivity.
- `PaperLib.CategoryTheory.TwistedArrow.isLaxSurjective_map`,
  `PaperLib.CategoryTheory.TwistedArrow.isLaxSurjective_diagFunctor`: lax surjectivity of
  `TwistedArrow.map` (for essentially surjective functors) and `TwistedArrow.diagFunctor`.
- `PaperLib.CategoryTheory.Functor.sectionsWhiskerLeft_bijective_of_isLaxSurjective`,
  `PaperLib.CategoryTheory.Limits.isIso_limit_pre_of_isLaxSurjective_subsingleton`: limit
  invariance for pointwise subsingleton diagrams along lax surjective functors.
- `PaperLib.CategoryTheory.isPosetalCat_iff_isThin_and_skeletal`,
  `PaperLib.CategoryTheory.isPosetalCat_of_partialOrder`, `PaperLib.CategoryTheory.IsPosetalCat.pi`,
  `PaperLib.CategoryTheory.Functor.isPosetalCat_sectionsCat`,
  `PaperLib.CategoryTheory.Functor.exists_sectionsWhiskerLeftFunctor_obj_eq_iff`,
  `PaperLib.CategoryTheory.Functor.mem_essImage_sectionsWhiskerLeftFunctor_iff`: posetal limit
  invariance and essential image criterion along lax surjective functors.
- `PaperLib.CategoryTheory.exists_twistedArrowEvalFunctor_obj_eq_iff`,
  `PaperLib.CategoryTheory.mem_essImage_twistedArrowEvalFunctor_iff`: twisted-arrow posetal limit
  criterion on identity arrows.
- `PaperLib.CategoryTheory.isPosetalCat_functorFiber`,
  `PaperLib.CategoryTheory.isPosetalCat_twistedArrowFiberDiagram_obj`,
  `PaperLib.CategoryTheory.isPosetalCat_natTransFiber`,
  `PaperLib.CategoryTheory.exists_natTransFiberEvalFunctor_obj_eq_iff`,
  `PaperLib.CategoryTheory.mem_essImage_natTransFiberEvalFunctor_iff`: pointwise lifting of natural
  transformations along functors with posetal fibers.
- `PaperLib.CategoryTheory.exists_not_essSurj_not_isLaxSurjective_twistedArrowMap`,
  `PaperLib.CategoryTheory.exists_isLaxSurjective_not_essSurj`,
  `PaperLib.CategoryTheory.exists_not_isLaxSurjective_not_bijective_sectionsWhiskerLeft`,
  `PaperLib.CategoryTheory.exists_not_isLaxSurjective_not_full_sectionsWhiskerLeftFunctor`:
  walking-arrow separation witnesses.

## References

* S. Mac Lane, *Categories for the Working Mathematician* (1998), Graduate Texts in Mathematics 5,
  Ch. II, Ch. III, and Ch. IX, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Ch. 1 and Ch. 2, doi:10.1007/3-540-27950-4.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 1, Ch. 3, and
  Ch. 6, ISBN 048680903X.

## Tags

lax surjective, twisted arrow, posetal category, sections, functor fiber, natural transformation
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace PaperLib.CategoryTheory

/-! ### Lax Surjective Functors -/

section LaxSurjective
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- A functor `F : C ⥤ D` is *lax surjective* if every `d : D` admits a morphism `F.obj c ⟶ d`. -/
@[expose] def Functor.IsLaxSurjective (F : C ⥤ D) : Prop :=
  ∀ d : D, ∃ c : C, Nonempty (F.obj c ⟶ d)

/-- Unfolding of `Functor.IsLaxSurjective`. -/
@[grind =] lemma Functor.isLaxSurjective_iff (F : C ⥤ D) :
    Functor.IsLaxSurjective F ↔ ∀ d : D, ∃ c : C, Nonempty (F.obj c ⟶ d) := Iff.rfl

/-- The identity functor on any category is lax surjective. -/
lemma Functor.IsLaxSurjective.id (C : Type u₁) [Category.{v₁} C] :
    Functor.IsLaxSurjective (𝟭 C) :=
  fun c ↦ ⟨c, ⟨𝟙 c⟩⟩

/-- Lax surjective functors are closed under composition. -/
lemma Functor.IsLaxSurjective.comp {F : C ⥤ D} {G : D ⥤ E}
    (hF : Functor.IsLaxSurjective F) (hG : Functor.IsLaxSurjective G) :
    Functor.IsLaxSurjective (F ⋙ G) := fun e ↦ by
  obtain ⟨d, ⟨g⟩⟩ := hG e; obtain ⟨c, ⟨f⟩⟩ := hF d; exact ⟨c, ⟨G.map f ≫ g⟩⟩

/-- Every essentially surjective functor is lax surjective. -/
lemma Functor.IsLaxSurjective.of_essSurj (F : C ⥤ D) [F.EssSurj] :
    Functor.IsLaxSurjective F :=
  fun d ↦ ⟨F.objPreimage d, ⟨(F.objObjPreimageIso d).hom⟩⟩

/-- Lax surjectivity is preserved under natural isomorphism. -/
lemma Functor.IsLaxSurjective.of_natIso {F G : C ⥤ D} (e : F ≅ G)
    (hF : Functor.IsLaxSurjective F) : Functor.IsLaxSurjective G := fun d ↦ by
  obtain ⟨c, ⟨f⟩⟩ := hF d; exact ⟨c, ⟨e.inv.app c ≫ f⟩⟩

/-- Congruence of `IsLaxSurjective` under natural isomorphism of functors. -/
lemma Functor.isLaxSurjective_congr {F G : C ⥤ D} (e : F ≅ G) :
    Functor.IsLaxSurjective F ↔ Functor.IsLaxSurjective G :=
  ⟨fun h ↦ h.of_natIso e, fun h ↦ h.of_natIso e.symm⟩
end LaxSurjective

/-! ### Functoriality and Lax Surjectivity of `TwistedArrow` -/

namespace TwistedArrow
section MapAndDiag
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Functorial action of `F : C ⥤ D` on twisted arrow categories. -/
@[expose, simps] def map (F : C ⥤ D) :
    CategoryTheory.TwistedArrow C ⥤ CategoryTheory.TwistedArrow D where
  obj a := ⟨F.obj a.left, F.obj a.right, F.map a.hom⟩
  map φ := CategoryTheory.TwistedArrow.homMk (F.map φ.left) (F.map φ.right)
    (by rw [← F.map_comp, ← F.map_comp, φ.w])
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- `TwistedArrow.map` preserves the identity functor. -/
lemma map_id (C : Type u₁) [Category.{v₁} C] :
    map (𝟭 C) = 𝟭 (CategoryTheory.TwistedArrow C) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ φ ↦ CategoryTheory.TwistedArrow.hom_ext
    (by change φ.left = (eqToHom rfl ≫ φ ≫ eqToHom rfl).left; simp)
    (by change φ.right = (eqToHom rfl ≫ φ ≫ eqToHom rfl).right; simp)

/-- `TwistedArrow.map` preserves composition of functors. -/
lemma map_comp (F : C ⥤ D) (G : D ⥤ E) : map (F ⋙ G) = map F ⋙ map G :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ φ ↦ CategoryTheory.TwistedArrow.hom_ext
    (by
      change G.map (F.map φ.left) =
        (eqToHom rfl ≫ (map G).map ((map F).map φ) ≫ eqToHom rfl).left
      simp; rfl)
    (by
      change G.map (F.map φ.right) =
        (eqToHom rfl ≫ (map G).map ((map F).map φ) ≫ eqToHom rfl).right
      simp; rfl)

/-- The identity arrow `𝟙 c` viewed as an object of `CategoryTheory.TwistedArrow C`. -/
@[expose] def idObj (c : C) : CategoryTheory.TwistedArrow C := ⟨c, c, 𝟙 c⟩

/-- Explicit fields of `idObj c`. -/
lemma idObj_def (c : C) : idObj c = ⟨c, c, 𝟙 c⟩ := rfl

@[simp, grind =] lemma idObj_left (c : C) : (idObj c).left = c := rfl

@[simp, grind =] lemma idObj_right (c : C) : (idObj c).right = c := rfl

@[simp, grind =] lemma idObj_hom (c : C) : (idObj c).hom = 𝟙 c := rfl

/-- The canonical morphism `idObj a.left ⟶ a` in `CategoryTheory.TwistedArrow C`. -/
@[expose] def fromIdLeft (a : CategoryTheory.TwistedArrow C) : idObj a.left ⟶ a :=
  CategoryTheory.TwistedArrow.homMk (g := idObj a.left) (f := a) (𝟙 a.left) a.hom (by simp)

/-- Explicit definition of `fromIdLeft a`. -/
lemma fromIdLeft_def (a : CategoryTheory.TwistedArrow C) :
    fromIdLeft a =
      CategoryTheory.TwistedArrow.homMk (g := idObj a.left) (f := a) (𝟙 a.left) a.hom (by simp) :=
  rfl

@[simp, grind =] lemma fromIdLeft_left (a : CategoryTheory.TwistedArrow C) :
    (fromIdLeft a).left = 𝟙 a.left := rfl

@[simp, grind =] lemma fromIdLeft_right (a : CategoryTheory.TwistedArrow C) :
    (fromIdLeft a).right = a.hom := rfl

/-- The canonical morphism `idObj a.right ⟶ a` in `CategoryTheory.TwistedArrow C`. -/
@[expose] def fromIdRight (a : CategoryTheory.TwistedArrow C) : idObj a.right ⟶ a :=
  CategoryTheory.TwistedArrow.homMk (g := idObj a.right) (f := a) a.hom (𝟙 a.right) (by simp)

/-- Explicit definition of `fromIdRight a`. -/
lemma fromIdRight_def (a : CategoryTheory.TwistedArrow C) :
    fromIdRight a =
      CategoryTheory.TwistedArrow.homMk (g := idObj a.right) (f := a) a.hom (𝟙 a.right)
        (by simp) :=
  rfl

@[simp, grind =] lemma fromIdRight_left (a : CategoryTheory.TwistedArrow C) :
    (fromIdRight a).left = a.hom := rfl

@[simp, grind =] lemma fromIdRight_right (a : CategoryTheory.TwistedArrow C) :
    (fromIdRight a).right = 𝟙 a.right := rfl

/-- The diagonal inclusion `Discrete C ⥤ CategoryTheory.TwistedArrow C` sending `c` to `idObj c`.
-/
@[expose] def diagFunctor (C : Type u₁) [Category.{v₁} C] :
    Discrete C ⥤ CategoryTheory.TwistedArrow C :=
  Discrete.functor idObj

/-- Explicit definition of `diagFunctor C`. -/
lemma diagFunctor_def (C : Type u₁) [Category.{v₁} C] :
    diagFunctor C = Discrete.functor idObj := rfl

@[simp, grind =] lemma diagFunctor_obj (c : Discrete C) :
    (diagFunctor C).obj c = idObj c.as := rfl

/-- If `F : C ⥤ D` is essentially surjective, then `TwistedArrow.map F` is lax surjective. -/
theorem isLaxSurjective_map (F : C ⥤ D) [F.EssSurj] :
    Functor.IsLaxSurjective (map F) := fun f ↦
  ⟨idObj (F.objPreimage f.left),
    ⟨CategoryTheory.TwistedArrow.homMk
      (g := (map F).obj (idObj (F.objPreimage f.left))) (f := f)
      (F.objObjPreimageIso f.left).inv ((F.objObjPreimageIso f.left).hom ≫ f.hom) (by
        change (F.objObjPreimageIso f.left).inv ≫ F.map (𝟙 _) ≫
          (F.objObjPreimageIso f.left).hom ≫ f.hom = f.hom
        rw [F.map_id, Category.id_comp, Iso.inv_hom_id_assoc])⟩⟩

/-- The diagonal functor `Discrete C ⥤ CategoryTheory.TwistedArrow C` is lax surjective. -/
theorem isLaxSurjective_diagFunctor (C : Type u₁) [Category.{v₁} C] :
    Functor.IsLaxSurjective (diagFunctor C) := fun f ↦ ⟨⟨f.left⟩, ⟨fromIdLeft f⟩⟩
end MapAndDiag
end TwistedArrow

/-! ### Limits of Subsingleton-Valued Functors -/

section SubsingletonLimits
universe v₁ v₂ u₁ u₂ w
variable {I : Type u₁} [Category.{v₁} I] {J : Type u₂} [Category.{v₂} J]

/-- Restriction of sections of `F : J ⥤ Type w` along a functor `α : I ⥤ J`. -/
@[expose] def Functor.sectionsWhiskerLeft (α : I ⥤ J) (F : J ⥤ Type w) :
    F.sections → (α ⋙ F).sections :=
  fun s ↦ ⟨fun i ↦ s.val (α.obj i), fun f ↦ s.property (α.map f)⟩

/-- Explicit formula for `Functor.sectionsWhiskerLeft α F s`. -/
lemma Functor.sectionsWhiskerLeft_def (α : I ⥤ J) (F : J ⥤ Type w) (s : F.sections) :
    Functor.sectionsWhiskerLeft α F s =
      ⟨fun i ↦ s.val (α.obj i), fun f ↦ s.property (α.map f)⟩ := rfl

@[simp, grind =] lemma Functor.sectionsWhiskerLeft_val (α : I ⥤ J) (F : J ⥤ Type w)
    (s : F.sections) (i : I) : (Functor.sectionsWhiskerLeft α F s).val i = s.val (α.obj i) := rfl

/-- For lax surjective `α : I ⥤ J` and pointwise subsingleton `F : J ⥤ Type w`, restriction of
sections `F.sections → (α ⋙ F).sections` is bijective. -/
theorem Functor.sectionsWhiskerLeft_bijective_of_isLaxSurjective (α : I ⥤ J) (F : J ⥤ Type w)
    (hα : Functor.IsLaxSurjective α) [hSub : ∀ j, Subsingleton (F.obj j)] :
    Function.Bijective (Functor.sectionsWhiskerLeft α F) :=
  ⟨fun _ _ _ ↦ Subtype.ext (funext fun j ↦ (hSub j).elim _ _), fun t ↦
    ⟨⟨fun j ↦ F.map (Classical.choice (hα j).choose_spec) (t.val (hα j).choose),
      fun _ ↦ (hSub _).elim _ _⟩, Subtype.ext (funext fun i ↦ (hSub (α.obj i)).elim _ _)⟩⟩

/-- Canonical bijection `F.sections ≃ (α ⋙ F).sections` for lax surjective `α` and pointwise
subsingleton `F`. -/
@[expose] noncomputable def Functor.sectionsEquivOfIsLaxSurjectiveSubsingleton (α : I ⥤ J)
    (F : J ⥤ Type w) (hα : Functor.IsLaxSurjective α) [∀ j, Subsingleton (F.obj j)] :
    F.sections ≃ (α ⋙ F).sections :=
  Equiv.ofBijective _ (Functor.sectionsWhiskerLeft_bijective_of_isLaxSurjective α F hα)

/-- Explicit definition of `Functor.sectionsEquivOfIsLaxSurjectiveSubsingleton`. -/
lemma Functor.sectionsEquivOfIsLaxSurjectiveSubsingleton_def (α : I ⥤ J) (F : J ⥤ Type w)
    (hα : Functor.IsLaxSurjective α) [∀ j, Subsingleton (F.obj j)] :
    Functor.sectionsEquivOfIsLaxSurjectiveSubsingleton α F hα =
      Equiv.ofBijective _ (Functor.sectionsWhiskerLeft_bijective_of_isLaxSurjective α F hα) := rfl

@[simp, grind =] lemma Functor.sectionsEquivOfIsLaxSurjectiveSubsingleton_apply (α : I ⥤ J)
    (F : J ⥤ Type w) (hα : Functor.IsLaxSurjective α) [∀ j, Subsingleton (F.obj j)]
    (s : F.sections) :
    Functor.sectionsEquivOfIsLaxSurjectiveSubsingleton α F hα s =
      Functor.sectionsWhiskerLeft α F s := rfl

/-- If `α : I ⥤ J` is lax surjective and `F : J ⥤ Type w` is pointwise subsingleton, then
`limit.pre F α : limit F ⟶ limit (α ⋙ F)` is an isomorphism. -/
theorem Limits.isIso_limit_pre_of_isLaxSurjective_subsingleton (α : I ⥤ J) (F : J ⥤ Type w)
    (hα : Functor.IsLaxSurjective α) [∀ j, Subsingleton (F.obj j)]
    [CategoryTheory.Limits.HasLimit F] [CategoryTheory.Limits.HasLimit (α ⋙ F)] :
    IsIso (CategoryTheory.Limits.limit.pre F α) := by
  rw [isIso_iff_bijective]
  have hcomp :
      ⇑(CategoryTheory.Limits.Types.limitEquivSections (α ⋙ F)) ∘
        ⇑(CategoryTheory.Limits.limit.pre F α) =
      Functor.sectionsWhiskerLeft α F ∘ ⇑(CategoryTheory.Limits.Types.limitEquivSections F) :=
    funext fun _ ↦ Subtype.ext (funext fun _ ↦ by simp [← ConcreteCategory.comp_apply])
  refine (Function.Bijective.of_comp_iff'
    (CategoryTheory.Limits.Types.limitEquivSections (α ⋙ F)).bijective _).mp ?_
  rw [hcomp]
  exact (Functor.sectionsWhiskerLeft_bijective_of_isLaxSurjective α F hα).comp
    (CategoryTheory.Limits.Types.limitEquivSections F).bijective
end SubsingletonLimits

/-! ### Posetal Categories and Limits of Posetal Diagrams -/

section PosetalLimits
universe v₁ v₂ u₁ u₂ w z

/-- A category `C` is *posetal* if it is thin and antisymmetric on objects. -/
@[expose] def IsPosetalCat (C : Type u₁) [Category.{v₁} C] : Prop :=
  Quiver.IsThin C ∧ ∀ x y : C, Nonempty (x ⟶ y) → Nonempty (y ⟶ x) → x = y

/-- Unfolding of `IsPosetalCat`. -/
@[grind =] lemma isPosetalCat_iff (C : Type u₁) [Category.{v₁} C] :
    IsPosetalCat C ↔
      Quiver.IsThin C ∧ ∀ x y : C, Nonempty (x ⟶ y) → Nonempty (y ⟶ x) → x = y := Iff.rfl

/-- A posetal category is thin. -/
lemma IsPosetalCat.isThin {C : Type u₁} [Category.{v₁} C] (hC : IsPosetalCat C) :
    Quiver.IsThin C := hC.1

/-- Mutual morphisms between objects of a posetal category force object equality. -/
lemma IsPosetalCat.antisymm {C : Type u₁} [Category.{v₁} C] (hC : IsPosetalCat C)
    {x y : C} (hxy : Nonempty (x ⟶ y)) (hyx : Nonempty (y ⟶ x)) : x = y := hC.2 x y hxy hyx

/-- A posetal category is skeletal. -/
lemma IsPosetalCat.skeletal {C : Type u₁} [Category.{v₁} C] (hC : IsPosetalCat C) : Skeletal C :=
  fun _ _ ⟨e⟩ ↦ hC.antisymm ⟨e.hom⟩ ⟨e.inv⟩

/-- A category is posetal if and only if it is thin and skeletal. -/
theorem isPosetalCat_iff_isThin_and_skeletal (C : Type u₁) [Category.{v₁} C] :
    IsPosetalCat C ↔ Quiver.IsThin C ∧ Skeletal C :=
  ⟨fun h ↦ ⟨h.isThin, h.skeletal⟩, fun ⟨hThin, hSkel⟩ ↦
    ⟨hThin, fun x y ⟨f⟩ ⟨g⟩ ↦ hSkel ⟨⟨f, g, (hThin x x).allEq _ _, (hThin y y).allEq _ _⟩⟩⟩⟩

/-- Every partially ordered set, viewed as a category via `Preorder.smallCategory`, is posetal. -/
lemma isPosetalCat_of_partialOrder (α : Type u₁) [PartialOrder α] : IsPosetalCat α :=
  ⟨inferInstance, fun _ _ ⟨f⟩ ⟨g⟩ ↦ le_antisymm (leOfHom f) (leOfHom g)⟩

/-- Any indexed product of posetal categories is posetal. -/
lemma IsPosetalCat.pi {ι : Type u₁} {C : ι → Type u₂} [∀ i, Category.{v₂} (C i)]
    (hC : ∀ i, IsPosetalCat (C i)) : IsPosetalCat (∀ i, C i) :=
  ⟨fun x y ↦ ⟨fun f g ↦ funext fun i ↦ ((hC i).isThin (x i) (y i)).allEq (f i) (g i)⟩,
    fun _ _ ⟨f⟩ ⟨g⟩ ↦ funext fun i ↦ (hC i).antisymm ⟨f i⟩ ⟨g i⟩⟩

private lemma mem_essImage_iff_exists_obj_eq {A : Type*} [Category* A] {B : Type*} [Category* B]
    (F : A ⥤ B) (hB : IsPosetalCat B) (b : B) : F.essImage b ↔ ∃ a : A, F.obj a = b :=
  ⟨fun ⟨a, ⟨e⟩⟩ ↦ ⟨a, hB.skeletal ⟨e⟩⟩, fun ⟨a, ha⟩ ↦ ⟨a, ⟨eqToIso ha⟩⟩⟩

namespace Functor
variable {I : Type u₁} [Category.{v₁} I] {J : Type u₂} [Category.{v₂} J]

/-- The strict category of sections of a diagram `F : J ⥤ Cat.{w, z}`, modeling `lim_J F`. -/
@[ext] structure SectionsCat (F : J ⥤ Cat.{w, z}) where
  /-- Component object in `F.obj j` for each `j : J`. -/
  obj : ∀ j : J, F.obj j
  /-- Strict compatibility along every morphism `φ : j ⟶ j'` in `J`. -/
  map_obj : ∀ {j j' : J} (φ : j ⟶ j'), (F.map φ).toFunctor.obj (obj j) = obj j'

namespace SectionsCat
/-- A morphism `s ⟶ t` in `SectionsCat F` is a compatible family `s.obj j ⟶ t.obj j`. -/
@[ext] structure Hom {F : J ⥤ Cat.{w, z}} (s t : SectionsCat F) where
  /-- Component morphism `s.obj j ⟶ t.obj j` in `F.obj j`. -/
  app : ∀ j : J, s.obj j ⟶ t.obj j
  /-- Compatibility with the transition functors `(F.map φ).toFunctor`. -/
  naturality : ∀ {j j' : J} (φ : j ⟶ j'),
    eqToHom (s.map_obj φ).symm ≫ (F.map φ).toFunctor.map (app j) ≫ eqToHom (t.map_obj φ) = app j'

/-- Category structure on `Functor.SectionsCat F`. -/
instance instCategory (F : J ⥤ Cat.{w, z}) : Category.{max u₂ w} (SectionsCat F) where
  Hom := Hom
  id s := ⟨fun j ↦ 𝟙 (s.obj j), fun _ ↦ by simp⟩
  comp η θ := ⟨fun j ↦ η.app j ≫ θ.app j, fun φ ↦ by rw [← η.naturality φ, ← θ.naturality φ]; simp⟩
  id_comp _ := Hom.ext (funext fun _ ↦ Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ ↦ Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ ↦ Category.assoc _ _ _)

@[ext] lemma hom_ext {F : J ⥤ Cat.{w, z}} {s t : SectionsCat F} {η θ : s ⟶ t}
    (h : ∀ j, η.app j = θ.app j) : η = θ := Hom.ext (funext h)

@[simp, grind =] lemma id_app {F : J ⥤ Cat.{w, z}} (s : SectionsCat F) (j : J) :
    (𝟙 s : s ⟶ s).app j = 𝟙 (s.obj j) := rfl

@[simp, grind =] lemma comp_app {F : J ⥤ Cat.{w, z}} {s t u : SectionsCat F}
    (η : s ⟶ t) (θ : t ⟶ u) (j : J) : (η ≫ θ).app j = η.app j ≫ θ.app j := rfl

end SectionsCat

/-- Restriction functor `SectionsCat F ⥤ SectionsCat (α ⋙ F)` along `α : I ⥤ J`. -/
@[expose, simps] def sectionsWhiskerLeftFunctor (α : I ⥤ J) (F : J ⥤ Cat.{w, z}) :
    SectionsCat F ⥤ SectionsCat (α ⋙ F) where
  obj s := ⟨fun i ↦ s.obj (α.obj i), fun φ ↦ s.map_obj (α.map φ)⟩
  map η := ⟨fun i ↦ η.app (α.obj i), fun φ ↦ η.naturality (α.map φ)⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- If `F : J ⥤ Cat.{w, z}` is pointwise posetal, then `SectionsCat F` is posetal. -/
theorem isPosetalCat_sectionsCat (F : J ⥤ Cat.{w, z}) (hF : ∀ j, IsPosetalCat (F.obj j)) :
    IsPosetalCat (SectionsCat F) :=
  ⟨fun _ _ ↦ ⟨fun _ _ ↦ SectionsCat.hom_ext fun j ↦ ((hF j).isThin _ _).allEq _ _⟩,
    fun _ _ ⟨η⟩ ⟨θ⟩ ↦ SectionsCat.ext (funext fun j ↦ (hF j).antisymm ⟨η.app j⟩ ⟨θ.app j⟩)⟩

/-- If `α : I ⥤ J` is lax surjective and `F : J ⥤ Cat.{w, z}` is pointwise posetal, then
restriction `sectionsWhiskerLeftFunctor α F` is fully faithful. -/
@[expose] noncomputable def sectionsWhiskerLeftFunctorFullyFaithful (α : I ⥤ J) (F : J ⥤ Cat.{w, z})
    (hα : IsLaxSurjective α) (hF : ∀ j, IsPosetalCat (F.obj j)) :
    (sectionsWhiskerLeftFunctor α F).FullyFaithful where
  preimage {s t} η :=
    ⟨fun j ↦ eqToHom (s.map_obj (Classical.choice (hα j).choose_spec)).symm ≫
        (F.map (Classical.choice (hα j).choose_spec)).toFunctor.map (η.app (hα j).choose) ≫
        eqToHom (t.map_obj (Classical.choice (hα j).choose_spec)),
      fun {_ j'} _ ↦ ((hF j').isThin _ _).allEq _ _⟩
  map_preimage _ := SectionsCat.hom_ext fun i ↦ ((hF (α.obj i)).isThin _ _).allEq _ _
  preimage_map _ := SectionsCat.hom_ext fun j ↦ ((hF j).isThin _ _).allEq _ _

/-- Strict image characterization for `sectionsWhiskerLeftFunctor α F` when `α` is lax
surjective. -/
theorem exists_sectionsWhiskerLeftFunctor_obj_eq_iff (α : I ⥤ J) (F : J ⥤ Cat.{w, z})
    (hα : IsLaxSurjective α) (t : SectionsCat (α ⋙ F)) :
    (∃ s : SectionsCat F, (sectionsWhiskerLeftFunctor α F).obj s = t) ↔
      ∀ (j : J) (i₁ i₂ : I) (φ₁ : α.obj i₁ ⟶ j) (φ₂ : α.obj i₂ ⟶ j),
        (F.map φ₁).toFunctor.obj (t.obj i₁) = (F.map φ₂).toFunctor.obj (t.obj i₂) := by
  refine ⟨fun ⟨s, hs⟩ j i₁ i₂ φ₁ φ₂ ↦ hs ▸ (s.map_obj φ₁).trans (s.map_obj φ₂).symm, fun hc ↦ ?_⟩
  refine ⟨⟨fun j ↦ (F.map (Classical.choice (hα j).choose_spec)).toFunctor.obj
      (t.obj (hα j).choose), fun {j j'} ψ ↦ by
    have hcomp : (F.map ψ).toFunctor.obj
        ((F.map (Classical.choice (hα j).choose_spec)).toFunctor.obj (t.obj (hα j).choose)) =
        (F.map (Classical.choice (hα j).choose_spec ≫ ψ)).toFunctor.obj (t.obj (hα j).choose) := by
      rw [F.map_comp, Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj]
    exact hcomp.trans (hc j' (hα j).choose (hα j').choose
      (Classical.choice (hα j).choose_spec ≫ ψ) (Classical.choice (hα j').choose_spec))⟩,
    SectionsCat.ext (funext fun i ↦ by
      have hid := hc (α.obj i) (hα (α.obj i)).choose i
        (Classical.choice (hα (α.obj i)).choose_spec) (𝟙 (α.obj i))
      rwa [F.map_id, Cat.Hom.id_toFunctor, CategoryTheory.Functor.id_obj] at hid)⟩

/-- Essential image characterization for `sectionsWhiskerLeftFunctor α F` when `α : I ⥤ J` is lax
surjective and `F : J ⥤ Cat.{w, z}` is pointwise posetal. -/
theorem mem_essImage_sectionsWhiskerLeftFunctor_iff (α : I ⥤ J) (F : J ⥤ Cat.{w, z})
    (hα : IsLaxSurjective α) (hF : ∀ j, IsPosetalCat (F.obj j)) (t : SectionsCat (α ⋙ F)) :
    (sectionsWhiskerLeftFunctor α F).essImage t ↔
      ∀ (j : J) (i₁ i₂ : I) (φ₁ : α.obj i₁ ⟶ j) (φ₂ : α.obj i₂ ⟶ j),
        (F.map φ₁).toFunctor.obj (t.obj i₁) = (F.map φ₂).toFunctor.obj (t.obj i₂) := by
  rw [mem_essImage_iff_exists_obj_eq _ (isPosetalCat_sectionsCat (α ⋙ F) fun i ↦ hF (α.obj i)),
    exists_sectionsWhiskerLeftFunctor_obj_eq_iff α F hα]

end Functor
end PosetalLimits

/-! ### Twisted-Arrow Posetal Limit Criterion -/

section DiscreteSectionsEquiv

universe u w z

/-- Equivalence between `SectionsCat G` over `Discrete C` and `∀ c : C, G.obj ⟨c⟩`. -/
@[expose] def Functor.sectionsCatDiscreteEquiv {C : Type u} (G : Discrete C ⥤ Cat.{w, z}) :
    Functor.SectionsCat G ≌ ∀ c : C, G.obj ⟨c⟩ where
  functor := { obj := fun s c ↦ s.obj ⟨c⟩, map := fun η c ↦ η.app ⟨c⟩ }
  inverse :=
    { obj := fun x ↦ ⟨fun c ↦ x c.as, fun {c₁ c₂} φ ↦ by
        obtain rfl : c₁ = c₂ := Discrete.ext (Discrete.eq_of_hom φ)
        rw [Subsingleton.elim φ (𝟙 c₁), G.map_id, Cat.Hom.id_toFunctor,
          CategoryTheory.Functor.id_obj]⟩
      map := fun f ↦ ⟨fun c ↦ f c.as, fun {c₁ c₂} φ ↦ by
        obtain rfl : c₁ = c₂ := Discrete.ext (Discrete.eq_of_hom φ)
        have hid : (G.map (𝟙 c₁)).toFunctor = 𝟭 _ := by rw [G.map_id, Cat.Hom.id_toFunctor]
        rw [Subsingleton.elim φ (𝟙 c₁)]; simp [CategoryTheory.Functor.congr_hom hid (f c₁.as)]⟩ }
  unitIso := NatIso.ofComponents (fun s ↦ Iso.refl s) fun _ ↦ by ext ⟨c⟩; simp
  counitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) fun _ ↦ by ext c; simp
  functor_unitIso_comp _ := by ext c; simp

@[simp, grind =] lemma Functor.sectionsCatDiscreteEquiv_functor_obj {C : Type u}
    (G : Discrete C ⥤ Cat.{w, z}) (s : Functor.SectionsCat G) (c : C) :
    (Functor.sectionsCatDiscreteEquiv G).functor.obj s c = s.obj ⟨c⟩ := rfl

@[simp, grind =] lemma Functor.sectionsCatDiscreteEquiv_inverse_obj_obj {C : Type u}
    (G : Discrete C ⥤ Cat.{w, z}) (x : ∀ c : C, G.obj ⟨c⟩) (c : Discrete C) :
    ((Functor.sectionsCatDiscreteEquiv G).inverse.obj x).obj c = x c.as := rfl

end DiscreteSectionsEquiv

section TwistedArrowPosetalLimit

universe v u w z
variable {C : Type u} [Category.{v} C]

/-- Evaluation of sections of `F : CategoryTheory.TwistedArrow C ⥤ Cat.{w, z}` on identity
arrows. -/
@[expose, simps] def twistedArrowEvalFunctor
    (F : CategoryTheory.TwistedArrow C ⥤ Cat.{w, z}) :
    Functor.SectionsCat F ⥤ ∀ c : C, F.obj (TwistedArrow.idObj c) where
  obj s c := s.obj (TwistedArrow.idObj c)
  map η c := η.app (TwistedArrow.idObj c)

/-- Factoring `twistedArrowEvalFunctor F` through `sectionsWhiskerLeftFunctor` on the diagonal. -/
lemma twistedArrowEvalFunctor_eq_comp (F : CategoryTheory.TwistedArrow C ⥤ Cat.{w, z}) :
    twistedArrowEvalFunctor F =
      Functor.sectionsWhiskerLeftFunctor (TwistedArrow.diagFunctor C) F ⋙
        (Functor.sectionsCatDiscreteEquiv (TwistedArrow.diagFunctor C ⋙ F)).functor := rfl

/-- For pointwise posetal `F : CategoryTheory.TwistedArrow C ⥤ Cat.{w, z}`,
`twistedArrowEvalFunctor F` is fully faithful. -/
@[expose] noncomputable def twistedArrowEvalFunctorFullyFaithful
    (F : CategoryTheory.TwistedArrow C ⥤ Cat.{w, z}) (hF : ∀ a, IsPosetalCat (F.obj a)) :
    (twistedArrowEvalFunctor F).FullyFaithful :=
  (Functor.sectionsWhiskerLeftFunctorFullyFaithful (TwistedArrow.diagFunctor C) F
    (TwistedArrow.isLaxSurjective_diagFunctor C) hF).comp
    (Functor.sectionsCatDiscreteEquiv (TwistedArrow.diagFunctor C ⋙ F)).fullyFaithfulFunctor

/-- Strict image characterization for `twistedArrowEvalFunctor F`. -/
theorem exists_twistedArrowEvalFunctor_obj_eq_iff
    (F : CategoryTheory.TwistedArrow C ⥤ Cat.{w, z})
    (x : ∀ c : C, F.obj (TwistedArrow.idObj c)) :
    (∃ s : Functor.SectionsCat F, (twistedArrowEvalFunctor F).obj s = x) ↔
      ∀ {c d : C} (f : c ⟶ d),
        (F.map (TwistedArrow.fromIdLeft ⟨c, d, f⟩)).toFunctor.obj (x c) =
          (F.map (TwistedArrow.fromIdRight ⟨c, d, f⟩)).toFunctor.obj (x d) := by
  let e := Functor.sectionsCatDiscreteEquiv (TwistedArrow.diagFunctor C ⋙ F)
  have hiff : (∃ s : Functor.SectionsCat F, (twistedArrowEvalFunctor F).obj s = x) ↔
      ∃ s : Functor.SectionsCat F,
        (Functor.sectionsWhiskerLeftFunctor (TwistedArrow.diagFunctor C) F).obj s =
          e.inverse.obj x :=
    ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs ▸ Functor.SectionsCat.ext (funext fun ⟨_⟩ ↦ rfl)⟩,
      fun ⟨s, hs⟩ ↦ ⟨s, congrArg e.functor.obj hs⟩⟩
  rw [hiff, Functor.exists_sectionsWhiskerLeftFunctor_obj_eq_iff
    (TwistedArrow.diagFunctor C) F (TwistedArrow.isLaxSurjective_diagFunctor C) (e.inverse.obj x)]
  refine ⟨fun h {c d} f ↦ h ⟨c, d, f⟩ ⟨c⟩ ⟨d⟩ (TwistedArrow.fromIdLeft ⟨c, d, f⟩)
    (TwistedArrow.fromIdRight ⟨c, d, f⟩), fun h a ⟨d₁⟩ ⟨d₂⟩ φ₁ φ₂ ↦ ?_⟩
  have hstep : ∀ (d : C) (φ : TwistedArrow.idObj d ⟶ a),
      (F.map φ).toFunctor.obj (x d) =
        (F.map (TwistedArrow.fromIdRight a)).toFunctor.obj (x a.right) := fun d φ ↦ by
    let u : a.left ⟶ d := φ.left; let v : d ⟶ a.right := φ.right
    have hw : u ≫ v = a.hom := by have h' : u ≫ 𝟙 d ≫ v = a.hom := φ.w; rwa [Category.id_comp] at h'
    let b : CategoryTheory.TwistedArrow C := ⟨d, a.right, v⟩
    let ψ : b ⟶ a := CategoryTheory.TwistedArrow.homMk (g := b) (f := a) u (𝟙 a.right)
      (by change u ≫ v ≫ 𝟙 a.right = a.hom; rw [Category.comp_id, hw])
    have h1 : TwistedArrow.fromIdLeft b ≫ ψ = φ :=
      CategoryTheory.TwistedArrow.hom_ext (Category.comp_id _) (Category.comp_id _)
    have h2 : TwistedArrow.fromIdRight b ≫ ψ = TwistedArrow.fromIdRight a :=
      CategoryTheory.TwistedArrow.hom_ext hw (Category.comp_id _)
    rw [← h1, ← h2, F.map_comp, F.map_comp, Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor,
      CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_obj, h v]
  exact (hstep d₁ φ₁).trans (hstep d₂ φ₂).symm

/-- Essential image characterization for `twistedArrowEvalFunctor F` when `F` is pointwise
posetal. -/
theorem mem_essImage_twistedArrowEvalFunctor_iff
    (F : CategoryTheory.TwistedArrow C ⥤ Cat.{w, z})
    (hF : ∀ a, IsPosetalCat (F.obj a)) (x : ∀ c : C, F.obj (TwistedArrow.idObj c)) :
    (twistedArrowEvalFunctor F).essImage x ↔
      ∀ {c d : C} (f : c ⟶ d),
        (F.map (TwistedArrow.fromIdLeft ⟨c, d, f⟩)).toFunctor.obj (x c) =
          (F.map (TwistedArrow.fromIdRight ⟨c, d, f⟩)).toFunctor.obj (x d) := by
  rw [mem_essImage_iff_exists_obj_eq _ (IsPosetalCat.pi fun c ↦ hF (TwistedArrow.idObj c)),
    exists_twistedArrowEvalFunctor_obj_eq_iff F]

end TwistedArrowPosetalLimit

/-! ### Lifting Along Functors with Posetal Fibers -/

section FunctorFiberLifting

universe v₁ v₂ v₃ u₁ u₂ u₃ w z

private lemma whisker_id_eq {B C : Type*} [Category* B] [Category* C]
    {L : B ⥤ B} {R : C ⥤ C} {H₁ H₂ : B ⥤ C} (hL : L = 𝟭 B) (hR : R = 𝟭 C) (η : H₁ ⟶ H₂) :
    CategoryTheory.Functor.whiskerLeft L (CategoryTheory.Functor.whiskerRight η R) =
      eqToHom (by rw [hL, hR, CategoryTheory.Functor.id_comp, CategoryTheory.Functor.comp_id]) ≫
        η ≫
        eqToHom (by rw [hL, hR, CategoryTheory.Functor.id_comp,
          CategoryTheory.Functor.comp_id]) := by
  subst hL; subst hR; ext; simp

private lemma whisker_comp_eq {A B C D A₀ D₀ : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* A₀] [Category* D₀]
    {L : A₀ ⥤ B} {L₁ : A₀ ⥤ A} {L₂ : A ⥤ B} {R : C ⥤ D₀} {R₁ : C ⥤ D} {R₂ : D ⥤ D₀}
    {H₁ H₂ : B ⥤ C} (hL : L = L₁ ⋙ L₂) (hR : R = R₁ ⋙ R₂) (η : H₁ ⟶ H₂) :
    CategoryTheory.Functor.whiskerLeft L (CategoryTheory.Functor.whiskerRight η R) =
      eqToHom (by rw [hL, hR]; rfl) ≫ CategoryTheory.Functor.whiskerLeft L₁
        (CategoryTheory.Functor.whiskerRight
          (CategoryTheory.Functor.whiskerLeft L₂
            (CategoryTheory.Functor.whiskerRight η R₁)) R₂) ≫
        eqToHom (by rw [hL, hR]; rfl) := by
  subst hL; subst hR; ext; simp

private lemma whiskerRight_whiskerRight_eq {B C D E E' : Type*}
    [Category* B] [Category* C] [Category* D] [Category* E] [Category* E']
    {H₁ H₂ : B ⥤ C} (η : H₁ ⟶ H₂) (R : C ⥤ D) (G : D ⥤ E) (G' : C ⥤ E') (Y : E' ⥤ E)
    (hcomm : R ⋙ G = G' ⋙ Y) {h₁ : H₁ ⋙ G' = H₂ ⋙ G'}
    (hover : CategoryTheory.Functor.whiskerRight η G' = eqToHom h₁) :
    CategoryTheory.Functor.whiskerRight (CategoryTheory.Functor.whiskerRight η R) G =
      eqToHom (by rw [CategoryTheory.Functor.assoc, hcomm, ← CategoryTheory.Functor.assoc, h₁,
        CategoryTheory.Functor.assoc, ← hcomm, ← CategoryTheory.Functor.assoc]) := by
  ext x
  have h1 := CategoryTheory.Functor.congr_hom hcomm (η.app x)
  have h2 := NatTrans.congr_app hover x
  simp only [CategoryTheory.Functor.whiskerRight_app, CategoryTheory.Functor.comp_map] at h1 h2 ⊢
  rw [h1, h2]; simp [eqToHom_map]

private lemma natTransFiber_naturality_of_faithful {A B A' B' Y Y' : Type*}
    [Category* A] [Category* B] [Category* A'] [Category* B'] [Category* Y] [Category* Y']
    (Xmap : A ⥤ A') (Zmap : B ⥤ B') (Gs : B ⥤ Y) (Gs' : B' ⥤ Y') (Ymap : Y ⥤ Y')
    [Gs'.Faithful] (hG : Zmap ⋙ Gs' = Gs ⋙ Ymap)
    {H₁ H₂ : A ⥤ B} {H₁' H₂' : A' ⥤ B'} (η : H₁ ⟶ H₂) (η' : H₁' ⟶ H₂')
    {h1 : H₁ ⋙ Zmap = Xmap ⋙ H₁'} {h2 : Xmap ⋙ H₂' = H₂ ⋙ Zmap}
    {hG1 : H₁ ⋙ Gs = H₂ ⋙ Gs} {hG2 : H₁' ⋙ Gs' = H₂' ⋙ Gs'}
    (hη : CategoryTheory.Functor.whiskerRight η Gs = eqToHom hG1)
    (hη' : CategoryTheory.Functor.whiskerRight η' Gs' = eqToHom hG2) :
    CategoryTheory.Functor.whiskerRight η Zmap =
      eqToHom h1 ≫ CategoryTheory.Functor.whiskerLeft Xmap η' ≫ eqToHom h2 := by
  ext x; apply Gs'.map_injective
  have hLx := NatTrans.congr_app (whiskerRight_whiskerRight_eq η Zmap Gs' Gs Ymap hG hη) x
  have hR := NatTrans.congr_app hη' (Xmap.obj x)
  simp only [CategoryTheory.Functor.whiskerRight_app, CategoryTheory.Functor.whiskerLeft_app,
    NatTrans.comp_app, CategoryTheory.Functor.map_comp, eqToHom_app, eqToHom_map] at hLx hR ⊢
  rw [hLx, hR]; simp

/-- The strict fiber category of functor lifts of `F : X ⥤ D` along `G : C ⥤ D`. -/
@[ext] structure FunctorFiber {X : Type u₁} [Category.{v₁} X] {C : Type u₂} [Category.{v₂} C]
    {D : Type u₃} [Category.{v₃} D] (G : C ⥤ D) (F : X ⥤ D) where
  /-- The lifted functor `X ⥤ C`. -/
  lift : X ⥤ C
  /-- Strict commutativity witness `lift ⋙ G = F`. -/
  fac : lift ⋙ G = F

namespace FunctorFiber
variable {X : Type u₁} [Category.{v₁} X] {C : Type u₂} [Category.{v₂} C]
  {D : Type u₃} [Category.{v₃} D]

/-- A morphism `H₁ ⟶ H₂` in `FunctorFiber G F` is a natural transformation over `𝟙 F`. -/
@[ext] structure Hom {G : C ⥤ D} {F : X ⥤ D} (H₁ H₂ : FunctorFiber G F) where
  /-- Underlying natural transformation between the lifted functors. -/
  hom : H₁.lift ⟶ H₂.lift
  /-- Compatibility over `F`: whiskering `hom` with `G` equals `eqToHom`. -/
  over : CategoryTheory.Functor.whiskerRight hom G = eqToHom (H₁.fac.trans H₂.fac.symm)

/-- Category structure on `FunctorFiber G F`. -/
instance instCategory (G : C ⥤ D) (F : X ⥤ D) : Category.{max u₁ v₂} (FunctorFiber G F) where
  Hom := Hom
  id H := { hom := 𝟙 H.lift, over := by simp }
  comp η θ :=
    ⟨η.hom ≫ θ.hom,
      by rw [CategoryTheory.Functor.whiskerRight_comp, η.over, θ.over, eqToHom_trans]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[ext] lemma hom_ext {G : C ⥤ D} {F : X ⥤ D} {H₁ H₂ : FunctorFiber G F} {η θ : H₁ ⟶ H₂}
    (h : η.hom = θ.hom) : η = θ := Hom.ext h

@[simp, grind =] lemma id_hom {G : C ⥤ D} {F : X ⥤ D} (H : FunctorFiber G F) :
    (𝟙 H : H ⟶ H).hom = 𝟙 H.lift := rfl

@[simp, grind =] lemma comp_hom {G : C ⥤ D} {F : X ⥤ D} {H₁ H₂ H₃ : FunctorFiber G F}
    (η : H₁ ⟶ H₂) (θ : H₂ ⟶ H₃) : (η ≫ θ).hom = η.hom ≫ θ.hom := rfl

@[simp, grind =] lemma eqToHom_hom {G : C ⥤ D} {F : X ⥤ D} {H₁ H₂ : FunctorFiber G F}
    (h : H₁ = H₂) : (eqToHom h).hom = eqToHom (congrArg FunctorFiber.lift h) := by subst h; rfl

end FunctorFiber

/-- A functor `G : C ⥤ D` *has posetal fibers* if `G` is faithful and any two mutually comparable
objects in the same fiber of `G` are equal. -/
@[expose] def Functor.HasPosetalFibers {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (G : C ⥤ D) : Prop :=
  G.Faithful ∧ ∀ x y : C, G.obj x = G.obj y → Nonempty (x ⟶ y) → Nonempty (y ⟶ x) → x = y

/-- Unfolding of `Functor.HasPosetalFibers`. -/
@[grind =] lemma Functor.hasPosetalFibers_iff {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (G : C ⥤ D) :
    Functor.HasPosetalFibers G ↔
      G.Faithful ∧ ∀ x y : C, G.obj x = G.obj y → Nonempty (x ⟶ y) → Nonempty (y ⟶ x) → x = y :=
  Iff.rfl

/-- A functor with posetal fibers is faithful. -/
lemma Functor.HasPosetalFibers.faithful {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {G : C ⥤ D} (hG : Functor.HasPosetalFibers G) :
    G.Faithful := hG.1

/-- In a functor with posetal fibers, mutually comparable objects in the same fiber are equal. -/
lemma Functor.HasPosetalFibers.antisymm {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {G : C ⥤ D} (hG : Functor.HasPosetalFibers G)
    {x y : C} (hobj : G.obj x = G.obj y) (hxy : Nonempty (x ⟶ y)) (hyx : Nonempty (y ⟶ x)) :
    x = y := hG.2 x y hobj hxy hyx

/-- If `G : C ⥤ D` has posetal fibers, then `FunctorFiber G F` is posetal. -/
theorem isPosetalCat_functorFiber {X : Type u₁} [Category.{v₁} X]
    {C : Type u₂} [Category.{v₂} C] {D : Type u₃} [Category.{v₃} D]
    (G : C ⥤ D) (F : X ⥤ D) (hG : Functor.HasPosetalFibers G) :
    IsPosetalCat (FunctorFiber G F) := by
  have : G.Faithful := hG.faithful
  refine ⟨fun _ _ ↦ ⟨fun η θ ↦ FunctorFiber.hom_ext (NatTrans.ext (funext fun x ↦
    G.map_injective ((NatTrans.congr_app η.over x).trans (NatTrans.congr_app θ.over x).symm)))⟩,
    fun H₁ H₂ ⟨η⟩ ⟨θ⟩ ↦ FunctorFiber.ext (CategoryTheory.Functor.ext (fun x ↦ hG.antisymm
      ((congrArg (fun K ↦ K.obj x) H₁.fac).trans (congrArg (fun K ↦ K.obj x) H₂.fac).symm)
      ⟨η.hom.app x⟩ ⟨θ.hom.app x⟩) fun _ _ f ↦ G.map_injective (by
        simpa [CategoryTheory.Functor.comp_map, eqToHom_map] using
          CategoryTheory.Functor.congr_hom (H₁.fac.trans H₂.fac.symm) f))⟩

section TwistedArrowFiber
variable {S : Type u₁} [Category.{v₁} S] {X Y Z : S ⥤ Cat.{w, z}}

private lemma map_id_toFunctor (D : S ⥤ Cat.{w, z}) (s : S) :
    (D.map (𝟙 s)).toFunctor = 𝟭 (D.obj s) := by rw [D.map_id, Cat.Hom.id_toFunctor]

private lemma map_comp_toFunctor (D : S ⥤ Cat.{w, z}) {a b c : S} (f : a ⟶ b) (g : b ⟶ c) :
    (D.map (f ≫ g)).toFunctor = (D.map f).toFunctor ⋙ (D.map g).toFunctor := by
  rw [D.map_comp, Cat.Hom.comp_toFunctor]

private lemma idObj_base_eq (F : X ⟶ Y) (s : S) :
    (X.map (TwistedArrow.idObj s).hom ≫ F.app (TwistedArrow.idObj s).right).toFunctor =
      (F.app s).toFunctor := by
  change (X.map (𝟙 s) ≫ F.app s).toFunctor = (F.app s).toFunctor; rw [X.map_id, Category.id_comp]

/-- The twisted-arrow fiber diagram `CategoryTheory.TwistedArrow S ⥤ Cat` assigning to
`f : s ⟶ s'` the strict fiber category of lifts of `X(f) ≫ F(s')` along `G(s')`. -/
@[expose] def twistedArrowFiberDiagram (F : X ⟶ Y) (G : Z ⟶ Y) :
    CategoryTheory.TwistedArrow S ⥤ Cat.{max w z, max w z} where
  obj a := Cat.of (FunctorFiber (G.app a.right).toFunctor (X.map a.hom ≫ F.app a.right).toFunctor)
  map {b a} φ := CategoryTheory.Functor.toCatHom
    { obj := fun H ↦
        ⟨(X.map φ.left).toFunctor ⋙ H.lift ⋙ (Z.map φ.right).toFunctor, by
          have hG := congrArg Cat.Hom.toFunctor (G.naturality φ.right)
          have hF := (congrArg Cat.Hom.toFunctor (F.naturality φ.right)).symm
          calc ((X.map φ.left).toFunctor ⋙ H.lift ⋙ (Z.map φ.right).toFunctor) ⋙
                (G.app a.right).toFunctor
            _ = (X.map φ.left).toFunctor ⋙ (H.lift ⋙ (G.app b.right).toFunctor) ⋙
                (Y.map φ.right).toFunctor := by
                rw [CategoryTheory.Functor.assoc, CategoryTheory.Functor.assoc,
                  ← Cat.Hom.comp_toFunctor, hG]
                rfl
            _ = (X.map φ.left ≫ X.map b.hom ≫ X.map φ.right ≫ F.app a.right).toFunctor := by
                rw [H.fac]
                simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.assoc] at hF ⊢
                rw [hF]
            _ = (X.map a.hom ≫ F.app a.right).toFunctor := by
                simp only [← X.map_comp, ← Category.assoc, φ.w]⟩
      map := fun η ↦
        ⟨CategoryTheory.Functor.whiskerLeft (X.map φ.left).toFunctor
            (CategoryTheory.Functor.whiskerRight η.hom (Z.map φ.right).toFunctor), by
          ext x
          have h := NatTrans.congr_app (whiskerRight_whiskerRight_eq η.hom
            (Z.map φ.right).toFunctor (G.app a.right).toFunctor (G.app b.right).toFunctor
            (Y.map φ.right).toFunctor (congrArg Cat.Hom.toFunctor (G.naturality φ.right)) η.over)
            ((X.map φ.left).toFunctor.obj x)
          simpa [eqToHom_app] using h⟩
      map_id _ := by apply FunctorFiber.hom_ext; simp
      map_comp _ _ := by apply FunctorFiber.hom_ext; simp }
  map_id a := by
    apply Cat.Hom.ext; have hX := map_id_toFunctor X a.left; have hZ := map_id_toFunctor Z a.right
    exact CategoryTheory.Functor.ext (fun H ↦ FunctorFiber.ext (by
      change (X.map (𝟙 a.left)).toFunctor ⋙ H.lift ⋙ (Z.map (𝟙 a.right)).toFunctor = H.lift
      rw [hX, hZ, CategoryTheory.Functor.id_comp, CategoryTheory.Functor.comp_id])) fun _ _ η ↦
      FunctorFiber.hom_ext (by simpa using whisker_id_eq hX hZ η.hom)
  map_comp {c b a} φ ψ := by
    apply Cat.Hom.ext
    have hX := map_comp_toFunctor X ψ.left φ.left; have hZ := map_comp_toFunctor Z φ.right ψ.right
    exact CategoryTheory.Functor.ext (fun H ↦ FunctorFiber.ext (by
      change (X.map (ψ.left ≫ φ.left)).toFunctor ⋙ H.lift ⋙
          (Z.map (φ.right ≫ ψ.right)).toFunctor =
        (X.map ψ.left).toFunctor ⋙ ((X.map φ.left).toFunctor ⋙ H.lift ⋙
          (Z.map φ.right).toFunctor) ⋙ (Z.map ψ.right).toFunctor
      simp only [hX, hZ, CategoryTheory.Functor.assoc])) fun _ _ η ↦
      FunctorFiber.hom_ext (by simpa using whisker_comp_eq hX hZ η.hom)

@[simp, grind =] lemma twistedArrowFiberDiagram_obj (F : X ⟶ Y) (G : Z ⟶ Y)
    (a : CategoryTheory.TwistedArrow S) :
    (twistedArrowFiberDiagram F G).obj a =
      Cat.of (FunctorFiber (G.app a.right).toFunctor (X.map a.hom ≫ F.app a.right).toFunctor) := rfl

@[simp, grind =] lemma twistedArrowFiberDiagram_map_obj_lift (F : X ⟶ Y) (G : Z ⟶ Y)
    {b a : CategoryTheory.TwistedArrow S} (φ : b ⟶ a)
    (H : (twistedArrowFiberDiagram F G).obj b) :
    (((twistedArrowFiberDiagram F G).map φ).toFunctor.obj H).lift =
      (X.map φ.left).toFunctor ⋙ H.lift ⋙ (Z.map φ.right).toFunctor := rfl

@[simp, grind =] lemma twistedArrowFiberDiagram_map_map_hom (F : X ⟶ Y) (G : Z ⟶ Y)
    {b a : CategoryTheory.TwistedArrow S} (φ : b ⟶ a)
    {H₁ H₂ : (twistedArrowFiberDiagram F G).obj b} (η : H₁ ⟶ H₂) :
    (((twistedArrowFiberDiagram F G).map φ).toFunctor.map η).hom =
      CategoryTheory.Functor.whiskerLeft (X.map φ.left).toFunctor
        (CategoryTheory.Functor.whiskerRight η.hom (Z.map φ.right).toFunctor) := rfl

/-- If every component `G.app s` has posetal fibers, `twistedArrowFiberDiagram F G` is pointwise
posetal. -/
theorem isPosetalCat_twistedArrowFiberDiagram_obj (F : X ⟶ Y) (G : Z ⟶ Y)
    (hG : ∀ s : S, Functor.HasPosetalFibers (G.app s).toFunctor)
    (a : CategoryTheory.TwistedArrow S) :
    IsPosetalCat ((twistedArrowFiberDiagram F G).obj a) :=
  isPosetalCat_functorFiber (G.app a.right).toFunctor (X.map a.hom ≫ F.app a.right).toFunctor
    (hG a.right)

/-- The strict fiber category of natural lifts `L : X ⟶ Z` satisfying `L ≫ G = F`. -/
@[ext] structure NatTransFiber (F : X ⟶ Y) (G : Z ⟶ Y) where
  /-- The lifted natural transformation `X ⟶ Z`. -/
  lift : X ⟶ Z
  /-- Strict commutativity witness `lift ≫ G = F`. -/
  fac : lift ≫ G = F

namespace NatTransFiber

/-- A morphism `K₁ ⟶ K₂` in `NatTransFiber F G` is a modification living over `𝟙 F`. -/
@[ext] structure Hom {F : X ⟶ Y} {G : Z ⟶ Y} (K₁ K₂ : NatTransFiber F G) where
  /-- Component natural transformation at each `s : S`. -/
  app : ∀ s : S, (K₁.lift.app s).toFunctor ⟶ (K₂.lift.app s).toFunctor
  /-- Modification naturality along every morphism `f : s ⟶ s'` in `S`. -/
  naturality : ∀ {s s' : S} (f : s ⟶ s'),
    CategoryTheory.Functor.whiskerRight (app s) (Z.map f).toFunctor =
      eqToHom (congrArg Cat.Hom.toFunctor (K₁.lift.naturality f).symm) ≫
        CategoryTheory.Functor.whiskerLeft (X.map f).toFunctor (app s') ≫
        eqToHom (congrArg Cat.Hom.toFunctor (K₂.lift.naturality f))
  /-- Compatibility over `F` at every object `s : S`. -/
  over : ∀ s : S,
    CategoryTheory.Functor.whiskerRight (app s) (G.app s).toFunctor =
      eqToHom (congrArg Cat.Hom.toFunctor (NatTrans.congr_app (K₁.fac.trans K₂.fac.symm) s))

/-- Category structure on `NatTransFiber F G`. -/
instance instCategory (F : X ⟶ Y) (G : Z ⟶ Y) : Category.{max u₁ w z} (NatTransFiber F G) where
  Hom := Hom
  id K := ⟨fun s ↦ 𝟙 (K.lift.app s).toFunctor, fun _ ↦ by simp, fun _ ↦ by simp⟩
  comp η θ :=
    ⟨fun s ↦ η.app s ≫ θ.app s,
      fun f ↦ by
        rw [CategoryTheory.Functor.whiskerRight_comp, η.naturality f, θ.naturality f,
          CategoryTheory.Functor.whiskerLeft_comp]
        simp,
      fun s ↦ by rw [CategoryTheory.Functor.whiskerRight_comp, η.over s, θ.over s, eqToHom_trans]⟩
  id_comp _ := Hom.ext (funext fun _ ↦ Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ ↦ Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ ↦ Category.assoc _ _ _)

@[ext] lemma hom_ext {F : X ⟶ Y} {G : Z ⟶ Y} {K₁ K₂ : NatTransFiber F G} {η θ : K₁ ⟶ K₂}
    (h : ∀ s, η.app s = θ.app s) : η = θ := Hom.ext (funext h)

@[simp, grind =] lemma id_app {F : X ⟶ Y} {G : Z ⟶ Y} (K : NatTransFiber F G) (s : S) :
    (𝟙 K : K ⟶ K).app s = 𝟙 (K.lift.app s).toFunctor := rfl

@[simp, grind =] lemma comp_app {F : X ⟶ Y} {G : Z ⟶ Y} {K₁ K₂ K₃ : NatTransFiber F G}
    (η : K₁ ⟶ K₂) (θ : K₂ ⟶ K₃) (s : S) : (η ≫ θ).app s = η.app s ≫ θ.app s := rfl

end NatTransFiber

/-- Pointwise evaluation functor sending a natural lift `K : X ⟶ Z` over `F` to its component
functor lifts `s ↦ K_s`. -/
@[expose, simps] def natTransFiberEvalFunctor (F : X ⟶ Y) (G : Z ⟶ Y) :
    NatTransFiber F G ⥤ ∀ s : S, FunctorFiber (G.app s).toFunctor (F.app s).toFunctor where
  obj K s := ⟨(K.lift.app s).toFunctor, congrArg Cat.Hom.toFunctor (NatTrans.congr_app K.fac s)⟩
  map η s := ⟨η.app s, η.over s⟩

/-- If every component `G.app s` has posetal fibers, then `NatTransFiber F G` is posetal. -/
theorem isPosetalCat_natTransFiber (F : X ⟶ Y) (G : Z ⟶ Y)
    (hG : ∀ s : S, Functor.HasPosetalFibers (G.app s).toFunctor) :
    IsPosetalCat (NatTransFiber F G) :=
  ⟨fun _ _ ↦ ⟨fun η θ ↦ NatTransFiber.hom_ext fun s ↦ congrArg FunctorFiber.Hom.hom
      (((isPosetalCat_functorFiber _ _ (hG s)).isThin _ _).allEq
        ((natTransFiberEvalFunctor F G).map η s) ((natTransFiberEvalFunctor F G).map θ s))⟩,
    fun _ _ ⟨η⟩ ⟨θ⟩ ↦ NatTransFiber.ext (NatTrans.ext (funext fun s ↦ Cat.Hom.ext (congrArg
      FunctorFiber.lift ((isPosetalCat_functorFiber _ _ (hG s)).antisymm
        ⟨(natTransFiberEvalFunctor F G).map η s⟩ ⟨(natTransFiberEvalFunctor F G).map θ s⟩))))⟩

/-- If `G : Z ⟶ Y` has pointwise posetal fibers, then `natTransFiberEvalFunctor F G` is fully
faithful. -/
@[expose] def natTransFiberEvalFunctorFullyFaithful (F : X ⟶ Y) (G : Z ⟶ Y)
    (hG : ∀ s : S, Functor.HasPosetalFibers (G.app s).toFunctor) :
    (natTransFiberEvalFunctor F G).FullyFaithful where
  preimage η :=
    ⟨fun s ↦ (η s).hom, fun {s s'} f ↦ by
      have : (G.app s').toFunctor.Faithful := (hG s').faithful
      exact natTransFiber_naturality_of_faithful (X.map f).toFunctor (Z.map f).toFunctor
        (G.app s).toFunctor (G.app s').toFunctor (Y.map f).toFunctor
        (congrArg Cat.Hom.toFunctor (G.naturality f)) (η s).hom (η s').hom (η s).over (η s').over,
      fun s ↦ (η s).over⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The twisted-arrow formula for natural lifts under pointwise posetal fibers:
`NatTransFiber F G` is equivalent to `Functor.SectionsCat (twistedArrowFiberDiagram F G)`. -/
@[expose] def natTransFiberEquivSectionsCat (F : X ⟶ Y) (G : Z ⟶ Y)
    (hG : ∀ s : S, Functor.HasPosetalFibers (G.app s).toFunctor) :
    NatTransFiber F G ≌ Functor.SectionsCat (twistedArrowFiberDiagram F G) :=
  have hposSec := Functor.isPosetalCat_sectionsCat _
    (isPosetalCat_twistedArrowFiberDiagram_obj F G hG)
  have hposNT := isPosetalCat_natTransFiber F G hG
  { functor :=
      { obj := fun K ↦
          ⟨fun a ↦ ⟨(K.lift.app a.left ≫ Z.map a.hom).toFunctor, congrArg Cat.Hom.toFunctor (by
              have hfac : K.lift.app a.left ≫ G.app a.left = F.app a.left :=
                NatTrans.congr_app K.fac a.left
              change (K.lift.app a.left ≫ Z.map a.hom) ≫ G.app a.right =
                X.map a.hom ≫ F.app a.right
              rw [Category.assoc, G.naturality a.hom, ← Category.assoc, hfac, F.naturality a.hom])⟩,
            fun {b a} φ ↦ FunctorFiber.ext (congrArg Cat.Hom.toFunctor (by
              change X.map φ.left ≫ K.lift.app b.left ≫ Z.map b.hom ≫ Z.map φ.right =
                K.lift.app a.left ≫ Z.map a.hom
              rw [← Category.assoc, K.lift.naturality φ.left, Category.assoc,
                ← Z.map_comp, ← Z.map_comp, φ.w]))⟩
        map := fun η ↦
          ⟨fun a ↦ ⟨CategoryTheory.Functor.whiskerRight (η.app a.left) (Z.map a.hom).toFunctor, by
              exact whiskerRight_whiskerRight_eq (η.app a.left) (Z.map a.hom).toFunctor
                (G.app a.right).toFunctor (G.app a.left).toFunctor (Y.map a.hom).toFunctor
                (congrArg Cat.Hom.toFunctor (G.naturality a.hom)) (η.over a.left)⟩,
            fun {_ a} _ ↦
              ((isPosetalCat_twistedArrowFiberDiagram_obj F G hG a).isThin _ _).allEq _ _⟩
        map_id _ := (hposSec.isThin _ _).allEq _ _
        map_comp _ _ := (hposSec.isThin _ _).allEq _ _ }
    inverse :=
      { obj := fun σ ↦
          ⟨{ app := fun s ↦ (σ.obj (TwistedArrow.idObj s)).lift.toCatHom
             naturality := fun {s s'} f ↦ Cat.Hom.ext (by
               let Ls : X.obj s ⥤ Z.obj s := (σ.obj (TwistedArrow.idObj s)).lift
               let Ls' : X.obj s' ⥤ Z.obj s' := (σ.obj (TwistedArrow.idObj s')).lift
               have hL : (X.map (𝟙 s)).toFunctor ⋙ Ls ⋙ (Z.map f).toFunctor =
                   (σ.obj ⟨s, s', f⟩).lift :=
                 congrArg FunctorFiber.lift (σ.map_obj (TwistedArrow.fromIdLeft ⟨s, s', f⟩))
               have hR : (X.map f).toFunctor ⋙ Ls' ⋙ (Z.map (𝟙 s')).toFunctor =
                   (σ.obj ⟨s, s', f⟩).lift :=
                 congrArg FunctorFiber.lift (σ.map_obj (TwistedArrow.fromIdRight ⟨s, s', f⟩))
               rw [map_id_toFunctor, CategoryTheory.Functor.id_comp] at hL
               rw [map_id_toFunctor, CategoryTheory.Functor.comp_id] at hR
               exact hR.trans hL.symm) },
            by ext s; exact (σ.obj (TwistedArrow.idObj s)).fac.trans (idObj_base_eq F s)⟩
        map := fun θ ↦
          ⟨fun s ↦ (θ.app (TwistedArrow.idObj s)).hom, fun {s s'} f ↦ by
            have : (G.app s').toFunctor.Faithful := (hG s').faithful
            exact natTransFiber_naturality_of_faithful (X.map f).toFunctor (Z.map f).toFunctor
              (G.app s).toFunctor (G.app s').toFunctor (Y.map f).toFunctor
              (congrArg Cat.Hom.toFunctor (G.naturality f))
              (θ.app (TwistedArrow.idObj s)).hom (θ.app (TwistedArrow.idObj s')).hom
              (θ.app (TwistedArrow.idObj s)).over (θ.app (TwistedArrow.idObj s')).over,
            fun s ↦ (θ.app (TwistedArrow.idObj s)).over⟩
        map_id _ := (hposNT.isThin _ _).allEq _ _
        map_comp _ _ := (hposNT.isThin _ _).allEq _ _ }
    unitIso := NatIso.ofComponents
      (fun K ↦ eqToIso (NatTransFiber.ext (NatTrans.ext (funext fun s ↦ Cat.Hom.ext (by
        change (K.lift.app s).toFunctor = (K.lift.app s ≫ Z.map (𝟙 s)).toFunctor
        rw [Z.map_id, Category.comp_id]))))) fun _ ↦ (hposNT.isThin _ _).allEq _ _
    counitIso := NatIso.ofComponents
      (fun σ ↦ eqToIso (Functor.SectionsCat.ext (funext fun a ↦ FunctorFiber.ext (by
        let La : X.obj a.left ⥤ Z.obj a.left := (σ.obj (TwistedArrow.idObj a.left)).lift
        have hL : (X.map (𝟙 a.left)).toFunctor ⋙ La ⋙ (Z.map a.hom).toFunctor = (σ.obj a).lift :=
          congrArg FunctorFiber.lift (σ.map_obj (TwistedArrow.fromIdLeft a))
        rwa [map_id_toFunctor, CategoryTheory.Functor.id_comp] at hL))))
      fun _ ↦ (hposSec.isThin _ _).allEq _ _
    functor_unitIso_comp _ := (hposSec.isThin _ _).allEq _ _ }

/-- Strict image characterization for `natTransFiberEvalFunctor F G`. -/
theorem exists_natTransFiberEvalFunctor_obj_eq_iff (F : X ⟶ Y) (G : Z ⟶ Y)
    (hG : ∀ s : S, Functor.HasPosetalFibers (G.app s).toFunctor)
    (H : ∀ s : S, FunctorFiber (G.app s).toFunctor (F.app s).toFunctor) :
    (∃ K : NatTransFiber F G, (natTransFiberEvalFunctor F G).obj K = H) ↔
      ∀ {s s' : S} (f : s ⟶ s'),
        (H s).lift ⋙ (Z.map f).toFunctor = (X.map f).toFunctor ⋙ (H s').lift := by
  let H' : ∀ s : S, (twistedArrowFiberDiagram F G).obj (TwistedArrow.idObj s) :=
    fun s ↦ ⟨(H s).lift, (H s).fac.trans (idObj_base_eq F s).symm⟩
  have hbridge : (∃ K : NatTransFiber F G, (natTransFiberEvalFunctor F G).obj K = H) ↔
      ∃ σ : Functor.SectionsCat (twistedArrowFiberDiagram F G),
        (twistedArrowEvalFunctor (twistedArrowFiberDiagram F G)).obj σ = H' :=
    ⟨fun ⟨K, hK⟩ ↦ ⟨(natTransFiberEquivSectionsCat F G hG).functor.obj K,
        funext fun s ↦ FunctorFiber.ext (by
          have hl : (K.lift.app s).toFunctor = (H s).lift :=
            congrArg FunctorFiber.lift (congrFun hK s)
          change (K.lift.app s ≫ Z.map (𝟙 s)).toFunctor = (H s).lift
          rw [Z.map_id, Category.comp_id, hl])⟩,
      fun ⟨σ, hσ⟩ ↦ ⟨(natTransFiberEquivSectionsCat F G hG).inverse.obj σ,
        funext fun s ↦ FunctorFiber.ext (by
          have hl : (σ.obj (TwistedArrow.idObj s)).lift = (H s).lift :=
            congrArg FunctorFiber.lift (congrFun hσ s)
          exact hl)⟩⟩
  rw [hbridge, exists_twistedArrowEvalFunctor_obj_eq_iff (twistedArrowFiberDiagram F G) H']
  refine ⟨fun h {s s'} f ↦ ?_, fun h {s s'} f ↦ FunctorFiber.ext ?_⟩
  · have hf : (X.map (𝟙 s)).toFunctor ⋙ (H s).lift ⋙ (Z.map f).toFunctor =
        (X.map f).toFunctor ⋙ (H s').lift ⋙ (Z.map (𝟙 s')).toFunctor :=
      congrArg FunctorFiber.lift (h f)
    rwa [map_id_toFunctor, map_id_toFunctor, CategoryTheory.Functor.id_comp,
      CategoryTheory.Functor.comp_id] at hf
  · change (X.map (𝟙 s)).toFunctor ⋙ (H s).lift ⋙ (Z.map f).toFunctor =
      (X.map f).toFunctor ⋙ (H s').lift ⋙ (Z.map (𝟙 s')).toFunctor
    rw [map_id_toFunctor, map_id_toFunctor, CategoryTheory.Functor.id_comp,
      CategoryTheory.Functor.comp_id]
    exact h f

/-- Essential image characterization for `natTransFiberEvalFunctor F G` under pointwise posetal
fibers. -/
theorem mem_essImage_natTransFiberEvalFunctor_iff (F : X ⟶ Y) (G : Z ⟶ Y)
    (hG : ∀ s : S, Functor.HasPosetalFibers (G.app s).toFunctor)
    (H : ∀ s : S, FunctorFiber (G.app s).toFunctor (F.app s).toFunctor) :
    (natTransFiberEvalFunctor F G).essImage H ↔
      ∀ {s s' : S} (f : s ⟶ s'),
        (H s).lift ⋙ (Z.map f).toFunctor = (X.map f).toFunctor ⋙ (H s').lift := by
  have hpos := IsPosetalCat.pi (C := fun s ↦ FunctorFiber (G.app s).toFunctor (F.app s).toFunctor)
    fun s ↦ isPosetalCat_functorFiber (G.app s).toFunctor (F.app s).toFunctor (hG s)
  rw [mem_essImage_iff_exists_obj_eq _ hpos, exists_natTransFiberEvalFunctor_obj_eq_iff F G hG]

end TwistedArrowFiber
end FunctorFiberLifting

/-! ### Concrete Separation Witnesses -/

section SeparationWitnesses

private lemma not_true_le_false (h : (true : Bool) ≤ false) : False :=
  Bool.noConfusion (le_antisymm h (Bool.false_le true))

private lemma not_isLaxSurjective_constTrue :
    ¬ Functor.IsLaxSurjective ((CategoryTheory.Functor.const (Discrete PUnit)).obj true) :=
  fun hlax ↦ by
    obtain ⟨_, ⟨φ⟩⟩ := hlax false; exact not_true_le_false (leOfHom φ)

/-- The inclusion of `false` into `Bool` is lax surjective and not essentially surjective, yet
its induced twisted-arrow functor fails to be lax surjective. -/
theorem exists_not_essSurj_not_isLaxSurjective_twistedArrowMap :
    ∃ (F : Discrete PUnit ⥤ Bool),
      Functor.IsLaxSurjective F ∧ ¬ F.EssSurj ∧
        ¬ Functor.IsLaxSurjective (TwistedArrow.map F) :=
  ⟨(CategoryTheory.Functor.const (Discrete PUnit)).obj false,
    fun b ↦ ⟨⟨PUnit.unit⟩, ⟨homOfLE (Bool.false_le b)⟩⟩,
    fun h ↦ not_true_le_false (leOfHom (h.mem_essImage true).getIso.inv),
    fun hlax ↦ by
      obtain ⟨_, ⟨φ⟩⟩ := hlax (TwistedArrow.idObj true); exact not_true_le_false (leOfHom φ.left)⟩

/-- The inclusion of `false` into the walking arrow category `Bool` is lax surjective, yet not
essentially surjective. -/
theorem exists_isLaxSurjective_not_essSurj :
    ∃ (F : Discrete PUnit ⥤ Bool), Functor.IsLaxSurjective F ∧ ¬ F.EssSurj := by
  obtain ⟨F, h1, h2, _⟩ := exists_not_essSurj_not_isLaxSurjective_twistedArrowMap; exact ⟨F, h1, h2⟩

/-- Without lax surjectivity, restriction of sections of a subsingleton-valued functor can fail to
be bijective. -/
theorem exists_not_isLaxSurjective_not_bijective_sectionsWhiskerLeft :
    ∃ (α : Discrete PUnit ⥤ Bool) (F : Bool ⥤ Type),
      ¬ Functor.IsLaxSurjective α ∧ (∀ b, Subsingleton (F.obj b)) ∧
        ¬ Function.Bijective (Functor.sectionsWhiskerLeft α F) := by
  let F : Bool ⥤ Type :=
    { obj := fun b ↦ match b with
        | false => PEmpty
        | true => PUnit
      map := fun {b₁ b₂} h ↦ match b₁, b₂, h with
        | false, _, _ => TypeCat.ofHom PEmpty.elim
        | true, true, _ => 𝟙 PUnit
        | true, false, h => False.elim (not_true_le_false (leOfHom h))
      map_id := fun b ↦ by
        cases b
        · ext x; exact x.elim
        · rfl
      map_comp := fun {b₁ b₂ b₃} f g ↦ by
        cases b₁ <;> cases b₂ <;> cases b₃ <;> first
          | exact False.elim (not_true_le_false (leOfHom f))
          | exact False.elim (not_true_le_false (leOfHom g))
          | (ext x; exact x.elim) | rfl }
  refine ⟨(CategoryTheory.Functor.const (Discrete PUnit)).obj true, F,
    not_isLaxSurjective_constTrue, fun b ↦ by cases b <;> infer_instance, fun hbij ↦ ?_⟩
  obtain ⟨s, _⟩ := hbij.2 ⟨fun _ ↦ PUnit.unit, fun _ ↦ rfl⟩; exact (s.val false).elim

/-- Without lax surjectivity, restriction of sections of a pointwise posetal `Cat`-valued diagram
can fail to be full. -/
theorem exists_not_isLaxSurjective_not_full_sectionsWhiskerLeftFunctor :
    ∃ (α : Discrete PUnit ⥤ Bool) (G : Bool ⥤ Cat.{0, 0}),
      ¬ Functor.IsLaxSurjective α ∧ (∀ b, IsPosetalCat (G.obj b)) ∧
        ¬ (Functor.sectionsWhiskerLeftFunctor α G).Full := by
  let G : Bool ⥤ Cat.{0, 0} :=
    { obj := fun b ↦ match b with
        | false => Cat.of Bool
        | true => Cat.of PUnit
      map := fun {b₁ b₂} h ↦ match b₁, b₂, h with
        | false, false, _ => 𝟙 (Cat.of Bool)
        | false, true, _ => ((CategoryTheory.Functor.const Bool).obj PUnit.unit).toCatHom
        | true, true, _ => 𝟙 (Cat.of PUnit)
        | true, false, h => False.elim (not_true_le_false (leOfHom h))
      map_id := fun b ↦ by cases b <;> rfl
      map_comp := fun {b₁ b₂ b₃} f g ↦ by
        cases b₁ <;> cases b₂ <;> cases b₃ <;> first
          | exact False.elim (not_true_le_false (leOfHom f))
          | exact False.elim (not_true_le_false (leOfHom g)) | rfl }
  refine ⟨(CategoryTheory.Functor.const (Discrete PUnit)).obj true, G,
    not_isLaxSurjective_constTrue, fun b ↦ by
      cases b
      · exact isPosetalCat_of_partialOrder Bool
      · exact isPosetalCat_of_partialOrder PUnit,
    fun hfull ↦ ?_⟩
  let mkSec : Bool → Functor.SectionsCat G := fun b₀ ↦
    ⟨fun b ↦ match b with
        | false => b₀
        | true => PUnit.unit,
      fun {b₁ b₂} h ↦ by
        cases b₁ <;> cases b₂ <;> first
          | exact False.elim (not_true_le_false (leOfHom h)) | rfl⟩
  have hEq :
      (Functor.sectionsWhiskerLeftFunctor
        ((CategoryTheory.Functor.const (Discrete PUnit)).obj true) G).obj (mkSec true) =
      (Functor.sectionsWhiskerLeftFunctor
        ((CategoryTheory.Functor.const (Discrete PUnit)).obj true) G).obj (mkSec false) :=
    Functor.SectionsCat.ext (funext fun _ ↦ rfl)
  obtain ⟨η, _⟩ := hfull.map_surjective (eqToHom hEq)
  exact not_true_le_false (leOfHom (η.app false : (true : Bool) ⟶ false))

end SeparationWitnesses

end PaperLib.CategoryTheory
