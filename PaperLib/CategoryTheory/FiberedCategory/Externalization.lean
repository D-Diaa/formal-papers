/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FiberedCategory.Cleavage
public import PaperLib.CategoryTheory.FiberedCategory.FamilyFibration
public import PaperLib.CategoryTheory.FiberedCategory.InternalCategory.Basic

/-!
# Externalization of Internal Categories

This module constructs the indexed-category externalization
`CategoryTheory.InternalCategory.Externalization` of an internal category `E : InternalCategory 𝒮`
in an ambient category `𝒮`, establishes its canonical split cleavage, characterizes strongly
cartesian morphisms, constructs its generic object `Externalization.genericObj E` admitting a
strongly cartesian lift from every object, and establishes a `BasedEquivalence` over `Type u`
between `Externalization.extProj (InternalCategory.ofSmallCategory C)` and `Fam.famProj.{u} C`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `CategoryTheory.InternalCategory.InternalFiber`,
  `CategoryTheory.InternalCategory.InternalFiber.InternalFiberHom`,
  `CategoryTheory.InternalCategory.InternalFiber.instCategory`: fiber categories over `I : 𝒮` of
  generalized objects `I ⟶ E.obj` and generalized morphisms `I ⟶ E.mor`.
* `CategoryTheory.InternalCategory.InternalFiber.internalIsoMk`,
  `CategoryTheory.InternalCategory.InternalFiber.internalReindex`: isomorphism constructor and
  precomposition reindexing functors `InternalFiber E I ⥤ InternalFiber E J`.
* `CategoryTheory.InternalCategory.extIndexedCat`: strict contravariant indexed category
  `𝒮ᵒᵖ ⥤ Cat.{v, v}` associated to `E`.
* `CategoryTheory.InternalCategory.Externalization`,
  `CategoryTheory.InternalCategory.Externalization.extProj`,
  `CategoryTheory.InternalCategory.Externalization.extCanonicalCleavage`: externalization total
  category `IndexedBundle E.extIndexedCat`, forgetful projection, and canonical split cleavage.
* `CategoryTheory.InternalCategory.Externalization.genericObj`,
  `CategoryTheory.InternalCategory.Externalization.genericLift`: generic object `⟨E.obj, ⟨𝟙 E.obj⟩⟩`
  and canonical lift from any object in `Externalization E`.
* `CategoryTheory.InternalCategory.Externalization.famEquivFunctor`,
  `CategoryTheory.InternalCategory.Externalization.famEquivInverse`,
  `CategoryTheory.InternalCategory.Externalization.famEquiv`: based equivalence over `Type u`
  between `Externalization.extProj (InternalCategory.ofSmallCategory C)` and `Fam.famProj.{u} C`.

## Main results

* `CategoryTheory.InternalCategory.InternalFiber.internalReindex_id`,
  `CategoryTheory.InternalCategory.InternalFiber.internalReindex_comp`: strict contravariant
  functoriality of fiberwise reindexing.
* `CategoryTheory.InternalCategory.Externalization.instIsSplitCleavageExtCanonicalCleavage`,
  `CategoryTheory.InternalCategory.Externalization.instIsFiberedExtProj`: split cleavage and
  Grothendieck fibration instances for `Externalization.extProj E`.
* `CategoryTheory.InternalCategory.Externalization.id_fiber_val`,
  `CategoryTheory.InternalCategory.Externalization.fiber_tgt_eq`,
  `CategoryTheory.InternalCategory.Externalization.comp_fiber_val`,
  `CategoryTheory.InternalCategory.Externalization.comp_cartesianLift_fiber_val`: coordinate
  formulas for identity, target compatibility, composition, and cartesian lifts in
  `Externalization E`.
* `CategoryTheory.InternalCategory.Externalization.isStronglyCartesian_iff`: characterization of
  strongly `extProj E`-cartesian morphisms as hom-lifts with invertible fiber component.
* `CategoryTheory.InternalCategory.Externalization.genericLift_isStronglyCartesian`: every object
  of `Externalization E` admits a strongly cartesian lift into `Externalization.genericObj E`.
* `CategoryTheory.InternalCategory.Externalization.famEquiv_functor`,
  `CategoryTheory.InternalCategory.Externalization.famEquiv_inverse`: functorial components of
  the based equivalence with the family fibration `Fam.famProj.{u} C`.

## References

* F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*,
  Encyclopedia of Mathematics and its Applications, vol. 51, Cambridge University Press, 1994,
  ISBN 0-521-44179-X, `doi:10.1017/cbo9780511525865`.
* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford Logic Guides,
  vol. 43, Oxford University Press, 2002, ISBN 0-19-851598-7,
  `doi:10.1093/oso/9780198515982.001.0001`.
* J. Bénabou, "Fibered categories and the foundations of naive category theory", *The Journal of
  Symbolic Logic* **50** (1985), no. 1, 10–37, `doi:10.2307/2273784`.

## Tags

internal category, indexed category, externalization, Grothendieck fibration, split cleavage,
generic object, family fibration
-/

public section

namespace CategoryTheory

open Opposite

universe v u v₂ u₂

namespace InternalCategory

/-! ### Fiber Categories and Strict Indexed Category -/

section ToIndexedCat

variable {𝒮 : Type u} [Category.{v} 𝒮]

/-- Object of the fiber category at `I : 𝒮` of the indexed category associated to an internal
category `E : InternalCategory 𝒮`, i.e., a generalized object `I ⟶ E.obj`. -/
@[ext]
structure InternalFiber (E : InternalCategory 𝒮) (I : 𝒮) : Type v where
  /-- Underlying morphism `I ⟶ E.obj` in the ambient category `𝒮`. -/
  toHom : I ⟶ E.obj

namespace InternalFiber

variable {E : InternalCategory 𝒮} {I : 𝒮}

/-- Morphism between generalized objects `α β : InternalFiber E I`, given by a generalized morphism
`val : I ⟶ E.mor` satisfying `val ≫ E.src = α.toHom` and `val ≫ E.tgt = β.toHom`. -/
@[ext]
structure InternalFiberHom (α β : InternalFiber E I) : Type v where
  /-- Underlying generalized morphism `I ⟶ E.mor`. -/
  val : I ⟶ E.mor
  /-- Source compatibility `val ≫ E.src = α.toHom`. -/
  src_eq : val ≫ E.src = α.toHom := by cat_disch
  /-- Target compatibility `val ≫ E.tgt = β.toHom`. -/
  tgt_eq : val ≫ E.tgt = β.toHom := by cat_disch

attribute [reassoc (attr := simp)] InternalFiberHom.src_eq InternalFiberHom.tgt_eq

/-- Category structure on the fiber `InternalCategory.InternalFiber E I` over `I : 𝒮`, with identity
`α.toHom ≫ E.idMor` and composition `E.compGeneralized`. -/
noncomputable instance instCategory (E : InternalCategory 𝒮) (I : 𝒮) :
    Category.{v} (InternalFiber E I) where
  Hom := InternalFiberHom
  id α := ⟨α.toHom ≫ E.idMor, by simp, by simp⟩
  comp f g :=
    ⟨E.compGeneralized f.val g.val (f.tgt_eq.trans g.src_eq.symm),
      by simp [f.src_eq], by simp [g.tgt_eq]⟩
  id_comp {α β} f := by
    refine InternalFiberHom.ext ?_
    have h1 : α.toHom ≫ E.idMor = f.val ≫ E.src ≫ E.idMor := by
      rw [← f.src_eq, Category.assoc]
    simp only [h1]
    exact E.id_compGeneralized f.val
  comp_id {α β} f := by
    refine InternalFiberHom.ext ?_
    have h1 : β.toHom ≫ E.idMor = f.val ≫ E.tgt ≫ E.idMor := by
      rw [← f.tgt_eq, Category.assoc]
    simp only [h1]
    exact E.compGeneralized_id f.val
  assoc f g h := InternalFiberHom.ext (E.compGeneralized_assoc f.val g.val h.val _ _)

/-- Extensionality for morphisms in `InternalCategory.InternalFiber E I`. -/
@[ext]
lemma hom_ext {α β : InternalFiber E I} {f g : α ⟶ β} (h : f.val = g.val) : f = g :=
  InternalFiberHom.ext h

/-- Source compatibility of a morphism in `InternalCategory.InternalFiber E I`. -/
@[reassoc]
lemma hom_src {α β : InternalFiber E I} (f : α ⟶ β) : f.val ≫ E.src = α.toHom :=
  f.src_eq

/-- Target compatibility of a morphism in `InternalCategory.InternalFiber E I`. -/
@[reassoc]
lemma hom_tgt {α β : InternalFiber E I} (f : α ⟶ β) : f.val ≫ E.tgt = β.toHom :=
  f.tgt_eq

/-- Explicit unfolding of the identity morphism in `InternalCategory.InternalFiber E I`. -/
lemma id_def (α : InternalFiber E I) :
    (𝟙 α : α ⟶ α) = ⟨α.toHom ≫ E.idMor, by simp, by simp⟩ := rfl

/-- Explicit unfolding of morphism composition in `InternalCategory.InternalFiber E I`. -/
lemma comp_def {α β γ : InternalFiber E I} (f : α ⟶ β) (g : β ⟶ γ) :
    f ≫ g = ⟨E.compGeneralized f.val g.val (f.tgt_eq.trans g.src_eq.symm), by simp, by simp⟩ :=
  rfl

/-- Underlying `𝒮`-morphism of the identity in `InternalCategory.InternalFiber E I`. -/
@[simp]
lemma id_val (α : InternalFiber E I) : (𝟙 α : α ⟶ α).val = α.toHom ≫ E.idMor := rfl

/-- Underlying `𝒮`-morphism of a composite in `InternalCategory.InternalFiber E I`. -/
@[simp]
lemma comp_val {α β γ : InternalFiber E I} (f : α ⟶ β) (g : β ⟶ γ) :
    (f ≫ g).val = E.compGeneralized f.val g.val (f.tgt_eq.trans g.src_eq.symm) := rfl

/-- Underlying `𝒮`-morphism of `eqToHom` in `InternalCategory.InternalFiber E I`. -/
@[simp]
lemma eqToHom_val {α β : InternalFiber E I} (h : α = β) :
    (eqToHom h : α ⟶ β).val = α.toHom ≫ E.idMor := by
  subst h; rfl

/-- Construct an isomorphism in `InternalCategory.InternalFiber E I` from inverse underlying
morphisms. -/
@[expose]
def internalIsoMk {α β : InternalFiber E I} (hom inv : I ⟶ E.mor)
    (hs₁ : hom ≫ E.src = α.toHom) (ht₁ : hom ≫ E.tgt = β.toHom)
    (hs₂ : inv ≫ E.src = β.toHom) (ht₂ : inv ≫ E.tgt = α.toHom)
    (hhi : E.compGeneralized hom inv (ht₁.trans hs₂.symm) = α.toHom ≫ E.idMor)
    (hih : E.compGeneralized inv hom (ht₂.trans hs₁.symm) = β.toHom ≫ E.idMor) :
    α ≅ β where
  hom := ⟨hom, hs₁, ht₁⟩
  inv := ⟨inv, hs₂, ht₂⟩
  hom_inv_id := hom_ext hhi
  inv_hom_id := hom_ext hih

/-- Underlying `𝒮`-morphism of `(InternalFiber.internalIsoMk ...).hom`. -/
@[simp]
lemma internalIsoMk_hom_val {α β : InternalFiber E I} (hom inv : I ⟶ E.mor)
    (hs₁ : hom ≫ E.src = α.toHom) (ht₁ : hom ≫ E.tgt = β.toHom)
    (hs₂ : inv ≫ E.src = β.toHom) (ht₂ : inv ≫ E.tgt = α.toHom)
    (hhi : E.compGeneralized hom inv (ht₁.trans hs₂.symm) = α.toHom ≫ E.idMor)
    (hih : E.compGeneralized inv hom (ht₂.trans hs₁.symm) = β.toHom ≫ E.idMor) :
    (internalIsoMk hom inv hs₁ ht₁ hs₂ ht₂ hhi hih).hom.val = hom := rfl

/-- Underlying `𝒮`-morphism of `(InternalFiber.internalIsoMk ...).inv`. -/
@[simp]
lemma internalIsoMk_inv_val {α β : InternalFiber E I} (hom inv : I ⟶ E.mor)
    (hs₁ : hom ≫ E.src = α.toHom) (ht₁ : hom ≫ E.tgt = β.toHom)
    (hs₂ : inv ≫ E.src = β.toHom) (ht₂ : inv ≫ E.tgt = α.toHom)
    (hhi : E.compGeneralized hom inv (ht₁.trans hs₂.symm) = α.toHom ≫ E.idMor)
    (hih : E.compGeneralized inv hom (ht₂.trans hs₁.symm) = β.toHom ≫ E.idMor) :
    (internalIsoMk hom inv hs₁ ht₁ hs₂ ht₂ hhi hih).inv.val = inv := rfl

/-- Underlying `𝒮`-morphism of `eqToHom h ≫ f` in `InternalCategory.InternalFiber E I`. -/
lemma eqToHom_comp_val {α α' β : InternalFiber E I} (h : α = α') (f : α' ⟶ β) :
    (eqToHom h ≫ f).val = f.val := by
  subst h; simp

/-- Underlying `𝒮`-morphism of `f ≫ eqToHom h` in `InternalCategory.InternalFiber E I`. -/
lemma comp_eqToHom_val {α β β' : InternalFiber E I} (f : α ⟶ β) (h : β = β') :
    (f ≫ eqToHom h).val = f.val := by
  subst h; simp

/-- Reindexing functor `InternalFiber E I ⥤ InternalFiber E J` along `u : J ⟶ I` given by
precomposition `u ≫ -`. -/
@[expose]
noncomputable def internalReindex (E : InternalCategory 𝒮) {I J : 𝒮} (u : J ⟶ I) :
    InternalFiber E I ⥤ InternalFiber E J where
  obj α := ⟨u ≫ α.toHom⟩
  map f := ⟨u ≫ f.val, by simp [Category.assoc], by simp [Category.assoc]⟩
  map_id α := hom_ext (by simp [Category.assoc])
  map_comp f g := hom_ext (by
    simp only [comp_val, compGeneralized_def, ← Category.assoc]
    congr 1
    exact E.isPullback.hom_ext (by simp) (by simp))

/-- Explicit unfolding of `InternalCategory.InternalFiber.internalReindex`. -/
lemma internalReindex_def (E : InternalCategory 𝒮) {I J : 𝒮} (u : J ⟶ I) :
    internalReindex E u =
      { obj := fun α ↦ ⟨u ≫ α.toHom⟩
        map := fun f ↦ ⟨u ≫ f.val, by simp [Category.assoc], by simp [Category.assoc]⟩
        map_id := (internalReindex E u).map_id
        map_comp := (internalReindex E u).map_comp } := rfl

/-- Object action of `InternalCategory.InternalFiber.internalReindex`. -/
@[simp]
lemma internalReindex_obj_toHom (E : InternalCategory 𝒮) {I J : 𝒮} (u : J ⟶ I)
    (α : InternalFiber E I) :
    ((internalReindex E u).obj α).toHom = u ≫ α.toHom := rfl

/-- Underlying `𝒮`-morphism of `(InternalFiber.internalReindex E u).map f`. -/
@[simp]
lemma internalReindex_map_val (E : InternalCategory 𝒮) {I J : 𝒮} (u : J ⟶ I)
    {α β : InternalFiber E I} (f : α ⟶ β) :
    ((internalReindex E u).map f).val = u ≫ f.val := rfl

/-- Strict identity law for `InternalCategory.InternalFiber.internalReindex`. -/
theorem internalReindex_id (E : InternalCategory 𝒮) (I : 𝒮) :
    internalReindex E (𝟙 I) = 𝟭 (InternalFiber E I) := by
  refine Functor.ext (fun α ↦ InternalFiber.ext (Category.id_comp α.toHom)) (fun {α β} f ↦ ?_)
  apply hom_ext
  rw [internalReindex_map_val, eqToHom_comp_val, comp_eqToHom_val, Functor.id_map, Category.id_comp]

/-- Strict contravariant composition law for `InternalCategory.InternalFiber.internalReindex`. -/
theorem internalReindex_comp (E : InternalCategory 𝒮) {K J I : 𝒮} (v : K ⟶ J) (u : J ⟶ I) :
    internalReindex E (v ≫ u) = internalReindex E u ⋙ internalReindex E v := by
  refine Functor.ext (fun α ↦ InternalFiber.ext (Category.assoc v u α.toHom)) (fun {α β} f ↦ ?_)
  apply hom_ext
  rw [internalReindex_map_val, eqToHom_comp_val, comp_eqToHom_val, Functor.comp_map,
    internalReindex_map_val, internalReindex_map_val, Category.assoc]

end InternalFiber

/-- Strict presheaf of categories `𝒮ᵒᵖ ⥤ Cat.{v, v}` associated to an internal category
`E : InternalCategory 𝒮`, sending `op I` to `InternalCategory.InternalFiber E I` and `u.op` to
precomposition `u ≫ -`. -/
@[expose, implicit_reducible]
noncomputable def extIndexedCat (E : InternalCategory 𝒮) : 𝒮ᵒᵖ ⥤ Cat.{v, v} where
  obj I := Cat.of (InternalFiber E I.unop)
  map u := (InternalFiber.internalReindex E u.unop).toCatHom
  map_id I := Cat.ext (by
    simpa [Cat.Hom.id_toFunctor] using InternalFiber.internalReindex_id E I.unop)
  map_comp u v := Cat.ext (by
    simpa [Cat.Hom.comp_toFunctor] using InternalFiber.internalReindex_comp E v.unop u.unop)

/-- Explicit unfolding of `InternalCategory.extIndexedCat`. -/
lemma extIndexedCat_def (E : InternalCategory 𝒮) :
    E.extIndexedCat =
      { obj := fun I ↦ Cat.of (InternalFiber E I.unop)
        map := fun u ↦ (InternalFiber.internalReindex E u.unop).toCatHom
        map_id := E.extIndexedCat.map_id
        map_comp := E.extIndexedCat.map_comp } := rfl

/-- Object evaluation of `InternalCategory.extIndexedCat`. -/
@[simp]
lemma extIndexedCat_obj (E : InternalCategory 𝒮) (I : 𝒮ᵒᵖ) :
    E.extIndexedCat.obj I = Cat.of (InternalFiber E I.unop) := rfl

/-- Morphism evaluation of `InternalCategory.extIndexedCat`. -/
@[simp]
lemma extIndexedCat_map (E : InternalCategory 𝒮) {I J : 𝒮ᵒᵖ} (u : I ⟶ J) :
    E.extIndexedCat.map u = (InternalFiber.internalReindex E u.unop).toCatHom := rfl

/-- Underlying functor of `E.extIndexedCat.map u`. -/
@[simp]
lemma extIndexedCat_map_toFunctor (E : InternalCategory 𝒮) {I J : 𝒮ᵒᵖ} (u : I ⟶ J) :
    (E.extIndexedCat.map u).toFunctor = InternalFiber.internalReindex E u.unop := rfl

/-- Underlying functor of `E.extIndexedCat.map f.op`. -/
@[simp]
lemma extIndexedCat_map_op_toFunctor (E : InternalCategory 𝒮) {I J : 𝒮} (f : I ⟶ J) :
    (E.extIndexedCat.map f.op).toFunctor = InternalFiber.internalReindex E f := rfl

end ToIndexedCat

/-! ### Externalization Fibration and Generic Object -/

section ExternalizationDef

variable {𝒮 : Type u} [Category.{v} 𝒮]

private lemma compGeneralized_congr {E : InternalCategory 𝒮} {W : 𝒮} {f₁ f₂ g₁ g₂ : W ⟶ E.mor}
    (hf : f₁ = f₂) (hg : g₁ = g₂)
    (h₁ : f₁ ≫ E.tgt = g₁ ≫ E.src) (h₂ : f₂ ≫ E.tgt = g₂ ≫ E.src) :
    E.compGeneralized f₁ g₁ h₁ = E.compGeneralized f₂ g₂ h₂ := by
  subst hf hg; rfl

/-- The *externalization* `Externalization E` of an internal category `E : InternalCategory 𝒮`,
defined as the indexed bundle `IndexedBundle E.extIndexedCat`. -/
abbrev Externalization (E : InternalCategory 𝒮) : Type (max u v) :=
  IndexedBundle E.extIndexedCat

namespace Externalization

/-- The canonical projection functor `Externalization.extProj E : Externalization E ⥤ 𝒮`. -/
noncomputable abbrev extProj (E : InternalCategory 𝒮) : Externalization E ⥤ 𝒮 :=
  IndexedBundle.forget E.extIndexedCat

/-- The canonical cleavage on `Externalization.extProj E`. -/
noncomputable abbrev extCanonicalCleavage (E : InternalCategory 𝒮) : (extProj E).Cleavage :=
  IndexedBundle.canonicalCleavage E.extIndexedCat

/-- The canonical cleavage on `Externalization.extProj E` is split. -/
noncomputable instance instIsSplitCleavageExtCanonicalCleavage (E : InternalCategory 𝒮) :
    (extCanonicalCleavage E).IsSplitCleavage :=
  IndexedBundle.instIsSplitCleavageCanonicalCleavage E.extIndexedCat

/-- The projection `Externalization.extProj E` is a Grothendieck fibration. -/
noncomputable instance instIsFiberedExtProj (E : InternalCategory 𝒮) : (extProj E).IsFibered :=
  IndexedBundle.instIsFiberedForget

/-- Underlying `𝒮`-morphism of the fiber component of the identity in `Externalization E`. -/
lemma id_fiber_val {E : InternalCategory 𝒮} (X : Externalization E) :
    (𝟙 X : X ⟶ X).fiber.val = X.fiber.toHom ≫ E.idMor := by
  rw [IndexedBundle.id_fiber, InternalFiber.eqToHom_val]

/-- Target compatibility of the fiber component of a morphism in `Externalization E`. -/
lemma fiber_tgt_eq {E : InternalCategory 𝒮} {X Y : Externalization E} (f : X ⟶ Y) :
    f.fiber.val ≫ E.tgt = f.base ≫ Y.fiber.toHom :=
  f.fiber.tgt_eq

/-- Underlying `𝒮`-morphism of the fiber component of a composite in `Externalization E`. -/
lemma comp_fiber_val {E : InternalCategory 𝒮} {X Y Z : Externalization E}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fiber.val =
      E.compGeneralized f.fiber.val (f.base ≫ g.fiber.val)
        (by
          have h1 := fiber_tgt_eq f
          have h2 : g.fiber.val ≫ E.src = Y.fiber.toHom := g.fiber.src_eq
          rw [h1, Category.assoc, h2]) := by
  rw [IndexedBundle.comp_fiber, InternalFiber.comp_val]
  exact compGeneralized_congr rfl (InternalFiber.comp_eqToHom_val _ _) _ _

/-- Underlying `𝒮`-morphism of the fiber component of `u ≫ IndexedBundle.cartesianLift f α`. -/
lemma comp_cartesianLift_fiber_val {E : InternalCategory 𝒮} {I J : 𝒮} (f : I ⟶ J)
    (α : E.extIndexedCat.obj (op J))
    {K : Externalization E} (u : K ⟶ ⟨I, (E.extIndexedCat.map f.op).toFunctor.obj α⟩) :
    (u ≫ IndexedBundle.cartesianLift f α).fiber.val = u.fiber.val := by
  rw [IndexedBundle.comp_fiber]
  simp only [IndexedBundle.cartesianLift_def, Functor.map_id, Category.id_comp]
  exact InternalFiber.comp_eqToHom_val _ _

/-- A morphism `φ : X ⟶ Y` in `Externalization E` is strongly `extProj E`-cartesian over
`u : I ⟶ J` if and only if it lifts `u` along `extProj E` and `φ.fiber` is an isomorphism in
`InternalFiber E X.base`. -/
theorem isStronglyCartesian_iff {E : InternalCategory 𝒮} {I J : 𝒮} (u : I ⟶ J)
    {X Y : Externalization E} (φ : X ⟶ Y) :
    (extProj E).IsStronglyCartesian u φ ↔ (extProj E).IsHomLift u φ ∧ IsIso φ.fiber where
  mp h := ⟨h.toIsHomLift, by
    have hbase : (extProj E).IsStronglyCartesian φ.base φ := by
      subst_hom_lift (extProj E) u φ
      exact h
    rwa [← IndexedBundle.isCartesianHom_iff_isStronglyCartesian,
      IndexedBundle.isCartesianHom_iff] at hbase⟩
  mpr
    | ⟨_, hiso⟩ => by
      subst_hom_lift (extProj E) u φ
      change (extProj E).IsStronglyCartesian φ.base φ
      rw [← IndexedBundle.isCartesianHom_iff_isStronglyCartesian,
        IndexedBundle.isCartesianHom_iff]
      exact hiso

/-- The generic object `⟨E.obj, ⟨𝟙 E.obj⟩⟩` in `Externalization E` lying over `E.obj`. -/
@[expose]
def genericObj (E : InternalCategory 𝒮) : Externalization E :=
  ⟨E.obj, ⟨𝟙 E.obj⟩⟩

/-- Base object of `Externalization.genericObj E`. -/
@[simp]
lemma genericObj_base (E : InternalCategory 𝒮) : (genericObj E).base = E.obj := rfl

/-- Underlying morphism of the fiber object of `Externalization.genericObj E`. -/
@[simp]
lemma genericObj_fiber_toHom (E : InternalCategory 𝒮) :
    (genericObj E).fiber.toHom = 𝟙 E.obj := rfl

/-- Canonical strongly cartesian morphism `X ⟶ Externalization.genericObj E` over
`X.fiber.toHom : X.base ⟶ E.obj`. -/
@[expose]
noncomputable def genericLift (E : InternalCategory 𝒮) (X : Externalization E) :
    X ⟶ genericObj E where
  base := X.fiber.toHom
  fiber := eqToHom (InternalFiber.ext (by
    change X.fiber.toHom = X.fiber.toHom ≫ 𝟙 E.obj
    rw [Category.comp_id]))

/-- Base morphism of `Externalization.genericLift`. -/
@[simp]
lemma genericLift_base (E : InternalCategory 𝒮) (X : Externalization E) :
    (genericLift E X).base = X.fiber.toHom := rfl

/-- Underlying `𝒮`-morphism of the fiber component of `Externalization.genericLift`. -/
@[simp]
lemma genericLift_fiber_val (E : InternalCategory 𝒮) (X : Externalization E) :
    (genericLift E X).fiber.val = X.fiber.toHom ≫ E.idMor := by
  dsimp [genericLift]
  exact InternalFiber.eqToHom_val _

/-- `Externalization.genericLift E X` is strongly cartesian over
`(extProj E).map (genericLift E X)`. -/
theorem genericLift_isStronglyCartesian (E : InternalCategory 𝒮) (X : Externalization E) :
    (extProj E).IsStronglyCartesian ((extProj E).map (genericLift E X)) (genericLift E X) := by
  refine (IndexedBundle.isCartesianHom_iff_isStronglyCartesian (genericLift E X)).mp ?_
  rw [IndexedBundle.isCartesianHom_iff]
  have hIso : IsIso (eqToHom (InternalFiber.ext (by
      change X.fiber.toHom = X.fiber.toHom ≫ 𝟙 E.obj
      rw [Category.comp_id]))) := inferInstance
  exact hIso

end Externalization

end ExternalizationDef

/-! ### Equivalence with the Family Fibration -/

section FamComparison

private lemma arrow_comp_congr {C : Type u} [Category C] {a a' b b' : Arrow C}
    (ha : a = a') (hb : b = b') (h : a.right = b.left) (h' : a'.right = b'.left) :
    Arrow.mk (a.hom ≫ eqToHom h ≫ b.hom) = Arrow.mk (a'.hom ≫ eqToHom h' ≫ b'.hom) := by
  subst ha hb; rfl

private lemma ofSmallCategory_compGeneralized {C : Type u} [SmallCategory C]
    {I : Type u} (f g : I ⟶ Arrow C)
    (hfg : f ≫ (ofSmallCategory C).tgt = g ≫ (ofSmallCategory C).src) (i : I) :
    (ofSmallCategory C).compGeneralized f g hfg i =
      Arrow.mk ((f i).hom ≫
        eqToHom (by
          have h := ConcreteCategory.congr_hom hfg i
          dsimp [ofSmallCategory_def] at h
          exact h) ≫
        (g i).hom) := by
  rw [compGeneralized_def, types_comp_apply]
  have h1 : ((ofSmallCategory C).isPullback.lift f g hfg i).1.1 = f i := by
    have h := ConcreteCategory.congr_hom ((ofSmallCategory C).isPullback.lift_fst f g hfg) i
    dsimp [ofSmallCategory_def] at h
    exact h
  have h2 : ((ofSmallCategory C).isPullback.lift f g hfg i).1.2 = g i := by
    have h := ConcreteCategory.congr_hom ((ofSmallCategory C).isPullback.lift_snd f g hfg) i
    dsimp [ofSmallCategory_def] at h
    exact h
  change Arrow.mk (((ofSmallCategory C).isPullback.lift f g hfg i).1.1.hom ≫
      eqToHom ((ofSmallCategory C).isPullback.lift f g hfg i).2 ≫
      ((ofSmallCategory C).isPullback.lift f g hfg i).1.2.hom) = _
  exact arrow_comp_congr h1 h2 _ _

private lemma arrow_hom_of_eq {C : Type u} [Category C] {a b : Arrow C} (h : a = b) :
    a.hom = eqToHom (congrArg Arrow.left h) ≫ b.hom ≫ eqToHom (congrArg Arrow.right h).symm := by
  subst h; simp

private lemma arrow_mk_eqToHom_conj {C : Type u} [Category C] {a b : C} (φ : Arrow C)
    (ha : a = φ.left) (hb : φ.right = b) :
    Arrow.mk (eqToHom ha ≫ φ.hom ≫ eqToHom hb) = φ := by
  subst ha hb; simp

private lemma isHomLift_id_of_map_eq_eqToHom {𝒮 : Type u} [Category.{v} 𝒮]
    {𝒳 : Type u₂} [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒮) {a b : 𝒳} (φ : a ⟶ b)
    (hab : p.obj b = p.obj a) (hφ : p.map φ = eqToHom hab.symm) :
    p.IsHomLift (𝟙 (p.obj a)) φ :=
  IsHomLift.of_fac p (𝟙 (p.obj a)) φ rfl hab (by rw [hφ]; simp)

/-- Forward functor `Externalization (InternalCategory.ofSmallCategory C) ⥤ Fam.{u} C`. -/
@[expose]
noncomputable def Externalization.famEquivFunctor (C : Type u) [SmallCategory C] :
    Externalization (ofSmallCategory C) ⥤ Fam.{u} C where
  obj X := ⟨X.base, fun i ↦ X.fiber.toHom i⟩
  map {X Y} f :=
    { base := f.base
      fiber := fun i ↦
        eqToHom (by
          have h := (ConcreteCategory.congr_hom f.fiber.src_eq i).symm
          dsimp [ofSmallCategory_def] at h
          exact h) ≫
          (f.fiber.val i : Arrow C).hom ≫
          eqToHom (by
            have h := ConcreteCategory.congr_hom (Externalization.fiber_tgt_eq f) i
            dsimp [ofSmallCategory_def] at h
            exact h) }
  map_id X := by
    refine Fam.hom_ext rfl fun i ↦ ?_
    let c : C := X.fiber.toHom i
    have hid : ((𝟙 X : X ⟶ X).fiber.val i) = Arrow.mk (𝟙 c) := by
      rw [Externalization.id_fiber_val]
      simp [ofSmallCategory_def, c]
    rw [Fam.id_fiber]
    dsimp only
    rw [arrow_hom_of_eq hid]
    simp
  map_comp {X Y Z} f g := by
    refine Fam.hom_ext rfl fun i ↦ ?_
    have hcomp := Externalization.comp_fiber_val f g
    have htgt : ((f.fiber.val i).right : C) =
        ((g.fiber.val ((ConcreteCategory.hom f.base) i)).left : C) := by
      have h := ConcreteCategory.congr_hom
        ((Externalization.fiber_tgt_eq f).trans
          (by rw [← g.fiber.src_eq, ← Category.assoc])) i
      change ((f.fiber.val i).right : C) = ((g.fiber.val (f.base i)).left : C) at h
      exact h
    have hfg : ((f ≫ g).fiber.val i) =
        Arrow.mk ((f.fiber.val i).hom ≫ eqToHom htgt ≫ (g.fiber.val (f.base i)).hom) := by
      rw [hcomp]
      exact ofSmallCategory_compGeneralized f.fiber.val (f.base ≫ g.fiber.val) _ i
    rw [Fam.comp_fiber]
    dsimp only
    simp only [eqToHom_refl, Category.comp_id]
    rw [arrow_hom_of_eq hfg]
    simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc]

/-- Inverse functor `Fam.{u} C ⥤ Externalization (InternalCategory.ofSmallCategory C)`. -/
@[expose]
noncomputable def Externalization.famEquivInverse (C : Type u) [SmallCategory C] :
    Fam.{u} C ⥤ Externalization (ofSmallCategory C) where
  obj X := ⟨X.index, ⟨↾X.fiber⟩⟩
  map f :=
    { base := ↾f.base
      fiber := ⟨↾fun i ↦ Arrow.mk (f.fiber i), rfl, rfl⟩ }
  map_id X := by
    refine IndexedBundle.hom_ext rfl (InternalFiber.hom_ext ?_)
    ext i
    rw [InternalFiber.comp_eqToHom_val]
    let X' : Externalization (ofSmallCategory C) := ⟨X.index, ⟨↾X.fiber⟩⟩
    have hid := Externalization.id_fiber_val X'
    change _ = (ConcreteCategory.hom ((𝟙 X' : X' ⟶ X').fiber.val)) i
    rw [hid]
    simp [X', ofSmallCategory_def]
  map_comp {X Y Z} f g := by
    refine IndexedBundle.hom_ext rfl (InternalFiber.hom_ext ?_)
    let f' : (⟨X.index, ⟨↾X.fiber⟩⟩ : Externalization (ofSmallCategory C)) ⟶
        ⟨Y.index, ⟨↾Y.fiber⟩⟩ :=
      { base := ↾f.base, fiber := ⟨↾fun i ↦ Arrow.mk (f.fiber i), rfl, rfl⟩ }
    let g' : (⟨Y.index, ⟨↾Y.fiber⟩⟩ : Externalization (ofSmallCategory C)) ⟶
        ⟨Z.index, ⟨↾Z.fiber⟩⟩ :=
      { base := ↾g.base, fiber := ⟨↾fun i ↦ Arrow.mk (g.fiber i), rfl, rfl⟩ }
    have hcomp := Externalization.comp_fiber_val f' g'
    ext i
    change Arrow.mk (f.fiber i ≫ g.fiber (f.base i)) =
      (ConcreteCategory.hom ((f' ≫ g').fiber ≫ eqToHom _).val) i
    rw [InternalFiber.comp_eqToHom_val, hcomp]
    have hg := ofSmallCategory_compGeneralized f'.fiber.val (f'.base ≫ g'.fiber.val) rfl i
    rw [hg]
    dsimp [f', g', ofSmallCategory_def]
    simp

private noncomputable def famEquivUnitHom {C : Type u} [SmallCategory C]
    (X : Externalization (ofSmallCategory C)) :
    X ⟶ (Externalization.famEquivFunctor C ⋙ Externalization.famEquivInverse C).obj X where
  base := 𝟙 X.base
  fiber := eqToHom (InternalFiber.ext (by ext i; rfl))

private noncomputable def famEquivUnitInv {C : Type u} [SmallCategory C]
    (X : Externalization (ofSmallCategory C)) :
    (Externalization.famEquivFunctor C ⋙ Externalization.famEquivInverse C).obj X ⟶ X where
  base := 𝟙 X.base
  fiber := eqToHom (InternalFiber.ext (by ext i; rfl))

private lemma famEquivUnitHom_base {C : Type u} [SmallCategory C]
    (X : Externalization (ofSmallCategory C)) :
    (famEquivUnitHom X).base = 𝟙 X.base := rfl

private lemma famEquivUnitInv_base {C : Type u} [SmallCategory C]
    (X : Externalization (ofSmallCategory C)) :
    (famEquivUnitInv X).base = 𝟙 X.base := rfl

private lemma famEquivUnitHom_fiber_val {C : Type u} [SmallCategory C]
    (X : Externalization (ofSmallCategory C)) :
    (famEquivUnitHom X).fiber.val = X.fiber.toHom ≫ (ofSmallCategory C).idMor := by
  dsimp [famEquivUnitHom]
  exact InternalFiber.eqToHom_val _

private lemma famEquivUnitInv_fiber_val {C : Type u} [SmallCategory C]
    (X : Externalization (ofSmallCategory C)) :
    (famEquivUnitInv X).fiber.val = X.fiber.toHom ≫ (ofSmallCategory C).idMor := by
  dsimp [famEquivUnitInv]
  exact (InternalFiber.eqToHom_val _).trans rfl

private lemma famEquivUnit_hom_inv_id {C : Type u} [SmallCategory C]
    (X : Externalization (ofSmallCategory C)) :
    famEquivUnitHom X ≫ famEquivUnitInv X = 𝟙 X := by
  refine IndexedBundle.hom_ext
    (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
    (InternalFiber.hom_ext ?_)
  rw [Externalization.comp_fiber_val (famEquivUnitHom X) (famEquivUnitInv X),
    InternalFiber.comp_eqToHom_val, Externalization.id_fiber_val]
  have h1 : (famEquivUnitHom X).fiber.val = X.fiber.toHom ≫ (ofSmallCategory C).idMor :=
    famEquivUnitHom_fiber_val X
  have h2 : (famEquivUnitHom X).base ≫ (famEquivUnitInv X).fiber.val =
      (X.fiber.toHom ≫ (ofSmallCategory C).idMor) ≫
        (ofSmallCategory C).tgt ≫ (ofSmallCategory C).idMor := by
    refine ConcreteCategory.hom_ext _ _ fun i ↦ ?_
    rw [types_comp_apply, famEquivUnitInv_fiber_val, famEquivUnitHom_base]
    simp only [ofSmallCategory_def]
    rfl
  rw [compGeneralized_congr h1 h2]
  exact (ofSmallCategory C).compGeneralized_id (X.fiber.toHom ≫ (ofSmallCategory C).idMor)

private lemma famEquivUnit_inv_hom_id {C : Type u} [SmallCategory C]
    (X : Externalization (ofSmallCategory C)) :
    famEquivUnitInv X ≫ famEquivUnitHom X =
      𝟙 ((Externalization.famEquivFunctor C ⋙ Externalization.famEquivInverse C).obj X) := by
  refine IndexedBundle.hom_ext
    (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
    (InternalFiber.hom_ext ?_)
  rw [Externalization.comp_fiber_val (famEquivUnitInv X) (famEquivUnitHom X),
    InternalFiber.comp_eqToHom_val, Externalization.id_fiber_val]
  let X' := (Externalization.famEquivFunctor C ⋙ Externalization.famEquivInverse C).obj X
  have hfib : X.fiber.toHom = X'.fiber.toHom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have h1 : (famEquivUnitInv X).fiber.val = X'.fiber.toHom ≫ (ofSmallCategory C).idMor :=
    (famEquivUnitInv_fiber_val X).trans (congrArg (· ≫ (ofSmallCategory C).idMor) hfib)
  have h2 : (famEquivUnitInv X).base ≫ (famEquivUnitHom X).fiber.val =
      (X'.fiber.toHom ≫ (ofSmallCategory C).idMor) ≫
        (ofSmallCategory C).tgt ≫ (ofSmallCategory C).idMor := by
    refine ConcreteCategory.hom_ext _ _ fun i ↦ ?_
    rw [types_comp_apply, famEquivUnitHom_fiber_val, famEquivUnitInv_base]
    simp only [ofSmallCategory_def]
    rfl
  refine (compGeneralized_congr h1 h2 _
      (by simp only [Category.assoc, InternalCategory.id_src, Category.comp_id])).trans ?_
  exact (ofSmallCategory C).compGeneralized_id (X'.fiber.toHom ≫ (ofSmallCategory C).idMor)

private lemma famEquivUnit_naturality {C : Type u} [SmallCategory C]
    {X Y : Externalization (ofSmallCategory C)} (f : X ⟶ Y) :
    f ≫ famEquivUnitHom Y =
      famEquivUnitHom X ≫
        (Externalization.famEquivFunctor C ⋙ Externalization.famEquivInverse C).map f := by
  refine IndexedBundle.hom_ext
    (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
    (InternalFiber.hom_ext ?_)
  rw [Externalization.comp_fiber_val f (famEquivUnitHom Y), InternalFiber.comp_eqToHom_val,
    Externalization.comp_fiber_val (famEquivUnitHom X)
      ((Externalization.famEquivFunctor C ⋙ Externalization.famEquivInverse C).map f)]
  -- Step 1: Identify both inner fiber factors with `f.fiber.val` via unit laws.
  have hL2 : f.base ≫ (famEquivUnitHom Y).fiber.val =
      f.fiber.val ≫ (ofSmallCategory C).tgt ≫ (ofSmallCategory C).idMor := by
    rw [famEquivUnitHom_fiber_val, ← Category.assoc, ← Externalization.fiber_tgt_eq f,
      Category.assoc]
  have hR1 : (famEquivUnitHom X).fiber.val =
      f.fiber.val ≫ (ofSmallCategory C).src ≫ (ofSmallCategory C).idMor := by
    rw [famEquivUnitHom_fiber_val, ← f.fiber.src_eq, Category.assoc]
  have hR2 : (famEquivUnitHom X).base ≫
      ((Externalization.famEquivFunctor C ⋙
        Externalization.famEquivInverse C).map f).fiber.val = f.fiber.val := by
    refine ConcreteCategory.hom_ext _ _ fun i ↦ ?_
    rw [types_comp_apply, famEquivUnitHom_base]
    dsimp [Externalization.famEquivInverse, Externalization.famEquivFunctor]
    change Arrow.mk (eqToHom _ ≫ (f.fiber.val i : Arrow C).hom ≫ eqToHom _) = f.fiber.val i
    exact arrow_mk_eqToHom_conj (f.fiber.val i) _ _
  -- Step 2: Reduce both `compGeneralized` sides to `f.fiber.val` and combine.
  have hL : (ofSmallCategory C).compGeneralized f.fiber.val
      (f.base ≫ (famEquivUnitHom Y).fiber.val)
      (by rw [Externalization.fiber_tgt_eq, Category.assoc,
        (famEquivUnitHom Y).fiber.src_eq]) = f.fiber.val :=
    (compGeneralized_congr rfl hL2 _ (by
      rw [Category.assoc, Category.assoc, (ofSmallCategory C).id_src, Category.comp_id])).trans
      ((ofSmallCategory C).compGeneralized_id f.fiber.val)
  have hR : (ofSmallCategory C).compGeneralized (famEquivUnitHom X).fiber.val
      ((famEquivUnitHom X).base ≫
        ((Externalization.famEquivFunctor C ⋙
          Externalization.famEquivInverse C).map f).fiber.val)
      (by rw [Externalization.fiber_tgt_eq, Category.assoc,
        ((Externalization.famEquivFunctor C ⋙
          Externalization.famEquivInverse C).map f).fiber.src_eq]) = f.fiber.val :=
    (compGeneralized_congr hR1 hR2 _ (by
      rw [Category.assoc, Category.assoc, (ofSmallCategory C).id_tgt, Category.comp_id])).trans
      ((ofSmallCategory C).id_compGeneralized f.fiber.val)
  exact hL.trans hR.symm

/-- Based equivalence over `Type u` between
`Externalization.extProj (InternalCategory.ofSmallCategory C)` and `Fam.famProj.{u} C`. -/
noncomputable def Externalization.famEquiv (C : Type u) [SmallCategory C] :
    BasedEquivalence (Externalization.extProj (ofSmallCategory C)) (Fam.famProj.{u} C) where
  functor := { toFunctor := famEquivFunctor C, w := rfl }
  inverse := { toFunctor := famEquivInverse C, w := rfl }
  unitIso :=
    let uIso : 𝟭 (Externalization (ofSmallCategory C)) ≅
        famEquivFunctor C ⋙ famEquivInverse C :=
      NatIso.ofComponents
        (fun X ↦
          { hom := famEquivUnitHom X
            inv := famEquivUnitInv X
            hom_inv_id := famEquivUnit_hom_inv_id X
            inv_hom_id := famEquivUnit_inv_hom_id X })
        (fun f ↦ famEquivUnit_naturality f)
    BasedNatIso.mkNatIso uIso (fun X ↦ by
      let X' : Externalization (ofSmallCategory C) := X
      dsimp only [BasedCategory.ofFunctor, uIso]
      exact isHomLift_id_of_map_eq_eqToHom (extProj (ofSmallCategory C)) (famEquivUnitHom X') rfl
        (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
  counitIso :=
    let cIso : famEquivInverse C ⋙ famEquivFunctor C ≅ 𝟭 (Fam.{u} C) :=
      NatIso.ofComponents
        (fun X ↦
          { hom := { base := _root_.id, fiber := fun i ↦ 𝟙 (X.fiber i) }
            inv := { base := _root_.id, fiber := fun i ↦ 𝟙 (X.fiber i) }
            hom_inv_id := Fam.hom_ext rfl (fun i ↦ by
              simp only [Fam.comp_fiber, Fam.id_fiber, eqToHom_refl, Category.comp_id]
              exact Category.comp_id _)
            inv_hom_id := Fam.hom_ext rfl (fun i ↦ by
              simp only [Fam.comp_fiber, Fam.id_fiber, eqToHom_refl, Category.comp_id]
              exact Category.comp_id _) })
        (fun {X Y} f ↦ Fam.hom_ext rfl (fun i ↦ by
          dsimp [Fam.comp_fiber, famEquivFunctor, famEquivInverse]
          simp only [Category.comp_id, Category.id_comp]
          change f.fiber i = f.fiber i ≫ eqToHom (rfl : Y.fiber (f.base i) = Y.fiber (f.base i))
          simp))
    BasedNatIso.mkNatIso cIso (fun X ↦ by
      dsimp only [BasedCategory.ofFunctor, cIso]
      change (Fam.famProj.{u} C).IsHomLift (𝟙 X.index) _
      exact IsHomLift.of_fac (Fam.famProj.{u} C) (𝟙 X.index) _ rfl rfl rfl)

/-- Explicit unfolding of `Externalization.famEquiv`. -/
lemma Externalization.famEquiv_def (C : Type u) [SmallCategory C] :
    (Externalization.famEquiv C).functor.toFunctor = Externalization.famEquivFunctor C := by rfl

/-- Forward functor component of `Externalization.famEquiv`. -/
@[simp]
lemma Externalization.famEquiv_functor (C : Type u) [SmallCategory C] :
    (Externalization.famEquiv C).functor.toFunctor = Externalization.famEquivFunctor C := by rfl

/-- Inverse functor component of `Externalization.famEquiv`. -/
@[simp]
lemma Externalization.famEquiv_inverse (C : Type u) [SmallCategory C] :
    (Externalization.famEquiv C).inverse.toFunctor = Externalization.famEquivInverse C := by rfl

end FamComparison

end InternalCategory

end CategoryTheory
