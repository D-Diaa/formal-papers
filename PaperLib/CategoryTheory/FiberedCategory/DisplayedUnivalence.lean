/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Skeletal
public import PaperLib.CategoryTheory.FiberedCategory.DisplayedCategory

/-!
# Rigid Skeletal Categories and Fiberwise Rigid Skeletal Displayed Categories

This module develops *rigid skeletal* (also called *gaunt*) categories and *fiberwise rigid
skeletal* displayed categories in Lean 4, together with displayed isomorphisms (`IsoDisp`), the
decomposition equivalence for isomorphisms in total categories (`totalIsoEquiv`), the total-category
criterion, a displayed Structure Identity Principle (`isRigidSkeletalDisp_of_sip`), and preservation
under full displayed subcategories. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because propositional equality `x = y` in Lean 4 lives in `Prop` (satisfying UIP), requiring
`eqToIso : (x = y) → (x ≅ y)` to be bijective does **not** capture Rezk / Ahrens–Kapulkin–Shulman
univalent categories in homotopy type theory (where identity types are 1-types that may carry
nontrivial automorphisms, as in `Type`, `Grp`, or `Ring`). Instead, bijectivity of `eqToIso` under
UIP is equivalent to being *rigid skeletal* (skeletal with subsingleton isomorphism types, or
equivalently skeletal with only identity automorphisms). Analogously, bijectivity of
`idToIsoDisp : (xx = yy) → IsoDisp D (Iso.refl x) xx yy` characterizes *fiberwise rigid skeletal*
displayed categories, so `isRigidSkeletal_totalCategory` establishes rigid skeletality of
`D.TotalCategory` rather than HoTT univalence of categories of structured objects over `Type`.

## Main definitions

- `PaperLib.CategoryTheory.IsRigidSkeletal`: rigid skeletal (gaunt) categories, where
  `eqToIso : (x = y) → (x ≅ y)` is bijective for all objects `x, y : C`.
- `PaperLib.CategoryTheory.DisplayedCategory.IsoDisp`,
  `PaperLib.CategoryTheory.DisplayedCategory.IsoDisp.refl`,
  `PaperLib.CategoryTheory.DisplayedCategory.IsoDisp.symm`,
  `PaperLib.CategoryTheory.DisplayedCategory.IsoDisp.trans`: displayed isomorphisms over a base
  isomorphism together with their identity, inverse, and composition.
- `PaperLib.CategoryTheory.DisplayedCategory.idToIsoDisp`,
  `PaperLib.CategoryTheory.DisplayedCategory.IsRigidSkeletalDisp`: transport of fiber equalities to
  displayed isomorphisms over `Iso.refl x` and fiberwise rigid skeletality for displayed
  categories.
- `PaperLib.CategoryTheory.DisplayedCategory.totalIsoToSigma`,
  `PaperLib.CategoryTheory.DisplayedCategory.sigmaToTotalIso`,
  `PaperLib.CategoryTheory.DisplayedCategory.totalIsoEquiv`: canonical equivalence decomposing total
  isomorphisms `X ≅ Y` in `D.TotalCategory` into base and displayed isomorphisms.

## Main results

- `PaperLib.CategoryTheory.IsRigidSkeletal.eq_of_iso`,
  `PaperLib.CategoryTheory.IsRigidSkeletal.subsingleton_iso`,
  `PaperLib.CategoryTheory.IsRigidSkeletal.skeletal`,
  `PaperLib.CategoryTheory.isRigidSkeletal_iff_skeletal_and_subsingleton_iso`,
  `PaperLib.CategoryTheory.isRigidSkeletal_iff_of_thin`,
  `PaperLib.CategoryTheory.isRigidSkeletal_of_partialOrder`: characterization of rigid skeletal
  categories as skeletal categories with subsingleton isomorphism types, specialization to thin
  categories, and rigid skeletality of partial orders.
- `PaperLib.CategoryTheory.DisplayedCategory.isRigidSkeletal_totalCategory`,
  `PaperLib.CategoryTheory.DisplayedCategory.isRigidSkeletalDisp_of_isRigidSkeletal_totalCategory`:
  rigid skeletality of `D.TotalCategory` from rigid skeletality of `C` and fiberwise rigid
  skeletality of `D`, and the converse implication for `D`.
- `PaperLib.CategoryTheory.DisplayedCategory.isRigidSkeletalDisp_of_sip`,
  `PaperLib.CategoryTheory.DisplayedCategory.isRigidSkeletalDisp_fullSub`,
  `PaperLib.CategoryTheory.DisplayedCategory.isRigidSkeletalDisp_fullSubOverBase`,
  `PaperLib.CategoryTheory.DisplayedCategory.isRigidSkeletal_totalCategory_fullSubOverBase`: the
  fiberwise rigid skeletal Structure Identity Principle and preservation under full displayed
  subcategories.

## References

- Benedikt Ahrens, Krzysztof Kapulkin, and Michael Shulman, *Univalent categories and the Rezk
  completion*, Math. Struct. Comput. Sci. **25** (2015), no. 5, 1010–1039,
  doi:10.1017/s0960129514000486.
- Benedikt Ahrens and Peter LeFanu Lumsdaine, *Displayed categories*, Log. Methods Comput. Sci.
  **15** (2019), no. 1, 20:1–20:36, doi:10.23638/lmcs-15(1:20)2019.
- Peter T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford Logic Guides
  **43**, Oxford University Press, 2002, doi:10.1093/oso/9780198515982.001.0001.
- Emily Riehl and Dominic Verity, *Elements of ∞-Category Theory*, Cambridge Studies in Advanced
  Mathematics **194**, Cambridge University Press, 2022, doi:10.1017/9781108936880.
-/

public section

universe v₁ v₂ u₁ u₂

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

section RigidSkeletal

/-- A category `C` is *rigid skeletal* (also called *gaunt*) if for every pair of objects
`x, y : C`, the canonical map `eqToIso : (x = y) → (x ≅ y)` is a bijection.

Note: under Lean's `Prop`-valued equality (with UIP), this forces `x ≅ y` to be a subsingleton
(in particular, all automorphisms are identities). True Rezk / Ahrens–Kapulkin–Shulman univalent
categories require homotopy-level identity types and are not captured by `Bijective eqToIso` in
UIP type theory. -/
@[expose]
def IsRigidSkeletal (C : Type u₁) [Category.{v₁} C] : Prop :=
  ∀ x y : C, Function.Bijective (eqToIso (C := C) (X := x) (Y := y))

/-- Unfolded characterization of `IsRigidSkeletal C` in terms of bijectivity of `eqToIso`. -/
@[grind =]
lemma isRigidSkeletal_iff (C : Type u₁) [Category.{v₁} C] :
    IsRigidSkeletal C ↔ ∀ x y : C, Function.Bijective (eqToIso (C := C) (X := x) (Y := y)) :=
  Iff.rfl

namespace IsRigidSkeletal

variable {C : Type u₁} [Category.{v₁} C]

/-- Any isomorphism `i : x ≅ y` in a rigid skeletal category yields an equality `x = y`. -/
theorem eq_of_iso (hC : IsRigidSkeletal C) {x y : C} (i : x ≅ y) : x = y := by
  obtain ⟨h, _⟩ := (hC x y).2 i
  exact h

/-- In a rigid skeletal category, `eqToIso (hC.eq_of_iso i)` recovers `i`. -/
lemma eqToIso_eq_of_iso (hC : IsRigidSkeletal C) {x y : C} (i : x ≅ y) :
    eqToIso (hC.eq_of_iso i) = i := by
  obtain ⟨h, rfl⟩ := (hC x y).2 i
  rfl

/-- In a rigid skeletal category `C`, every type of isomorphisms `x ≅ y` is a subsingleton. -/
lemma subsingleton_iso (hC : IsRigidSkeletal C) (x y : C) : Subsingleton (x ≅ y) where
  allEq i j := by
    obtain ⟨hi, rfl⟩ := (hC x y).2 i
    obtain ⟨hj, rfl⟩ := (hC x y).2 j
    rw [Subsingleton.elim hi hj]

/-- Every rigid skeletal category is skeletal. -/
theorem skeletal (hC : IsRigidSkeletal C) : Skeletal C :=
  fun _ _ ⟨i⟩ ↦ hC.eq_of_iso i

end IsRigidSkeletal

/-- Under Lean's `Prop`-valued equality, a category `C` is rigid skeletal if and only if it is
skeletal and every isomorphism type `x ≅ y` is a subsingleton. -/
theorem isRigidSkeletal_iff_skeletal_and_subsingleton_iso (C : Type u₁) [Category.{v₁} C] :
    IsRigidSkeletal C ↔ Skeletal C ∧ ∀ x y : C, Subsingleton (x ≅ y) where
  mp hC := ⟨hC.skeletal, hC.subsingleton_iso⟩
  mpr h x y :=
    ⟨fun h₁ h₂ _ ↦ Subsingleton.elim h₁ h₂, fun i ↦ ⟨h.1 ⟨i⟩, (h.2 x y).elim _ _⟩⟩

/-- A thin (posetal) category `C`, where every hom-type `x ⟶ y` is a subsingleton, is rigid
skeletal if and only if mutually comparable objects are equal. -/
theorem isRigidSkeletal_iff_of_thin (C : Type u₁) [Category.{v₁} C]
    (h_thin : ∀ x y : C, Subsingleton (x ⟶ y)) :
    IsRigidSkeletal C ↔ ∀ x y : C, (x ⟶ y) → (y ⟶ x) → x = y where
  mp hC x y f g :=
    hC.eq_of_iso ⟨f, g, (h_thin x x).elim _ _, (h_thin y y).elim _ _⟩
  mpr h_anti x y :=
    ⟨fun h₁ h₂ _ ↦ Subsingleton.elim h₁ h₂, fun i ↦
      ⟨h_anti x y i.hom i.inv, Iso.ext ((h_thin x y).elim _ _)⟩⟩

/-- Any partial order viewed as a category via `Preorder.smallCategory` is rigid skeletal. -/
theorem isRigidSkeletal_of_partialOrder (α : Type u₁) [PartialOrder α] :
    IsRigidSkeletal α := by
  rw [isRigidSkeletal_iff_of_thin α Preorder.subsingleton_hom]
  exact fun _ _ f g ↦ le_antisymm (leOfHom f) (leOfHom g)

end RigidSkeletal

namespace DisplayedCategory

open _root_.CategoryTheory.DisplayedCategory

section DisplayedIso

variable {C : Type u₁} [Category.{v₁} C] (D : _root_.CategoryTheory.DisplayedCategory C)

/-- A displayed isomorphism `ii : IsoDisp D i xx yy` over a base isomorphism `i : x ≅ y` consists
of forward and inverse displayed morphisms over `i.hom` and `i.inv` whose composites are
heterogeneously equal to the displayed identities over `i.hom_inv_id` and `i.inv_hom_id`. -/
@[ext]
structure IsoDisp {x y : C} (i : x ≅ y) (xx : D.Obj x) (yy : D.Obj y) where
  /-- The forward displayed morphism over `i.hom`. -/
  hom : D.Hom i.hom xx yy
  /-- The inverse displayed morphism over `i.inv`. -/
  inv : D.Hom i.inv yy xx
  /-- Left inverse law over `i.hom_inv_id`. -/
  hom_inv_id : D.comp hom inv ≍ D.id xx := by intros; simp
  /-- Right inverse law over `i.inv_hom_id`. -/
  inv_hom_id : D.comp inv hom ≍ D.id yy := by intros; simp

variable {D}

/-- Heterogeneous congruence for displayed composition in the left factor. -/
lemma comp_heq_left {x y z : C} {f₁ f₂ : x ⟶ y} {g : y ⟶ z}
    {xx : D.Obj x} {yy : D.Obj y} {zz : D.Obj z}
    {ff₁ : D.Hom f₁ xx yy} {ff₂ : D.Hom f₂ xx yy} (gg : D.Hom g yy zz)
    (hf : f₁ = f₂) (hff : ff₁ ≍ ff₂) :
    D.comp ff₁ gg ≍ D.comp ff₂ gg := by
  subst hf
  cases hff
  rfl

/-- Heterogeneous congruence for displayed composition in the right factor. -/
lemma comp_heq_right {x y z : C} {f : x ⟶ y} {g₁ g₂ : y ⟶ z}
    {xx : D.Obj x} {yy : D.Obj y} {zz : D.Obj z}
    (ff : D.Hom f xx yy) {gg₁ : D.Hom g₁ yy zz} {gg₂ : D.Hom g₂ yy zz}
    (hg : g₁ = g₂) (hgg : gg₁ ≍ gg₂) :
    D.comp ff gg₁ ≍ D.comp ff gg₂ := by
  subst hg
  cases hgg
  rfl

/-- The identity displayed isomorphism over `Iso.refl x`. -/
@[expose, simps hom inv]
def IsoDisp.refl {x : C} (xx : D.Obj x) : IsoDisp D (Iso.refl x) xx xx where
  hom := D.id xx
  inv := D.id xx
  hom_inv_id := D.id_comp (D.id xx)
  inv_hom_id := D.id_comp (D.id xx)

/-- The inverse of a displayed isomorphism `ii : IsoDisp D i xx yy` over `i.symm`. -/
@[expose, simps hom inv]
def IsoDisp.symm {x y : C} {i : x ≅ y} {xx : D.Obj x} {yy : D.Obj y}
    (ii : IsoDisp D i xx yy) : IsoDisp D i.symm yy xx where
  hom := ii.inv
  inv := ii.hom
  hom_inv_id := ii.inv_hom_id
  inv_hom_id := ii.hom_inv_id

/-- Composition of displayed isomorphisms over `i ≪≫ j`. -/
@[expose, simps hom inv]
def IsoDisp.trans {x y z : C} {i : x ≅ y} {j : y ≅ z}
    {xx : D.Obj x} {yy : D.Obj y} {zz : D.Obj z}
    (ii : IsoDisp D i xx yy) (jj : IsoDisp D j yy zz) : IsoDisp D (i ≪≫ j) xx zz where
  hom := D.comp ii.hom jj.hom
  inv := D.comp jj.inv ii.inv
  hom_inv_id := by
    have h_mid : D.comp (D.comp jj.hom jj.inv) ii.inv ≍ ii.inv :=
      (comp_heq_left ii.inv j.hom_inv_id jj.hom_inv_id).trans (D.id_comp ii.inv)
    have h_right : D.comp jj.hom (D.comp jj.inv ii.inv) ≍ ii.inv :=
      (D.assoc jj.hom jj.inv ii.inv).symm.trans h_mid
    have h_step : D.comp ii.hom (D.comp jj.hom (D.comp jj.inv ii.inv)) ≍ D.comp ii.hom ii.inv :=
      comp_heq_right ii.hom (by simp only [Iso.hom_inv_id_assoc]) h_right
    exact (D.assoc ii.hom jj.hom (D.comp jj.inv ii.inv)).trans (h_step.trans ii.hom_inv_id)
  inv_hom_id := by
    have h_mid : D.comp (D.comp ii.inv ii.hom) jj.hom ≍ jj.hom :=
      (comp_heq_left jj.hom i.inv_hom_id ii.inv_hom_id).trans (D.id_comp jj.hom)
    have h_right : D.comp ii.inv (D.comp ii.hom jj.hom) ≍ jj.hom :=
      (D.assoc ii.inv ii.hom jj.hom).symm.trans h_mid
    have h_step : D.comp jj.inv (D.comp ii.inv (D.comp ii.hom jj.hom)) ≍ D.comp jj.inv jj.hom :=
      comp_heq_right jj.inv (by simp only [Iso.inv_hom_id_assoc]) h_right
    exact (D.assoc jj.inv ii.inv (D.comp ii.hom jj.hom)).trans (h_step.trans jj.inv_hom_id)

variable (D)

/-- Transport a fiber equality `h : xx = yy` over `x : C` to a displayed isomorphism over
`Iso.refl x`. -/
@[expose]
def idToIsoDisp {x : C} {xx yy : D.Obj x} (h : xx = yy) :
    IsoDisp D (Iso.refl x) xx yy := by
  subst h
  exact IsoDisp.refl xx

/-- `idToIsoDisp D` on `rfl` is `IsoDisp.refl xx`. -/
@[simp]
lemma idToIsoDisp_refl {x : C} (xx : D.Obj x) (h : xx = xx) :
    idToIsoDisp D h = IsoDisp.refl xx :=
  rfl

/-- A displayed category `D` over `C` is *fiberwise rigid skeletal* if for every base object
`x : C` and displayed objects `xx, yy : D.Obj x`, the canonical map
`idToIsoDisp D : (xx = yy) → IsoDisp D (Iso.refl x) xx yy` is a bijection.

Note: under Lean's `Prop`-valued equality (with UIP), this forces every fiber `IsoDisp` over
`Iso.refl x` to be a subsingleton; true Ahrens–Lumsdaine displayed univalence requires
homotopy-level fiber identity types. -/
@[expose]
def IsRigidSkeletalDisp : Prop :=
  ∀ {x : C} (xx yy : D.Obj x),
    Function.Bijective (idToIsoDisp D (x := x) (xx := xx) (yy := yy))

/-- Unfolded characterization of `IsRigidSkeletalDisp D`. -/
@[grind =]
lemma isRigidSkeletalDisp_iff :
    IsRigidSkeletalDisp D ↔
      ∀ {x : C} (xx yy : D.Obj x),
        Function.Bijective (idToIsoDisp D (x := x) (xx := xx) (yy := yy)) :=
  Iff.rfl

namespace IsRigidSkeletalDisp

variable {D}

/-- Any displayed isomorphism `ii : IsoDisp D (Iso.refl x) xx yy` in a fiberwise rigid skeletal
displayed category yields a fiber equality `xx = yy`. -/
theorem eq_of_isoDisp (hD : IsRigidSkeletalDisp D) {x : C} {xx yy : D.Obj x}
    (ii : IsoDisp D (Iso.refl x) xx yy) : xx = yy := by
  obtain ⟨h, _⟩ := (hD xx yy).2 ii
  exact h

/-- In a fiberwise rigid skeletal displayed category, `idToIsoDisp D (hD.eq_of_isoDisp ii)`
recovers `ii`. -/
lemma idToIsoDisp_eq_of_isoDisp (hD : IsRigidSkeletalDisp D) {x : C} {xx yy : D.Obj x}
    (ii : IsoDisp D (Iso.refl x) xx yy) :
    idToIsoDisp D (hD.eq_of_isoDisp ii) = ii := by
  obtain ⟨h, rfl⟩ := (hD xx yy).2 ii
  rfl

/-- In a fiberwise rigid skeletal displayed category, `IsoDisp D (Iso.refl x) xx yy` is a
subsingleton. -/
lemma subsingleton_isoDisp_refl (hD : IsRigidSkeletalDisp D) {x : C} (xx yy : D.Obj x) :
    Subsingleton (IsoDisp D (Iso.refl x) xx yy) where
  allEq ii jj := by
    obtain ⟨h₁, rfl⟩ := (hD xx yy).2 ii
    obtain ⟨h₂, rfl⟩ := (hD xx yy).2 jj
    rw [Subsingleton.elim h₁ h₂]

end IsRigidSkeletalDisp

end DisplayedIso

section TotalCategoryRigidSkeletal

variable {C : Type u₁} [Category.{v₁} C] (D : _root_.CategoryTheory.DisplayedCategory C)

/-- Heterogeneous congruence for displayed components of propositionally equal total morphisms. -/
lemma totalHom_disp_heq_of_eq {X Y : D.TotalCategory} {f g : X ⟶ Y} (h : f = g) :
    TotalHom.disp f ≍ TotalHom.disp g := by
  subst h
  rfl

/-- Decompose an isomorphism `e : X ≅ Y` in `D.TotalCategory` into a base isomorphism
`X.base ≅ Y.base` and a displayed isomorphism over it. -/
@[expose]
def totalIsoToSigma {X Y : D.TotalCategory} (e : X ≅ Y) :
    Σ i : X.base ≅ Y.base, IsoDisp D i X.disp Y.disp :=
  ⟨⟨TotalHom.base e.hom, TotalHom.base e.inv,
      congrArg TotalHom.base e.hom_inv_id, congrArg TotalHom.base e.inv_hom_id⟩,
    ⟨TotalHom.disp e.hom, TotalHom.disp e.inv,
      totalHom_disp_heq_of_eq D e.hom_inv_id,
      totalHom_disp_heq_of_eq D e.inv_hom_id⟩⟩

/-- Assemble an isomorphism `X ≅ Y` in `D.TotalCategory` from a base isomorphism
`i : X.base ≅ Y.base` and a displayed isomorphism `ii : IsoDisp D i X.disp Y.disp`. -/
@[expose]
def sigmaToTotalIso {X Y : D.TotalCategory}
    (p : Σ i : X.base ≅ Y.base, IsoDisp D i X.disp Y.disp) : X ≅ Y where
  hom := ⟨p.1.hom, p.2.hom⟩
  inv := ⟨p.1.inv, p.2.inv⟩
  hom_inv_id := TotalCategory.hom_ext p.1.hom_inv_id p.2.hom_inv_id
  inv_hom_id := TotalCategory.hom_ext p.1.inv_hom_id p.2.inv_hom_id

/-- Canonical equivalence between isomorphisms `X ≅ Y` in `D.TotalCategory` and pairs of a base
isomorphism `i : X.base ≅ Y.base` together with a displayed isomorphism
`IsoDisp D i X.disp Y.disp`. -/
@[expose]
def totalIsoEquiv (X Y : D.TotalCategory) :
    (X ≅ Y) ≃ Σ i : X.base ≅ Y.base, IsoDisp D i X.disp Y.disp where
  toFun := totalIsoToSigma D
  invFun := sigmaToTotalIso D
  left_inv e := by
    ext; rfl
  right_inv p := by
    rcases p with ⟨i, ii⟩
    rfl

/-- If the base category `C` is rigid skeletal and `D` is fiberwise rigid skeletal, then the total
category `D.TotalCategory` is rigid skeletal. -/
theorem isRigidSkeletal_totalCategory (hC : IsRigidSkeletal C) (hD : IsRigidSkeletalDisp D) :
    IsRigidSkeletal D.TotalCategory := by
  rintro ⟨x, xx⟩ ⟨y, yy⟩
  refine ⟨fun h₁ h₂ _ ↦ Subsingleton.elim h₁ h₂, fun e ↦ ?_⟩
  rcases h_sig : totalIsoToSigma D e with ⟨i, ii⟩
  obtain ⟨rfl, rfl⟩ := (hC x y).2 i
  obtain ⟨rfl, rfl⟩ := (hD xx yy).2 ii
  refine ⟨rfl, ?_⟩
  have h_eq : sigmaToTotalIso D (totalIsoToSigma D e) = e :=
    (totalIsoEquiv D ⟨x, xx⟩ ⟨x, xx⟩).left_inv e
  rw [h_sig] at h_eq
  rw [← h_eq, eqToIso_refl]
  ext
  rfl

/-- Conversely, if the total category `D.TotalCategory` is rigid skeletal, then `D` is fiberwise
rigid skeletal. -/
theorem isRigidSkeletalDisp_of_isRigidSkeletal_totalCategory
    (hTot : IsRigidSkeletal D.TotalCategory) :
    IsRigidSkeletalDisp D := by
  intro x xx yy
  refine ⟨fun h₁ h₂ _ ↦ Subsingleton.elim h₁ h₂, fun ii ↦ ?_⟩
  let X : D.TotalCategory := ⟨x, xx⟩
  let Y : D.TotalCategory := ⟨x, yy⟩
  let e : X ≅ Y := sigmaToTotalIso D ⟨Iso.refl x, ii⟩
  obtain ⟨h, he⟩ := (hTot X Y).2 e
  have hd : xx ≍ yy := (TotalCategory.ext_iff.mp h).2
  rw [heq_eq_eq] at hd
  subst hd
  refine ⟨rfl, ?_⟩
  have h_eq : h = rfl := Subsingleton.elim h rfl
  subst h_eq
  have h_iso : e = Iso.refl X := he.symm.trans (eqToIso_refl rfl)
  have h_hom_heq : ii.hom ≍ D.id xx :=
    (TotalHom.ext_iff.mp (congrArg Iso.hom h_iso)).2
  have h_inv_heq : ii.inv ≍ D.id xx :=
    (TotalHom.ext_iff.mp (congrArg Iso.inv h_iso)).2
  rw [heq_eq_eq] at h_hom_heq h_inv_heq
  ext
  · exact h_hom_heq.symm
  · exact h_inv_heq.symm

end TotalCategoryRigidSkeletal

section SIPAndFullSubcategories

variable {C : Type u₁} [Category.{v₁} C] (D : _root_.CategoryTheory.DisplayedCategory C)

/-- Fiberwise rigid skeletal Structure Identity Principle: a displayed category `D` is fiberwise
rigid skeletal whenever vertical endomorphism types `D.Hom (𝟙 x) xx xx` are subsingletons and
mutually inverse displayed morphisms over `𝟙 x` force equality of displayed objects. -/
theorem isRigidSkeletalDisp_of_sip
    (h_sub : ∀ {x : C} (xx : D.Obj x), Subsingleton (D.Hom (𝟙 x) xx xx))
    (h_anti : ∀ {x : C} (xx yy : D.Obj x),
      D.Hom (𝟙 x) xx yy → D.Hom (𝟙 x) yy xx → xx = yy) :
    IsRigidSkeletalDisp D := by
  intro x xx yy
  refine ⟨fun h₁ h₂ _ ↦ Subsingleton.elim h₁ h₂, fun ii ↦ ?_⟩
  obtain rfl : xx = yy := h_anti xx yy ii.hom ii.inv
  exact ⟨rfl, IsoDisp.ext ((h_sub xx).elim _ _) ((h_sub xx).elim _ _)⟩

/-- Every full displayed subcategory `D.FullSub P` of a fiberwise rigid skeletal displayed category
`D` is fiberwise rigid skeletal. -/
theorem isRigidSkeletalDisp_fullSub (hD : IsRigidSkeletalDisp D)
    (P : ∀ {x : C}, D.Obj x → Prop) :
    IsRigidSkeletalDisp (D.FullSub P) := by
  intro x xx yy
  refine ⟨fun h₁ h₂ _ ↦ Subsingleton.elim h₁ h₂, fun ii ↦ ?_⟩
  let ii₀ : IsoDisp D (Iso.refl x) xx.val yy.val :=
    ⟨ii.hom, ii.inv, ii.hom_inv_id, ii.inv_hom_id⟩
  obtain ⟨h₁, hh₁⟩ := (hD xx.val yy.val).2 ii₀
  obtain rfl : xx = yy := Subtype.ext h₁
  refine ⟨rfl, ?_⟩
  have h₁_rfl : h₁ = rfl := Subsingleton.elim h₁ rfl
  subst h₁_rfl
  ext
  · exact (congrArg IsoDisp.hom hh₁ : D.id xx.val = ii.hom)
  · exact (congrArg IsoDisp.inv hh₁ : D.id xx.val = ii.inv)

variable (C)

/-- For any predicate `P : C → Prop`, the full displayed subcategory `fullSubOverBase C P` over `C`
is fiberwise rigid skeletal. -/
theorem isRigidSkeletalDisp_fullSubOverBase (P : C → Prop) :
    IsRigidSkeletalDisp (fullSubOverBase C P) := by
  refine isRigidSkeletalDisp_of_sip (fullSubOverBase C P) ?_ ?_
  · intro x xx
    rw [fullSubOverBase_hom_def]
    infer_instance
  · intro x xx yy _ _
    exact Subsingleton.elim (α := PLift (P x)) xx yy

/-- If `C` is rigid skeletal, then for every predicate `P : C → Prop` the total category
`(fullSubOverBase C P).TotalCategory` is rigid skeletal. -/
theorem isRigidSkeletal_totalCategory_fullSubOverBase (hC : IsRigidSkeletal C) (P : C → Prop) :
    IsRigidSkeletal (fullSubOverBase C P).TotalCategory :=
  isRigidSkeletal_totalCategory (fullSubOverBase C P) hC
    (isRigidSkeletalDisp_fullSubOverBase C P)

end SIPAndFullSubcategories

end DisplayedCategory

end PaperLib.CategoryTheory
