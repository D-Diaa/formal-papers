/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.DifferentialBundle

/-!
# Anchored Bundles and Prolongations in Tangent Categories

This module formalizes **anchored bundles**, their morphisms and category structure, canonical
tangent and trivial anchored bundle constructions, **first and second prolongations** (together
with the generalized lift and the two canonical lift structures on the first prolongation), and
explicit positive and negative sharpness witnesses in `AddCommGrpCat.{u}`, following Mackenzie
(2005) and MacAdam (Ch. 3, §3.4).

## Main declarations

* `PaperLib.CategoryTheory.TangentCategory.AnchoredBundle`, `AnchoredBundle.anchorHom`,
  `AnchoredBundle.zero_anchor`: anchored bundles `(A, anchor)` over a differential bundle, viewing
  the anchor as a differential bundle morphism over `𝟙 base`, and zero-section compatibility.
* `PaperLib.CategoryTheory.TangentCategory.AnchoredBundle.Hom`, `AnchoredBundle.instCategory`,
  `AnchoredBundle.toDifferentialBundleFunctor`, `AnchoredBundle.totalFunctor`,
  `AnchoredBundle.baseFunctor`: anchored bundle morphisms, the category `AnchoredBundle C`, and
  its forgetful functors (`toDifferentialBundleFunctor` and `totalFunctor` are faithful and
  reflect isomorphisms).
* `PaperLib.CategoryTheory.TangentCategory.tangentAnchoredBundle`,
  `PaperLib.CategoryTheory.TangentCategory.tangentAnchoredBundleFunctor`,
  `PaperLib.CategoryTheory.TangentCategory.trivialAnchorBundle`,
  `PaperLib.CategoryTheory.TangentCategory.trivialAnchorFunctor`,
  `PaperLib.CategoryTheory.TangentCategory.baseAdjTangentAnchoredBundle`: canonical tangent and
  trivial anchored bundles, their fully faithful embeddings into `AnchoredBundle C`, and the
  reflection adjunction `AnchoredBundle.baseFunctor C ⊣ tangentAnchoredBundleFunctor C`.
* `PaperLib.CategoryTheory.TangentCategory.FirstProlongation`, `FirstProlongation.lift`,
  `FirstProlongation.map`, `FirstProlongation.genLift`, `FirstProlongation.liftOne`,
  `FirstProlongation.liftTwo`, `FirstProlongation.genLift_liftOne`,
  `PaperLib.CategoryTheory.TangentCategory.SecondProlongation`, `SecondProlongation.lift`,
  `SecondProlongation.map`, `PaperLib.CategoryTheory.TangentCategory.tangentFirstProlongation`,
  `PaperLib.CategoryTheory.TangentCategory.tangentSecondProlongation`: first and second
  `T`-pullback prolongations, induced prolongation maps, the generalized lift `genLift`, the two
  canonical lifts `liftOne` and `liftTwo` on the first prolongation, and canonical prolongations of
  `tangentAnchoredBundle X`.
* `PaperLib.CategoryTheory.TangentCategory.intTangentAnchoredBundle`,
  `PaperLib.CategoryTheory.TangentCategory.intTangentFirstProlongation`,
  `PaperLib.CategoryTheory.TangentCategory.intTangentSecondProlongation`,
  `PaperLib.CategoryTheory.TangentCategory.intTangentAnchoredBundle_nontrivial`,
  `PaperLib.CategoryTheory.TangentCategory.not_anchor_comm_proj_zero_intTangentAnchoredBundle`,
  `PaperLib.CategoryTheory.TangentCategory.zero_anchor_lift_comm_not_anchor_proj`:
  universe-polymorphic non-degenerate positive witness (with inhabited first and second
  prolongations) and sharpness witnesses in `AddCommGrpCat.{u}`.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge Univ. Press, 2005.
* B. MacAdam, *Vector Bundles in Tangent Categories* (Ch. 3, §3.4: anchored bundles and
  prolongations).
-/

public section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.TangentCategory
open PaperLib.CategoryTheory.Functor (iter)

namespace PaperLib.CategoryTheory.TangentCategory

section AnchoredBundleSection

/-- An *anchored bundle* in a tangent category `C` is a differential bundle
`toDifferentialBundle` equipped with an anchor morphism `anchor : total ⟶ T.obj base` that is
a morphism of differential bundles over `𝟙 base`. -/
structure AnchoredBundle (C : Type u) [Category.{v} C] [TangentCategory C] :
    Type max u v extends DifferentialBundle C where
  /-- The anchor morphism `anchor : E ⟶ T M` from the total object to the tangent bundle of
  the base. -/
  anchor : toDifferentialBundle.total ⟶ T.obj toDifferentialBundle.base
  /-- Linearity of `anchor`: `anchor` commutes with the vertical lift maps `liftMap` and
  `ℓ.app base`. -/
  anchor_lift_comm :
    toDifferentialBundle.liftMap ≫ T.map anchor = anchor ≫ ℓ.app toDifferentialBundle.base
  /-- Bundle projection compatibility: `anchor` commutes with `p.app base` and `proj` over
  `𝟙 base`. -/
  anchor_proj : anchor ≫ p.app toDifferentialBundle.base = toDifferentialBundle.proj

namespace AnchoredBundle

variable {C : Type u} [Category.{v} C] [TangentCategory C]

attribute [reassoc] anchor_lift_comm
attribute [reassoc (attr := simp)] anchor_proj

/-- View the anchor of `A : AnchoredBundle C` as a differential bundle morphism
`A.toDifferentialBundle ⟶ tangentDifferentialBundle A.base`. -/
@[expose]
def anchorHom (A : AnchoredBundle C) :
    A.toDifferentialBundle ⟶ tangentDifferentialBundle A.base where
  f := A.anchor
  lift_comm := A.anchor_lift_comm

@[simp]
theorem anchorHom_f (A : AnchoredBundle C) : A.anchorHom.f = A.anchor := rfl

@[simp]
theorem anchorHom_baseHom (A : AnchoredBundle C) : A.anchorHom.baseHom = 𝟙 A.base := by
  symm
  apply A.anchorHom.eq_baseHom_of_proj
  change A.anchor ≫ p.app A.base = A.proj ≫ 𝟙 A.base
  rw [A.anchor_proj, Category.comp_id]

/-- For any anchored bundle `A`, the zero section intertwines `A.anchor` with `zero.app A.base`. -/
@[reassoc (attr := simp)]
theorem zero_anchor (A : AnchoredBundle C) :
    A.zero ≫ A.anchor = zero.app A.base := by
  have hz : A.zero ≫ A.anchor = A.anchorHom.baseHom ≫ zero.app A.base := A.anchorHom.zero_comm
  rw [anchorHom_baseHom] at hz
  dsimp at hz
  rw [Category.id_comp] at hz
  exact hz

/-- Composing the natural idempotent `A.proj ≫ A.zero` with `A.anchor` yields
`A.proj ≫ zero.app A.base`. -/
@[reassoc]
theorem proj_zero_anchor (A : AnchoredBundle C) :
    (A.proj ≫ A.zero) ≫ A.anchor = A.proj ≫ zero.app A.base := by
  rw [Category.assoc, A.zero_anchor]

/-- A morphism of anchored bundles `A ⟶ B` in `C` is a morphism of their underlying differential
bundles commuting with the anchor maps over the induced base morphism. -/
structure Hom (A B : AnchoredBundle C) extends
    DifferentialBundle.Hom A.toDifferentialBundle B.toDifferentialBundle where
  /-- Compatibility of the morphism with the anchor maps over `toHom.baseHom`. -/
  anchor_comm : f ≫ B.anchor = A.anchor ≫ T.map toHom.baseHom

attribute [reassoc] Hom.anchor_comm

/-- Extensionality for `AnchoredBundle.Hom` via the underlying total-space morphism. -/
@[ext]
theorem Hom.ext {A B : AnchoredBundle C} {φ ψ : Hom A B} (h : φ.f = ψ.f) : φ = ψ := by
  cases φ
  cases ψ
  congr 1
  exact PreDifferentialBundle.Hom.ext h

/-- Extensionality for `AnchoredBundle.Hom` via the underlying differential bundle morphism. -/
theorem Hom.ext_toHom {A B : AnchoredBundle C} {φ ψ : Hom A B} (h : φ.toHom = ψ.toHom) :
    φ = ψ :=
  Hom.ext (congrArg PreDifferentialBundle.Hom.f h)

/-- Category structure on `AnchoredBundle C`. -/
instance instCategory : Category.{v} (AnchoredBundle C) where
  Hom := Hom
  id A : Hom A A :=
    { toHom := (𝟙 A.toDifferentialBundle : A.toDifferentialBundle ⟶ A.toDifferentialBundle)
      anchor_comm := by
        change 𝟙 A.total ≫ A.anchor =
          A.anchor ≫ T.map (𝟙 A.toDifferentialBundle : A.toDifferentialBundle ⟶ _).baseHom
        rw [DifferentialBundle.id_baseHom, T.map_id, Category.id_comp, Category.comp_id] }
  comp {A B D} (φ : Hom A B) (ψ : Hom B D) : Hom A D :=
    { toHom := (φ.toHom ≫ ψ.toHom : A.toDifferentialBundle ⟶ D.toDifferentialBundle)
      anchor_comm := by
        change (φ.f ≫ ψ.f) ≫ D.anchor =
          A.anchor ≫ T.map ((φ.toHom ≫ ψ.toHom : A.toDifferentialBundle ⟶ _).baseHom)
        rw [DifferentialBundle.comp_baseHom, T.map_comp, Category.assoc, ψ.anchor_comm,
          φ.anchor_comm_assoc] }
  id_comp φ := Hom.ext (Category.id_comp φ.f)
  comp_id φ := Hom.ext (Category.comp_id φ.f)
  assoc φ ψ χ := Hom.ext (Category.assoc φ.f ψ.f χ.f)

/-- Extensionality for morphisms in `AnchoredBundle C` via their total-space maps. -/
@[ext]
theorem ext {A B : AnchoredBundle C} {φ ψ : A ⟶ B} (h : φ.f = ψ.f) : φ = ψ := Hom.ext h

@[simp, grind =]
theorem id_toHom (A : AnchoredBundle C) :
    (𝟙 A : A ⟶ A).toHom =
      (𝟙 A.toDifferentialBundle : A.toDifferentialBundle ⟶ A.toDifferentialBundle) := rfl

@[simp, grind =]
theorem comp_toHom {A B D : AnchoredBundle C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ).toHom =
      (φ.toHom ≫ ψ.toHom : A.toDifferentialBundle ⟶ D.toDifferentialBundle) := rfl

@[simp, grind =]
theorem id_f (A : AnchoredBundle C) : (𝟙 A : A ⟶ A).f = 𝟙 A.total := rfl

@[simp, grind =]
theorem comp_f {A B D : AnchoredBundle C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ).f = φ.f ≫ ψ.f := rfl

theorem id_baseHom (A : AnchoredBundle C) :
    (𝟙 A : A ⟶ A).baseHom = 𝟙 A.base :=
  DifferentialBundle.id_baseHom A.toDifferentialBundle

theorem comp_baseHom {A B D : AnchoredBundle C} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ).baseHom = φ.baseHom ≫ ψ.baseHom :=
  DifferentialBundle.comp_baseHom φ.toHom ψ.toHom

private theorem isIso_of_isIso_f {A B : AnchoredBundle C} (φ : A ⟶ B) [IsIso φ.f] :
    IsIso φ := by
  let ψ : B.toDifferentialBundle ⟶ A.toDifferentialBundle :=
    { f := inv φ.f
      lift_comm := by
        rw [IsIso.eq_inv_comp, ← PreDifferentialBundle.Hom.lift_comm_assoc, ← T.map_comp]
        simp }
  have hhom : φ.f ≫ ψ.f = 𝟙 A.total := IsIso.hom_inv_id φ.f
  have hinv : ψ.f ≫ φ.f = 𝟙 B.total := IsIso.inv_hom_id φ.f
  have hbase : φ.baseHom ≫ ψ.baseHom = 𝟙 A.base := by
    rw [← DifferentialBundle.comp_baseHom]
    have hcomp : (φ.toHom ≫ ψ : A.toDifferentialBundle ⟶ A.toDifferentialBundle) =
        𝟙 A.toDifferentialBundle := DifferentialBundle.ext hhom
    rw [hcomp, DifferentialBundle.id_baseHom]
  have hanc : ψ.f ≫ A.anchor = B.anchor ≫ T.map ψ.baseHom := by
    calc
      ψ.f ≫ A.anchor
          = ψ.f ≫ A.anchor ≫ 𝟙 (T.obj A.base) := by rw [Category.comp_id]
      _ = ψ.f ≫ A.anchor ≫ T.map (φ.baseHom ≫ ψ.baseHom) := by rw [hbase, T.map_id]
      _ = ψ.f ≫ (A.anchor ≫ T.map φ.baseHom) ≫ T.map ψ.baseHom := by
            rw [T.map_comp, Category.assoc]
      _ = (ψ.f ≫ φ.f) ≫ B.anchor ≫ T.map ψ.baseHom := by
            rw [← φ.anchor_comm, Category.assoc, Category.assoc]
      _ = B.anchor ≫ T.map ψ.baseHom := by rw [hinv, Category.id_comp]
  exact ⟨⟨{ toHom := ψ, anchor_comm := hanc }, ext hhom, ext hinv⟩⟩

variable (C) in
/-- The forgetful functor `AnchoredBundle C ⥤ DifferentialBundle C`. -/
@[expose]
def toDifferentialBundleFunctor : AnchoredBundle C ⥤ DifferentialBundle C where
  obj A := A.toDifferentialBundle
  map φ := φ.toHom

@[simp]
theorem toDifferentialBundleFunctor_obj (A : AnchoredBundle C) :
    (toDifferentialBundleFunctor C).obj A = A.toDifferentialBundle := rfl

@[simp]
theorem toDifferentialBundleFunctor_map {A B : AnchoredBundle C} (φ : A ⟶ B) :
    (toDifferentialBundleFunctor C).map φ = φ.toHom := rfl

instance instFaithfulToDifferentialBundleFunctor : (toDifferentialBundleFunctor C).Faithful where
  map_injective h := ext (congrArg PreDifferentialBundle.Hom.f h)

instance instReflectsIsomorphismsToDifferentialBundleFunctor :
    (toDifferentialBundleFunctor C).ReflectsIsomorphisms where
  reflects {_ _} φ h := by
    let _ : IsIso ((toDifferentialBundleFunctor C).map φ) := h
    have _ : IsIso φ.f :=
      (DifferentialBundle.totalFunctor C).map_isIso ((toDifferentialBundleFunctor C).map φ)
    exact isIso_of_isIso_f φ

variable (C) in
/-- The forgetful functor `AnchoredBundle C ⥤ C` sending an anchored bundle to its total object. -/
@[expose]
def totalFunctor : AnchoredBundle C ⥤ C where
  obj A := A.total
  map φ := φ.f

@[simp]
theorem totalFunctor_obj (A : AnchoredBundle C) :
    (totalFunctor C).obj A = A.total := rfl

@[simp]
theorem totalFunctor_map {A B : AnchoredBundle C} (φ : A ⟶ B) :
    (totalFunctor C).map φ = φ.f := rfl

theorem totalFunctor_eq_comp :
    totalFunctor C = toDifferentialBundleFunctor C ⋙ DifferentialBundle.totalFunctor C := rfl

instance instFaithfulTotalFunctor : (totalFunctor C).Faithful where
  map_injective h := ext h

instance instReflectsIsomorphismsTotalFunctor : (totalFunctor C).ReflectsIsomorphisms where
  reflects {_ _} φ h :=
    let _ : IsIso φ.f := h
    isIso_of_isIso_f φ

variable (C) in
/-- The forgetful functor `AnchoredBundle C ⥤ C` sending an anchored bundle to its base object. -/
@[expose]
def baseFunctor : AnchoredBundle C ⥤ C where
  obj A := A.base
  map φ := φ.baseHom

@[simp]
theorem baseFunctor_obj (A : AnchoredBundle C) :
    (baseFunctor C).obj A = A.base := rfl

@[simp]
theorem baseFunctor_map {A B : AnchoredBundle C} (φ : A ⟶ B) :
    (baseFunctor C).map φ = φ.baseHom := rfl

theorem baseFunctor_eq_comp :
    baseFunctor C = toDifferentialBundleFunctor C ⋙ DifferentialBundle.baseFunctor C := rfl

end AnchoredBundle

end AnchoredBundleSection

section CanonicalAnchoredBundles

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- The canonical tangent anchored bundle `(T X, p_X, zero_X, ℓ_X, 𝟙 (T X))` of `X : C`. -/
@[expose]
def tangentAnchoredBundle (X : C) : AnchoredBundle C where
  toDifferentialBundle := tangentDifferentialBundle X
  anchor := 𝟙 (T.obj X)
  anchor_lift_comm := by
    change ℓ.app X ≫ T.map (𝟙 (T.obj X)) = 𝟙 (T.obj X) ≫ ℓ.app X
    rw [T.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  anchor_proj := by
    change 𝟙 (T.obj X) ≫ p.app X = p.app X
    exact Category.id_comp (p.app X)

@[simp]
theorem tangentAnchoredBundle_toDifferentialBundle (X : C) :
    (tangentAnchoredBundle X).toDifferentialBundle = tangentDifferentialBundle X := rfl

@[simp]
theorem tangentAnchoredBundle_anchor (X : C) :
    (tangentAnchoredBundle X).anchor = 𝟙 (T.obj X) := rfl

@[simp]
theorem tangentAnchoredBundle_total (X : C) :
    (tangentAnchoredBundle X).total = T.obj X := rfl

@[simp]
theorem tangentAnchoredBundle_liftMap (X : C) :
    (tangentAnchoredBundle X).liftMap = ℓ.app X := rfl

@[simp]
theorem tangentAnchoredBundle_base (X : C) :
    (tangentAnchoredBundle X).base = X := rfl

@[simp]
theorem tangentAnchoredBundle_proj (X : C) :
    (tangentAnchoredBundle X).proj = p.app X := rfl

@[simp]
theorem tangentAnchoredBundle_zero (X : C) :
    (tangentAnchoredBundle X).zero = zero.app X := rfl

@[simp]
theorem tangentAnchoredBundle_two (X : C) :
    (tangentAnchoredBundle X).two = T₂.obj X := rfl

@[simp]
theorem tangentAnchoredBundle_fst (X : C) :
    (tangentAnchoredBundle X).fst = π₀.app X := rfl

@[simp]
theorem tangentAnchoredBundle_snd (X : C) :
    (tangentAnchoredBundle X).snd = π₁.app X := rfl

variable (C) in
/-- The fully faithful functor `C ⥤ AnchoredBundle C` sending each object `X` to
`tangentAnchoredBundle X`. -/
@[expose]
def tangentAnchoredBundleFunctor : C ⥤ AnchoredBundle C where
  obj := tangentAnchoredBundle
  map f :=
    { toHom := (tangentDifferentialBundleFunctor C).map f
      anchor_comm := by
        change T.map f ≫ 𝟙 (T.obj _) =
          𝟙 (T.obj _) ≫ T.map ((tangentDifferentialBundleFunctor C).map f).baseHom
        rw [tangentDifferentialBundleFunctor_map_baseHom f, Category.comp_id, Category.id_comp]
        rfl }
  map_id X := AnchoredBundle.ext (T.map_id X)
  map_comp f g := AnchoredBundle.ext (T.map_comp f g)

@[simp]
theorem tangentAnchoredBundleFunctor_obj (X : C) :
    (tangentAnchoredBundleFunctor C).obj X = tangentAnchoredBundle X := rfl

@[simp]
theorem tangentAnchoredBundleFunctor_map_f {X Y : C} (f : X ⟶ Y) :
    ((tangentAnchoredBundleFunctor C).map f).f = T.map f := rfl

@[simp]
theorem tangentAnchoredBundleFunctor_map_baseHom {X Y : C} (f : X ⟶ Y) :
    ((tangentAnchoredBundleFunctor C).map f).baseHom = f :=
  tangentDifferentialBundleFunctor_map_baseHom f

theorem tangentAnchoredBundleFunctor_comp_toDifferentialBundleFunctor :
    tangentAnchoredBundleFunctor C ⋙ AnchoredBundle.toDifferentialBundleFunctor C =
      tangentDifferentialBundleFunctor C := rfl

theorem tangentAnchoredBundleFunctor_comp_baseFunctor :
    tangentAnchoredBundleFunctor C ⋙ AnchoredBundle.baseFunctor C = 𝟭 C := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {X Y} f ↦ ?_)
  change ((tangentAnchoredBundleFunctor C).map f).baseHom = eqToHom rfl ≫ (𝟭 C).map f ≫ eqToHom rfl
  rw [tangentAnchoredBundleFunctor_map_baseHom, eqToHom_refl, eqToHom_refl, Functor.id_map,
    Category.comp_id, Category.id_comp]

instance instFaithfulTangentAnchoredBundleFunctor : (tangentAnchoredBundleFunctor C).Faithful where
  map_injective {X Y f g} h := by
    have hb := congrArg (fun φ : tangentAnchoredBundle X ⟶ tangentAnchoredBundle Y ↦ φ.baseHom) h
    exact (tangentAnchoredBundleFunctor_map_baseHom f).symm.trans
      (hb.trans (tangentAnchoredBundleFunctor_map_baseHom g))

instance instFullTangentAnchoredBundleFunctor : (tangentAnchoredBundleFunctor C).Full where
  map_surjective {X Y} φ := by
    let φ' : tangentAnchoredBundle X ⟶ tangentAnchoredBundle Y := φ
    refine ⟨φ'.baseHom, AnchoredBundle.ext ?_⟩
    have h : φ'.f ≫ 𝟙 (T.obj Y) = 𝟙 (T.obj X) ≫ T.map φ'.baseHom := φ'.anchor_comm
    exact ((Category.comp_id φ'.f).symm.trans (h.trans (Category.id_comp _))).symm

/-- Any morphism `g : A.base ⟶ X` induces a canonical anchored bundle morphism
`A ⟶ tangentAnchoredBundle X` given on total objects by `A.anchor ≫ T.map g`. -/
@[expose]
def AnchoredBundle.toTangentAnchoredBundle (A : AnchoredBundle C) {X : C} (g : A.base ⟶ X) :
    A ⟶ tangentAnchoredBundle X where
  f := A.anchor ≫ T.map g
  lift_comm := by
    change A.liftMap ≫ T.map (A.anchor ≫ T.map g) = (A.anchor ≫ T.map g) ≫ ℓ.app X
    rw [T.map_comp, A.anchor_lift_comm_assoc, Category.assoc]
    exact congrArg (A.anchor ≫ ·) (ℓ.naturality g).symm
  anchor_comm := by
    change (A.anchor ≫ T.map g) ≫ 𝟙 (T.obj X) =
      A.anchor ≫ T.map (A.zero ≫ (A.anchor ≫ T.map g) ≫ p.app X)
    have hp : T.map g ≫ p.app X = p.app A.base ≫ g := by simp
    have hbase : A.zero ≫ (A.anchor ≫ T.map g) ≫ p.app X = g := by
      rw [Category.assoc A.anchor (T.map g) (p.app X), hp, ← Category.assoc, A.zero_anchor,
        zero_proj_assoc]
    rw [hbase, Category.comp_id]

@[simp]
theorem AnchoredBundle.toTangentAnchoredBundle_f (A : AnchoredBundle C) {X : C} (g : A.base ⟶ X) :
    (A.toTangentAnchoredBundle g).f = A.anchor ≫ T.map g := rfl

@[simp]
theorem AnchoredBundle.toTangentAnchoredBundle_baseHom (A : AnchoredBundle C) {X : C}
    (g : A.base ⟶ X) :
    (A.toTangentAnchoredBundle g).baseHom = g := by
  change A.zero ≫ (A.anchor ≫ T.map g) ≫ p.app X = g
  have hp : T.map g ≫ p.app X = p.app A.base ≫ g := by simp
  rw [Category.assoc A.anchor (T.map g) (p.app X), hp, ← Category.assoc, A.zero_anchor,
    zero_proj_assoc]

variable (C) in
/-- The reflection adjunction `AnchoredBundle.baseFunctor C ⊣ tangentAnchoredBundleFunctor C`
exhibiting `C` as a reflective subcategory of `AnchoredBundle C`, with unit `A.anchor`. -/
@[expose]
def baseAdjTangentAnchoredBundle :
    AnchoredBundle.baseFunctor C ⊣ tangentAnchoredBundleFunctor C where
  unit :=
    { app := fun A ↦ (A.toTangentAnchoredBundle (𝟙 A.base) :
        (𝟭 (AnchoredBundle C)).obj A ⟶
          (AnchoredBundle.baseFunctor C ⋙ tangentAnchoredBundleFunctor C).obj A)
      naturality := fun {A B} φ ↦ by
        ext
        dsimp
        change φ.f ≫ B.anchor ≫ T.map (𝟙 B.base) =
          (A.anchor ≫ T.map (𝟙 A.base)) ≫ T.map φ.baseHom
        rw [T.map_id, T.map_id, Category.comp_id, Category.comp_id]
        exact φ.anchor_comm }
  counit :=
    { app := fun X ↦
        (𝟙 X : (tangentAnchoredBundleFunctor C ⋙ AnchoredBundle.baseFunctor C).obj X ⟶
          (𝟭 C).obj X)
      naturality := fun {X Y} f ↦ by
        change ((tangentAnchoredBundleFunctor C).map f).baseHom ≫ 𝟙 Y = 𝟙 X ≫ f
        rw [tangentAnchoredBundleFunctor_map_baseHom]
        exact (Category.comp_id f).trans (Category.id_comp f).symm }
  left_triangle_components A := by
    change (A.toTangentAnchoredBundle (𝟙 A.base)).baseHom ≫ 𝟙 A.base = 𝟙 A.base
    rw [AnchoredBundle.toTangentAnchoredBundle_baseHom]
    exact Category.comp_id (𝟙 A.base)
  right_triangle_components X := by
    ext
    change ((tangentAnchoredBundle X).toTangentAnchoredBundle
        (𝟙 (tangentAnchoredBundle X).base)).f ≫
      ((tangentAnchoredBundleFunctor C).map (𝟙 X)).f = 𝟙 (T.obj X)
    rw [AnchoredBundle.toTangentAnchoredBundle_f, tangentAnchoredBundle_anchor,
      tangentAnchoredBundleFunctor_map_f]
    change (𝟙 (T.obj X) ≫ T.map (𝟙 X)) ≫ T.map (𝟙 X) = 𝟙 (T.obj X)
    rw [T.map_id]
    exact (Category.comp_id _).trans (Category.comp_id _)

/-- Equip any differential bundle `E` with the trivial anchor `E.proj ≫ zero.app E.base`. -/
@[expose]
def trivialAnchorBundle (E : DifferentialBundle C) : AnchoredBundle C where
  toDifferentialBundle := E
  anchor := E.proj ≫ zero.app E.base
  anchor_lift_comm := by
    rw [T.map_comp, E.liftMap_map_proj_assoc, Category.assoc, zero_ℓ E.base]
  anchor_proj := by
    rw [Category.assoc, zero_proj E.base, Category.comp_id]

@[simp]
theorem trivialAnchorBundle_toDifferentialBundle (E : DifferentialBundle C) :
    (trivialAnchorBundle E).toDifferentialBundle = E := rfl

@[simp]
theorem trivialAnchorBundle_anchor (E : DifferentialBundle C) :
    (trivialAnchorBundle E).anchor = E.proj ≫ zero.app E.base := rfl

@[simp]
theorem trivialAnchorBundle_total (E : DifferentialBundle C) :
    (trivialAnchorBundle E).total = E.total := rfl

@[simp]
theorem trivialAnchorBundle_liftMap (E : DifferentialBundle C) :
    (trivialAnchorBundle E).liftMap = E.liftMap := rfl

@[simp]
theorem trivialAnchorBundle_base (E : DifferentialBundle C) :
    (trivialAnchorBundle E).base = E.base := rfl

@[simp]
theorem trivialAnchorBundle_proj (E : DifferentialBundle C) :
    (trivialAnchorBundle E).proj = E.proj := rfl

@[simp]
theorem trivialAnchorBundle_zero (E : DifferentialBundle C) :
    (trivialAnchorBundle E).zero = E.zero := rfl

@[simp]
theorem trivialAnchorBundle_two (E : DifferentialBundle C) :
    (trivialAnchorBundle E).two = E.two := rfl

@[simp]
theorem trivialAnchorBundle_fst (E : DifferentialBundle C) :
    (trivialAnchorBundle E).fst = E.fst := rfl

@[simp]
theorem trivialAnchorBundle_snd (E : DifferentialBundle C) :
    (trivialAnchorBundle E).snd = E.snd := rfl

variable (C) in
/-- The fully faithful functor `DifferentialBundle C ⥤ AnchoredBundle C` equipping each
differential bundle with the trivial anchor `E.proj ≫ zero.app E.base`. -/
@[expose]
def trivialAnchorFunctor : DifferentialBundle C ⥤ AnchoredBundle C where
  obj := trivialAnchorBundle
  map {E F} φ :=
    { toHom := φ
      anchor_comm := by
        change φ.f ≫ (F.proj ≫ zero.app F.base) = (E.proj ≫ zero.app E.base) ≫ T.map φ.baseHom
        have hz : φ.baseHom ≫ zero.app F.base = zero.app E.base ≫ T.map φ.baseHom :=
          zero.naturality φ.baseHom
        rw [φ.proj_comm_assoc, Category.assoc, hz] }
  map_id E := AnchoredBundle.ext (DifferentialBundle.id_f E)
  map_comp φ ψ := AnchoredBundle.ext (DifferentialBundle.comp_f φ ψ)

@[simp]
theorem trivialAnchorFunctor_obj (E : DifferentialBundle C) :
    (trivialAnchorFunctor C).obj E = trivialAnchorBundle E := rfl

@[simp]
theorem trivialAnchorFunctor_map_f {E F : DifferentialBundle C} (φ : E ⟶ F) :
    ((trivialAnchorFunctor C).map φ).f = φ.f := rfl

@[simp]
theorem trivialAnchorFunctor_map_baseHom {E F : DifferentialBundle C} (φ : E ⟶ F) :
    ((trivialAnchorFunctor C).map φ).baseHom = φ.baseHom := rfl

theorem trivialAnchorFunctor_comp_toDifferentialBundleFunctor :
    trivialAnchorFunctor C ⋙ AnchoredBundle.toDifferentialBundleFunctor C =
      𝟭 (DifferentialBundle C) := rfl

instance instFaithfulTrivialAnchorFunctor : (trivialAnchorFunctor C).Faithful where
  map_injective {E F _ _} h :=
    DifferentialBundle.ext
      (congrArg (fun α : trivialAnchorBundle E ⟶ trivialAnchorBundle F ↦ α.f) h)

instance instFullTrivialAnchorFunctor : (trivialAnchorFunctor C).Full where
  map_surjective ψ := ⟨ψ.toHom, AnchoredBundle.ext rfl⟩

end CanonicalAnchoredBundles

section Prolongations

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- A *first prolongation* of an anchored bundle `A : AnchoredBundle C` is a `T`-pullback
`(obj, fst, snd)` of `A.anchor : A.total ⟶ T.obj A.base` and
`T.map A.proj : T.obj A.total ⟶ T.obj A.base`. -/
structure FirstProlongation (A : AnchoredBundle C) : Type max u v where
  /-- The total object of the first prolongation. -/
  obj : C
  /-- The first pullback projection `obj ⟶ A.total`. -/
  fst : obj ⟶ A.total
  /-- The second pullback projection `obj ⟶ T.obj A.total`. -/
  snd : obj ⟶ T.obj A.total
  /-- Witness that `(obj, fst, snd)` is a pullback of `A.anchor` and `T.map A.proj`. -/
  isPullback : IsPullback fst snd A.anchor (T.map A.proj)
  /-- Every iterate `iter T k` preserves the pullback square `isPullback`. -/
  preservesPullback : ∀ k : ℕ, IsPullback ((iter T k).map fst) ((iter T k).map snd)
    ((iter T k).map A.anchor) ((iter T k).map (T.map A.proj))

namespace FirstProlongation

variable {A : AnchoredBundle C}

/-- Commutativity of the first prolongation pullback square:
`P.fst ≫ A.anchor = P.snd ≫ T.map A.proj`. -/
@[reassoc]
theorem w (P : FirstProlongation A) :
    P.fst ≫ A.anchor = P.snd ≫ T.map A.proj := P.isPullback.w

/-- The tangent functor `T` preserves the pullback square of `P : FirstProlongation A`. -/
theorem preservesPullback_one (P : FirstProlongation A) :
    IsPullback (T.map P.fst) (T.map P.snd) (T.map A.anchor) (T.map (T.map A.proj)) :=
  P.preservesPullback 1

/-- Universal lift into the first prolongation `P : FirstProlongation A`. -/
@[expose]
noncomputable def lift (P : FirstProlongation A) {W : C} (u : W ⟶ A.total) (v : W ⟶ T.obj A.total)
    (h : u ≫ A.anchor = v ≫ T.map A.proj) : W ⟶ P.obj :=
  P.isPullback.lift u v h

theorem lift_def (P : FirstProlongation A) {W : C} (u : W ⟶ A.total) (v : W ⟶ T.obj A.total)
    (h : u ≫ A.anchor = v ≫ T.map A.proj) :
    P.lift u v h = P.isPullback.lift u v h := rfl

@[reassoc (attr := simp)]
theorem lift_fst (P : FirstProlongation A) {W : C} (u : W ⟶ A.total) (v : W ⟶ T.obj A.total)
    (h : u ≫ A.anchor = v ≫ T.map A.proj) :
    P.lift u v h ≫ P.fst = u :=
  P.isPullback.lift_fst u v h

@[reassoc (attr := simp)]
theorem lift_snd (P : FirstProlongation A) {W : C} (u : W ⟶ A.total) (v : W ⟶ T.obj A.total)
    (h : u ≫ A.anchor = v ≫ T.map A.proj) :
    P.lift u v h ≫ P.snd = v :=
  P.isPullback.lift_snd u v h

/-- Extensionality for morphisms into `P.obj` via `P.fst` and `P.snd`. -/
theorem hom_ext (P : FirstProlongation A) {W : C} {f g : W ⟶ P.obj}
    (h0 : f ≫ P.fst = g ≫ P.fst) (h1 : f ≫ P.snd = g ≫ P.snd) : f = g :=
  P.isPullback.hom_ext h0 h1

/-- Induced morphism `PA.obj ⟶ PB.obj` between first prolongations associated with an anchored
bundle morphism `φ : A ⟶ B`. -/
@[expose]
noncomputable def map {A B : AnchoredBundle C} (φ : A ⟶ B) (PA : FirstProlongation A)
    (PB : FirstProlongation B) : PA.obj ⟶ PB.obj :=
  PB.lift (PA.fst ≫ φ.f) (PA.snd ≫ T.map φ.f) (by
    rw [Category.assoc, φ.anchor_comm, PA.w_assoc, ← T.map_comp, ← φ.proj_comm, T.map_comp,
      Category.assoc])

@[reassoc (attr := simp)]
theorem map_fst {A B : AnchoredBundle C} (φ : A ⟶ B) (PA : FirstProlongation A)
    (PB : FirstProlongation B) :
    map φ PA PB ≫ PB.fst = PA.fst ≫ φ.f :=
  PB.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem map_snd {A B : AnchoredBundle C} (φ : A ⟶ B) (PA : FirstProlongation A)
    (PB : FirstProlongation B) :
    map φ PA PB ≫ PB.snd = PA.snd ≫ T.map φ.f :=
  PB.lift_snd _ _ _

@[simp]
theorem map_id (PA : FirstProlongation A) : map (𝟙 A) PA PA = 𝟙 PA.obj := by
  apply PA.hom_ext <;> simp

theorem map_comp {A B D : AnchoredBundle C} (φ : A ⟶ B) (ψ : B ⟶ D)
    (PA : FirstProlongation A) (PB : FirstProlongation B) (PD : FirstProlongation D) :
    map (φ ≫ ψ) PA PD = map φ PA PB ≫ map ψ PB PD := by
  apply PD.hom_ext <;> simp

/-- The generalized lift `genLift : A.total ⟶ P.obj` defined by `(A.proj ≫ A.zero, A.liftMap)`. -/
@[expose]
noncomputable def genLift (P : FirstProlongation A) : A.total ⟶ P.obj :=
  P.lift (A.proj ≫ A.zero) A.liftMap (by
    rw [Category.assoc, A.zero_anchor, A.liftMap_map_proj])

@[reassoc (attr := simp)]
theorem genLift_fst (P : FirstProlongation A) :
    P.genLift ≫ P.fst = A.proj ≫ A.zero :=
  P.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem genLift_snd (P : FirstProlongation A) :
    P.genLift ≫ P.snd = A.liftMap :=
  P.lift_snd _ _ _

/-- Naturality of the generalized lift with respect to anchored bundle morphisms. -/
theorem genLift_natural {A B : AnchoredBundle C} (φ : A ⟶ B)
    (PA : FirstProlongation A) (PB : FirstProlongation B) :
    φ.f ≫ PB.genLift = PA.genLift ≫ map φ PA PB := by
  apply PB.hom_ext
  · simp [φ.proj_comm_assoc, φ.toHom.zero_comm]
  · simp

/-- The first canonical lift map `liftOne : P.obj ⟶ T.obj P.obj` on `P : FirstProlongation A`,
induced by `(P.fst ≫ A.liftMap, P.snd ≫ ℓ.app A.total)` via `P.preservesPullback 1`. -/
@[expose]
noncomputable def liftOne (P : FirstProlongation A) : P.obj ⟶ T.obj P.obj :=
  P.preservesPullback_one.lift (P.fst ≫ A.liftMap) (P.snd ≫ ℓ.app A.total) (by
    have hnat : T.map A.proj ≫ ℓ.app A.base = ℓ.app A.total ≫ T.map (T.map A.proj) := by
      simp
    rw [Category.assoc, A.anchor_lift_comm, P.w_assoc, Category.assoc, hnat])

@[reassoc (attr := simp)]
theorem liftOne_map_fst (P : FirstProlongation A) :
    P.liftOne ≫ T.map P.fst = P.fst ≫ A.liftMap :=
  P.preservesPullback_one.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem liftOne_map_snd (P : FirstProlongation A) :
    P.liftOne ≫ T.map P.snd = P.snd ≫ ℓ.app A.total :=
  P.preservesPullback_one.lift_snd _ _ _

/-- Coassociativity of `P.liftOne`. -/
@[reassoc]
theorem liftOne_coassoc (P : FirstProlongation A) :
    P.liftOne ≫ ℓ.app P.obj = P.liftOne ≫ T.map P.liftOne := by
  apply (P.preservesPullback 2).hom_ext
  · change (P.liftOne ≫ ℓ.app P.obj) ≫ T.map (T.map P.fst) =
      (P.liftOne ≫ T.map P.liftOne) ≫ T.map (T.map P.fst)
    have hnat : ℓ.app P.obj ≫ T.map (T.map P.fst) = T.map P.fst ≫ ℓ.app A.total :=
      (ℓ.naturality P.fst).symm
    rw [Category.assoc, hnat, P.liftOne_map_fst_assoc, A.liftMap_coassoc, Category.assoc,
      ← T.map_comp, P.liftOne_map_fst, T.map_comp, P.liftOne_map_fst_assoc]
  · change (P.liftOne ≫ ℓ.app P.obj) ≫ T.map (T.map P.snd) =
      (P.liftOne ≫ T.map P.liftOne) ≫ T.map (T.map P.snd)
    have hnat : ℓ.app P.obj ≫ T.map (T.map P.snd) = T.map P.snd ≫ ℓ.app (T.obj A.total) :=
      (ℓ.naturality P.snd).symm
    rw [Category.assoc, hnat, P.liftOne_map_snd_assoc, ℓ_coassoc A.total, Category.assoc,
      ← T.map_comp, P.liftOne_map_snd, T.map_comp, P.liftOne_map_snd_assoc]

/-- The generalized lift `P.genLift : A.total ⟶ P.obj` intertwines `A.liftMap` and
`P.liftOne`. -/
@[reassoc]
theorem genLift_liftOne (P : FirstProlongation A) :
    P.genLift ≫ P.liftOne = A.liftMap ≫ T.map P.genLift := by
  apply P.preservesPullback_one.hom_ext
  · rw [Category.assoc, P.liftOne_map_fst, P.genLift_fst_assoc, ← Category.assoc,
      ← A.liftMap_map_proj_zero, Category.assoc, ← T.map_comp, P.genLift_fst]
  · rw [Category.assoc, P.liftOne_map_snd, P.genLift_snd_assoc, A.liftMap_coassoc,
      Category.assoc, ← T.map_comp, P.genLift_snd]

/-- The second canonical lift map `liftTwo : P.obj ⟶ T.obj P.obj` on `P : FirstProlongation A`,
induced by `(P.fst ≫ zero.app A.total, P.snd ≫ T.map A.liftMap ≫ c.app A.total)` via
`P.preservesPullback 1`. -/
@[expose]
noncomputable def liftTwo (P : FirstProlongation A) : P.obj ⟶ T.obj P.obj :=
  P.preservesPullback_one.lift (P.fst ≫ zero.app A.total)
    (P.snd ≫ T.map A.liftMap ≫ c.app A.total) (by
      have hz1 : zero.app A.total ≫ T.map A.anchor = A.anchor ≫ zero.app (T.obj A.base) :=
        (zero.naturality A.anchor).symm
      have hc : c.app A.total ≫ T.map (T.map A.proj) = T.map (T.map A.proj) ≫ c.app A.base := by
        simpa using (c.naturality A.proj).symm
      have hlhs : (P.fst ≫ zero.app A.total) ≫ T.map A.anchor =
          P.snd ≫ T.map A.proj ≫ zero.app (T.obj A.base) := by
        rw [Category.assoc, hz1, P.w_assoc]
      have hrhs : (P.snd ≫ T.map A.liftMap ≫ c.app A.total) ≫ T.map (T.map A.proj) =
          P.snd ≫ T.map A.proj ≫ zero.app (T.obj A.base) := by
        rw [Category.assoc, Category.assoc, hc, ← T.map_comp_assoc, A.liftMap_map_proj, T.map_comp,
          Category.assoc, map_zero_c A.base]
      exact hlhs.trans hrhs.symm)

@[reassoc (attr := simp)]
theorem liftTwo_map_fst (P : FirstProlongation A) :
    P.liftTwo ≫ T.map P.fst = P.fst ≫ zero.app A.total :=
  P.preservesPullback_one.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem liftTwo_map_snd (P : FirstProlongation A) :
    P.liftTwo ≫ T.map P.snd = P.snd ≫ T.map A.liftMap ≫ c.app A.total :=
  P.preservesPullback_one.lift_snd _ _ _

/-- Coassociativity of `P.liftTwo`. -/
@[reassoc]
theorem liftTwo_coassoc (P : FirstProlongation A) :
    P.liftTwo ≫ ℓ.app P.obj = P.liftTwo ≫ T.map P.liftTwo := by
  apply (P.preservesPullback 2).hom_ext
  · change (P.liftTwo ≫ ℓ.app P.obj) ≫ T.map (T.map P.fst) =
      (P.liftTwo ≫ T.map P.liftTwo) ≫ T.map (T.map P.fst)
    have hnat : ℓ.app P.obj ≫ T.map (T.map P.fst) = T.map P.fst ≫ ℓ.app A.total :=
      (ℓ.naturality P.fst).symm
    rw [Category.assoc, hnat, P.liftTwo_map_fst_assoc, zero_ℓ A.total, Category.assoc,
      ← T.map_comp, P.liftTwo_map_fst, T.map_comp, P.liftTwo_map_fst_assoc]
  · change (P.liftTwo ≫ ℓ.app P.obj) ≫ T.map (T.map P.snd) =
      (P.liftTwo ≫ T.map P.liftTwo) ≫ T.map (T.map P.snd)
    have hnat : ℓ.app P.obj ≫ T.map (T.map P.snd) = T.map P.snd ≫ ℓ.app (T.obj A.total) :=
      (ℓ.naturality P.snd).symm
    have hcnat : c.app A.total ≫ T.map (T.map A.liftMap) =
        T.map (T.map A.liftMap) ≫ c.app (T.obj A.total) := by
      simpa using (c.naturality A.liftMap).symm
    calc
      (P.liftTwo ≫ ℓ.app P.obj) ≫ T.map (T.map P.snd)
          = P.liftTwo ≫ T.map P.snd ≫ ℓ.app (T.obj A.total) := by rw [Category.assoc, hnat]
      _ = P.snd ≫ T.map A.liftMap ≫ c.app A.total ≫ ℓ.app (T.obj A.total) := by
            rw [P.liftTwo_map_snd_assoc]
      _ = P.snd ≫ T.map A.liftMap ≫ T.map (ℓ.app A.total) ≫ c.app (T.obj A.total) ≫
            T.map (c.app A.total) := by rw [← c_ℓ A.total]
      _ = P.snd ≫ T.map (A.liftMap ≫ T.map A.liftMap) ≫ c.app (T.obj A.total) ≫
            T.map (c.app A.total) := by rw [← T.map_comp_assoc, A.liftMap_coassoc]
      _ = P.snd ≫ T.map A.liftMap ≫ T.map (T.map A.liftMap) ≫ c.app (T.obj A.total) ≫
            T.map (c.app A.total) := by rw [T.map_comp, Category.assoc]
      _ = P.snd ≫ T.map A.liftMap ≫ c.app A.total ≫ T.map (T.map A.liftMap) ≫
            T.map (c.app A.total) := by rw [← Category.assoc _ (c.app _), ← hcnat, Category.assoc]
      _ = P.liftTwo ≫ T.map P.snd ≫ T.map (T.map A.liftMap) ≫ T.map (c.app A.total) := by
            rw [← P.liftTwo_map_snd_assoc]
      _ = (P.liftTwo ≫ T.map P.liftTwo) ≫ T.map (T.map P.snd) := by
            rw [← T.map_comp, ← T.map_comp, ← P.liftTwo_map_snd, T.map_comp, Category.assoc]

/-- Naturality of `liftOne` with respect to anchored bundle morphisms. -/
theorem map_liftOne {A B : AnchoredBundle C} (φ : A ⟶ B)
    (PA : FirstProlongation A) (PB : FirstProlongation B) :
    map φ PA PB ≫ PB.liftOne = PA.liftOne ≫ T.map (map φ PA PB) := by
  apply PB.preservesPullback_one.hom_ext
  · calc
      (map φ PA PB ≫ PB.liftOne) ≫ T.map PB.fst
          = map φ PA PB ≫ PB.fst ≫ B.liftMap := by rw [Category.assoc, PB.liftOne_map_fst]
      _ = PA.fst ≫ φ.f ≫ B.liftMap := by rw [map_fst_assoc]
      _ = PA.fst ≫ A.liftMap ≫ T.map φ.f := by rw [φ.toHom.lift_comm]
      _ = (PA.liftOne ≫ T.map PA.fst) ≫ T.map φ.f := by
            rw [← Category.assoc, PA.liftOne_map_fst]
      _ = (PA.liftOne ≫ T.map (map φ PA PB)) ≫ T.map PB.fst := by
            rw [Category.assoc, ← T.map_comp, ← map_fst, T.map_comp, Category.assoc]
  · have hnat : T.map φ.f ≫ ℓ.app B.total = ℓ.app A.total ≫ T.map (T.map φ.f) := by simp
    calc
      (map φ PA PB ≫ PB.liftOne) ≫ T.map PB.snd
          = map φ PA PB ≫ PB.snd ≫ ℓ.app B.total := by rw [Category.assoc, PB.liftOne_map_snd]
      _ = PA.snd ≫ T.map φ.f ≫ ℓ.app B.total := by rw [map_snd_assoc]
      _ = PA.snd ≫ ℓ.app A.total ≫ T.map (T.map φ.f) := by rw [hnat]
      _ = (PA.liftOne ≫ T.map PA.snd) ≫ T.map (T.map φ.f) := by
            rw [← Category.assoc, PA.liftOne_map_snd]
      _ = (PA.liftOne ≫ T.map (map φ PA PB)) ≫ T.map PB.snd := by
            rw [Category.assoc, ← T.map_comp, ← map_snd, T.map_comp, Category.assoc]

/-- Naturality of `liftTwo` with respect to anchored bundle morphisms. -/
theorem map_liftTwo {A B : AnchoredBundle C} (φ : A ⟶ B)
    (PA : FirstProlongation A) (PB : FirstProlongation B) :
    map φ PA PB ≫ PB.liftTwo = PA.liftTwo ≫ T.map (map φ PA PB) := by
  apply PB.preservesPullback_one.hom_ext
  · have hznat : φ.f ≫ zero.app B.total = zero.app A.total ≫ T.map φ.f := zero.naturality φ.f
    calc
      (map φ PA PB ≫ PB.liftTwo) ≫ T.map PB.fst
          = map φ PA PB ≫ PB.fst ≫ zero.app B.total := by
              rw [Category.assoc, PB.liftTwo_map_fst]
      _ = PA.fst ≫ φ.f ≫ zero.app B.total := by rw [map_fst_assoc]
      _ = PA.fst ≫ zero.app A.total ≫ T.map φ.f := by rw [hznat]
      _ = (PA.liftTwo ≫ T.map PA.fst) ≫ T.map φ.f := by
            rw [← Category.assoc, PA.liftTwo_map_fst]
      _ = (PA.liftTwo ≫ T.map (map φ PA PB)) ≫ T.map PB.fst := by
            rw [Category.assoc, ← T.map_comp, ← map_fst, T.map_comp, Category.assoc]
  · have hcnat : T.map (T.map φ.f) ≫ c.app B.total = c.app A.total ≫ T.map (T.map φ.f) := by
      simpa using c.naturality φ.f
    calc
      (map φ PA PB ≫ PB.liftTwo) ≫ T.map PB.snd
          = map φ PA PB ≫ PB.snd ≫ T.map B.liftMap ≫ c.app B.total := by
              rw [Category.assoc, PB.liftTwo_map_snd]
      _ = PA.snd ≫ (T.map φ.f ≫ T.map B.liftMap) ≫ c.app B.total := by
            rw [map_snd_assoc, Category.assoc]
      _ = PA.snd ≫ T.map (A.liftMap ≫ T.map φ.f) ≫ c.app B.total := by
            rw [← T.map_comp, φ.toHom.lift_comm]
      _ = PA.snd ≫ T.map A.liftMap ≫ T.map (T.map φ.f) ≫ c.app B.total := by
            rw [T.map_comp, Category.assoc]
      _ = PA.snd ≫ T.map A.liftMap ≫ c.app A.total ≫ T.map (T.map φ.f) := by
            rw [hcnat]
      _ = (PA.liftTwo ≫ T.map PA.snd) ≫ T.map (T.map φ.f) := by
            rw [← PA.liftTwo_map_snd_assoc, Category.assoc]
      _ = (PA.liftTwo ≫ T.map (map φ PA PB)) ≫ T.map PB.snd := by
            rw [Category.assoc, ← T.map_comp, ← map_snd, T.map_comp, Category.assoc]

end FirstProlongation

/-- A *second prolongation* of an anchored bundle `A : AnchoredBundle C` over a chosen first
prolongation `P : FirstProlongation A` is a `T`-pullback `(obj, fst, snd)` of
`P.snd ≫ T.map A.anchor : P.obj ⟶ T.obj (T.obj A.base)` and
`T.map (T.map A.proj) : T.obj (T.obj A.total) ⟶ T.obj (T.obj A.base)`. -/
structure SecondProlongation (A : AnchoredBundle C) (P : FirstProlongation A) :
    Type max u v where
  /-- The total object of the second prolongation. -/
  obj : C
  /-- The first pullback projection `obj ⟶ P.obj`. -/
  fst : obj ⟶ P.obj
  /-- The second pullback projection `obj ⟶ T.obj (T.obj A.total)`. -/
  snd : obj ⟶ T.obj (T.obj A.total)
  /-- Witness that `(obj, fst, snd)` is a pullback of `P.snd ≫ T.map A.anchor` and
  `T.map (T.map A.proj)`. -/
  isPullback : IsPullback fst snd (P.snd ≫ T.map A.anchor) (T.map (T.map A.proj))
  /-- Every iterate `iter T k` preserves the pullback square `isPullback`. -/
  preservesPullback : ∀ k : ℕ, IsPullback ((iter T k).map fst) ((iter T k).map snd)
    ((iter T k).map (P.snd ≫ T.map A.anchor)) ((iter T k).map (T.map (T.map A.proj)))

namespace SecondProlongation

variable {A : AnchoredBundle C} {P : FirstProlongation A}

/-- Commutativity of the second prolongation pullback square:
`P2.fst ≫ P.snd ≫ T.map A.anchor = P2.snd ≫ T.map (T.map A.proj)`. -/
@[reassoc]
theorem w (P2 : SecondProlongation A P) :
    P2.fst ≫ P.snd ≫ T.map A.anchor = P2.snd ≫ T.map (T.map A.proj) :=
  P2.isPullback.w

/-- The tangent functor `T` preserves the pullback square of `P2 : SecondProlongation A P`. -/
theorem preservesPullback_one (P2 : SecondProlongation A P) :
    IsPullback (T.map P2.fst) (T.map P2.snd) (T.map (P.snd ≫ T.map A.anchor))
      (T.map (T.map (T.map A.proj))) :=
  P2.preservesPullback 1

/-- Universal lift into the second prolongation `P2 : SecondProlongation A P`. -/
@[expose]
noncomputable def lift (P2 : SecondProlongation A P) {W : C} (u : W ⟶ P.obj)
    (v : W ⟶ T.obj (T.obj A.total))
    (h : u ≫ P.snd ≫ T.map A.anchor = v ≫ T.map (T.map A.proj)) : W ⟶ P2.obj :=
  P2.isPullback.lift u v h

theorem lift_def (P2 : SecondProlongation A P) {W : C} (u : W ⟶ P.obj)
    (v : W ⟶ T.obj (T.obj A.total))
    (h : u ≫ P.snd ≫ T.map A.anchor = v ≫ T.map (T.map A.proj)) :
    P2.lift u v h = P2.isPullback.lift u v h := rfl

@[reassoc (attr := simp)]
theorem lift_fst (P2 : SecondProlongation A P) {W : C} (u : W ⟶ P.obj)
    (v : W ⟶ T.obj (T.obj A.total))
    (h : u ≫ P.snd ≫ T.map A.anchor = v ≫ T.map (T.map A.proj)) :
    P2.lift u v h ≫ P2.fst = u :=
  P2.isPullback.lift_fst u v h

@[reassoc (attr := simp)]
theorem lift_snd (P2 : SecondProlongation A P) {W : C} (u : W ⟶ P.obj)
    (v : W ⟶ T.obj (T.obj A.total))
    (h : u ≫ P.snd ≫ T.map A.anchor = v ≫ T.map (T.map A.proj)) :
    P2.lift u v h ≫ P2.snd = v :=
  P2.isPullback.lift_snd u v h

/-- Extensionality for morphisms into `P2.obj` via `P2.fst` and `P2.snd`. -/
theorem hom_ext (P2 : SecondProlongation A P) {W : C} {f g : W ⟶ P2.obj}
    (h0 : f ≫ P2.fst = g ≫ P2.fst) (h1 : f ≫ P2.snd = g ≫ P2.snd) : f = g :=
  P2.isPullback.hom_ext h0 h1

/-- Induced morphism `P2A.obj ⟶ P2B.obj` between second prolongations associated with an
anchored bundle morphism `φ : A ⟶ B`. -/
@[expose]
noncomputable def map {A B : AnchoredBundle C} (φ : A ⟶ B)
    {PA : FirstProlongation A} {PB : FirstProlongation B}
    (P2A : SecondProlongation A PA) (P2B : SecondProlongation B PB) : P2A.obj ⟶ P2B.obj :=
  P2B.lift (P2A.fst ≫ FirstProlongation.map φ PA PB) (P2A.snd ≫ T.map (T.map φ.f)) (by
    rw [Category.assoc, FirstProlongation.map_snd_assoc, ← T.map_comp, φ.anchor_comm, T.map_comp,
      Category.assoc, P2A.w_assoc, ← T.map_comp, ← T.map_comp, ← φ.proj_comm, T.map_comp,
      T.map_comp])

@[reassoc (attr := simp)]
theorem map_fst {A B : AnchoredBundle C} (φ : A ⟶ B)
    {PA : FirstProlongation A} {PB : FirstProlongation B}
    (P2A : SecondProlongation A PA) (P2B : SecondProlongation B PB) :
    map φ P2A P2B ≫ P2B.fst = P2A.fst ≫ FirstProlongation.map φ PA PB :=
  P2B.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem map_snd {A B : AnchoredBundle C} (φ : A ⟶ B)
    {PA : FirstProlongation A} {PB : FirstProlongation B}
    (P2A : SecondProlongation A PA) (P2B : SecondProlongation B PB) :
    map φ P2A P2B ≫ P2B.snd = P2A.snd ≫ T.map (T.map φ.f) :=
  P2B.lift_snd _ _ _

@[simp]
theorem map_id {PA : FirstProlongation A} (P2A : SecondProlongation A PA) :
    map (𝟙 A) P2A P2A = 𝟙 P2A.obj := by
  apply P2A.hom_ext <;> simp

theorem map_comp {A B D : AnchoredBundle C} (φ : A ⟶ B) (ψ : B ⟶ D)
    {PA : FirstProlongation A} {PB : FirstProlongation B} {PD : FirstProlongation D}
    (P2A : SecondProlongation A PA) (P2B : SecondProlongation B PB)
    (P2D : SecondProlongation D PD) :
    map (φ ≫ ψ) P2A P2D = map φ P2A P2B ≫ map ψ P2B P2D := by
  apply P2D.hom_ext <;> simp [FirstProlongation.map_comp φ ψ PA PB PD]

end SecondProlongation

/-- The canonical first prolongation `(T (T X), T (p_X), 𝟙 (T (T X)))` of
`tangentAnchoredBundle X`. -/
@[expose]
def tangentFirstProlongation (X : C) : FirstProlongation (tangentAnchoredBundle X) where
  obj := T.obj (T.obj X)
  fst := T.map (p.app X)
  snd := 𝟙 (T.obj (T.obj X))
  isPullback :=
    (IsPullback.of_id_snd :
      IsPullback (T.map (p.app X)) (𝟙 (T.obj (T.obj X))) (𝟙 (T.obj X)) (T.map (p.app X)))
  preservesPullback k := by
    dsimp
    rw [(iter T k).map_id (T.obj (T.obj X)), (iter T k).map_id (T.obj X)]
    exact IsPullback.of_id_snd

@[simp]
theorem tangentFirstProlongation_obj (X : C) :
    (tangentFirstProlongation X).obj = T.obj (T.obj X) := rfl

@[simp]
theorem tangentFirstProlongation_fst (X : C) :
    (tangentFirstProlongation X).fst = T.map (p.app X) := rfl

@[simp]
theorem tangentFirstProlongation_snd (X : C) :
    (tangentFirstProlongation X).snd = 𝟙 (T.obj (T.obj X)) := rfl

/-- On `tangentFirstProlongation X`, the generalized lift coincides with `ℓ.app X`. -/
@[simp]
theorem tangentFirstProlongation_genLift (X : C) :
    (tangentFirstProlongation X).genLift = (ℓ.app X : T.obj X ⟶ T.obj (T.obj X)) :=
  (Category.comp_id _).symm.trans (tangentFirstProlongation X).genLift_snd

/-- On `tangentFirstProlongation X`, `liftOne` coincides with `ℓ.app (T.obj X)`. -/
@[simp]
theorem tangentFirstProlongation_liftOne (X : C) :
    (tangentFirstProlongation X).liftOne =
      (ℓ.app (T.obj X) : T.obj (T.obj X) ⟶ T.obj (T.obj (T.obj X))) := by
  have h1 : T.map (tangentFirstProlongation X).snd = 𝟙 (T.obj (T.obj (T.obj X))) :=
    T.map_id (T.obj (T.obj X))
  have h2 : (tangentFirstProlongation X).liftOne ≫ T.map (tangentFirstProlongation X).snd =
      ℓ.app (T.obj X) :=
    (tangentFirstProlongation X).liftOne_map_snd.trans (Category.id_comp _)
  rw [h1] at h2
  exact (Category.comp_id (tangentFirstProlongation X).liftOne).symm.trans h2

/-- On `tangentFirstProlongation X`, `liftTwo` coincides with
`T.map (ℓ.app X) ≫ c.app (T.obj X)`. -/
@[simp]
theorem tangentFirstProlongation_liftTwo (X : C) :
    (tangentFirstProlongation X).liftTwo =
      (T.map (ℓ.app X) ≫ c.app (T.obj X) :
        T.obj (T.obj X) ⟶ T.obj (T.obj (T.obj X))) := by
  have h1 : T.map (tangentFirstProlongation X).snd = 𝟙 (T.obj (T.obj (T.obj X))) :=
    T.map_id (T.obj (T.obj X))
  have h2 : (tangentFirstProlongation X).liftTwo ≫ T.map (tangentFirstProlongation X).snd =
      T.map (ℓ.app X) ≫ c.app (T.obj X) :=
    (tangentFirstProlongation X).liftTwo_map_snd.trans (Category.id_comp _)
  rw [h1] at h2
  exact (Category.comp_id (tangentFirstProlongation X).liftTwo).symm.trans h2

/-- The canonical second prolongation `(T (T (T X)), T (T (p_X)), 𝟙 (T (T (T X))))` of
`tangentAnchoredBundle X`. -/
@[expose]
def tangentSecondProlongation (X : C) :
    SecondProlongation (tangentAnchoredBundle X) (tangentFirstProlongation X) where
  obj := T.obj (T.obj (T.obj X))
  fst := T.map (T.map (p.app X))
  snd := 𝟙 (T.obj (T.obj (T.obj X)))
  isPullback := by
    dsimp
    rw [T.map_id (T.obj X), Category.id_comp]
    exact IsPullback.of_id_snd
  preservesPullback k := by
    dsimp
    rw [T.map_id (T.obj X), Category.id_comp, (iter T k).map_id (T.obj (T.obj (T.obj X))),
      (iter T k).map_id (T.obj (T.obj X))]
    exact IsPullback.of_id_snd

@[simp]
theorem tangentSecondProlongation_obj (X : C) :
    (tangentSecondProlongation X).obj = T.obj (T.obj (T.obj X)) := rfl

@[simp]
theorem tangentSecondProlongation_fst (X : C) :
    (tangentSecondProlongation X).fst = T.map (T.map (p.app X)) := rfl

@[simp]
theorem tangentSecondProlongation_snd (X : C) :
    (tangentSecondProlongation X).snd = 𝟙 (T.obj (T.obj (T.obj X))) := rfl

end Prolongations

section Witnesses

open MonoidalCategory

/-- Local tangent category instance on `AddCommGrpCat.{u}` for anchored-bundle witnesses. -/
noncomputable local instance instTangentCategoryAddCommGrpAnchoredWitness :
    TangentCategory AddCommGrpCat.{u} :=
  addCommGrpCatTangent.{u}

/-- Non-degenerate positive witness: the tangent anchored bundle of `ULift.{u} ℤ` in
`AddCommGrpCat.{u}` with tangent structure `addCommGrpCatTangent.{u}`. -/
@[expose]
noncomputable def intTangentAnchoredBundle :
    @AnchoredBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u} :=
  @tangentAnchoredBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
    (AddCommGrpCat.of (ULift.{u} ℤ))

theorem intTangentAnchoredBundle_def :
    intTangentAnchoredBundle.{u} =
      @tangentAnchoredBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
        (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

@[simp]
theorem intTangentAnchoredBundle_toDifferentialBundle :
    intTangentAnchoredBundle.{u}.toDifferentialBundle = intTangentDifferentialBundle.{u} := rfl

@[simp]
theorem intTangentAnchoredBundle_base :
    intTangentAnchoredBundle.{u}.base = AddCommGrpCat.of (ULift.{u} ℤ) := rfl

theorem intTangentAnchoredBundle_total :
    intTangentAnchoredBundle.{u}.total =
      (addCommGrpCatTangent.{u}).T.obj (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

@[simp]
theorem intTangentAnchoredBundle_anchor :
    intTangentAnchoredBundle.{u}.anchor =
      𝟙 ((addCommGrpCatTangent.{u}).T.obj (AddCommGrpCat.of (ULift.{u} ℤ))) := rfl

@[simp]
theorem intTangentAnchoredBundle_proj :
    intTangentAnchoredBundle.{u}.proj =
      (addCommGrpCatTangent.{u}).p.app (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

@[simp]
theorem intTangentAnchoredBundle_zero :
    intTangentAnchoredBundle.{u}.zero =
      (addCommGrpCatTangent.{u}).zero.app (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

/-- Canonical first prolongation witness for `intTangentAnchoredBundle.{u}`. -/
@[expose]
noncomputable def intTangentFirstProlongation :
    @FirstProlongation AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
      intTangentAnchoredBundle.{u} :=
  @tangentFirstProlongation AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
    (AddCommGrpCat.of (ULift.{u} ℤ))

theorem intTangentFirstProlongation_def :
    intTangentFirstProlongation.{u} =
      @tangentFirstProlongation AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
        (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

@[simp]
theorem intTangentFirstProlongation_obj :
    intTangentFirstProlongation.{u}.obj =
      (addCommGrpCatTangent.{u}).T.obj
        ((addCommGrpCatTangent.{u}).T.obj (AddCommGrpCat.of (ULift.{u} ℤ))) := rfl

/-- Canonical second prolongation witness for `intTangentAnchoredBundle.{u}`. -/
@[expose]
noncomputable def intTangentSecondProlongation :
    @SecondProlongation AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
      intTangentAnchoredBundle.{u} intTangentFirstProlongation.{u} :=
  @tangentSecondProlongation AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
    (AddCommGrpCat.of (ULift.{u} ℤ))

theorem intTangentSecondProlongation_def :
    intTangentSecondProlongation.{u} =
      @tangentSecondProlongation AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
        (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

@[simp]
theorem intTangentSecondProlongation_obj :
    intTangentSecondProlongation.{u}.obj =
      (addCommGrpCatTangent.{u}).T.obj
        ((addCommGrpCatTangent.{u}).T.obj
          ((addCommGrpCatTangent.{u}).T.obj (AddCommGrpCat.of (ULift.{u} ℤ)))) := rfl

/-- The anchor of `intTangentAnchoredBundle` is nonzero. -/
theorem intTangentAnchoredBundle_anchor_ne_zero :
    intTangentAnchoredBundle.{u}.anchor ≠ 0 := by
  intro hzero
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  let _ := AddCommGrpCat.cartesianMonoidalCategory.{u}
  have hid : (𝟙 (G ⊗ G) : G ⊗ G ⟶ G ⊗ G) = 0 := hzero
  have h1 := congrArg (fun f : G ⊗ G ⟶ G ⊗ G ↦
    CartesianMonoidalCategory.lift (𝟙 G) (0 : G ⟶ G) ≫ f ≫ CartesianMonoidalCategory.fst G G) hid
  simp only [Category.id_comp, CartesianMonoidalCategory.lift_fst, Limits.zero_comp,
    Limits.comp_zero] at h1
  exact one_ne_zero (congrArg (fun f : G ⟶ G ↦ ULift.down (f (ULift.up (1 : ℤ)))) h1)

/-- The anchor of `intTangentAnchoredBundle` does not equal the trivial anchor
`proj ≫ zero.app base`. -/
theorem intTangentAnchoredBundle_anchor_ne_proj_zero :
    intTangentAnchoredBundle.{u}.anchor ≠
      intTangentAnchoredBundle.{u}.proj ≫
        (@zero AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).app
          intTangentAnchoredBundle.{u}.base := by
  intro heq
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  let _ := AddCommGrpCat.cartesianMonoidalCategory.{u}
  have h1 : (𝟙 (G ⊗ G) : G ⊗ G ⟶ G ⊗ G) =
      CartesianMonoidalCategory.fst G G ≫ CartesianMonoidalCategory.lift (𝟙 G) (0 : G ⟶ G) := heq
  have h2 := congrArg (fun f : G ⊗ G ⟶ G ⊗ G ↦
    CartesianMonoidalCategory.lift (0 : G ⟶ G) (𝟙 G) ≫ f ≫ CartesianMonoidalCategory.snd G G) h1
  rw [Category.id_comp, CartesianMonoidalCategory.lift_snd, Category.assoc,
    CartesianMonoidalCategory.lift_fst_assoc, Limits.zero_comp] at h2
  exact one_ne_zero (congrArg (fun f : G ⟶ G ↦ ULift.down (f (ULift.up (1 : ℤ)))) h2)

/-- `intTangentAnchoredBundle` is distinct from the trivially anchored bundle on the same
underlying differential bundle `intTangentDifferentialBundle`. -/
theorem intTangentAnchoredBundle_ne_trivialAnchorBundle :
    intTangentAnchoredBundle.{u} ≠
      @trivialAnchorBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
        intTangentDifferentialBundle.{u} := by
  intro heq
  have hanc : intTangentAnchoredBundle.{u}.anchor =
      (@trivialAnchorBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
        intTangentDifferentialBundle.{u}).anchor :=
    eq_of_heq (congr_arg_heq AnchoredBundle.anchor heq)
  exact intTangentAnchoredBundle_anchor_ne_proj_zero.{u} hanc

/-- Combined non-degeneracy witness for `intTangentAnchoredBundle`: its anchor is nonzero,
distinct from the trivial anchor, its bundle projection is not an isomorphism, its vertical lift
differs from the zero section, and it admits explicit first and second prolongations. -/
theorem intTangentAnchoredBundle_nontrivial :
    intTangentAnchoredBundle.{u}.anchor ≠ 0 ∧
      intTangentAnchoredBundle.{u}.anchor ≠
        intTangentAnchoredBundle.{u}.proj ≫
          (@zero AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).app
            intTangentAnchoredBundle.{u}.base ∧
      ¬ IsIso intTangentAnchoredBundle.{u}.proj ∧
      intTangentAnchoredBundle.{u}.liftMap ≠
        (@zero AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).app
          intTangentAnchoredBundle.{u}.total ∧
      Nonempty (@FirstProlongation AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
        intTangentAnchoredBundle.{u}) ∧
      Nonempty (@SecondProlongation AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
        intTangentAnchoredBundle.{u} intTangentFirstProlongation.{u}) :=
  ⟨intTangentAnchoredBundle_anchor_ne_zero.{u},
    intTangentAnchoredBundle_anchor_ne_proj_zero.{u},
    intTangentDifferentialBundle_not_isIso_proj.{u},
    intTangentDifferentialBundle_liftMap_ne_zero.{u},
    ⟨intTangentFirstProlongation.{u}⟩,
    ⟨intTangentSecondProlongation.{u}⟩⟩

/-- Negative sharpness witness: the natural idempotent `proj ≫ zero` of
`intTangentDifferentialBundle` is a valid differential bundle endomorphism over `𝟙 base` that
fails the anchor compatibility condition for `intTangentAnchoredBundle`. -/
theorem not_anchor_comm_proj_zero_intTangentAnchoredBundle :
    ∃ φ : intTangentDifferentialBundle.{u} ⟶ intTangentDifferentialBundle.{u},
      φ.baseHom = 𝟙 intTangentDifferentialBundle.{u}.base ∧
      φ.f ≫ intTangentAnchoredBundle.{u}.anchor ≠
        intTangentAnchoredBundle.{u}.anchor ≫
          (addCommGrpCatTangent.{u}).T.map φ.baseHom := by
  let E := intTangentDifferentialBundle.{u}
  let φ : E ⟶ E :=
    { f := E.proj ≫ E.zero
      lift_comm := E.liftMap_map_proj_zero }
  have hbase : φ.baseHom = 𝟙 E.base := by
    symm
    apply φ.eq_baseHom_of_proj
    change (E.proj ≫ E.zero) ≫ E.proj = E.proj ≫ 𝟙 E.base
    rw [Category.assoc, E.zero_proj, Category.comp_id]
  refine ⟨φ, hbase, ?_⟩
  intro hcomm
  dsimp at hcomm
  change φ.f ≫ 𝟙 ((addCommGrpCatTangent.{u}).T.obj E.base) =
    𝟙 ((addCommGrpCatTangent.{u}).T.obj E.base) ≫ (addCommGrpCatTangent.{u}).T.map φ.baseHom
    at hcomm
  rw [hbase, (addCommGrpCatTangent.{u}).T.map_id] at hcomm
  exact intTangentAnchoredBundle_anchor_ne_proj_zero.{u}
    ((Category.comp_id _).symm.trans (hcomm.trans (Category.id_comp _))).symm

/-- Negative sharpness witness: the zero morphism `0 : T G ⟶ T G` (for `G = ULift.{u} ℤ`)
commutes with the vertical lift maps of `intTangentDifferentialBundle` and
`tangentDifferentialBundle G`, yet fails the bundle projection condition `anchor_proj`. -/
theorem zero_anchor_lift_comm_not_anchor_proj :
    let E := intTangentDifferentialBundle.{u}
    let z : E.total ⟶ (addCommGrpCatTangent.{u}).T.obj E.base := 0
    E.liftMap ≫ (addCommGrpCatTangent.{u}).T.map z =
        z ≫ (addCommGrpCatTangent.{u}).ℓ.app E.base ∧
      z ≫ (addCommGrpCatTangent.{u}).p.app E.base ≠ E.proj := by
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  let _ := AddCommGrpCat.cartesianMonoidalCategory.{u}
  let z : intTangentDifferentialBundle.{u}.total ⟶ (addCommGrpCatTangent.{u}).T.obj G := 0
  refine ⟨?_, ?_⟩
  · have hz : (addCommGrpCatTangent.{u}).T.map z = 0 := by
      change z ⊗ₘ z = 0
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.tensorHom_fst, Limits.zero_comp, Limits.comp_zero]
      · rw [CartesianMonoidalCategory.tensorHom_snd, Limits.zero_comp, Limits.comp_zero]
    change intTangentDifferentialBundle.{u}.liftMap ≫ (addCommGrpCatTangent.{u}).T.map z =
      z ≫ (addCommGrpCatTangent.{u}).ℓ.app G
    rw [hz, Limits.comp_zero, Limits.zero_comp]
  · intro hproj
    have h1 : (0 : G ⊗ G ⟶ G ⊗ G) ≫ CartesianMonoidalCategory.fst G G =
        CartesianMonoidalCategory.fst G G := hproj
    have h2 := congrArg (fun f : G ⊗ G ⟶ G ↦
      CartesianMonoidalCategory.lift (𝟙 G) (0 : G ⟶ G) ≫ f) h1
    rw [Limits.zero_comp, Limits.comp_zero, CartesianMonoidalCategory.lift_fst] at h2
    exact one_ne_zero (congrArg (fun f : G ⟶ G ↦ ULift.down (f (ULift.up (1 : ℤ)))) h2.symm)

end Witnesses

end PaperLib.CategoryTheory.TangentCategory
