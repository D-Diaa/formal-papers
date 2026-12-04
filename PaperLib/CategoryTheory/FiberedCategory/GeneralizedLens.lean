/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FiberedCategory.IndexedBundle
public import Mathlib.CategoryTheory.Category.Cat.Op

/-!
# Pointwise Opposite Indexed Categories and Generalized Lenses

For a strict contravariant indexed category `Bun : Cᵒᵖ ⥤ Cat`, this module defines the pointwise
opposite indexed category `Functor.pointwiseOp Bun` via `CategoryTheory.Cat.opFunctor`,
establishes double-opposite involutivity
(`PaperLib.CategoryTheory.Functor.pointwiseOpPointwiseOpIso`) and compatibility with pointwise
products (`PaperLib.CategoryTheory.indexedCatProdPointwiseOpIso`), constructs Spivak's category
`PaperLib.CategoryTheory.GeneralizedLens Bun` of generalized `Bun`-lenses with its forward
projection `PaperLib.CategoryTheory.GeneralizedLens.forget`, and proves its canonical equivalence
over `C` with `PaperLib.CategoryTheory.IndexedBundle` applied to `Functor.pointwiseOp Bun`,
together with nontrivial lens existence witnesses.

## Main definitions

- `PaperLib.CategoryTheory.Functor.pointwiseOp`: pointwise opposite indexed category
  $\mathsf{Bun}^{\mathrm{op}} := \mathsf{Bun} \gg (-)^{\mathrm{op}}$.
- `PaperLib.CategoryTheory.Functor.pointwiseOpPointwiseOpIso`,
  `PaperLib.CategoryTheory.indexedCatProdPointwiseOpIso`: double-opposite natural isomorphism
  $(\mathsf{Bun}^{\mathrm{op}})^{\mathrm{op}} \cong \mathsf{Bun}$ and product compatibility
  $(\mathsf{Bun}_1 \times \mathsf{Bun}_2)^{\mathrm{op}} \cong
  \mathsf{Bun}_1^{\mathrm{op}} \times \mathsf{Bun}_2^{\mathrm{op}}$.
- `PaperLib.CategoryTheory.GeneralizedLens`, `PaperLib.CategoryTheory.GeneralizedLens.Hom`,
  `PaperLib.CategoryTheory.GeneralizedLens.instCategoryStruct`,
  `PaperLib.CategoryTheory.GeneralizedLens.instCategory`,
  `PaperLib.CategoryTheory.GeneralizedLens.forget`: category $\mathbf{Lens}_{\mathsf{Bun}}$ of
  generalized $\mathsf{Bun}$-lenses and its forward projection functor to `C`.
- `PaperLib.CategoryTheory.GeneralizedLens.toBundleOp`,
  `PaperLib.CategoryTheory.GeneralizedLens.fromBundleOp`,
  `PaperLib.CategoryTheory.GeneralizedLens.bundleOpEquiv`: canonical equivalence of categories
  $\mathbf{Lens}_{\mathsf{Bun}} \simeq \int \mathsf{Bun}^{\mathrm{op}}$.

## Main results

- `PaperLib.CategoryTheory.GeneralizedLens.hom_ext`,
  `PaperLib.CategoryTheory.GeneralizedLens.hom_passback_eq_of_eq`,
  `PaperLib.CategoryTheory.GeneralizedLens.hom_ext_iff`: extensionality and morphism equality
  characterizations in `PaperLib.CategoryTheory.GeneralizedLens`.
- `PaperLib.CategoryTheory.GeneralizedLens.toBundleOp_comp_fromBundleOp`,
  `PaperLib.CategoryTheory.GeneralizedLens.fromBundleOp_comp_toBundleOp`,
  `PaperLib.CategoryTheory.GeneralizedLens.toBundleOp_comp_forget`,
  `PaperLib.CategoryTheory.GeneralizedLens.fromBundleOp_comp_forget`: strict mutual-inverse
  identities and commutativity with base projections to `C`.
- `PaperLib.CategoryTheory.GeneralizedLens.exists_nontrivial_distinct_passback_and_nonid_base`:
  existence of distinct parallel lenses sharing a common forward pass as well as lenses with
  non-identity forward passes.

## References

* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapters 1 and 3, doi:10.1007/3-540-27950-4.
* [B. Ahrens and P. L. Lumsdaine, *Displayed Categories*][ahrens2017] (2019), Logical Methods in
  Computer Science 15(1), doi:10.23638/lmcs-15(1:20)2019.
* [D. I. Spivak, *Generalized Lens Categories via Functors
  $\mathcal{C}^{\mathrm{op}} \to \mathbf{Cat}$*][Spivak2019] (2019).

## Tags

category theory, indexed category, fibered category, generalized lens, opposite category
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

open Opposite

section PointwiseOpposite

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C]

/-- Pointwise opposite $\mathsf{Bun}^{\mathrm{op}} : \mathcal{C}^{\mathrm{op}} \to \mathbf{Cat}$ of
a contravariant indexed category $\mathsf{Bun} : \mathcal{C}^{\mathrm{op}} \to \mathbf{Cat}$,
sending $c \mapsto \mathsf{Bun}(c)^{\mathrm{op}}$ and $f^{\mathrm{op}} \mapsto (f^*)^{\mathrm{op}}$
via `Cat.opFunctor`. -/
@[expose, simps!]
def Functor.pointwiseOp (Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}) : Cᵒᵖ ⥤ Cat.{v₂, u₂} :=
  Bun ⋙ Cat.opFunctor

/-- Canonical natural isomorphism $(\mathsf{Bun}^{\mathrm{op}})^{\mathrm{op}} \cong \mathsf{Bun}$
induced by whiskering `Bun` with `Cat.opFunctorInvolutive`. -/
@[expose, simps!]
def Functor.pointwiseOpPointwiseOpIso (Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}) :
    Functor.pointwiseOp (Functor.pointwiseOp Bun) ≅ Bun :=
  Functor.associator Bun Cat.opFunctor Cat.opFunctor ≪≫
    Functor.isoWhiskerLeft Bun Cat.opFunctorInvolutive ≪≫
    Functor.rightUnitor Bun

/-- Canonical natural isomorphism $(\mathsf{Bun}_1 \times \mathsf{Bun}_2)^{\mathrm{op}} \cong
\mathsf{Bun}_1^{\mathrm{op}} \times \mathsf{Bun}_2^{\mathrm{op}}$ witnessing compatibility of
pointwise opposite with pointwise cartesian product of indexed categories via
`CategoryTheory.prodOpEquiv`. -/
@[expose, simps!]
def indexedCatProdPointwiseOpIso (Bun₁ : Cᵒᵖ ⥤ Cat.{v₂, u₂}) (Bun₂ : Cᵒᵖ ⥤ Cat.{v₃, u₃}) :
    Functor.pointwiseOp (indexedCatProd Bun₁ Bun₂) ≅
      indexedCatProd (Functor.pointwiseOp Bun₁) (Functor.pointwiseOp Bun₂) :=
  NatIso.ofComponents
    (fun c ↦ Iso.mk
      (prodOpEquiv (Bun₁.obj c) (Bun₂.obj c)).functor.toCatHom
      (prodOpEquiv (Bun₁.obj c) (Bun₂.obj c)).inverse.toCatHom
      (by ext; rfl) (by ext; rfl))
    (fun _ ↦ by ext; rfl)

end PointwiseOpposite

section GeneralizedLens

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C]

/-- Objects of Spivak's category of generalized $\mathsf{Bun}$-lenses
$\mathbf{Lens}_{\mathsf{Bun}}$, written $\binom{A}{c}$ with $c \in \mathcal{C}$ and
$A \in \mathsf{Bun}(c)$. -/
@[ext]
structure GeneralizedLens (Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}) where
  /-- The base context (exposed state or output space) $c \in \mathcal{C}$. -/
  base : C
  /-- The fiber object $A \in \mathsf{Bun}(c)$ over `base`. -/
  fiber : Bun.obj (op base)

namespace GeneralizedLens

variable {Bun : Cᵒᵖ ⥤ Cat.{v₂, u₂}}

/-- A generalized $\mathsf{Bun}$-lens $\binom{f^\sharp}{f} : \binom{A}{c} \leftrightarrows
\binom{A'}{c'}$ consisting of a forward pass $f : c \to c'$ in $\mathcal{C}$ and a backward pass
(passback) $f^\sharp : f^* A' \to A$ in $\mathsf{Bun}(c)$. -/
structure Hom (X Y : GeneralizedLens Bun) where
  /-- The forward pass $f : c \to c'$ between base contexts. -/
  base : X.base ⟶ Y.base
  /-- The backward pass (passback) $f^\sharp : f^* A' \to A$ in $\mathsf{Bun}(c)$. -/
  passback : (Bun.map base.op).toFunctor.obj Y.fiber ⟶ X.fiber

/-- Category structure data (identities and lens composition) on `GeneralizedLens Bun`. -/
instance instCategoryStruct : CategoryStruct (GeneralizedLens Bun) where
  Hom := Hom
  id X := { base := 𝟙 X.base, passback := eqToHom (by simp) }
  comp f g :=
    { base := f.base ≫ g.base
      passback := eqToHom (by simp) ≫ (Bun.map f.base.op).toFunctor.map g.passback ≫ f.passback }

/-- Forward base component of the identity morphism in `GeneralizedLens Bun`. -/
@[simp, grind =]
lemma id_base (X : GeneralizedLens Bun) : (𝟙 X : X ⟶ X).base = 𝟙 X.base := rfl

/-- Backward passback component of the identity morphism in `GeneralizedLens Bun`. -/
@[simp, grind =]
lemma id_passback (X : GeneralizedLens Bun) :
    (𝟙 X : X ⟶ X).passback = eqToHom (by simp) := rfl

/-- Forward base component of a composite morphism in `GeneralizedLens Bun`. -/
@[simp, grind =]
lemma comp_base {X Y Z : GeneralizedLens Bun} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).base = f.base ≫ g.base := rfl

/-- Backward passback component of a composite morphism in `GeneralizedLens Bun`. -/
@[simp, grind =]
lemma comp_passback {X Y Z : GeneralizedLens Bun} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).passback =
      eqToHom (by simp) ≫ (Bun.map f.base.op).toFunctor.map g.passback ≫ f.passback := rfl

/-- Extensionality for morphisms in `GeneralizedLens Bun` via forward base maps and passbacks. -/
@[ext (iff := false)]
theorem hom_ext {X Y : GeneralizedLens Bun} {f g : X ⟶ Y} (hb : f.base = g.base)
    (hp : eqToHom (by rw [hb]) ≫ f.passback = g.passback) : f = g := by
  cases f; cases g; dsimp at hb; subst hb; congr; simpa using hp

/-- Backward passback equality (up to base-equality transport) from equality of lens morphisms. -/
theorem hom_passback_eq_of_eq {X Y : GeneralizedLens Bun} {f g : X ⟶ Y} (h : f = g) :
    eqToHom (by rw [congrArg Hom.base h]) ≫ f.passback = g.passback := by
  subst h; simp

/-- Characterization of morphism equality in `GeneralizedLens Bun` via forward base equality and
transported passback equality. -/
theorem hom_ext_iff {X Y : GeneralizedLens Bun} {f g : X ⟶ Y} :
    f = g ↔ ∃ hb : f.base = g.base, eqToHom (by rw [hb]) ≫ f.passback = g.passback :=
  ⟨fun h ↦ ⟨congrArg Hom.base h, hom_passback_eq_of_eq h⟩,
    fun ⟨hb, hp⟩ ↦ hom_ext hb hp⟩

private lemma id_comp_passback {X Y : GeneralizedLens Bun} (f : X ⟶ Y) :
    eqToHom (by simp) ≫ (𝟙 X ≫ f).passback = f.passback := by
  simp only [comp_passback, id_passback]
  dsimp only [id_base]
  have hId : (Bun.map (𝟙 X.base).op).toFunctor = 𝟭 _ := by
    rw [op_id, Bun.map_id, Cat.Hom.id_toFunctor]
  rw [Functor.congr_hom hId]
  simp

private lemma comp_id_passback {X Y : GeneralizedLens Bun} (f : X ⟶ Y) :
    eqToHom (by simp) ≫ (f ≫ 𝟙 Y).passback = f.passback := by
  simp [comp_passback, id_passback, eqToHom_map]

private lemma assoc_passback {W X Y Z : GeneralizedLens Bun} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    eqToHom (by simp) ≫ ((f ≫ g) ≫ h).passback = (f ≫ g ≫ h).passback := by
  simp only [comp_passback, Functor.map_comp, Category.assoc]
  dsimp only [comp_base]
  have hComp : (Bun.map (f.base ≫ g.base).op).toFunctor =
      (Bun.map g.base.op).toFunctor ⋙ (Bun.map f.base.op).toFunctor := by
    rw [op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor]
  rw [Functor.congr_hom hComp]
  simp [eqToHom_map]

/-- Category instance on the category of generalized $\mathsf{Bun}$-lenses. -/
instance instCategory : Category (GeneralizedLens Bun) where
  toCategoryStruct := instCategoryStruct
  id_comp f := by exact hom_ext (by simp) (id_comp_passback f)
  comp_id f := by exact hom_ext (by simp) (comp_id_passback f)
  assoc f g h := by exact hom_ext (by simp) (assoc_passback f g h)

/-- Forward base component of `eqToHom` in `GeneralizedLens Bun`. -/
@[simp]
lemma eqToHom_base {X Y : GeneralizedLens Bun} (h : X = Y) :
    (eqToHom h).base = eqToHom (congrArg GeneralizedLens.base h) := by subst h; rfl

/-- Backward passback component of `eqToHom` in `GeneralizedLens Bun`. -/
@[simp]
lemma eqToHom_passback {X Y : GeneralizedLens Bun} (h : X = Y) :
    (eqToHom h).passback = eqToHom (by subst h; simp) := by subst h; rfl

variable (Bun) in
/-- Forward projection functor $\mathbf{Lens}_{\mathsf{Bun}} \to \mathcal{C}$ sending a lens to its
forward pass. -/
@[expose, simps]
def forget : GeneralizedLens Bun ⥤ C where
  obj X := X.base
  map f := f.base

private lemma passback_op_id {D : Type u₂} [Category.{v₂} D] {a b : D} (h₁ : b = a)
    (h₂ : op a = op b) (h₃ : op b = op b) :
    (eqToHom h₁).op = eqToHom h₂ ≫ eqToHom h₃ := by
  subst h₁; simp

private lemma passback_op_comp {D : Type u₂} [Category.{v₂} D] {a b c d : D}
    (h₁ : d = c) (u : c ⟶ b) (v : b ⟶ a) (h₂ : op c = op d) (h₃ : op d = op d) :
    (eqToHom h₁ ≫ u ≫ v).op = (v.op ≫ u.op ≫ eqToHom h₂) ≫ eqToHom h₃ := by
  subst h₁; simp

private lemma fiber_unop_id {D : Type u₂} [Category.{v₂} D] {a b : Dᵒᵖ}
    (h₁ : unop b = unop b) (h₂ : a = b) (h₃ : unop b = unop a) :
    eqToHom h₁ ≫ (eqToHom h₂).unop = eqToHom h₃ := by
  subst h₂; simp

private lemma fiber_unop_comp {D : Type u₂} [Category.{v₂} D] {a b c d e : Dᵒᵖ}
    (h₀ : unop e = unop d) (u : a ⟶ b) (v : b ⟶ c) (h₁ : c = d) (h₂ : unop e = unop c) :
    eqToHom h₀ ≫ (u ≫ v ≫ eqToHom h₁).unop = eqToHom h₂ ≫ v.unop ≫ u.unop := by
  subst h₁; simp

variable (Bun) in
/-- Forward comparison functor from `GeneralizedLens Bun` to
`IndexedBundle (Functor.pointwiseOp Bun)`. -/
@[expose, simps]
def toBundleOp : GeneralizedLens Bun ⥤ IndexedBundle (Functor.pointwiseOp Bun) where
  obj X := ⟨X.base, op X.fiber⟩
  map f := ⟨f.base, f.passback.op⟩
  map_id _ := IndexedBundle.hom_ext (by simp) (by
    simp only [id_passback, IndexedBundle.id_fiber]
    exact passback_op_id _ _ _)
  map_comp _ _ := IndexedBundle.hom_ext (by simp) (by
    simp only [comp_passback, IndexedBundle.comp_fiber]
    exact passback_op_comp _ _ _ _ _)

variable (Bun) in
/-- Inverse comparison functor from `IndexedBundle (Functor.pointwiseOp Bun)` to
`GeneralizedLens Bun`. -/
@[expose, simps]
def fromBundleOp : IndexedBundle (Functor.pointwiseOp Bun) ⥤ GeneralizedLens Bun where
  obj X := ⟨X.base, unop X.fiber⟩
  map f := ⟨f.base, f.fiber.unop⟩
  map_id X := hom_ext (by simp) (by
    simp only [IndexedBundle.id_fiber, id_passback]
    exact fiber_unop_id (D := Bun.obj (op X.base)) _ _ _)
  map_comp {X _ _} f g := hom_ext (by simp) (by
    simp only [IndexedBundle.comp_fiber, comp_passback]
    exact fiber_unop_comp (D := Bun.obj (op X.base)) _ _ _ _ _)

variable (Bun) in
/-- Canonical equivalence of categories $\mathbf{Lens}_{\mathsf{Bun}} \simeq
\int \mathsf{Bun}^{\mathrm{op}}$ identifying generalized $\mathsf{Bun}$-lenses with bundles of the
pointwise opposite indexed category. -/
@[expose, simps!]
def bundleOpEquiv : GeneralizedLens Bun ≌ IndexedBundle (Functor.pointwiseOp Bun) where
  functor := toBundleOp Bun
  inverse := fromBundleOp Bun
  unitIso := Iso.refl (𝟭 (GeneralizedLens Bun))
  counitIso := Iso.refl (fromBundleOp Bun ⋙ toBundleOp Bun)
  functor_unitIso_comp X := by
    simp only [Iso.refl_hom, NatTrans.id_app]
    exact (Category.comp_id _).trans ((toBundleOp Bun).map_id X)

/-- Strict left-inverse identity `toBundleOp Bun ⋙ fromBundleOp Bun = 𝟭 (GeneralizedLens Bun)`. -/
@[simp]
theorem toBundleOp_comp_fromBundleOp :
    toBundleOp Bun ⋙ fromBundleOp Bun = 𝟭 (GeneralizedLens Bun) := rfl

/-- Strict right-inverse identity
`fromBundleOp Bun ⋙ toBundleOp Bun = 𝟭 (IndexedBundle (Functor.pointwiseOp Bun))`. -/
@[simp]
theorem fromBundleOp_comp_toBundleOp :
    fromBundleOp Bun ⋙ toBundleOp Bun = 𝟭 (IndexedBundle (Functor.pointwiseOp Bun)) := rfl

/-- The forward comparison functor `toBundleOp` commutes strictly with the projections to `C`. -/
@[simp]
theorem toBundleOp_comp_forget :
    toBundleOp Bun ⋙ IndexedBundle.forget (Functor.pointwiseOp Bun) = forget Bun := rfl

/-- The inverse comparison functor `fromBundleOp` commutes strictly with the projections to `C`. -/
@[simp]
theorem fromBundleOp_comp_forget :
    fromBundleOp Bun ⋙ forget Bun = IndexedBundle.forget (Functor.pointwiseOp Bun) := rfl

/-- Over arbitrary universes `u₁` and `u₂`, taking `Bun : (Type u₁)ᵒᵖ ⥤ Cat.{u₂, u₂ + 1}`
constant at `Type u₂`, `GeneralizedLens Bun` is nontrivial and admits both distinct parallel
lenses sharing a common forward pass (with distinct passbacks) and lenses with non-identity forward
passes. -/
theorem exists_nontrivial_distinct_passback_and_nonid_base :
    ∃ (Bun : (Type u₁)ᵒᵖ ⥤ Cat.{u₂, u₂ + 1}) (_ : Nontrivial (GeneralizedLens Bun))
      (X Y : GeneralizedLens Bun) (f₁ f₂ : X ⟶ Y) (g : X ⟶ X),
      X.base ≠ Y.base ∧ f₁.base = f₂.base ∧ f₁ ≠ f₂ ∧ g.base ≠ 𝟙 X.base := by
  let Bun : (Type u₁)ᵒᵖ ⥤ Cat.{u₂, u₂ + 1} := (Functor.const _).obj (Cat.of (Type u₂))
  let X : GeneralizedLens Bun := ⟨ULift.{u₁} Bool, ULift.{u₂} Bool⟩
  let Y : GeneralizedLens Bun := ⟨ULift.{u₁} PUnit, ULift.{u₂} Bool⟩
  let f₁ : X ⟶ Y :=
    ⟨TypeCat.ofHom (fun _ : ULift.{u₁} Bool ↦ ⟨.unit⟩),
      TypeCat.ofHom (fun _ : ULift.{u₂} Bool ↦ ⟨true⟩)⟩
  let f₂ : X ⟶ Y :=
    ⟨TypeCat.ofHom (fun _ : ULift.{u₁} Bool ↦ ⟨.unit⟩),
      TypeCat.ofHom (fun _ : ULift.{u₂} Bool ↦ ⟨false⟩)⟩
  let g : X ⟶ X := ⟨TypeCat.ofHom (fun b : ULift.{u₁} Bool ↦ ⟨!b.down⟩), TypeCat.ofHom id⟩
  have hXY : X.base ≠ Y.base := fun h ↦ by
    have hEq : (⟨true⟩ : ULift.{u₁} Bool) = ⟨false⟩ :=
      (Equiv.cast h).injective (Subsingleton.elim _ _)
    cases hEq
  refine ⟨Bun, ⟨X, Y, fun h ↦ hXY (congrArg GeneralizedLens.base h)⟩, X, Y, f₁, f₂, g,
    hXY, rfl, fun hEq ↦ ?_, fun hId ↦ ?_⟩
  · have hP : (TypeCat.ofHom (fun _ : ULift.{u₂} Bool ↦ ⟨true⟩) :
        ULift.{u₂} Bool ⟶ ULift.{u₂} Bool) =
        TypeCat.ofHom (fun _ : ULift.{u₂} Bool ↦ ⟨false⟩) := by
      simpa [f₁, f₂] using hom_passback_eq_of_eq hEq
    cases congrArg (fun u : ULift.{u₂} Bool ⟶ ULift.{u₂} Bool ↦ (u ⟨true⟩).down) hP
  · cases congrArg (fun b : ULift.{u₁} Bool ⟶ ULift.{u₁} Bool ↦ (b ⟨true⟩).down) hId

end GeneralizedLens

end GeneralizedLens

end PaperLib.CategoryTheory
