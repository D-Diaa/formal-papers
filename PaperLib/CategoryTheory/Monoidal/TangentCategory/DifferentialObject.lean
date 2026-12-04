/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.Preadditive
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Differential Objects and Affine Connections in a Tangent Category

This module formalizes **differential objects**, **linear maps** between them, the categories
`DiffCat` and `DLinCat`, **affine vertical connections**, **affine horizontal connections**, and
**affine connections** in a (Cartesian) tangent category following Cockett–Cruttwell (2017, 2018)
and Lucyshyn-Wright (2018), together with non-vacuity witnesses in preadditive Cartesian
categories and `AddCommGrpCat.{u}`.

## Main declarations

* `CategoryTheory.TangentDifferentialObject`: a commutative additive monoid object `obj` in a
  Cartesian tangent category equipped with lift `lift : obj ⟶ T.obj obj` and differential
  projection `diffProj : T.obj obj ⟶ obj` satisfying `lift ≫ diffProj = 𝟙 obj` and axioms
  **DO.1**–**DO.4**.
* `CategoryTheory.IsTangentDiffLinear`: predicate for a morphism between differential objects to
  commute with `lift` and `diffProj`, together with induced `IsAddMonHom` preservation.
* `CategoryTheory.DiffCat` and `CategoryTheory.DLinCat`: categories of differential objects with
  arbitrary morphisms and linear morphisms, respectively, with forgetful functors to `C`.
* `CategoryTheory.AffineVerticalConnection`, `CategoryTheory.AffineHorizontalConnection`, and
  `CategoryTheory.AffineConnection`: vertical connections `κ`, horizontal connections `∇`, full
  affine connections satisfying `horiz_vert` and `decomp`, and the torsion-free predicate.
* `CategoryTheory.TangentDifferentialObject.ofPreadditive`,
  `CategoryTheory.AffineConnection.ofPreadditive`, `CategoryTheory.addCommGrpCatDifferentialObject`,
  `CategoryTheory.addCommGrpCatAffineConnection`, and
  `CategoryTheory.addCommGrpCatDifferentialObject_nontrivial`: canonical witnesses and concrete
  nontriviality in `AddCommGrpCat.{u}` on `ULift.{u} ℤ`.

## References

* J. R. B. Cockett and G. S. H. Cruttwell, *Connections and vertical structures in tangent
  categories*, Appl. Categ. Structures 25 (2017), 859–891.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential bundles and fibrations for tangent
  categories*, Cah. Topol. Géom. Différ. Catég. 59 (2018), 10–92.
* R. B. B. Lucyshyn-Wright, *On the geometric notion of connection and its expression in tangent
  categories*, Theory Appl. Categ. 33 (2018), 832–866.
-/

public section

universe v u

namespace CategoryTheory

open Limits hiding prodComparison prodComparison_fst prodComparison_snd
  prodComparison_fst_assoc prodComparison_snd_assoc terminalComparison
open MonoidalCategory CartesianMonoidalCategory TangentCategory CartesianTangentCategory

section DifferentialObject

/-- A *differential object* in a Cartesian tangent category `C` is a commutative additive monoid
object `(obj, addMon, commAdd)` equipped with a section-retraction pair
`obj ⟶ T.obj obj ⟶ obj` satisfying axioms **DO.1**–**DO.4**. -/
structure TangentDifferentialObject (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [TangentCategory C] [CartesianTangentCategory C] where
  /-- The underlying object in `C`. -/
  obj : C
  /-- The additive monoid object structure on `obj`. -/
  addMon : AddMonObj obj
  /-- Commutativity of `addMon` with respect to the canonical Cartesian braiding. -/
  commAdd : @IsCommAddMonObj C _ _ BraidedCategory.ofCartesianMonoidalCategory obj addMon
  /-- The differential lift morphism `obj ⟶ T.obj obj`. -/
  lift : obj ⟶ T.obj obj
  /-- The differential projection morphism `T.obj obj ⟶ obj`. -/
  diffProj : T.obj obj ⟶ obj
  /-- `diffProj` is a retraction of `lift`. -/
  lift_diffProj : lift ≫ diffProj = 𝟙 obj
  /-- **DO.1** (projection): `diffProj` commutes with addition. -/
  add_diffProj : T.map addMon.add ≫ diffProj =
    prodComparison T obj obj ≫ (diffProj ⊗ₘ diffProj) ≫ addMon.add
  /-- **DO.1** (lift): `lift` commutes with addition. -/
  add_lift : addMon.add ≫ lift =
    (lift ⊗ₘ lift) ≫ inv (prodComparison T obj obj) ≫ T.map addMon.add
  /-- **DO.2** (projection): `diffProj` sends the tangent zero section to the monoid zero. -/
  zero_diffProj : zero.app obj ≫ diffProj = toUnit obj ≫ addMon.zero
  /-- **DO.2** (lift): `p` sends `lift` to the monoid zero. -/
  lift_proj : lift ≫ p.app obj = toUnit obj ≫ addMon.zero
  /-- **DO.3** (projection): `diffProj` intertwines `add.app obj` with `addMon.add`. -/
  T₂_add_diffProj : add.app obj ≫ diffProj =
    CartesianMonoidalCategory.lift (π₀.app obj ≫ diffProj) (π₁.app obj ≫ diffProj) ≫
      addMon.add
  /-- **DO.3** (lift): `lift` intertwines `addMon.add` with `add.app obj`. -/
  add_lift_T₂ : addMon.add ≫ lift =
    (isPullback_T₂ obj).lift (fst obj obj ≫ lift) (snd obj obj ≫ lift)
      (by rw [Category.assoc, lift_proj, Category.assoc, lift_proj,
        comp_toUnit_assoc, comp_toUnit_assoc]) ≫ add.app obj
  /-- **DO.4** (projection): compatibility of `diffProj` with `ℓ`. -/
  ℓ_diffProj : ℓ.app obj ≫ T.map diffProj ≫ diffProj = diffProj
  /-- **DO.4** (lift): compatibility of `lift` with `ℓ`. -/
  lift_ℓ : lift ≫ ℓ.app obj = lift ≫ T.map lift

namespace TangentDifferentialObject

attribute [reassoc (attr := simp)] lift_diffProj
attribute [reassoc] add_diffProj add_lift zero_diffProj lift_proj T₂_add_diffProj
  add_lift_T₂ ℓ_diffProj lift_ℓ

section API

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [TangentCategory C]
  [CartesianTangentCategory C] (A : TangentDifferentialObject C)

/-- The zero morphism `𝟙_ C ⟶ A.obj` of a differential object. -/
def zero : 𝟙_ C ⟶ A.obj := A.addMon.zero

theorem zero_def : A.zero = A.addMon.zero := by rfl

@[simp] theorem zero_eq : A.zero = A.addMon.zero := by rfl

/-- The addition morphism `A.obj ⊗ A.obj ⟶ A.obj` of a differential object. -/
def add : A.obj ⊗ A.obj ⟶ A.obj := A.addMon.add

theorem add_def : A.add = A.addMon.add := by rfl

@[simp] theorem add_eq : A.add = A.addMon.add := by rfl

/-- Left unit law for the additive monoid structure of `A`. -/
@[reassoc] theorem zero_add : A.zero ▷ A.obj ≫ A.add = (λ_ A.obj).hom := by
  rw [zero_def, add_def]; exact A.addMon.zero_add

/-- Right unit law for the additive monoid structure of `A`. -/
@[reassoc] theorem add_zero : A.obj ◁ A.zero ≫ A.add = (ρ_ A.obj).hom := by
  rw [zero_def, add_def]; exact A.addMon.add_zero

/-- Associativity law for the additive monoid structure of `A`. -/
@[reassoc] theorem add_assoc :
    A.add ▷ A.obj ≫ A.add = (α_ A.obj A.obj A.obj).hom ≫ A.obj ◁ A.add ≫ A.add := by
  rw [add_def]; exact A.addMon.add_assoc

/-- Commutativity of addition in `A` expressed with the Cartesian swap. -/
@[reassoc] theorem add_comm :
    CartesianMonoidalCategory.lift (snd A.obj A.obj) (fst A.obj A.obj) ≫ A.add = A.add := by
  let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
  rw [add_def, lift_snd_fst]
  exact @IsCommAddMonObj.add_comm C _ _ BraidedCategory.ofCartesianMonoidalCategory
    A.obj A.addMon A.commAdd

/-- For any `BraidedCategory C` instance, `A.obj` carries `IsCommAddMonObj` via `A.addMon`. -/
theorem isCommAddMonObj [BraidedCategory C] :
    @IsCommAddMonObj C _ _ ‹BraidedCategory C› A.obj A.addMon :=
  let _ := A.addMon
  { add_comm := by
      have hb : (‹BraidedCategory C›) = BraidedCategory.ofCartesianMonoidalCategory :=
        Subsingleton.elim _ _
      rw [hb]
      exact @IsCommAddMonObj.add_comm C _ _ BraidedCategory.ofCartesianMonoidalCategory
        A.obj A.addMon A.commAdd }

/-- Coassociativity form of `lift_ℓ`: `A.lift ≫ ℓ.app A.obj = A.lift ≫ T.map A.lift`. -/
@[reassoc] theorem lift_coassoc : A.lift ≫ ℓ.app A.obj = A.lift ≫ T.map A.lift :=
  A.lift_ℓ

end API

section Constructors

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [TangentCategory C]
  [CartesianTangentCategory C]

/-- Construct a `TangentDifferentialObject C` from an `AddMonObj X` satisfying swap
commutativity and the differential object axioms **DO.1**–**DO.4**. -/
@[expose] def ofAddMonObj (X : C) [inst : AddMonObj X]
    (hcomm : CartesianMonoidalCategory.lift (snd X X) (fst X X) ≫ inst.add = inst.add)
    (lift : X ⟶ T.obj X) (diffProj : T.obj X ⟶ X)
    (lift_diffProj : lift ≫ diffProj = 𝟙 X)
    (add_diffProj : T.map inst.add ≫ diffProj =
      prodComparison T X X ≫ (diffProj ⊗ₘ diffProj) ≫ inst.add)
    (add_lift : inst.add ≫ lift =
      (lift ⊗ₘ lift) ≫ inv (prodComparison T X X) ≫ T.map inst.add)
    (zero_diffProj : TangentCategory.zero.app X ≫ diffProj = toUnit X ≫ inst.zero)
    (lift_proj : lift ≫ p.app X = toUnit X ≫ inst.zero)
    (T₂_add_diffProj : TangentCategory.add.app X ≫ diffProj =
      CartesianMonoidalCategory.lift (π₀.app X ≫ diffProj) (π₁.app X ≫ diffProj) ≫ inst.add)
    (add_lift_T₂ : inst.add ≫ lift =
      (isPullback_T₂ X).lift (fst X X ≫ lift) (snd X X ≫ lift)
        (by rw [Category.assoc, lift_proj, Category.assoc, lift_proj,
          comp_toUnit_assoc, comp_toUnit_assoc]) ≫ TangentCategory.add.app X)
    (ℓ_diffProj : ℓ.app X ≫ T.map diffProj ≫ diffProj = diffProj)
    (lift_ℓ : lift ≫ ℓ.app X = lift ≫ T.map lift) :
    TangentDifferentialObject C where
  obj := X
  addMon := inst
  commAdd := @IsCommAddMonObj.mk C _ _ BraidedCategory.ofCartesianMonoidalCategory X inst hcomm
  lift := lift
  diffProj := diffProj
  lift_diffProj := lift_diffProj
  add_diffProj := add_diffProj
  add_lift := add_lift
  zero_diffProj := zero_diffProj
  lift_proj := lift_proj
  T₂_add_diffProj := T₂_add_diffProj
  add_lift_T₂ := add_lift_T₂
  ℓ_diffProj := ℓ_diffProj
  lift_ℓ := lift_ℓ

section
variable (X : C) [inst : AddMonObj X]
  (hc : CartesianMonoidalCategory.lift (snd X X) (fst X X) ≫ inst.add = inst.add)
  (hl : X ⟶ T.obj X) (hp : T.obj X ⟶ X) (h1 : hl ≫ hp = 𝟙 X)
  (h2 : T.map inst.add ≫ hp = prodComparison T X X ≫ (hp ⊗ₘ hp) ≫ inst.add)
  (h3 : inst.add ≫ hl = (hl ⊗ₘ hl) ≫ inv (prodComparison T X X) ≫ T.map inst.add)
  (h4 : TangentCategory.zero.app X ≫ hp = toUnit X ≫ inst.zero)
  (h5 : hl ≫ p.app X = toUnit X ≫ inst.zero)
  (h6 : TangentCategory.add.app X ≫ hp =
    CartesianMonoidalCategory.lift (π₀.app X ≫ hp) (π₁.app X ≫ hp) ≫ inst.add)
  (h7 : inst.add ≫ hl =
    (isPullback_T₂ X).lift (fst X X ≫ hl) (snd X X ≫ hl)
      (by rw [Category.assoc, h5, Category.assoc, h5,
        comp_toUnit_assoc, comp_toUnit_assoc]) ≫ TangentCategory.add.app X)
  (h8 : ℓ.app X ≫ T.map hp ≫ hp = hp)
  (h9 : hl ≫ ℓ.app X = hl ≫ T.map hl)

theorem ofAddMonObj_def :
    ofAddMonObj X hc hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9 =
      { obj := X, addMon := inst,
        commAdd := @IsCommAddMonObj.mk C _ _ BraidedCategory.ofCartesianMonoidalCategory X inst hc,
        lift := hl, diffProj := hp, lift_diffProj := h1, add_diffProj := h2, add_lift := h3,
        zero_diffProj := h4, lift_proj := h5, T₂_add_diffProj := h6, add_lift_T₂ := h7,
        ℓ_diffProj := h8, lift_ℓ := h9 } := rfl

@[simp] theorem ofAddMonObj_obj :
    (ofAddMonObj X hc hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9).obj = X := rfl
@[simp] theorem ofAddMonObj_addMon :
    (ofAddMonObj X hc hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9).addMon = inst := rfl
@[simp] theorem ofAddMonObj_lift :
    (ofAddMonObj X hc hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9).lift = hl := rfl
@[simp] theorem ofAddMonObj_diffProj :
    (ofAddMonObj X hc hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9).diffProj = hp := rfl
end

/-- Construct a `TangentDifferentialObject C` using an ambient `[BraidedCategory C]` and
`[IsCommAddMonObj X]` instance. -/
@[expose] def ofCommAddMonObj [BraidedCategory C] (X : C) [inst : AddMonObj X]
    [hcomm : IsCommAddMonObj X] (lift : X ⟶ T.obj X) (diffProj : T.obj X ⟶ X)
    (lift_diffProj : lift ≫ diffProj = 𝟙 X)
    (add_diffProj : T.map inst.add ≫ diffProj =
      prodComparison T X X ≫ (diffProj ⊗ₘ diffProj) ≫ inst.add)
    (add_lift : inst.add ≫ lift =
      (lift ⊗ₘ lift) ≫ inv (prodComparison T X X) ≫ T.map inst.add)
    (zero_diffProj : TangentCategory.zero.app X ≫ diffProj = toUnit X ≫ inst.zero)
    (lift_proj : lift ≫ p.app X = toUnit X ≫ inst.zero)
    (T₂_add_diffProj : TangentCategory.add.app X ≫ diffProj =
      CartesianMonoidalCategory.lift (π₀.app X ≫ diffProj) (π₁.app X ≫ diffProj) ≫ inst.add)
    (add_lift_T₂ : inst.add ≫ lift =
      (isPullback_T₂ X).lift (fst X X ≫ lift) (snd X X ≫ lift)
        (by rw [Category.assoc, lift_proj, Category.assoc, lift_proj,
          comp_toUnit_assoc, comp_toUnit_assoc]) ≫ TangentCategory.add.app X)
    (ℓ_diffProj : ℓ.app X ≫ T.map diffProj ≫ diffProj = diffProj)
    (lift_ℓ : lift ≫ ℓ.app X = lift ≫ T.map lift) :
    TangentDifferentialObject C :=
  ofAddMonObj X
    (by rw [lift_snd_fst]
        exact hcomm.add_comm)
    lift diffProj lift_diffProj add_diffProj add_lift zero_diffProj lift_proj
    T₂_add_diffProj add_lift_T₂ ℓ_diffProj lift_ℓ

section
variable [BraidedCategory C] (X : C) [inst : AddMonObj X] [hcomm : IsCommAddMonObj X]
  (hl : X ⟶ T.obj X) (hp : T.obj X ⟶ X) (h1 : hl ≫ hp = 𝟙 X)
  (h2 : T.map inst.add ≫ hp = prodComparison T X X ≫ (hp ⊗ₘ hp) ≫ inst.add)
  (h3 : inst.add ≫ hl = (hl ⊗ₘ hl) ≫ inv (prodComparison T X X) ≫ T.map inst.add)
  (h4 : TangentCategory.zero.app X ≫ hp = toUnit X ≫ inst.zero)
  (h5 : hl ≫ p.app X = toUnit X ≫ inst.zero)
  (h6 : TangentCategory.add.app X ≫ hp =
    CartesianMonoidalCategory.lift (π₀.app X ≫ hp) (π₁.app X ≫ hp) ≫ inst.add)
  (h7 : inst.add ≫ hl =
    (isPullback_T₂ X).lift (fst X X ≫ hl) (snd X X ≫ hl)
      (by rw [Category.assoc, h5, Category.assoc, h5,
        comp_toUnit_assoc, comp_toUnit_assoc]) ≫ TangentCategory.add.app X)
  (h8 : ℓ.app X ≫ T.map hp ≫ hp = hp)
  (h9 : hl ≫ ℓ.app X = hl ≫ T.map hl)

theorem ofCommAddMonObj_def :
    ofCommAddMonObj X hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9 =
      ofAddMonObj X (ofCommAddMonObj X hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9).commAdd.add_comm
        hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9 := rfl

@[simp] theorem ofCommAddMonObj_obj :
    (ofCommAddMonObj X hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9).obj = X := rfl
@[simp] theorem ofCommAddMonObj_addMon :
    (ofCommAddMonObj X hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9).addMon = inst := rfl
@[simp] theorem ofCommAddMonObj_lift :
    (ofCommAddMonObj X hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9).lift = hl := rfl
@[simp] theorem ofCommAddMonObj_diffProj :
    (ofCommAddMonObj X hl hp h1 h2 h3 h4 h5 h6 h7 h8 h9).diffProj = hp := rfl
end

end Constructors

end TangentDifferentialObject

end DifferentialObject

section LinearAndCategories

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [TangentCategory C]
  [CartesianTangentCategory C]

/-- A morphism `f : A.obj ⟶ B.obj` between differential objects is *linear* when it commutes
with both the differential lifts and differential projections. -/
def IsTangentDiffLinear {A B : TangentDifferentialObject C} (f : A.obj ⟶ B.obj) : Prop :=
  A.lift ≫ T.map f = f ≫ B.lift ∧ T.map f ≫ B.diffProj = A.diffProj ≫ f

theorem isTangentDiffLinear_def {A B : TangentDifferentialObject C} (f : A.obj ⟶ B.obj) :
    IsTangentDiffLinear f =
      (A.lift ≫ T.map f = f ≫ B.lift ∧ T.map f ≫ B.diffProj = A.diffProj ≫ f) := by rfl

theorem isTangentDiffLinear_iff {A B : TangentDifferentialObject C} (f : A.obj ⟶ B.obj) :
    IsTangentDiffLinear f ↔
      A.lift ≫ T.map f = f ≫ B.lift ∧ T.map f ≫ B.diffProj = A.diffProj ≫ f := by rfl

namespace IsTangentDiffLinear

@[reassoc] theorem lift_natural {A B : TangentDifferentialObject C} {f : A.obj ⟶ B.obj}
    (hf : IsTangentDiffLinear f) : A.lift ≫ T.map f = f ≫ B.lift := hf.1

@[reassoc] theorem diffProj_natural {A B : TangentDifferentialObject C} {f : A.obj ⟶ B.obj}
    (hf : IsTangentDiffLinear f) : T.map f ≫ B.diffProj = A.diffProj ≫ f := hf.2

/-- The identity morphism on a differential object is linear. -/
theorem id (A : TangentDifferentialObject C) : IsTangentDiffLinear (𝟙 A.obj) := by
  rw [isTangentDiffLinear_iff]
  simp

/-- Linear morphisms between differential objects are closed under composition. -/
theorem comp {A B D : TangentDifferentialObject C} {f : A.obj ⟶ B.obj} {g : B.obj ⟶ D.obj}
    (hf : IsTangentDiffLinear f) (hg : IsTangentDiffLinear g) :
    IsTangentDiffLinear (f ≫ g) := by
  rw [isTangentDiffLinear_iff]
  refine ⟨?_, ?_⟩
  · rw [T.map_comp, hf.lift_natural_assoc, hg.lift_natural, Category.assoc]
  · rw [T.map_comp, Category.assoc, hg.diffProj_natural, ← Category.assoc, hf.diffProj_natural,
      Category.assoc]

/-- Every linear morphism between differential objects preserves the zero morphism. -/
@[reassoc] theorem zero_hom {A B : TangentDifferentialObject C} {f : A.obj ⟶ B.obj}
    (hf : IsTangentDiffLinear f) : A.addMon.zero ≫ f = B.addMon.zero := by
  have h1 : A.addMon.zero ≫ toUnit A.obj = 𝟙 (𝟙_ C) := toUnit_unique _ _
  have h2 : A.addMon.zero ≫ f ≫ toUnit B.obj = 𝟙 (𝟙_ C) := toUnit_unique _ _
  calc
    A.addMon.zero ≫ f
      = (A.addMon.zero ≫ toUnit A.obj) ≫ A.addMon.zero ≫ f := by rw [h1, Category.id_comp]
    _ = A.addMon.zero ≫ (toUnit A.obj ≫ A.addMon.zero) ≫ f := by simp only [Category.assoc]
    _ = A.addMon.zero ≫ (A.lift ≫ p.app A.obj) ≫ f := by rw [A.lift_proj]
    _ = A.addMon.zero ≫ A.lift ≫ T.map f ≫ p.app B.obj := by
      simp only [Category.assoc, p.naturality, Functor.id_map]
    _ = A.addMon.zero ≫ f ≫ B.lift ≫ p.app B.obj := by rw [hf.lift_natural_assoc]
    _ = (A.addMon.zero ≫ f ≫ toUnit B.obj) ≫ B.addMon.zero := by
      simp only [B.lift_proj, Category.assoc]
    _ = B.addMon.zero := by rw [h2, Category.id_comp]

/-- Every linear morphism between differential objects preserves addition. -/
@[reassoc] theorem add_hom {A B : TangentDifferentialObject C} {f : A.obj ⟶ B.obj}
    (hf : IsTangentDiffLinear f) :
    A.addMon.add ≫ f = (f ⊗ₘ f) ≫ B.addMon.add := by
  have h_lift :
      (isPullback_T₂ A.obj).lift (fst A.obj A.obj ≫ A.lift) (snd A.obj A.obj ≫ A.lift)
          (by rw [Category.assoc, A.lift_proj, Category.assoc, A.lift_proj,
            comp_toUnit_assoc, comp_toUnit_assoc]) ≫ T₂.map f =
        (f ⊗ₘ f) ≫ (isPullback_T₂ B.obj).lift (fst B.obj B.obj ≫ B.lift)
          (snd B.obj B.obj ≫ B.lift)
          (by rw [Category.assoc, B.lift_proj, Category.assoc, B.lift_proj,
            comp_toUnit_assoc, comp_toUnit_assoc]) := by
    apply (isPullback_T₂ B.obj).hom_ext
    · rw [Category.assoc, π₀.naturality]
      simp only [IsPullback.lift_fst, IsPullback.lift_fst_assoc, Category.assoc,
        tensorHom_fst_assoc, hf.lift_natural]
    · rw [Category.assoc, π₁.naturality]
      simp only [IsPullback.lift_snd, IsPullback.lift_snd_assoc, Category.assoc,
        tensorHom_snd_assoc, hf.lift_natural]
  have h_main : A.addMon.add ≫ f ≫ B.lift = (f ⊗ₘ f) ≫ B.addMon.add ≫ B.lift := by
    calc
      A.addMon.add ≫ f ≫ B.lift
        = (A.addMon.add ≫ A.lift) ≫ T.map f := by rw [← hf.lift_natural, Category.assoc]
      _ = ((isPullback_T₂ A.obj).lift (fst A.obj A.obj ≫ A.lift) (snd A.obj A.obj ≫ A.lift) _ ≫
          add.app A.obj) ≫ T.map f := by rw [A.add_lift_T₂]
      _ = (isPullback_T₂ A.obj).lift (fst A.obj A.obj ≫ A.lift) (snd A.obj A.obj ≫ A.lift) _ ≫
          T₂.map f ≫ add.app B.obj := by
        rw [Category.assoc, ← add.naturality f]
      _ = (f ⊗ₘ f) ≫ B.addMon.add ≫ B.lift := by
        rw [← Category.assoc, h_lift, Category.assoc, ← B.add_lift_T₂]
  have h_proj := congrArg (· ≫ B.diffProj) h_main
  simpa only [Category.assoc, B.lift_diffProj, Category.comp_id] using h_proj

/-- Every linear morphism between differential objects is an `IsAddMonHom`. -/
theorem isAddMonHom {A B : TangentDifferentialObject C} {f : A.obj ⟶ B.obj}
    (hf : IsTangentDiffLinear f) :
    @IsAddMonHom C _ _ A.obj B.obj A.addMon B.addMon f :=
  @IsAddMonHom.mk C _ _ A.obj B.obj A.addMon B.addMon f hf.zero_hom hf.add_hom

end IsTangentDiffLinear

@[simp] theorem isTangentDiffLinear_id (A : TangentDifferentialObject C) :
    IsTangentDiffLinear (𝟙 A.obj) := IsTangentDiffLinear.id A

end LinearAndCategories

section DiffCatSection

/-- The category `Diff(C)` of differential objects in `C` and arbitrary morphisms between their
underlying objects. -/
@[ext] structure DiffCat (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [TangentCategory C] [CartesianTangentCategory C] where
  /-- The underlying differential object. -/
  of : TangentDifferentialObject C

namespace DiffCat

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [TangentCategory C]
  [CartesianTangentCategory C]

instance instCategory : Category (DiffCat C) where
  Hom X Y := X.of.obj ⟶ Y.of.obj
  id X := 𝟙 X.of.obj
  comp f g := f ≫ g

theorem id_def (X : DiffCat C) : (𝟙 X : X.of.obj ⟶ X.of.obj) = 𝟙 X.of.obj := rfl
theorem comp_def {X Y Z : DiffCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X.of.obj ⟶ Z.of.obj) = (f : X.of.obj ⟶ Y.of.obj) ≫ (g : Y.of.obj ⟶ Z.of.obj) :=
  rfl

@[simp] theorem id_eq (X : DiffCat C) : (𝟙 X : X.of.obj ⟶ X.of.obj) = 𝟙 X.of.obj := rfl

variable (C) in
/-- The forgetful functor `DiffCat C ⥤ C` sending a differential object to its underlying
object. -/
@[expose] def forget : DiffCat C ⥤ C where
  obj X := X.of.obj
  map f := f

theorem forget_def : forget C = { obj := fun X ↦ X.of.obj, map := fun f ↦ f } := rfl
@[simp] theorem forget_obj (X : DiffCat C) : (forget C).obj X = X.of.obj := rfl
@[simp] theorem forget_map {X Y : DiffCat C} (f : X ⟶ Y) : (forget C).map f = f := rfl

instance instFaithfulForget : (forget C).Faithful where
  map_injective h := h

end DiffCat

end DiffCatSection

section DLinCatSection

/-- The category `DLin(C)` of differential objects in `C` and linear morphisms. -/
@[ext] structure DLinCat (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [TangentCategory C] [CartesianTangentCategory C] where
  /-- The underlying differential object. -/
  of : TangentDifferentialObject C

namespace DLinCat

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [TangentCategory C]
  [CartesianTangentCategory C]

instance instCategory : Category (DLinCat C) where
  Hom X Y := { f : X.of.obj ⟶ Y.of.obj // IsTangentDiffLinear f }
  id X := ⟨𝟙 X.of.obj, IsTangentDiffLinear.id X.of⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

@[ext] theorem hom_ext {X Y : DLinCat C} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

theorem id_def (X : DLinCat C) :
    (𝟙 X : X ⟶ X) = ⟨𝟙 X.of.obj, IsTangentDiffLinear.id X.of⟩ := rfl
theorem comp_def {X Y Z : DLinCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X ⟶ Z) = ⟨f.1 ≫ g.1, f.2.comp g.2⟩ := rfl

@[simp] theorem id_eq (X : DLinCat C) : (𝟙 X : X ⟶ X).1 = 𝟙 X.of.obj := rfl
@[simp] theorem comp_eq {X Y Z : DLinCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X ⟶ Z).1 = f.1 ≫ g.1 := rfl

variable (C) in
/-- The forgetful functor `DLinCat C ⥤ C`. -/
@[expose] def forget : DLinCat C ⥤ C where
  obj X := X.of.obj
  map f := f.1

theorem forget_def : forget C = { obj := fun X ↦ X.of.obj, map := fun f ↦ f.1 } := rfl
@[simp] theorem forget_obj (X : DLinCat C) : (forget C).obj X = X.of.obj := rfl
@[simp] theorem forget_map {X Y : DLinCat C} (f : X ⟶ Y) : (forget C).map f = f.1 := rfl

instance instFaithfulForget : (forget C).Faithful where
  map_injective h := hom_ext h

variable (C) in
/-- The wide subcategory inclusion `DLinCat C ⥤ DiffCat C`. -/
@[expose] def toDiffCat : DLinCat C ⥤ DiffCat C where
  obj X := ⟨X.of⟩
  map f := f.1

theorem toDiffCat_def : toDiffCat C = { obj := fun X ↦ ⟨X.of⟩, map := fun f ↦ f.1 } := rfl
@[simp] theorem toDiffCat_obj (X : DLinCat C) : (toDiffCat C).obj X = ⟨X.of⟩ := rfl
@[simp] theorem toDiffCat_map {X Y : DLinCat C} (f : X ⟶ Y) :
    (toDiffCat C).map f = f.1 := rfl

instance instFaithfulToDiffCat : (toDiffCat C).Faithful where
  map_injective h := hom_ext h

end DLinCat

end DLinCatSection

section AffineConnections

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- An *affine vertical connection* on `M : C` is a retraction `κ : T(T M) ⟶ T M` of `ℓ.app M`
that is compatible with both vertical lifts `ℓ.app (T.obj M)` and
`T.map (ℓ.app M) ≫ c.app (T.obj M)` on `T(T M)`. -/
structure AffineVerticalConnection (M : C) where
  /-- The vertical descent morphism `T.obj (T.obj M) ⟶ T.obj M`. -/
  κ : T.obj (T.obj M) ⟶ T.obj M
  /-- `κ` is a retraction of `ℓ.app M`. -/
  ℓ_κ : ℓ.app M ≫ κ = 𝟙 (T.obj M)
  /-- Compatibility of `κ` with the outer vertical lift `ℓ.app (T.obj M)`. -/
  ℓ_T_κ : ℓ.app (T.obj M) ≫ T.map κ = κ ≫ ℓ.app M
  /-- Compatibility of `κ` with the inner vertical lift `T.map (ℓ.app M) ≫ c.app (T.obj M)`. -/
  T_ℓ_c_T_κ : T.map (ℓ.app M) ≫ c.app (T.obj M) ≫ T.map κ = κ ≫ ℓ.app M

namespace AffineVerticalConnection

attribute [reassoc (attr := simp)] ℓ_κ
attribute [reassoc] ℓ_T_κ T_ℓ_c_T_κ

section API

variable {M : C} (conn : AffineVerticalConnection M)

private lemma proj_zero_κ_eq_κ_proj_zero :
    p.app (T.obj M) ≫ zero.app (T.obj M) ≫ conn.κ = conn.κ ≫ p.app M ≫ zero.app M := by
  have hp : T.map conn.κ ≫ p.app (T.obj M) = p.app (T.obj (T.obj M)) ≫ conn.κ := by
    simpa only [Functor.id_map, Functor.id_obj] using p.naturality conn.κ
  rw [← Category.assoc, ← ℓ_proj_fst, Category.assoc, ← hp, ← Category.assoc,
    conn.ℓ_T_κ, Category.assoc, ℓ_proj_fst]

private lemma map_proj_map_zero_κ_eq_κ_proj_zero :
    T.map (p.app M) ≫ T.map (zero.app M) ≫ conn.κ = conn.κ ≫ p.app M ≫ zero.app M := by
  have hp : p.app (T.obj (T.obj M)) ≫ conn.κ = T.map conn.κ ≫ p.app (T.obj M) := by
    simpa only [Functor.id_map, Functor.id_obj] using (p.naturality conn.κ).symm
  calc
    T.map (p.app M) ≫ T.map (zero.app M) ≫ conn.κ
      = T.map (p.app M ≫ zero.app M) ≫ conn.κ := by rw [T.map_comp_assoc]
    _ = T.map (ℓ.app M ≫ p.app (T.obj M)) ≫ conn.κ := by rw [ℓ_proj_fst]
    _ = T.map (ℓ.app M) ≫ T.map (p.app (T.obj M)) ≫ conn.κ := by rw [T.map_comp_assoc]
    _ = T.map (ℓ.app M) ≫ c.app (T.obj M) ≫ p.app (T.obj (T.obj M)) ≫ conn.κ := by
      rw [c_proj_snd_assoc]
    _ = (T.map (ℓ.app M) ≫ c.app (T.obj M) ≫ T.map conn.κ) ≫ p.app (T.obj M) := by
      rw [hp, Category.assoc, Category.assoc]
    _ = conn.κ ≫ ℓ.app M ≫ p.app (T.obj M) := by rw [conn.T_ℓ_c_T_κ, Category.assoc]
    _ = conn.κ ≫ p.app M ≫ zero.app M := by rw [ℓ_proj_fst]

/-- Composing `zero.app (T.obj M)` with `conn.κ` yields `p.app M ≫ zero.app M`. -/
@[reassoc] theorem zero_κ : zero.app (T.obj M) ≫ conn.κ = p.app M ≫ zero.app M := by
  have h12 := congrArg (zero.app (T.obj M) ≫ ·)
    ((proj_zero_κ_eq_κ_proj_zero conn).trans (map_proj_map_zero_κ_eq_κ_proj_zero conn).symm)
  have hzero : zero.app (T.obj M) ≫ T.map (p.app M) = p.app M ≫ zero.app M := by
    simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality (p.app M)).symm
  have hpz : zero.app (T.obj M) ≫ p.app (T.obj M) = 𝟙 (T.obj M) := by
    simpa only [Functor.id_obj] using zero_proj (T.obj M)
  have hlhs : zero.app (T.obj M) ≫ p.app (T.obj M) ≫ zero.app (T.obj M) ≫ conn.κ =
      zero.app (T.obj M) ≫ conn.κ := by
    dsimp only [Functor.id_obj]
    rw [← Category.assoc, hpz, Category.id_comp]
  have hrhs : zero.app (T.obj M) ≫ T.map (p.app M) ≫ T.map (zero.app M) ≫ conn.κ =
      p.app M ≫ zero.app M := by
    dsimp only [Functor.id_obj]
    rw [← Category.assoc, hzero, Category.assoc, ← Category.assoc (zero.app M), ← zero_ℓ,
      Category.assoc, conn.ℓ_κ, Category.comp_id]
  exact hlhs.symm.trans (h12.trans hrhs)

/-- Composing `T.map (zero.app M)` with `conn.κ` yields `p.app M ≫ zero.app M`. -/
@[reassoc] theorem map_zero_κ : T.map (zero.app M) ≫ conn.κ = p.app M ≫ zero.app M := by
  have heq : T.map (p.app M) ≫ T.map (zero.app M) ≫ conn.κ =
      p.app (T.obj M) ≫ p.app M ≫ zero.app M := by
    rw [map_proj_map_zero_κ_eq_κ_proj_zero, ← proj_zero_κ_eq_κ_proj_zero, conn.zero_κ]
  have hleft := congrArg (T.map (zero.app M) ≫ ·) heq
  have hid : T.map (zero.app M) ≫ T.map (p.app M) = 𝟙 (T.obj M) := by
    dsimp only [Functor.id_obj]
    rw [← T.map_comp, zero_proj, T.map_id]
  have hpz : T.map (zero.app M) ≫ p.app (T.obj M) = p.app M ≫ zero.app M := by
    simpa only [Functor.id_map, Functor.id_obj] using p.naturality (zero.app M)
  have hzp : zero.app M ≫ p.app M = 𝟙 M := by
    simpa only [Functor.id_obj] using zero_proj M
  calc
    T.map (zero.app M) ≫ conn.κ
      = (T.map (zero.app M) ≫ T.map (p.app M)) ≫ T.map (zero.app M) ≫ conn.κ := by
        dsimp only [Functor.id_obj]; rw [hid, Category.id_comp]
    _ = T.map (zero.app M) ≫ p.app (T.obj M) ≫ p.app M ≫ zero.app M := by
      simpa only [Category.assoc] using hleft
    _ = (p.app M ≫ zero.app M) ≫ p.app M ≫ zero.app M := by
      rw [← Category.assoc, hpz]
    _ = p.app M ≫ (zero.app M ≫ p.app M) ≫ zero.app M := by
      simp only [Category.assoc]
    _ = p.app M ≫ zero.app M := by
      dsimp only [Functor.id_obj]; rw [hzp, Category.id_comp]

/-- Any affine vertical connection projects along `p.app M` to `p.app (T.obj M) ≫ p.app M`. -/
@[reassoc] theorem κ_proj : conn.κ ≫ p.app M = p.app (T.obj M) ≫ p.app M := by
  have h1 : conn.κ ≫ p.app M ≫ zero.app M = p.app (T.obj M) ≫ p.app M ≫ zero.app M := by
    rw [← proj_zero_κ_eq_κ_proj_zero, conn.zero_κ]
  simpa only [Functor.id_obj, Category.assoc, zero_proj, Category.comp_id] using
    congrArg (· ≫ p.app M) h1

/-- Any affine vertical connection also satisfies `conn.κ ≫ p.app M = T.map (p.app M) ≫ p.app M`. -/
@[reassoc] theorem κ_map_proj : conn.κ ≫ p.app M = T.map (p.app M) ≫ p.app M := by
  have hp : T.map (p.app M) ≫ p.app M = p.app (T.obj M) ≫ p.app M := by
    simpa only [Functor.id_map, Functor.id_obj] using p.naturality (p.app M)
  exact (conn.κ_proj).trans hp.symm

/-- Compatibility condition for the universal lift appearing in the decomposition law of an
affine connection. -/
theorem vert_lift_cond :
    (p.app (T.obj M) ≫ zero.app (T.obj M)) ≫ T.map (p.app M) =
      (conn.κ ≫ ℓ.app M) ≫ T.map (p.app M) := by
  have hzero : zero.app (T.obj M) ≫ T.map (p.app M) = p.app M ≫ zero.app M := by
    simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality (p.app M)).symm
  rw [Category.assoc, hzero, Category.assoc, ℓ_proj, conn.κ_proj_assoc]

/-- An affine vertical connection is *torsion-free* (symmetric) if `c.app M ≫ conn.κ = conn.κ`. -/
def IsTorsionFree : Prop := c.app M ≫ conn.κ = conn.κ

theorem isTorsionFree_def : conn.IsTorsionFree = (c.app M ≫ conn.κ = conn.κ) := by rfl

theorem isTorsionFree_iff : conn.IsTorsionFree ↔ c.app M ≫ conn.κ = conn.κ := by rfl

end API

end AffineVerticalConnection

/-- An *affine horizontal connection* on `M : C` is a section `nabla : T₂.obj M ⟶ T(T M)` of
`(p.app (T.obj M), T.map (p.app M))` that is compatible with both vertical lifts on `T(T M)`. -/
structure AffineHorizontalConnection (M : C) where
  /-- The horizontal lift morphism `T₂.obj M ⟶ T.obj (T.obj M)`. -/
  nabla : T₂.obj M ⟶ T.obj (T.obj M)
  /-- First projection section condition: `nabla ≫ p.app (T.obj M) = π₀.app M`. -/
  nabla_fst : nabla ≫ p.app (T.obj M) = π₀.app M
  /-- Second projection section condition: `nabla ≫ T.map (p.app M) = π₁.app M`. -/
  nabla_snd : nabla ≫ T.map (p.app M) = π₁.app M
  /-- Compatibility of `nabla` with the inner vertical lift
  `T.map (ℓ.app M) ≫ c.app (T.obj M)`. -/
  nabla_lift_fst :
    (preserves_T₂_one M).lift (π₀.app M ≫ ℓ.app M) (π₁.app M ≫ zero.app (T.obj M))
        (by rw [Category.assoc, ℓ_proj, Category.assoc]
            have hz : zero.app (T.obj M) ≫ T.map (p.app M) = p.app M ≫ zero.app M := by
              simpa only [Functor.id_map, Functor.id_obj] using (zero.naturality (p.app M)).symm
            rw [hz, ← Category.assoc, (isPullback_T₂ M).w, Category.assoc]) ≫ T.map nabla =
      nabla ≫ T.map (ℓ.app M) ≫ c.app (T.obj M)
  /-- Compatibility of `nabla` with the outer vertical lift `ℓ.app (T.obj M)`. -/
  nabla_lift_snd :
    (preserves_T₂_one M).lift (π₀.app M ≫ zero.app (T.obj M)) (π₁.app M ≫ ℓ.app M)
        (μ_lift_cond M) ≫ T.map nabla =
      nabla ≫ ℓ.app (T.obj M)

namespace AffineHorizontalConnection

attribute [reassoc (attr := simp)] nabla_fst nabla_snd
attribute [reassoc] nabla_lift_fst nabla_lift_snd

end AffineHorizontalConnection

namespace AffineConnection

/-- Projection compatibility condition ensuring that the vertical and horizontal summands in the
affine connection decomposition lie in the same fiber over `p.app (T.obj M)`. -/
theorem decomp_cond {M : C} (vert : AffineVerticalConnection M)
    (horiz : AffineHorizontalConnection M) :
    ((preserves_T₂_one M).lift (p.app (T.obj M) ≫ zero.app (T.obj M)) (vert.κ ≫ ℓ.app M)
        (vert.vert_lift_cond) ≫ T.map (add.app M)) ≫ p.app (T.obj M) =
      ((isPullback_T₂ M).lift (p.app (T.obj M)) (T.map (p.app M))
        (by simpa only [Functor.id_map, Functor.id_obj] using (p.naturality (p.app M)).symm) ≫
        horiz.nabla) ≫ p.app (T.obj M) := by
  have hpadd : T.map (add.app M) ≫ p.app (T.obj M) = p.app (T₂.obj M) ≫ add.app M := by
    simpa only [Functor.id_map, Functor.id_obj] using p.naturality (add.app M)
  have hlift : (preserves_T₂_one M).lift (p.app (T.obj M) ≫ zero.app (T.obj M))
        (vert.κ ≫ ℓ.app M) (vert.vert_lift_cond) ≫ p.app (T₂.obj M) =
      (isPullback_T₂ M).lift (p.app (T.obj M)) (p.app (T.obj M) ≫ p.app M ≫ zero.app M)
        (by simp [Category.assoc]) := by
    apply (isPullback_T₂ M).hom_ext
    · have hp0 : p.app (T₂.obj M) ≫ π₀.app M = T.map (π₀.app M) ≫ p.app (T.obj M) := by
        simpa only [Functor.id_map, Functor.id_obj] using (p.naturality (π₀.app M)).symm
      rw [Category.assoc, hp0, (preserves_T₂_one M).lift_fst_assoc, Category.assoc]
      simp only [Functor.id_obj, zero_proj, Category.comp_id, IsPullback.lift_fst]
    · have hp1 : p.app (T₂.obj M) ≫ π₁.app M = T.map (π₁.app M) ≫ p.app (T.obj M) := by
        simpa only [Functor.id_map, Functor.id_obj] using (p.naturality (π₁.app M)).symm
      rw [Category.assoc, hp1, (preserves_T₂_one M).lift_snd_assoc, Category.assoc, ℓ_proj_fst,
        ← Category.assoc, vert.κ_proj, Category.assoc, IsPullback.lift_snd]
  have hlhs : ((preserves_T₂_one M).lift (p.app (T.obj M) ≫ zero.app (T.obj M))
        (vert.κ ≫ ℓ.app M) (vert.vert_lift_cond) ≫ T.map (add.app M)) ≫ p.app (T.obj M) =
      p.app (T.obj M) := by
    rw [Category.assoc, hpadd, ← Category.assoc, hlift]
    have hfac : (isPullback_T₂ M).lift (p.app (T.obj M))
          (p.app (T.obj M) ≫ p.app M ≫ zero.app M) (by simp [Category.assoc]) =
        p.app (T.obj M) ≫ (isPullback_T₂ M).lift (𝟙 (T.obj M)) (p.app M ≫ zero.app M)
          (by simp) := by
      apply (isPullback_T₂ M).hom_ext <;> simp
    rw [hfac, Category.assoc, add_zero_id]
    simp only [Functor.id_obj, Category.comp_id]
  have hrhs : ((isPullback_T₂ M).lift (p.app (T.obj M)) (T.map (p.app M))
        (by simpa only [Functor.id_map, Functor.id_obj] using (p.naturality (p.app M)).symm) ≫
        horiz.nabla) ≫ p.app (T.obj M) =
      p.app (T.obj M) := by
    rw [Category.assoc, horiz.nabla_fst, IsPullback.lift_fst]
  exact hlhs.trans hrhs.symm

end AffineConnection

/-- A *(full) affine connection* on `M : C` pairs an `AffineVerticalConnection M` and an
`AffineHorizontalConnection M` satisfying `horiz_vert` and the tangent decomposition law
`decomp`. -/
structure AffineConnection (M : C) where
  /-- The vertical connection component `κ`. -/
  vert : AffineVerticalConnection M
  /-- The horizontal connection component `nabla`. -/
  horiz : AffineHorizontalConnection M
  /-- `horiz.nabla ≫ vert.κ` vanishes to the zero section `π₀.app M ≫ p.app M ≫ zero.app M`. -/
  horiz_vert : horiz.nabla ≫ vert.κ = π₀.app M ≫ p.app M ≫ zero.app M
  /-- Decomposition of `T(T M)` as the fiberwise sum of the vertical and horizontal parts. -/
  decomp :
    (isPullback_T₂ (T.obj M)).lift
      ((preserves_T₂_one M).lift (p.app (T.obj M) ≫ zero.app (T.obj M)) (vert.κ ≫ ℓ.app M)
        (vert.vert_lift_cond) ≫ T.map (add.app M))
      ((isPullback_T₂ M).lift (p.app (T.obj M)) (T.map (p.app M))
        (by simpa only [Functor.id_map, Functor.id_obj] using (p.naturality (p.app M)).symm) ≫
        horiz.nabla)
      (AffineConnection.decomp_cond vert horiz) ≫ add.app (T.obj M) = 𝟙 (T.obj (T.obj M))

namespace AffineConnection

attribute [reassoc] horiz_vert

section API

variable {M : C} (conn : AffineConnection M)

/-- `conn.horiz.nabla ≫ conn.vert.κ` also equals `π₁.app M ≫ p.app M ≫ zero.app M`. -/
@[reassoc] theorem horiz_vert_snd :
    conn.horiz.nabla ≫ conn.vert.κ = π₁.app M ≫ p.app M ≫ zero.app M := by
  rw [conn.horiz_vert, ← Category.assoc, (isPullback_T₂ M).w, Category.assoc]

/-- An affine connection is *torsion-free* when its vertical connection component is
torsion-free. -/
def IsTorsionFree : Prop := conn.vert.IsTorsionFree

theorem isTorsionFree_def : conn.IsTorsionFree = conn.vert.IsTorsionFree := by rfl

theorem isTorsionFree_iff : conn.IsTorsionFree ↔ c.app M ≫ conn.vert.κ = conn.vert.κ := by rfl

end API

end AffineConnection

end AffineConnections

section PreadditiveWitness

section GeneralPreadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [CartesianMonoidalCategory C]

/-- Canonical commutative `AddMonObj` structure on any object `A` of a preadditive Cartesian
monoidal category `C`, with `zero = 0` and `add = fst A A + snd A A`. -/
@[expose, instance_reducible]
def preadditiveAddMonObj (A : C) : AddMonObj A where
  zero := (0 : 𝟙_ C ⟶ A)
  add := fst A A + snd A A
  zero_add := by simp [leftUnitor_hom]
  add_zero := by simp [rightUnitor_hom]
  add_assoc := by simp [_root_.add_assoc]

theorem preadditiveAddMonObj_def (A : C) :
    preadditiveAddMonObj A =
      { zero := (0 : 𝟙_ C ⟶ A), add := fst A A + snd A A,
        zero_add := (preadditiveAddMonObj A).zero_add,
        add_zero := (preadditiveAddMonObj A).add_zero,
        add_assoc := (preadditiveAddMonObj A).add_assoc } := rfl

@[simp] theorem preadditiveAddMonObj_zero (A : C) :
    (preadditiveAddMonObj A).zero = (0 : 𝟙_ C ⟶ A) := rfl

@[simp] theorem preadditiveAddMonObj_add (A : C) :
    (preadditiveAddMonObj A).add = fst A A + snd A A := rfl

/-- `preadditiveAddMonObj A` is commutative under `BraidedCategory.ofCartesianMonoidalCategory`. -/
theorem preadditiveAddMonObj_isComm (A : C) :
    @IsCommAddMonObj C _ _ BraidedCategory.ofCartesianMonoidalCategory A
      (preadditiveAddMonObj A) :=
  let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
  let _ := preadditiveAddMonObj A
  { add_comm := by
      simp only [preadditiveAddMonObj_add, Preadditive.comp_add, braiding_hom_fst,
        braiding_hom_snd, _root_.add_comm] }

omit [Preadditive C] in
private def diagLift {W X : C} (f g : W ⟶ X) : W ⟶ (diagEndofunctor C).obj X :=
  CartesianMonoidalCategory.lift f g

omit [Preadditive C] in
private def diagFst (X : C) : (diagEndofunctor C).obj X ⟶ X := fst X X

omit [Preadditive C] in
private def diagSnd (X : C) : (diagEndofunctor C).obj X ⟶ X := snd X X

omit [Preadditive C] in
private lemma diag_inv_prodComparison (A : C) :
    inv (prodComparison (diagEndofunctor C) A A) =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (fst (A ⊗ A) (A ⊗ A) ≫ fst A A)
          (snd (A ⊗ A) (A ⊗ A) ≫ fst A A))
        (CartesianMonoidalCategory.lift (fst (A ⊗ A) (A ⊗ A) ≫ snd A A)
          (snd (A ⊗ A) (A ⊗ A) ≫ snd A A)) := by
  have := instPreservesLimitsOfSizeDiagEndofunctor.{0, 0} C
  apply IsIso.inv_eq_of_hom_inv_id
  apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp [prodComparison]

private lemma diag_isPullback_T₂_lift_eq {W : C} (X : C)
    (a b : W ⟶ (TangentCategory.ofPreadditiveCartesian C).T.obj X)
    (hab : a ≫ (TangentCategory.ofPreadditiveCartesian C).p.app X =
      b ≫ (TangentCategory.ofPreadditiveCartesian C).p.app X) :
    ((TangentCategory.ofPreadditiveCartesian C).isPullback_T₂ X).lift a b hab =
      CartesianMonoidalCategory.lift (a ≫ diagFst X)
        (CartesianMonoidalCategory.lift (a ≫ diagSnd X) (b ≫ diagSnd X)) := by
  let a' : W ⟶ X ⊗ X := a
  let b' : W ⟶ X ⊗ X := b
  have hab' : a' ≫ fst X X = b' ≫ fst X X := hab
  apply ((TangentCategory.ofPreadditiveCartesian C).isPullback_T₂ X).hom_ext
  · refine (IsPullback.lift_fst _ _ _ _).trans (Eq.symm ?_)
    change CartesianMonoidalCategory.lift (a' ≫ fst X X)
        (CartesianMonoidalCategory.lift (a' ≫ snd X X) (b' ≫ snd X X)) ≫
      CartesianMonoidalCategory.lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ fst X X) = a'
    apply hom_ext <;> simp
  · refine (IsPullback.lift_snd _ _ _ _).trans (Eq.symm ?_)
    change CartesianMonoidalCategory.lift (a' ≫ fst X X)
        (CartesianMonoidalCategory.lift (a' ≫ snd X X) (b' ≫ snd X X)) ≫
      CartesianMonoidalCategory.lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ snd X X) = b'
    apply hom_ext
    · simp [hab']
    · simp

private lemma diag_preserves_T₂_one_lift_eq {W : C} (X : C)
    (a b : W ⟶ (TangentCategory.ofPreadditiveCartesian C).T.obj
      ((TangentCategory.ofPreadditiveCartesian C).T.obj X))
    (hab : a ≫ (TangentCategory.ofPreadditiveCartesian C).T.map
        ((TangentCategory.ofPreadditiveCartesian C).p.app X) =
      b ≫ (TangentCategory.ofPreadditiveCartesian C).T.map
        ((TangentCategory.ofPreadditiveCartesian C).p.app X)) :
    (@preserves_T₂_one C _ (TangentCategory.ofPreadditiveCartesian C) X).lift a b hab =
      diagLift
        (CartesianMonoidalCategory.lift (a ≫ diagFst _ ≫ diagFst X)
          (CartesianMonoidalCategory.lift (a ≫ diagFst _ ≫ diagSnd X)
            (b ≫ diagFst _ ≫ diagSnd X)))
        (CartesianMonoidalCategory.lift (a ≫ diagSnd _ ≫ diagFst X)
          (CartesianMonoidalCategory.lift (a ≫ diagSnd _ ≫ diagSnd X)
            (b ≫ diagSnd _ ≫ diagSnd X))) := by
  let a' : W ⟶ (X ⊗ X) ⊗ (X ⊗ X) := a
  let b' : W ⟶ (X ⊗ X) ⊗ (X ⊗ X) := b
  have hab' : a' ≫ (fst X X ⊗ₘ fst X X) = b' ≫ (fst X X ⊗ₘ fst X X) := hab
  have h0 : a' ≫ fst (X ⊗ X) (X ⊗ X) ≫ fst X X = b' ≫ fst (X ⊗ X) (X ⊗ X) ≫ fst X X := by
    simpa [Category.assoc] using congrArg (· ≫ fst X X) hab'
  have h1 : a' ≫ snd (X ⊗ X) (X ⊗ X) ≫ fst X X = b' ≫ snd (X ⊗ X) (X ⊗ X) ≫ fst X X := by
    simpa [Category.assoc] using congrArg (· ≫ snd X X) hab'
  apply (@preserves_T₂_one C _ (TangentCategory.ofPreadditiveCartesian C) X).hom_ext
  · refine (IsPullback.lift_fst _ _ _ _).trans (Eq.symm ?_)
    change CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (a' ≫ fst (X ⊗ X) (X ⊗ X) ≫ fst X X)
          (CartesianMonoidalCategory.lift (a' ≫ fst (X ⊗ X) (X ⊗ X) ≫ snd X X)
            (b' ≫ fst (X ⊗ X) (X ⊗ X) ≫ snd X X)))
        (CartesianMonoidalCategory.lift (a' ≫ snd (X ⊗ X) (X ⊗ X) ≫ fst X X)
          (CartesianMonoidalCategory.lift (a' ≫ snd (X ⊗ X) (X ⊗ X) ≫ snd X X)
            (b' ≫ snd (X ⊗ X) (X ⊗ X) ≫ snd X X))) ≫
      (CartesianMonoidalCategory.lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ fst X X) ⊗ₘ
       CartesianMonoidalCategory.lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ fst X X)) = a'
    apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp
  · refine (IsPullback.lift_snd _ _ _ _).trans (Eq.symm ?_)
    change CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (a' ≫ fst (X ⊗ X) (X ⊗ X) ≫ fst X X)
          (CartesianMonoidalCategory.lift (a' ≫ fst (X ⊗ X) (X ⊗ X) ≫ snd X X)
            (b' ≫ fst (X ⊗ X) (X ⊗ X) ≫ snd X X)))
        (CartesianMonoidalCategory.lift (a' ≫ snd (X ⊗ X) (X ⊗ X) ≫ fst X X)
          (CartesianMonoidalCategory.lift (a' ≫ snd (X ⊗ X) (X ⊗ X) ≫ snd X X)
            (b' ≫ snd (X ⊗ X) (X ⊗ X) ≫ snd X X))) ≫
      (CartesianMonoidalCategory.lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ snd X X) ⊗ₘ
       CartesianMonoidalCategory.lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ snd X X)) = b'
    apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp [h0, h1]

/-- Canonical `TangentDifferentialObject` structure on any object `A : C` in the preadditive
Cartesian tangent category `TangentCategory.ofPreadditiveCartesian C`. -/
@[expose] noncomputable def TangentDifferentialObject.ofPreadditive (A : C) :
    @TangentDifferentialObject C _ _ (TangentCategory.ofPreadditiveCartesian C)
      (TangentCategory.ofPreadditiveCartesian_cartesian C) :=
  @TangentDifferentialObject.ofAddMonObj C _ _ (TangentCategory.ofPreadditiveCartesian C)
    (TangentCategory.ofPreadditiveCartesian_cartesian C) A (preadditiveAddMonObj A)
    (by simp [Preadditive.comp_add, _root_.add_comm])
    (CartesianMonoidalCategory.lift 0 (𝟙 A)) (snd A A)
    (by simp)
    (by
      dsimp only [ofPreadditiveCartesian_T, diagEndofunctor_map, preadditiveAddMonObj_add]
      simp [prodComparison, Preadditive.comp_add])
    (by
      dsimp only [ofPreadditiveCartesian_T, diagEndofunctor_map, preadditiveAddMonObj_add]
      rw [diag_inv_prodComparison A]
      apply hom_ext <;> simp [Preadditive.comp_add])
    (by simp)
    (by simp)
    (by
      dsimp only [ofPreadditiveCartesian_add_app, ofPreadditiveCartesian_π₀_app,
        ofPreadditiveCartesian_π₁_app, preadditiveAddMonObj_add]
      simp)
    (by
      rw [diag_isPullback_T₂_lift_eq A]
      dsimp only [diagFst, diagSnd, ofPreadditiveCartesian_add_app, preadditiveAddMonObj_add]
      apply hom_ext <;> simp)
    (by dsimp only [ofPreadditiveCartesian_ℓ_app, ofPreadditiveCartesian_T, diagEndofunctor_map];
        simp)
    (by dsimp only [ofPreadditiveCartesian_ℓ_app, ofPreadditiveCartesian_T, diagEndofunctor_map];
        apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp)

theorem TangentDifferentialObject.ofPreadditive_def (A : C) :
    TangentDifferentialObject.ofPreadditive A =
      @TangentDifferentialObject.ofAddMonObj C _ _ (TangentCategory.ofPreadditiveCartesian C)
        (TangentCategory.ofPreadditiveCartesian_cartesian C) A (preadditiveAddMonObj A)
        (by simp [Preadditive.comp_add, _root_.add_comm])
        (CartesianMonoidalCategory.lift 0 (𝟙 A)) (snd A A)
        (@TangentDifferentialObject.lift_diffProj C _ _ (TangentCategory.ofPreadditiveCartesian C)
          (TangentCategory.ofPreadditiveCartesian_cartesian C)
          (TangentDifferentialObject.ofPreadditive A))
        (@TangentDifferentialObject.add_diffProj C _ _ (TangentCategory.ofPreadditiveCartesian C)
          (TangentCategory.ofPreadditiveCartesian_cartesian C)
          (TangentDifferentialObject.ofPreadditive A))
        (@TangentDifferentialObject.add_lift C _ _ (TangentCategory.ofPreadditiveCartesian C)
          (TangentCategory.ofPreadditiveCartesian_cartesian C)
          (TangentDifferentialObject.ofPreadditive A))
        (@TangentDifferentialObject.zero_diffProj C _ _ (TangentCategory.ofPreadditiveCartesian C)
          (TangentCategory.ofPreadditiveCartesian_cartesian C)
          (TangentDifferentialObject.ofPreadditive A))
        (@TangentDifferentialObject.lift_proj C _ _ (TangentCategory.ofPreadditiveCartesian C)
          (TangentCategory.ofPreadditiveCartesian_cartesian C)
          (TangentDifferentialObject.ofPreadditive A))
        (@TangentDifferentialObject.T₂_add_diffProj C _ _
          (TangentCategory.ofPreadditiveCartesian C)
          (TangentCategory.ofPreadditiveCartesian_cartesian C)
          (TangentDifferentialObject.ofPreadditive A))
        (@TangentDifferentialObject.add_lift_T₂ C _ _ (TangentCategory.ofPreadditiveCartesian C)
          (TangentCategory.ofPreadditiveCartesian_cartesian C)
          (TangentDifferentialObject.ofPreadditive A))
        (@TangentDifferentialObject.ℓ_diffProj C _ _ (TangentCategory.ofPreadditiveCartesian C)
          (TangentCategory.ofPreadditiveCartesian_cartesian C)
          (TangentDifferentialObject.ofPreadditive A))
        (@TangentDifferentialObject.lift_ℓ C _ _ (TangentCategory.ofPreadditiveCartesian C)
          (TangentCategory.ofPreadditiveCartesian_cartesian C)
          (TangentDifferentialObject.ofPreadditive A)) := by rfl

@[simp] theorem TangentDifferentialObject.ofPreadditive_obj (A : C) :
    @TangentDifferentialObject.obj C _ _ (TangentCategory.ofPreadditiveCartesian C)
      (TangentCategory.ofPreadditiveCartesian_cartesian C)
      (TangentDifferentialObject.ofPreadditive A) = A := by rfl

@[simp] theorem TangentDifferentialObject.ofPreadditive_lift (A : C) :
    @TangentDifferentialObject.lift C _ _ (TangentCategory.ofPreadditiveCartesian C)
      (TangentCategory.ofPreadditiveCartesian_cartesian C)
      (TangentDifferentialObject.ofPreadditive A) =
      CartesianMonoidalCategory.lift 0 (𝟙 A) := by rfl

@[simp] theorem TangentDifferentialObject.ofPreadditive_diffProj (A : C) :
    @TangentDifferentialObject.diffProj C _ _ (TangentCategory.ofPreadditiveCartesian C)
      (TangentCategory.ofPreadditiveCartesian_cartesian C)
      (TangentDifferentialObject.ofPreadditive A) = snd A A := by rfl

/-- Canonical torsion-free `AffineVerticalConnection` on any object `A : C` in
`TangentCategory.ofPreadditiveCartesian C`, sending `((m, v), (w, z)) ↦ (m, z)`. -/
@[expose] noncomputable def AffineVerticalConnection.ofPreadditive (A : C) :
    @AffineVerticalConnection C _ (TangentCategory.ofPreadditiveCartesian C) A :=
  @AffineVerticalConnection.mk C _ (TangentCategory.ofPreadditiveCartesian C) A
    (CartesianMonoidalCategory.lift (fst (A ⊗ A) (A ⊗ A) ≫ fst A A)
      (snd (A ⊗ A) (A ⊗ A) ≫ snd A A))
    (by
      dsimp only [ofPreadditiveCartesian_ℓ_app]
      apply hom_ext <;> simp)
    (by
      dsimp only [ofPreadditiveCartesian_ℓ_app, ofPreadditiveCartesian_T, diagEndofunctor_obj,
        diagEndofunctor_map]
      apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp)
    (by
      dsimp only [ofPreadditiveCartesian_ℓ_app, ofPreadditiveCartesian_c_app,
        ofPreadditiveCartesian_T, diagEndofunctor_obj, diagEndofunctor_map]
      apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp)

theorem AffineVerticalConnection.ofPreadditive_def (A : C) :
    AffineVerticalConnection.ofPreadditive A =
      @AffineVerticalConnection.mk C _ (TangentCategory.ofPreadditiveCartesian C) A
        (CartesianMonoidalCategory.lift (fst (A ⊗ A) (A ⊗ A) ≫ fst A A)
          (snd (A ⊗ A) (A ⊗ A) ≫ snd A A))
        (@AffineVerticalConnection.ℓ_κ C _ (TangentCategory.ofPreadditiveCartesian C) A
          (AffineVerticalConnection.ofPreadditive A))
        (@AffineVerticalConnection.ℓ_T_κ C _ (TangentCategory.ofPreadditiveCartesian C) A
          (AffineVerticalConnection.ofPreadditive A))
        (@AffineVerticalConnection.T_ℓ_c_T_κ C _ (TangentCategory.ofPreadditiveCartesian C) A
          (AffineVerticalConnection.ofPreadditive A)) := by rfl

@[simp] theorem AffineVerticalConnection.ofPreadditive_κ (A : C) :
    @AffineVerticalConnection.κ C _ (TangentCategory.ofPreadditiveCartesian C) A
      (AffineVerticalConnection.ofPreadditive A) =
      CartesianMonoidalCategory.lift (fst (A ⊗ A) (A ⊗ A) ≫ fst A A)
        (snd (A ⊗ A) (A ⊗ A) ≫ snd A A) := by rfl

/-- `AffineVerticalConnection.ofPreadditive A` is torsion-free. -/
theorem AffineVerticalConnection.ofPreadditive_isTorsionFree (A : C) :
    @AffineVerticalConnection.IsTorsionFree C _ (TangentCategory.ofPreadditiveCartesian C) A
      (AffineVerticalConnection.ofPreadditive A) := by
  rw [@AffineVerticalConnection.isTorsionFree_iff C _ (TangentCategory.ofPreadditiveCartesian C) A]
  rw [ofPreadditiveCartesian_c_app, AffineVerticalConnection.ofPreadditive_κ]
  apply hom_ext <;> simp

/-- Canonical `AffineHorizontalConnection` on any object `A : C` in
`TangentCategory.ofPreadditiveCartesian C`, sending `(m, (v, w)) ↦ ((m, v), (w, 0))`. -/
@[expose] noncomputable def AffineHorizontalConnection.ofPreadditive (A : C) :
    @AffineHorizontalConnection C _ (TangentCategory.ofPreadditiveCartesian C) A :=
  @AffineHorizontalConnection.mk C _ (TangentCategory.ofPreadditiveCartesian C) A
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst A (A ⊗ A)) (snd A (A ⊗ A) ≫ fst A A))
      (CartesianMonoidalCategory.lift (snd A (A ⊗ A) ≫ snd A A) 0))
    (by
      dsimp only [ofPreadditiveCartesian_p_app, ofPreadditiveCartesian_π₀_app]
      apply hom_ext <;> simp)
    (by
      dsimp only [ofPreadditiveCartesian_T, diagEndofunctor_map, ofPreadditiveCartesian_p_app,
        ofPreadditiveCartesian_π₁_app]
      apply hom_ext <;> simp)
    (by
      rw [diag_preserves_T₂_one_lift_eq A]
      dsimp only [diagLift, diagFst, diagSnd, ofPreadditiveCartesian_T, diagEndofunctor_obj,
        diagEndofunctor_map, ofPreadditiveCartesian_π₀_app, ofPreadditiveCartesian_π₁_app,
        ofPreadditiveCartesian_ℓ_app, ofPreadditiveCartesian_zero_app,
        ofPreadditiveCartesian_c_app]
      apply hom_ext <;> [apply hom_ext; apply hom_ext] <;>
        [apply hom_ext; apply hom_ext; apply hom_ext; apply hom_ext] <;>
        simp [lift_fst_assoc, lift_snd_assoc])
    (by
      rw [diag_preserves_T₂_one_lift_eq A]
      dsimp only [diagLift, diagFst, diagSnd, ofPreadditiveCartesian_T, diagEndofunctor_obj,
        diagEndofunctor_map, ofPreadditiveCartesian_π₀_app, ofPreadditiveCartesian_π₁_app,
        ofPreadditiveCartesian_ℓ_app, ofPreadditiveCartesian_zero_app]
      apply hom_ext <;> [apply hom_ext; apply hom_ext] <;>
        [apply hom_ext; apply hom_ext; apply hom_ext; apply hom_ext] <;>
        simp [lift_fst_assoc, lift_snd_assoc])

theorem AffineHorizontalConnection.ofPreadditive_def (A : C) :
    AffineHorizontalConnection.ofPreadditive A =
      @AffineHorizontalConnection.mk C _ (TangentCategory.ofPreadditiveCartesian C) A
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (fst A (A ⊗ A)) (snd A (A ⊗ A) ≫ fst A A))
          (CartesianMonoidalCategory.lift (snd A (A ⊗ A) ≫ snd A A) 0))
        (@AffineHorizontalConnection.nabla_fst C _ (TangentCategory.ofPreadditiveCartesian C) A
          (AffineHorizontalConnection.ofPreadditive A))
        (@AffineHorizontalConnection.nabla_snd C _ (TangentCategory.ofPreadditiveCartesian C) A
          (AffineHorizontalConnection.ofPreadditive A))
        (@AffineHorizontalConnection.nabla_lift_fst C _ (TangentCategory.ofPreadditiveCartesian C) A
          (AffineHorizontalConnection.ofPreadditive A))
        (@AffineHorizontalConnection.nabla_lift_snd C _ (TangentCategory.ofPreadditiveCartesian C) A
          (AffineHorizontalConnection.ofPreadditive A)) := by rfl

@[simp] theorem AffineHorizontalConnection.ofPreadditive_nabla (A : C) :
    @AffineHorizontalConnection.nabla C _ (TangentCategory.ofPreadditiveCartesian C) A
      (AffineHorizontalConnection.ofPreadditive A) =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (fst A (A ⊗ A)) (snd A (A ⊗ A) ≫ fst A A))
        (CartesianMonoidalCategory.lift (snd A (A ⊗ A) ≫ snd A A) 0) := by rfl

/-- Canonical torsion-free `AffineConnection` on any object `A : C` in
`TangentCategory.ofPreadditiveCartesian C`. -/
@[expose] noncomputable def AffineConnection.ofPreadditive (A : C) :
    @AffineConnection C _ (TangentCategory.ofPreadditiveCartesian C) A :=
  @AffineConnection.mk C _ (TangentCategory.ofPreadditiveCartesian C) A
    (AffineVerticalConnection.ofPreadditive A)
    (AffineHorizontalConnection.ofPreadditive A)
    (by
      rw [AffineHorizontalConnection.ofPreadditive_nabla, AffineVerticalConnection.ofPreadditive_κ,
        ofPreadditiveCartesian_π₀_app, ofPreadditiveCartesian_p_app,
        ofPreadditiveCartesian_zero_app]
      apply hom_ext <;> simp)
    (by
      rw [diag_isPullback_T₂_lift_eq ((TangentCategory.ofPreadditiveCartesian C).T.obj A),
        diag_preserves_T₂_one_lift_eq A, diag_isPullback_T₂_lift_eq A]
      rw [AffineVerticalConnection.ofPreadditive_κ, AffineHorizontalConnection.ofPreadditive_nabla]
      dsimp only [diagLift, diagFst, diagSnd, ofPreadditiveCartesian_T, diagEndofunctor_obj,
        diagEndofunctor_map]
      rw [ofPreadditiveCartesian_p_app, ofPreadditiveCartesian_zero_app,
        ofPreadditiveCartesian_ℓ_app, ofPreadditiveCartesian_add_app,
        ofPreadditiveCartesian_add_app]
      apply hom_ext <;> [apply hom_ext; apply hom_ext] <;>
        simp [lift_fst_assoc, lift_snd_assoc])

theorem AffineConnection.ofPreadditive_def (A : C) :
    AffineConnection.ofPreadditive A =
      @AffineConnection.mk C _ (TangentCategory.ofPreadditiveCartesian C) A
        (AffineVerticalConnection.ofPreadditive A)
        (AffineHorizontalConnection.ofPreadditive A)
        (@AffineConnection.horiz_vert C _ (TangentCategory.ofPreadditiveCartesian C) A
          (AffineConnection.ofPreadditive A))
        (@AffineConnection.decomp C _ (TangentCategory.ofPreadditiveCartesian C) A
          (AffineConnection.ofPreadditive A)) := by rfl

@[simp] theorem AffineConnection.ofPreadditive_vert (A : C) :
    @AffineConnection.vert C _ (TangentCategory.ofPreadditiveCartesian C) A
      (AffineConnection.ofPreadditive A) = AffineVerticalConnection.ofPreadditive A := by rfl

@[simp] theorem AffineConnection.ofPreadditive_horiz (A : C) :
    @AffineConnection.horiz C _ (TangentCategory.ofPreadditiveCartesian C) A
      (AffineConnection.ofPreadditive A) = AffineHorizontalConnection.ofPreadditive A := by rfl

/-- `AffineConnection.ofPreadditive A` is torsion-free. -/
theorem AffineConnection.ofPreadditive_isTorsionFree (A : C) :
    @AffineConnection.IsTorsionFree C _ (TangentCategory.ofPreadditiveCartesian C) A
      (AffineConnection.ofPreadditive A) :=
  AffineVerticalConnection.ofPreadditive_isTorsionFree A

end GeneralPreadditive

section AddCommGrpCatWitness

/-- Canonical differential object structure on any `G : AddCommGrpCat.{u}` in
`addCommGrpCatTangent.{u}`. -/
@[expose] noncomputable def addCommGrpCatDifferentialObject (G : AddCommGrpCat.{u}) :
    @TangentDifferentialObject AddCommGrpCat.{u} _ AddCommGrpCat.cartesianMonoidalCategory
      addCommGrpCatTangent.{u} addCommGrpCatTangent_cartesian.{u} :=
  @TangentDifferentialObject.ofPreadditive AddCommGrpCat.{u} _ _
    AddCommGrpCat.cartesianMonoidalCategory G

theorem addCommGrpCatDifferentialObject_def (G : AddCommGrpCat.{u}) :
    addCommGrpCatDifferentialObject G =
      @TangentDifferentialObject.ofPreadditive AddCommGrpCat.{u} _ _
        AddCommGrpCat.cartesianMonoidalCategory G := by rfl

@[simp] theorem addCommGrpCatDifferentialObject_obj (G : AddCommGrpCat.{u}) :
    @TangentDifferentialObject.obj AddCommGrpCat.{u} _ AddCommGrpCat.cartesianMonoidalCategory
      addCommGrpCatTangent.{u} addCommGrpCatTangent_cartesian.{u}
      (addCommGrpCatDifferentialObject G) = G := by rfl

@[simp] theorem addCommGrpCatDifferentialObject_lift (G : AddCommGrpCat.{u}) :
    @TangentDifferentialObject.lift AddCommGrpCat.{u} _ AddCommGrpCat.cartesianMonoidalCategory
      addCommGrpCatTangent.{u} addCommGrpCatTangent_cartesian.{u}
      (addCommGrpCatDifferentialObject G) =
      @CartesianMonoidalCategory.lift AddCommGrpCat.{u} _
        AddCommGrpCat.cartesianMonoidalCategory G _ _ 0 (𝟙 G) := by rfl

@[simp] theorem addCommGrpCatDifferentialObject_diffProj (G : AddCommGrpCat.{u}) :
    @TangentDifferentialObject.diffProj AddCommGrpCat.{u} _ AddCommGrpCat.cartesianMonoidalCategory
      addCommGrpCatTangent.{u} addCommGrpCatTangent_cartesian.{u}
      (addCommGrpCatDifferentialObject G) =
      @SemiCartesianMonoidalCategory.snd AddCommGrpCat.{u} _
        AddCommGrpCat.cartesianMonoidalCategory.toSemiCartesianMonoidalCategory G G := by rfl

/-- Canonical torsion-free affine connection on any `G : AddCommGrpCat.{u}` in
`addCommGrpCatTangent.{u}`. -/
@[expose] noncomputable def addCommGrpCatAffineConnection (G : AddCommGrpCat.{u}) :
    @AffineConnection AddCommGrpCat.{u} _ addCommGrpCatTangent.{u} G :=
  @AffineConnection.ofPreadditive AddCommGrpCat.{u} _ _
    AddCommGrpCat.cartesianMonoidalCategory G

theorem addCommGrpCatAffineConnection_def (G : AddCommGrpCat.{u}) :
    addCommGrpCatAffineConnection G =
      @AffineConnection.ofPreadditive AddCommGrpCat.{u} _ _
        AddCommGrpCat.cartesianMonoidalCategory G := by rfl

@[simp] theorem addCommGrpCatAffineConnection_vert (G : AddCommGrpCat.{u}) :
    @AffineConnection.vert AddCommGrpCat.{u} _ addCommGrpCatTangent.{u} G
      (addCommGrpCatAffineConnection G) =
      @AffineVerticalConnection.ofPreadditive AddCommGrpCat.{u} _ _
        AddCommGrpCat.cartesianMonoidalCategory G := by rfl

@[simp] theorem addCommGrpCatAffineConnection_horiz (G : AddCommGrpCat.{u}) :
    @AffineConnection.horiz AddCommGrpCat.{u} _ addCommGrpCatTangent.{u} G
      (addCommGrpCatAffineConnection G) =
      @AffineHorizontalConnection.ofPreadditive AddCommGrpCat.{u} _ _
        AddCommGrpCat.cartesianMonoidalCategory G := by rfl

/-- `addCommGrpCatAffineConnection G` is torsion-free. -/
theorem addCommGrpCatAffineConnection_isTorsionFree (G : AddCommGrpCat.{u}) :
    @AffineConnection.IsTorsionFree AddCommGrpCat.{u} _ addCommGrpCatTangent.{u} G
      (addCommGrpCatAffineConnection G) :=
  @AffineConnection.ofPreadditive_isTorsionFree AddCommGrpCat.{u} _ _
    AddCommGrpCat.cartesianMonoidalCategory G

/-- Non-vacuity and nontriviality witness on `G = AddCommGrpCat.of (ULift.{u} ℤ)`: the
differential projection differs from `p`, the differential lift differs from `zero`, the vertical
connection differs from `p.T`, and the horizontal connection differs from `μ`. -/
theorem addCommGrpCatDifferentialObject_nontrivial :
    let _ := AddCommGrpCat.cartesianMonoidalCategory
    let _ := addCommGrpCatTangent.{u}
    let _ := addCommGrpCatTangent_cartesian.{u}
    let G := AddCommGrpCat.of (ULift.{u} ℤ)
    let A := addCommGrpCatDifferentialObject.{u} G
    let conn := addCommGrpCatAffineConnection.{u} G
    A.diffProj ≠ p.app G ∧ A.lift ≠ zero.app G ∧ conn.vert.κ ≠ p.app (T.obj G) ∧
      conn.horiz.nabla ≠ μ G := by
  let _ := AddCommGrpCat.cartesianMonoidalCategory
  let _ := addCommGrpCatTangent.{u}
  let _ := addCommGrpCatTangent_cartesian.{u}
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  let A := addCommGrpCatDifferentialObject.{u} G
  let conn := addCommGrpCatAffineConnection.{u} G
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · let x : (G ⊗ G : AddCommGrpCat.{u}) := (⟨(0 : ℤ)⟩, ⟨(1 : ℤ)⟩)
    have hval := ConcreteCategory.congr_hom h x
    have h1 : A.diffProj x = (⟨(1 : ℤ)⟩ : ULift.{u} ℤ) := rfl
    have h2 : (p.app G : G ⊗ G ⟶ G) x = (⟨(0 : ℤ)⟩ : ULift.{u} ℤ) := rfl
    cases h1.symm.trans (hval.trans h2)
  · let x : G := ⟨(1 : ℤ)⟩
    have hval := ConcreteCategory.congr_hom (congrArg (· ≫ snd G G) h) x
    have h1 : (A.lift ≫ snd G G) x = (⟨(1 : ℤ)⟩ : ULift.{u} ℤ) := rfl
    have h2 : (zero.app G ≫ snd G G) x = (⟨(0 : ℤ)⟩ : ULift.{u} ℤ) := rfl
    cases h1.symm.trans (hval.trans h2)
  · let x : ((G ⊗ G) ⊗ (G ⊗ G) : AddCommGrpCat.{u}) :=
      ((⟨(0 : ℤ)⟩, ⟨(0 : ℤ)⟩), (⟨(0 : ℤ)⟩, ⟨(1 : ℤ)⟩))
    have hval := ConcreteCategory.congr_hom (congrArg (· ≫ snd G G) h) x
    have h1 : (conn.vert.κ ≫ snd G G) x = (⟨(1 : ℤ)⟩ : ULift.{u} ℤ) := rfl
    have h2 : (p.app (T.obj G) ≫ snd G G) x = (⟨(0 : ℤ)⟩ : ULift.{u} ℤ) := rfl
    cases h1.symm.trans (hval.trans h2)
  · let x : (G ⊗ (G ⊗ G) : AddCommGrpCat.{u}) := (⟨(0 : ℤ)⟩, (⟨(0 : ℤ)⟩, ⟨(1 : ℤ)⟩))
    have hval := ConcreteCategory.congr_hom
      (congrArg (· ≫ snd (G ⊗ G) (G ⊗ G) ≫ fst G G) h) x
    have h1 : (conn.horiz.nabla ≫ snd (G ⊗ G) (G ⊗ G) ≫ fst G G) x =
        (⟨(1 : ℤ)⟩ : ULift.{u} ℤ) := rfl
    have h2 : (μ G ≫ snd (G ⊗ G) (G ⊗ G) ≫ fst G G) x = (⟨(0 : ℤ)⟩ : ULift.{u} ℤ) := by
      change ((@μ AddCommGrpCat.{u} _ addCommGrpCatTangent.{u} G) ≫ _) x = _
      rw [μ_def]
      dsimp only [addCommGrpCatTangent_def]
      rw [diag_preserves_T₂_one_lift_eq G]
      dsimp only [diagLift, diagFst, diagSnd, TangentCategory.ofPreadditiveCartesian_T,
        diagEndofunctor_obj, diagEndofunctor_map, TangentCategory.ofPreadditiveCartesian_add_app,
        TangentCategory.ofPreadditiveCartesian_π₀_app,
        TangentCategory.ofPreadditiveCartesian_π₁_app,
        TangentCategory.ofPreadditiveCartesian_zero_app,
        TangentCategory.ofPreadditiveCartesian_ℓ_app]
      simp [lift_fst_assoc, lift_snd_assoc]
      rfl
    cases h1.symm.trans (hval.trans h2)

end AddCommGrpCatWitness

end PreadditiveWitness

end CategoryTheory
