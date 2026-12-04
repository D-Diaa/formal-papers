/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import PaperLib.CategoryTheory.FiberedCategory.MonoidalGrothendieck

/-!
# Chosen Finite Products in `MonCat` and Braided Monoidal Delooping to `Cat`

This module equips `MonCat.{u}` with chosen finite products (`PUnit` and `M × N`), yielding
computable `CartesianMonoidalCategory` and `BraidedCategory` instances, and upgrades the canonical
single-object delooping functor `MonCat.toCat : MonCat.{u} ⥤ Cat.{u, 0}` to a computable strong
braided monoidal functor.

Furthermore, for any functor `F : C ⥤ MonCat.{w}`, we establish the explicit semidirect-product
composition law on `Grothendieck (F ⋙ MonCat.toCat)` and its monoidal fiber action when `F` is
lax monoidal.

## Main definitions

- `MonCat.chosenTerminal`, `MonCat.chosenTerminalIsTerminal`, `MonCat.prodCone`,
  `MonCat.isLimitProdCone`, `MonCat.instCartesianMonoidalCategory`, `MonCat.instBraidedCategory`:
  chosen finite products and computable Cartesian braided monoidal structure on `MonCat.{u}`.
- `MonCat.toCatUnitIso`, `MonCat.toCatMulIso`, `MonCat.toCatCoreMonoidal`,
  `MonCat.instMonoidalToCat`, `MonCat.instBraidedToCat`: computable strong braided monoidal
  structure on `MonCat.toCat : MonCat.{u} ⥤ Cat.{u, 0}`.
- `CategoryTheory.Grothendieck.monCatObj`, `CategoryTheory.Grothendieck.monCatHom`,
  `CategoryTheory.Grothendieck.monCatHomEquiv`: objects and morphisms in
  `Grothendieck (F ⋙ MonCat.toCat)`.

## Main results

- `MonCat.tensorUnit_eq`, `MonCat.tensorObj_eq`, `MonCat.tensorObj_coe`, `MonCat.fst_apply`,
  `MonCat.snd_apply`, `MonCat.tensorHom_apply`, `MonCat.whiskerLeft_apply`,
  `MonCat.whiskerRight_apply`, `MonCat.associator_hom_apply`, `MonCat.associator_inv_apply`,
  `MonCat.leftUnitor_hom_apply`, `MonCat.rightUnitor_hom_apply`, `MonCat.braiding_hom_apply`:
  definitional `simp` API for the Cartesian monoidal structure on `MonCat.{u}`.
- `MonCat.toCat_laxMonoidal_ε_obj`, `MonCat.toCat_laxMonoidal_μ_obj`,
  `MonCat.toCat_laxMonoidal_μ_map`: `simp` evaluation formulas for `MonCat.toCat`.
- `CategoryTheory.Grothendieck.monCatHom_id`, `CategoryTheory.Grothendieck.monCatHom_comp`,
  `CategoryTheory.Grothendieck.monCatObj_tensorUnit`,
  `CategoryTheory.Grothendieck.monCatObj_tensorObj`,
  `CategoryTheory.Grothendieck.monCatHom_tensorHom`: explicit semidirect Grothendieck
  composition and monoidal action formulas.

## References

- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics 5,
  Springer, 1971, doi:10.1007/978-1-4612-9839-7.
- Francis Borceux, *Handbook of Categorical Algebra 2: Categories and Structures*, Cambridge
  University Press, 1994, doi:10.1017/cbo9780511525865.
- Emily Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN 0-486-80903-X.
- André Joyal and Ross Street, *Braided Tensor Categories*, Advances in Mathematics **102**
  (1993), 20–78, doi:10.1006/aima.1993.1055.

## Tags

monoids, delooping, single-object category, Cartesian monoidal category, braided monoidal functor,
Grothendieck construction, semidirect product
-/

public section

universe w v u

open CategoryTheory MonoidalCategory Limits

attribute [local instance] CategoryTheory.uliftCategory

namespace MonCat

/-- The chosen terminal object `PUnit` in `MonCat.{u}`. -/
abbrev chosenTerminal : MonCat.{u} := MonCat.of PUnit.{u + 1}

/-- `MonCat.chosenTerminal` is terminal in `MonCat.{u}`. -/
@[expose] def chosenTerminalIsTerminal : IsTerminal chosenTerminal.{u} :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ MonCat.ofHom { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl })
    (fun _ _ ↦ MonCat.hom_ext <| MonoidHom.ext fun _ ↦ Subsingleton.elim _ _)

/-- The chosen binary product cone `M × N` in `MonCat.{u}`. -/
@[expose] def prodCone (M N : MonCat.{u}) : BinaryFan M N :=
  BinaryFan.mk (P := MonCat.of (M × N))
    (MonCat.ofHom (MonoidHom.fst M N))
    (MonCat.ofHom (MonoidHom.snd M N))

/-- `MonCat.prodCone M N` is a limit cone in `MonCat.{u}`. -/
@[expose] def isLimitProdCone (M N : MonCat.{u}) : IsLimit (prodCone M N) :=
  BinaryFan.isLimitMk
    (fun S ↦ MonCat.ofHom (S.fst.hom.prod S.snd.hom))
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ _ h1 h2 ↦ MonCat.hom_ext <| MonoidHom.ext fun x ↦
      Prod.ext (congrArg (fun k : _ ⟶ M ↦ k x) h1) (congrArg (fun k : _ ⟶ N ↦ k x) h2))

/-- Chosen finite products equip `MonCat.{u}` with a computable Cartesian monoidal structure. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory MonCat.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨_, chosenTerminalIsTerminal.{u}⟩
    (fun M N ↦ { cone := prodCone M N, isLimit := isLimitProdCone M N })

/-- Braided monoidal structure on `MonCat.{u}` from its Cartesian monoidal structure. -/
instance instBraidedCategory : BraidedCategory MonCat.{u} :=
  BraidedCategory.ofCartesianMonoidalCategory

/-- The monoidal unit of `MonCat.{u}` is `MonCat.of PUnit.{u + 1}`. -/
theorem tensorUnit_eq : (𝟙_ MonCat.{u}) = MonCat.of PUnit.{u + 1} := rfl

/-- The monoidal product `M ⊗ N` in `MonCat.{u}` is `MonCat.of (M × N)`. -/
theorem tensorObj_eq (M N : MonCat.{u}) : (M ⊗ N) = MonCat.of (M × N) := rfl

/-- The underlying type of `M ⊗ N` in `MonCat.{u}` is `M × N`. -/
theorem tensorObj_coe (M N : MonCat.{u}) : ((M ⊗ N : MonCat.{u}) : Type u) = (M × N) := rfl

@[simp]
theorem fst_apply (M N : MonCat.{u}) (p : M × N) :
    (CartesianMonoidalCategory.fst M N) p = p.1 := rfl

@[simp]
theorem snd_apply (M N : MonCat.{u}) (p : M × N) :
    (CartesianMonoidalCategory.snd M N) p = p.2 := rfl

@[simp]
theorem tensorHom_apply {M₁ N₁ M₂ N₂ : MonCat.{u}} (f : M₁ ⟶ N₁) (g : M₂ ⟶ N₂)
    (p : M₁ × M₂) : (f ⊗ₘ g) p = (f p.1, g p.2) := rfl

@[simp]
theorem whiskerLeft_apply (M : MonCat.{u}) {N₁ N₂ : MonCat.{u}} (g : N₁ ⟶ N₂)
    (p : M × N₁) : (M ◁ g) p = (p.1, g p.2) := rfl

@[simp]
theorem whiskerRight_apply {M₁ M₂ : MonCat.{u}} (f : M₁ ⟶ M₂) (N : MonCat.{u})
    (p : M₁ × N) : (f ▷ N) p = (f p.1, p.2) := rfl

@[simp]
theorem associator_hom_apply (L M N : MonCat.{u}) (p : (L × M) × N) :
    (α_ L M N).hom p = (p.1.1, (p.1.2, p.2)) := rfl

@[simp]
theorem associator_inv_apply (L M N : MonCat.{u}) (p : L × (M × N)) :
    (α_ L M N).inv p = ((p.1, p.2.1), p.2.2) := rfl

@[simp]
theorem leftUnitor_hom_apply (M : MonCat.{u}) (p : PUnit × M) :
    (λ_ M).hom p = p.2 := rfl

@[simp]
theorem rightUnitor_hom_apply (M : MonCat.{u}) (p : M × PUnit) :
    (ρ_ M).hom p = p.1 := rfl

@[simp]
theorem braiding_hom_apply (M N : MonCat.{u}) (p : M × N) :
    (β_ M N).hom p = (p.2, p.1) := rfl

/-! ### Braided Strong Monoidal Structure on `MonCat.toCat` -/

/-- Explicit isomorphism `𝟙_ Cat.{u, 0} ≅ MonCat.toCat.{u}.obj (𝟙_ MonCat.{u})`. -/
@[expose] def toCatUnitIso : 𝟙_ Cat.{u, 0} ≅ MonCat.toCat.{u}.obj (𝟙_ MonCat.{u}) where
  hom :=
    ({ obj := fun _ ↦ SingleObj.star PUnit.{u + 1}
       map := fun _ ↦ (1 : PUnit.{u + 1})
       map_id := fun _ ↦ rfl
       map_comp := fun _ _ ↦ rfl } :
      Cat.chosenTerminal.{u, 0} ⥤ SingleObj PUnit.{u + 1}).toCatHom
  inv :=
    ({ obj := fun _ ↦ ⟨⟨()⟩⟩
       map := fun _ ↦ 𝟙 (⟨⟨()⟩⟩ : Cat.chosenTerminal.{u, 0})
       map_id := fun _ ↦ rfl
       map_comp := fun _ _ ↦ (Category.id_comp _).symm } :
      SingleObj PUnit.{u + 1} ⥤ Cat.chosenTerminal.{u, 0}).toCatHom
  hom_inv_id := Cat.Hom.ext <| CategoryTheory.Functor.hext (fun ⟨⟨⟨⟩⟩⟩ ↦ rfl)
    (by rintro ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟨⟩⟩⟩⟩; rfl)
  inv_hom_id := Cat.Hom.ext <| CategoryTheory.Functor.hext (fun _ ↦ rfl)
    (by rintro _ _ ⟨⟩; rfl)

/-- Explicit isomorphism `MonCat.toCat.obj M ⊗ MonCat.toCat.obj N ≅ MonCat.toCat.obj (M ⊗ N)`. -/
@[expose] def toCatMulIso (M N : MonCat.{u}) :
    MonCat.toCat.{u}.obj M ⊗ MonCat.toCat.{u}.obj N ≅ MonCat.toCat.{u}.obj (M ⊗ N) where
  hom :=
    ({ obj := fun _ ↦ SingleObj.star (M × N)
       map := fun f ↦ f
       map_id := fun _ ↦ rfl
       map_comp := fun _ _ ↦ rfl } :
      SingleObj M × SingleObj N ⥤ SingleObj (M × N)).toCatHom
  inv :=
    ({ obj := fun _ ↦ (SingleObj.star M, SingleObj.star N)
       map := fun f ↦ f
       map_id := fun _ ↦ rfl
       map_comp := fun _ _ ↦ rfl } :
      SingleObj (M × N) ⥤ SingleObj M × SingleObj N).toCatHom
  hom_inv_id := Cat.Hom.ext <| CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  inv_hom_id := Cat.Hom.ext <| CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

/-- Computable core strong monoidal structure on `MonCat.toCat : MonCat.{u} ⥤ Cat.{u, 0}`. -/
@[expose, implicit_reducible]
def toCatCoreMonoidal : MonCat.toCat.{u}.CoreMonoidal where
  εIso := toCatUnitIso
  μIso := toCatMulIso
  μIso_hom_natural_left _ _ :=
    Cat.Hom.ext <| CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  μIso_hom_natural_right _ _ :=
    Cat.Hom.ext <| CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  associativity _ _ _ :=
    Cat.Hom.ext <| CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  left_unitality _ :=
    Cat.Hom.ext <| CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  right_unitality _ :=
    Cat.Hom.ext <| CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

/-- Strong monoidal functor instance on `MonCat.toCat : MonCat.{u} ⥤ Cat.{u, 0}`. -/
@[implicit_reducible]
instance instMonoidalToCat : MonCat.toCat.{u}.Monoidal :=
  toCatCoreMonoidal.toMonoidal

/-- Braided strong monoidal functor instance on `MonCat.toCat : MonCat.{u} ⥤ Cat.{u, 0}`. -/
instance instBraidedToCat : MonCat.toCat.{u}.Braided where
  braided _ _ := Cat.Hom.ext <| CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

@[simp]
theorem toCat_laxMonoidal_ε_obj (x : 𝟙_ Cat.{u, 0}) :
    (Functor.LaxMonoidal.ε MonCat.toCat.{u}).toFunctor.obj x = SingleObj.star PUnit.{u + 1} := rfl

@[simp]
theorem toCat_laxMonoidal_μ_obj (M N : MonCat.{u}) (p : SingleObj M × SingleObj N) :
    (Functor.LaxMonoidal.μ MonCat.toCat.{u} M N).toFunctor.obj p = SingleObj.star (M × N) := rfl

@[simp]
theorem toCat_laxMonoidal_μ_map (M N : MonCat.{u})
    {p q : SingleObj M × SingleObj N} (f : p ⟶ q) :
    (Functor.LaxMonoidal.μ MonCat.toCat.{u} M N).toFunctor.map f = f := rfl

end MonCat

/-! ### Semidirect-Product Grothendieck Construction for `MonCat`-Valued Functors -/

namespace CategoryTheory.Grothendieck

open scoped CategoryTheory.Grothendieck

section MonCatGrothendieck

variable {C : Type u} [Category.{v} C]

/-- The unique Grothendieck object over `X : C` for `F ⋙ MonCat.toCat`. -/
@[expose] def monCatObj (F : C ⥤ MonCat.{w}) (X : C) : Grothendieck (F ⋙ MonCat.toCat) :=
  ⟨X, SingleObj.star (F.obj X)⟩

@[simp]
theorem monCatObj_base (F : C ⥤ MonCat.{w}) (X : C) : (monCatObj F X).base = X := rfl

@[simp]
theorem monCatObj_eta (F : C ⥤ MonCat.{w}) (P : Grothendieck (F ⋙ MonCat.toCat)) :
    monCatObj F P.base = P := by
  cases P
  rfl

/-- Construct a morphism `(X, *) ⟶ (Y, *)` in `Grothendieck (F ⋙ MonCat.toCat)` from a base
morphism `f : X ⟶ Y` and an element `g : F.obj Y` in the target fiber monoid. -/
@[expose] def monCatHom (F : C ⥤ MonCat.{w}) {X Y : C} (f : X ⟶ Y) (g : F.obj Y) :
    monCatObj F X ⟶ monCatObj F Y :=
  ⟨f, g⟩

@[simp]
theorem monCatHom_base (F : C ⥤ MonCat.{w}) {X Y : C} (f : X ⟶ Y) (g : F.obj Y) :
    (monCatHom F f g).base = f := rfl

@[simp]
theorem monCatHom_fiber (F : C ⥤ MonCat.{w}) {X Y : C} (f : X ⟶ Y) (g : F.obj Y) :
    (monCatHom F f g).fiber = g := rfl

/-- Bijection between morphisms `monCatObj F X ⟶ monCatObj F Y` in `Grothendieck (F ⋙ MonCat.toCat)`
and pairs `(f : X ⟶ Y, g : F.obj Y)`. -/
@[expose] def monCatHomEquiv (F : C ⥤ MonCat.{w}) (X Y : C) :
    ((X ⟶ Y) × F.obj Y) ≃ (monCatObj F X ⟶ monCatObj F Y) where
  toFun p := monCatHom F p.1 p.2
  invFun φ := (φ.base, φ.fiber)
  left_inv _ := rfl
  right_inv φ := by cases φ; rfl

@[simp]
theorem monCatHom_id (F : C ⥤ MonCat.{w}) (X : C) :
    monCatHom F (𝟙 X) (1 : F.obj X) = 𝟙 (monCatObj F X) := by
  refine Grothendieck.ext _ _ rfl ?_
  simp only [eqToHom_refl, id_fiber, monCatHom_fiber]
  exact (Category.id_comp _).trans (SingleObj.id_as_one _ _).symm

/-- Semidirect-product composition law in `Grothendieck (F ⋙ MonCat.toCat)`:
`(f₁, g₁) ≫ (f₂, g₂) = (f₁ ≫ f₂, g₂ * F.map f₂ g₁)`. -/
@[simp]
theorem monCatHom_comp (F : C ⥤ MonCat.{w}) {X Y Z : C}
    (f₁ : X ⟶ Y) (g₁ : F.obj Y) (f₂ : Y ⟶ Z) (g₂ : F.obj Z) :
    monCatHom F f₁ g₁ ≫ monCatHom F f₂ g₂ =
      monCatHom F (f₁ ≫ f₂) (g₂ * F.map f₂ g₁) := by
  refine Grothendieck.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.id_comp, Grothendieck.comp_fiber, monCatHom_fiber]
  rfl

section Monoidal

variable [MonoidalCategory.{v} C]

@[simp]
theorem monCatObj_tensorUnit (F : C ⥤ MonCat.{w}) [F.LaxMonoidal] :
    𝟙_ (Grothendieck (F ⋙ MonCat.toCat)) = monCatObj F (𝟙_ C) := rfl

@[simp]
theorem monCatObj_tensorObj (F : C ⥤ MonCat.{w}) [F.LaxMonoidal] (X Y : C) :
    monCatObj F X ⊗ monCatObj F Y = monCatObj F (X ⊗ Y) := rfl

/-- Monoidal product of morphisms in `Grothendieck (F ⋙ MonCat.toCat)` applies the lax monoidal
comparison map `μ F Y₁ Y₂` to the pair of fiber elements `(g₁, g₂)`. -/
@[simp]
theorem monCatHom_tensorHom (F : C ⥤ MonCat.{w}) [F.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : C} (f₁ : X₁ ⟶ Y₁) (g₁ : F.obj Y₁) (f₂ : X₂ ⟶ Y₂) (g₂ : F.obj Y₂) :
    monCatHom F f₁ g₁ ⊗ₘ monCatHom F f₂ g₂ =
      monCatHom F (f₁ ⊗ₘ f₂) (Functor.LaxMonoidal.μ F Y₁ Y₂ (g₁, g₂)) := by
  refine Grothendieck.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.id_comp, tensorHom_fiber, monCatHom_fiber]
  rfl

end Monoidal

end MonCatGrothendieck

end CategoryTheory.Grothendieck
