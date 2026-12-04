/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.Hopf.Comodule
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Bimon_
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Comodules, Yetter–Drinfeld Modules, Pre-Braiding, and Hopf Bimodules over Braided Bimonoids

For an internal comonoid or braided bimonoid `B` in a monoidal or braided monoidal category `C`
(without assuming strictness of `C`), building on `RightComodObj`, `IsRightComodHom`, and
`ModObj.tensorObj` from `PaperLib.CategoryTheory.Monoidal.Hopf.Comodule`, this module develops:

1. **Left comodules and right modules (`ComodObj`, `Comod`, `RightModObj`)**:
   colinear/equivariant morphism predicates (`IsComodHom`, `IsRightModHom`),
   regular/unit/cofree/isomorphism-transfer instances, and bundled `Comod B` with `Comod.forget B`.
2. **Left-left Yetter–Drinfeld modules (`YetterDrinfeldObj`, `YetterDrinfeld`)**: the braided
   bialgebra Yetter–Drinfeld compatibility equation (without antipode), faithful forgetful functors
   to `C`, `Comod B`, and `Mod C B`, and `YetterDrinfeld.unitEquiv C : YetterDrinfeld (𝟙_ C) ≌ C`.
3. **Pre-braiding, Yang–Baxter equation, and `Type u` sharpness benchmarks**: naturality and
   `B`-linearity of `YetterDrinfeld.prebraiding`, `YetterDrinfeld.prebraiding_yang_baxter`,
   conjugation Yetter–Drinfeld modules `YetterDrinfeld.conjGroup G` (non-trivial on
   `Equiv.Perm (Fin 3)`), refutation of Yetter–Drinfeld compatibility for left translation on
   `Equiv.Perm (Fin 3)`, and non-invertibility of `prebraiding` over `Multiplicative ℕ`.
4. **Braided Hopf bimodules (`HopfBimodObj`, `HopfBimod`)**: two-sided `B`-(co)modules satisfying
   the four braided bimodule-bicolinearity laws, forgetful functors, and `HopfBimod.regular B`.

All results are proved under standard Lean axioms.

## Main definitions

* `CategoryTheory.ComodObj`, `CategoryTheory.IsComodHom`,
  `CategoryTheory.Comod`, `CategoryTheory.RightModObj`,
  `CategoryTheory.IsRightModHom`.
* `CategoryTheory.BimonObj.instTensorUnit`,
  `CategoryTheory.YetterDrinfeldObj`, `CategoryTheory.YetterDrinfeld`,
  `CategoryTheory.YetterDrinfeld.unitEquiv`.
* `CategoryTheory.YetterDrinfeld.prebraiding`,
  `CategoryTheory.BimonObj.ofTypeMonoid`,
  `CategoryTheory.YetterDrinfeld.conjGroup`,
  `CategoryTheory.YetterDrinfeld.shiftMultiplicativeNat`.
* `CategoryTheory.HopfBimodObj`, `CategoryTheory.HopfBimod`,
  `CategoryTheory.HopfBimod.regular`.

## Main results

* `CategoryTheory.YetterDrinfeld.unit_coact_eq`,
  `CategoryTheory.YetterDrinfeld.unit_smul_eq`,
  `CategoryTheory.YetterDrinfeld.prebraiding_naturality`,
  `CategoryTheory.YetterDrinfeldObj.prebraiding_tensor_right`,
  `CategoryTheory.YetterDrinfeldObj.isModHom_prebraiding`,
  `CategoryTheory.YetterDrinfeld.prebraiding_yang_baxter`.
* `CategoryTheory.YetterDrinfeld.isIso_prebraiding_conjGroup`,
  `CategoryTheory.YetterDrinfeld.conjGroup_perm_fin3_smul_nontrivial`,
  `CategoryTheory.YetterDrinfeld.conjGroup_perm_fin3_coact_nontrivial`,
  `CategoryTheory.YetterDrinfeldObj.not_yd_comm_leftMul_perm_fin3`,
  `CategoryTheory.YetterDrinfeld.not_isIso_prebraiding_shiftMultiplicativeNat`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995,
  doi:10.1007/978-1-4612-0783-2.
* S. Majid, *Foundations of Quantum Group Theory*, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511613104.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, American Mathematical Society, 1993, doi:10.1090/cbms/082.
* D. N. Yetter, *Quantum groups and representations of monoidal categories*,
  Math. Proc. Cambridge Philos. Soc. **108** (1990), 261–290, doi:10.1017/s0305004100069139.
* M. Zunino, *Yetter–Drinfeld modules for crossed structures*,
  J. Pure Appl. Algebra **193** (2004), 313–343, doi:10.1016/j.jpaa.2004.02.014.
-/

public section

universe v₁ u₁ u

namespace CategoryTheory

open Category MonoidalCategory MonObj ComonObj BraidedCategory

/-! ### 1. Comodule Objects, Bundled Comodules, and Right (Co)Modules -/

section ComodAndRightActions

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A left comodule object over an internal comonoid `B` in `C`, equipped with `coact : X ⟶ B ⊗ X`
satisfying counitality and coassociativity. -/
class ComodObj (B : C) [ComonObj B] (X : C) where
  /-- The left coaction morphism `X ⟶ B ⊗ X`. -/
  coact : X ⟶ B ⊗ X
  counit_coact : coact ≫ ε[B] ▷ X = (λ_ X).inv := by cat_disch
  coact_coact : coact ≫ Δ[B] ▷ X = coact ≫ B ◁ coact ≫ (α_ B B X).inv := by cat_disch

namespace ComodObj

attribute [reassoc (attr := simp)] counit_coact coact_coact

/-- Coassociativity of the left coaction with the associator on the right-hand side. -/
@[reassoc] theorem coact_coact_flip (B : C) [ComonObj B] (X : C) [ComodObj B X] :
    coact (B := B) (X := X) ≫ B ◁ coact (B := B) (X := X) =
      coact (B := B) (X := X) ≫ Δ[B] ▷ X ≫ (α_ B B X).hom := by
  simp

/-- Two `ComodObj B X` structures coincide when their coaction morphisms agree. -/
@[ext] theorem ext {B X : C} [ComonObj B] {h₁ h₂ : ComodObj B X} (H : h₁.coact = h₂.coact) :
    h₁ = h₂ := by
  cases h₁
  cases h₂
  subst H
  rfl

/-- The regular left comodule structure of a comonoid object `B` over itself via `Δ[B]`. -/
abbrev regular (B : C) [ComonObj B] : ComodObj B B :=
  ⟨Δ[B], ComonObj.counit_comul B, ComonObj.comul_assoc_flip B⟩

@[simp, grind =] lemma regular_coact (B : C) [ComonObj B] : (regular B).coact = Δ[B] := rfl

attribute [local instance] ComonObj.instTensorUnit in
/-- Every object `X` in `C` is canonically a left comodule over `𝟙_ C` via `(λ_ X).inv`. -/
@[simps] instance instTensorUnit (X : C) : ComodObj (𝟙_ C) X where
  coact := (λ_ X).inv
  counit_coact := by simp
  coact_coact := by
    dsimp [ComonObj.instTensorUnit]
    monoidal

/-- The cofree left `B`-comodule structure on `B ⊗ X`, with coaction `Δ[B] ▷ X ≫ (α_ B B X).hom`. -/
@[expose, instance_reducible, simps]
def cofree (B : C) [ComonObj B] (X : C) : ComodObj B (B ⊗ X) where
  coact := Δ[B] ▷ X ≫ (α_ B B X).hom
  counit_coact := by
    rw [assoc, ← associator_naturality_left, ← comp_whiskerRight_assoc, counit_comul,
      leftUnitor_tensor_inv]
  coact_coact := by
    calc (Δ[B] ▷ X ≫ (α_ B B X).hom) ≫ Δ[B] ▷ (B ⊗ X)
      _ = (Δ[B] ≫ Δ[B] ▷ B) ▷ X ≫ (α_ (B ⊗ B) B X).hom := by monoidal
      _ = (Δ[B] ≫ B ◁ Δ[B] ≫ (α_ B B B).inv) ▷ X ≫ (α_ (B ⊗ B) B X).hom := by
          rw [ComonObj.comul_assoc_flip]
      _ = _ := by monoidal

/-- Transport a left comodule structure along `e₁ : B ≅ B'` and `e₂ : X ≅ Y`. -/
@[expose, instance_reducible, simps -isSimp]
def ofIso {B B' : C} [ComonObj B] [ComonObj B'] (e₁ : B ≅ B') [IsComonHom e₁.hom]
    {X Y : C} (e₂ : X ≅ Y) [ComodObj B X] : ComodObj B' Y where
  coact := e₂.inv ≫ coact (B := B) ≫ (e₁.hom ⊗ₘ e₂.hom)
  counit_coact := by
    rw [assoc, assoc, ← tensorHom_id, tensorHom_comp_tensorHom, IsComonHom.hom_counit, comp_id,
      tensorHom_def, counit_coact_assoc, ← leftUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  coact_coact := by
    have hΔ : (e₁.hom ⊗ₘ e₂.hom) ≫ Δ[B'] ▷ Y =
        Δ[B] ▷ X ≫ ((e₁.hom ⊗ₘ e₁.hom) ⊗ₘ e₂.hom) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, IsComonHom.hom_comul, comp_id,
        ← id_comp e₂.hom, ← tensorHom_comp_tensorHom, tensorHom_id, id_comp]
    have hR : (e₁.hom ⊗ₘ e₂.hom) ≫ B' ◁ (e₂.inv ≫ coact (B := B) ≫ (e₁.hom ⊗ₘ e₂.hom)) =
        B ◁ coact (B := B) ≫ (e₁.hom ⊗ₘ (e₁.hom ⊗ₘ e₂.hom)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, comp_id, Iso.hom_inv_id_assoc,
        ← id_comp e₁.hom, ← tensorHom_comp_tensorHom, id_tensorHom, id_comp]
    rw [assoc, assoc, hΔ, coact_coact_assoc, assoc, assoc, reassoc_of% hR,
      associator_inv_naturality]

end ComodObj

/-- Predicate asserting that `f : X ⟶ Y` is left `B`-colinear (`coact ≫ B ◁ f = f ≫ coact`). -/
class IsComodHom (B : C) [ComonObj B] {X Y : C} [ComodObj B X] [ComodObj B Y]
    (f : X ⟶ Y) : Prop where
  coact_hom : ComodObj.coact (B := B) ≫ B ◁ f = f ≫ ComodObj.coact (B := B) := by cat_disch

attribute [reassoc (attr := simp)] IsComodHom.coact_hom

/-- Equational characterization of `IsComodHom B f`. -/
@[simp, grind =] lemma isComodHom_iff (B : C) [ComonObj B] {X Y : C}
    [ComodObj B X] [ComodObj B Y] (f : X ⟶ Y) :
    IsComodHom B f ↔ ComodObj.coact (B := B) ≫ B ◁ f = f ≫ ComodObj.coact (B := B) :=
  ⟨fun h ↦ h.coact_hom, fun h ↦ ⟨h⟩⟩

instance instIsComodHomId (B : C) [ComonObj B] (X : C) [ComodObj B X] :
    IsComodHom B (𝟙 X) where

instance instIsComodHomComp (B : C) [ComonObj B] {X Y Z : C}
    [ComodObj B X] [ComodObj B Y] [ComodObj B Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsComodHom B f] [IsComodHom B g] : IsComodHom B (f ≫ g) where

instance instIsComodHomIsoInv (B : C) [ComonObj B] {X Y : C}
    [ComodObj B X] [ComodObj B Y] (e : X ≅ Y) [IsComodHom B e.hom] :
    IsComodHom B e.inv where
  coact_hom := by
    rw [← cancel_epi e.hom, ← assoc, ← IsComodHom.coact_hom (B := B) (f := e.hom), assoc,
      ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, comp_id, Iso.hom_inv_id_assoc]

instance instIsComodHomInv (B : C) [ComonObj B] {X Y : C}
    [ComodObj B X] [ComodObj B Y] (f : X ⟶ Y) [IsComodHom B f] [IsIso f] :
    IsComodHom B (inv f) where
  coact_hom := by
    rw [← cancel_epi f, ← assoc, ← IsComodHom.coact_hom (B := B) (f := f), assoc,
      ← whiskerLeft_comp, IsIso.hom_inv_id, whiskerLeft_id, comp_id, IsIso.hom_inv_id_assoc]

/-- Bundled category of left `B`-comodules internal to `C`. -/
structure Comod (B : C) [ComonObj B] where
  /-- The underlying object in `C`. -/
  X : C
  [comod : ComodObj B X]

attribute [instance] Comod.comod

namespace Comod

variable {B : C} [ComonObj B]

/-- A morphism of bundled left `B`-comodules. -/
@[ext] structure Hom (M N : Comod B) where
  /-- The underlying morphism in `C`. -/
  hom : M.X ⟶ N.X
  [isComodHom : IsComodHom B hom]

attribute [instance] Hom.isComodHom

/-- Construct a morphism in `Comod B` from an underlying arrow and its colinearity proof. -/
@[expose, simps] def Hom.mk' {M N : Comod B} (f : M.X ⟶ N.X)
    (hf : ComodObj.coact (B := B) ≫ B ◁ f = f ≫ ComodObj.coact (B := B) := by cat_disch) :
    Hom M N :=
  let _ : IsComodHom B f := ⟨hf⟩
  ⟨f⟩

instance instCategory : Category (Comod B) where
  Hom := Hom
  id M := ⟨𝟙 M.X⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

/-- Morphisms in `Comod B` are determined by their underlying morphisms in `C`. -/
@[ext] lemma hom_ext {M N : Comod B} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp, grind =] lemma id_hom (M : Comod B) : (𝟙 M : M ⟶ M).hom = 𝟙 M.X := rfl

@[simp, reassoc, grind =] lemma comp_hom {M N K : Comod B} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

instance instIsComodHomHom {M N : Comod B} (f : M ⟶ N) : IsComodHom B f.hom :=
  f.isComodHom

/-- Construct an isomorphism in `Comod B` from a left `B`-colinear isomorphism in `C`. -/
@[expose, simps] def isoMk {M N : Comod B} (e : M.X ≅ N.X) [IsComodHom B e.hom] : M ≅ N :=
  ⟨⟨e.hom⟩, ⟨e.inv⟩, by ext; simp, by ext; simp⟩

variable (B)

/-- A comonoid object `B` viewed as the regular bundled left `B`-comodule. -/
@[expose, simps] def regular : Comod B :=
  let _ : ComodObj B B := ComodObj.regular B
  ⟨B⟩

instance instInhabited : Inhabited (Comod B) := ⟨regular B⟩

/-- The forgetful functor from `Comod B` to the ambient category `C`. -/
@[expose, simps] def forget : Comod B ⥤ C where
  obj M := M.X
  map f := f.hom

instance instFaithfulForget : (forget B).Faithful where

instance instReflectsIsomorphismsForget : (forget B).ReflectsIsomorphisms where
  reflects f (_ : IsIso f.hom) := ⟨⟨⟨inv f.hom⟩, by ext; simp, by ext; simp⟩⟩

end Comod

/-- A right module object over an internal monoid `B` in `C`, equipped with `rsmul : X ⊗ B ⟶ X`
satisfying right unitality and right associativity. -/
class RightModObj (B : C) [MonObj B] (X : C) where
  /-- The right action morphism `X ⊗ B ⟶ X`. -/
  rsmul : X ⊗ B ⟶ X
  rsmul_one : X ◁ η[B] ≫ rsmul = (ρ_ X).hom := by cat_disch
  rsmul_mul : X ◁ μ[B] ≫ rsmul = (α_ X B B).inv ≫ rsmul ▷ B ≫ rsmul := by cat_disch

namespace RightModObj

attribute [reassoc (attr := simp)] rsmul_one rsmul_mul

/-- Two `RightModObj B X` structures coincide when their right action morphisms agree. -/
@[ext] theorem ext {B X : C} [MonObj B] {h₁ h₂ : RightModObj B X} (H : h₁.rsmul = h₂.rsmul) :
    h₁ = h₂ := by
  cases h₁
  cases h₂
  subst H
  rfl

/-- The regular right module structure of `B` over itself via `μ[B]`. -/
abbrev regular (B : C) [MonObj B] : RightModObj B B where
  rsmul := μ[B]

@[simp, grind =] lemma regular_rsmul (B : C) [MonObj B] : (regular B).rsmul = μ[B] := rfl

/-- Every object `X` is canonically a right module over `𝟙_ C` via `(ρ_ X).hom`. -/
@[simps] instance instTensorUnit (X : C) : RightModObj (𝟙_ C) X where
  rsmul := (ρ_ X).hom
  rsmul_one := by dsimp; monoidal
  rsmul_mul := by dsimp; monoidal

end RightModObj

/-- Predicate asserting that `f : X ⟶ Y` is right `B`-linear (`rsmul ≫ f = f ▷ B ≫ rsmul`). -/
class IsRightModHom (B : C) [MonObj B] {X Y : C} [RightModObj B X] [RightModObj B Y]
    (f : X ⟶ Y) : Prop where
  rsmul_hom : RightModObj.rsmul (B := B) ≫ f = f ▷ B ≫ RightModObj.rsmul (B := B) := by cat_disch

attribute [reassoc (attr := simp)] IsRightModHom.rsmul_hom

/-- Equational characterization of `IsRightModHom B f`. -/
@[simp, grind =] lemma isRightModHom_iff (B : C) [MonObj B] {X Y : C}
    [RightModObj B X] [RightModObj B Y] (f : X ⟶ Y) :
    IsRightModHom B f ↔
      RightModObj.rsmul (B := B) ≫ f = f ▷ B ≫ RightModObj.rsmul (B := B) :=
  ⟨fun h ↦ h.rsmul_hom, fun h ↦ ⟨h⟩⟩

instance instIsRightModHomId (B : C) [MonObj B] (X : C) [RightModObj B X] :
    IsRightModHom B (𝟙 X) where

instance instIsRightModHomComp (B : C) [MonObj B] {X Y Z : C}
    [RightModObj B X] [RightModObj B Y] [RightModObj B Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsRightModHom B f] [IsRightModHom B g] :
    IsRightModHom B (f ≫ g) where

instance instIsRightModHomIsoInv (B : C) [MonObj B] {X Y : C}
    [RightModObj B X] [RightModObj B Y] (e : X ≅ Y) [IsRightModHom B e.hom] :
    IsRightModHom B e.inv where
  rsmul_hom := by
    rw [← cancel_mono e.hom, assoc, assoc, Iso.inv_hom_id, comp_id,
      IsRightModHom.rsmul_hom (B := B) (f := e.hom), ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, id_whiskerRight, id_comp]

instance instIsRightModHomInv (B : C) [MonObj B] {X Y : C}
    [RightModObj B X] [RightModObj B Y] (f : X ⟶ Y) [IsRightModHom B f] [IsIso f] :
    IsRightModHom B (inv f) where
  rsmul_hom := by
    rw [← cancel_mono f, assoc, assoc, IsIso.inv_hom_id, comp_id,
      IsRightModHom.rsmul_hom (B := B) (f := f), ← comp_whiskerRight_assoc,
      IsIso.inv_hom_id, id_whiskerRight, id_comp]

end ComodAndRightActions

/-! ### 2. Left-Left Yetter–Drinfeld Modules over a Braided Bimonoid -/

section YetterDrinfeld

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The canonical bimonoid structure on `𝟙_ C` in any braided monoidal category. -/
@[expose, instance_reducible]
def BimonObj.instTensorUnit : BimonObj (𝟙_ C) where
  toComonObj := ComonObj.instTensorUnit C
  mul_comul := by
    dsimp [ComonObj.instTensorUnit, tensorμ]
    simp only [braiding_tensorUnit_left]
    monoidal
  one_comul := by dsimp [ComonObj.instTensorUnit, MonObj.tensorObj.one_def]; simp
  mul_counit := by dsimp [ComonObj.instTensorUnit]; simp
  one_counit := by dsimp [ComonObj.instTensorUnit]; simp

/-- A left-left Yetter–Drinfeld module over an internal bimonoid `B` in a braided monoidal category
`C` is a left `B`-module and left `B`-comodule satisfying the braided bialgebra Yetter–Drinfeld
compatibility identity (formulated without requiring an antipode). -/
class YetterDrinfeldObj (B : C) [BimonObj B] (X : C) extends ModObj B X, ComodObj B X where
  /-- The braided bialgebra Yetter–Drinfeld compatibility law on `B ⊗ X ⟶ B ⊗ X`. -/
  yd_comm :
    Δ[B] ▷ X ≫ (α_ B B X).hom ≫ B ◁ (β_ B X).hom ≫ (α_ B X B).inv ≫
      γ[B,X] ▷ B ≫ ComodObj.coact (B := B) ▷ B ≫
      (α_ B X B).hom ≫ B ◁ (β_ X B).hom ≫ (α_ B B X).inv ≫ μ[B] ▷ X =
    (Δ[B] ⊗ₘ ComodObj.coact (B := B)) ≫ tensorμ B B B X ≫ (μ[B] ⊗ₘ γ[B,X]) := by cat_disch

namespace YetterDrinfeldObj

attribute [reassoc] yd_comm

/-- Two `YetterDrinfeldObj B X` structures coincide when their underlying module and comodule
structures agree. -/
@[ext] theorem ext {B X : C} [BimonObj B] {h₁ h₂ : YetterDrinfeldObj B X}
    (hmod : h₁.toModObj = h₂.toModObj) (hcomod : h₁.toComodObj = h₂.toComodObj) : h₁ = h₂ := by
  cases h₁
  cases h₂
  cases hmod
  cases hcomod
  rfl

attribute [local instance] BimonObj.instTensorUnit in
/-- Every object `X` in `C` is canonically a Yetter–Drinfeld module over `𝟙_ C`. -/
instance instTensorUnit (X : C) : YetterDrinfeldObj (𝟙_ C) X where
  toModObj := inferInstance
  toComodObj := ComodObj.instTensorUnit X
  yd_comm := by
    change (λ_ (𝟙_ C)).inv ▷ X ≫ (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ 𝟙_ C ◁ (β_ (𝟙_ C) X).hom ≫
        (α_ (𝟙_ C) X (𝟙_ C)).inv ≫ (λ_ X).hom ▷ 𝟙_ C ≫ (λ_ X).inv ▷ 𝟙_ C ≫
        (α_ (𝟙_ C) X (𝟙_ C)).hom ≫ 𝟙_ C ◁ (β_ X (𝟙_ C)).hom ≫
        (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (λ_ (𝟙_ C)).hom ▷ X =
      ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ X).inv) ≫ tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) X ≫
        ((λ_ (𝟙_ C)).hom ⊗ₘ (λ_ X).hom)
    dsimp [tensorμ]
    simp only [braiding_tensorUnit_left, braiding_tensorUnit_right]
    monoidal

end YetterDrinfeldObj

/-- Bundled category of left-left Yetter–Drinfeld modules over a braided bimonoid `B` in `C`. -/
structure YetterDrinfeld (B : C) [BimonObj B] where
  /-- The underlying object in `C`. -/
  V : C
  [yd : YetterDrinfeldObj B V]

attribute [instance] YetterDrinfeld.yd

namespace YetterDrinfeld

section GeneralBimonoid

variable {B : C} [BimonObj B]

/-- Morphisms in `YetterDrinfeld B` are simultaneously left `B`-linear and left `B`-colinear. -/
@[ext] structure Hom (X Y : YetterDrinfeld B) where
  /-- The underlying morphism in `C`. -/
  hom : X.V ⟶ Y.V
  [isModHom : IsModHom B hom]
  [isComodHom : IsComodHom B hom]

attribute [instance] Hom.isModHom Hom.isComodHom

/-- Construct a Yetter–Drinfeld morphism from an arrow and explicit linearity/colinearity proofs. -/
@[expose, simps] def Hom.mk' {X Y : YetterDrinfeld B} (f : X.V ⟶ Y.V)
    (hmod : γ[B,X.V] ≫ f = B ◁ f ≫ γ[B,Y.V] := by cat_disch)
    (hcomod : ComodObj.coact (B := B) ≫ B ◁ f = f ≫ ComodObj.coact (B := B) := by cat_disch) :
    Hom X Y :=
  let _ : IsModHom B f := ⟨hmod⟩
  let _ : IsComodHom B f := ⟨hcomod⟩
  ⟨f⟩

instance instCategory : Category (YetterDrinfeld B) where
  Hom := Hom
  id X := ⟨𝟙 X.V⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

/-- Morphisms in `YetterDrinfeld B` are determined by their underlying morphisms in `C`. -/
@[ext] lemma hom_ext {X Y : YetterDrinfeld B} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp, grind =] lemma id_hom (X : YetterDrinfeld B) : (𝟙 X : X ⟶ X).hom = 𝟙 X.V := rfl

@[simp, reassoc, grind =] lemma comp_hom {X Y Z : YetterDrinfeld B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

instance instIsModHomHom {X Y : YetterDrinfeld B} (f : X ⟶ Y) : IsModHom B f.hom :=
  f.isModHom

instance instIsComodHomHom {X Y : YetterDrinfeld B} (f : X ⟶ Y) : IsComodHom B f.hom :=
  f.isComodHom

/-- Construct an isomorphism in `YetterDrinfeld B` from a `B`-linear, `B`-colinear iso in `C`. -/
@[expose, simps] def isoMk {X Y : YetterDrinfeld B} (e : X.V ≅ Y.V)
    [IsModHom B e.hom] [IsComodHom B e.hom] : X ≅ Y :=
  ⟨⟨e.hom⟩, ⟨e.inv⟩, by ext; simp, by ext; simp⟩

variable (B)

/-- The forgetful functor `YetterDrinfeld B ⥤ C`. -/
@[expose, simps] def forget : YetterDrinfeld B ⥤ C where
  obj X := X.V
  map f := f.hom

instance instFaithfulForget : (forget B).Faithful where

instance instReflectsIsomorphismsForget : (forget B).ReflectsIsomorphisms where
  reflects f (_ : IsIso f.hom) := by
    have _ : IsModHom B (asIso f.hom).hom := f.isModHom
    have _ : IsComodHom B (asIso f.hom).hom := f.isComodHom
    exact ⟨⟨(isoMk (asIso f.hom)).inv, by ext; simp, by ext; simp⟩⟩

/-- Forgetful functor `YetterDrinfeld B ⥤ Comod B` retaining the left `B`-comodule structure. -/
@[expose, simps] def toComod : YetterDrinfeld B ⥤ Comod B where
  obj X := ⟨X.V⟩
  map f := ⟨f.hom⟩

instance instFaithfulToComod : (toComod B).Faithful where
  map_injective h := hom_ext (congrArg Comod.Hom.hom h)

@[simp, grind =] lemma toComod_forget : toComod B ⋙ Comod.forget B = forget B := rfl

/-- Forgetful functor `YetterDrinfeld B ⥤ Mod C B` retaining the left `B`-module structure. -/
@[expose, simps] def toMod : YetterDrinfeld B ⥤ Mod C B where
  obj X := ⟨X.V⟩
  map f := ⟨f.hom⟩

instance instFaithfulToMod : (toMod B).Faithful where
  map_injective h := hom_ext (congrArg Mod.Hom.hom h)

@[simp, grind =] lemma toMod_forget : toMod B ⋙ Mod.forget B = forget B := rfl

end GeneralBimonoid

section TrivialUnit

attribute [local instance] BimonObj.instTensorUnit

/-- Over `𝟙_ C`, every left `𝟙_ C`-comodule coaction equals `(λ_ V).inv`. -/
lemma unit_coact_eq (V : C) [ComodObj (𝟙_ C) V] :
    ComodObj.coact (B := 𝟙_ C) (X := V) = (λ_ V).inv := by
  have h := ComodObj.counit_coact (B := 𝟙_ C) (X := V)
  dsimp [BimonObj.instTensorUnit, ComonObj.instTensorUnit] at h
  simpa using h

omit [BraidedCategory C] in
/-- Over `𝟙_ C`, every left `𝟙_ C`-module action equals `(λ_ V).hom`. -/
lemma unit_smul_eq (V : C) [ModObj (𝟙_ C) V] : γ[𝟙_ C,V] = (λ_ V).hom := by
  simpa using ModObj.one_smul_self (𝟙_ C) V

/-- Over `𝟙_ C`, every morphism `f : X.V ⟶ Y.V` in `C` lifts to `YetterDrinfeld (𝟙_ C)`. -/
@[expose, simps!] def homMkUnit {X Y : YetterDrinfeld (𝟙_ C)} (f : X.V ⟶ Y.V) : X ⟶ Y :=
  Hom.mk' f
    (by
      rw [@unit_smul_eq _ _ _ X.V X.yd.toModObj, @unit_smul_eq _ _ _ Y.V Y.yd.toModObj]
      exact (leftUnitor_naturality f).symm)
    (by
      rw [@unit_coact_eq _ _ _ _ X.V X.yd.toComodObj, @unit_coact_eq _ _ _ _ Y.V Y.yd.toComodObj]
      exact (leftUnitor_inv_naturality f).symm)

variable (C) in
/-- Functor `C ⥤ YetterDrinfeld (𝟙_ C)` equipping `X` with `YetterDrinfeldObj.instTensorUnit X`. -/
@[expose] noncomputable def ofTensorUnit : C ⥤ YetterDrinfeld (𝟙_ C) where
  obj X := ⟨X⟩
  map f := homMkUnit f

@[simp, grind =] lemma ofTensorUnit_obj_V (X : C) : ((ofTensorUnit C).obj X).V = X := rfl

@[simp, grind =] lemma ofTensorUnit_map_hom {X Y : C} (f : X ⟶ Y) :
    ((ofTensorUnit C).map f).hom = f := rfl

/-- Canonical isomorphism `M ≅ (ofTensorUnit C).obj M.V` in `YetterDrinfeld (𝟙_ C)`. -/
@[expose] noncomputable def unitIsoApp (M : YetterDrinfeld (𝟙_ C)) :
    M ≅ (ofTensorUnit C).obj M.V where
  hom := homMkUnit (X := M) (Y := (ofTensorUnit C).obj M.V) (𝟙 M.V)
  inv := homMkUnit (X := (ofTensorUnit C).obj M.V) (Y := M) (𝟙 M.V)
  hom_inv_id := by ext; exact id_comp (𝟙 M.V)
  inv_hom_id := by ext; exact id_comp (𝟙 M.V)

@[simp, grind =] lemma unitIsoApp_hom_hom (M : YetterDrinfeld (𝟙_ C)) :
    (unitIsoApp M).hom.hom = 𝟙 M.V := rfl

@[simp, grind =] lemma unitIsoApp_inv_hom (M : YetterDrinfeld (𝟙_ C)) :
    (unitIsoApp M).inv.hom = 𝟙 M.V := rfl

variable (C) in
/-- Over the trivial bimonoid `𝟙_ C`, `YetterDrinfeld (𝟙_ C)` is canonically equivalent to `C` via
`YetterDrinfeld.forget (𝟙_ C)`. -/
@[expose] noncomputable def unitEquiv : YetterDrinfeld (𝟙_ C) ≌ C where
  functor := forget (𝟙_ C)
  inverse := ofTensorUnit C
  unitIso := NatIso.ofComponents unitIsoApp
    (fun f ↦ by ext; exact (comp_id f.hom).trans (id_comp f.hom).symm)
  counitIso := Iso.refl _
  functor_unitIso_comp M := comp_id (𝟙 M.V)

@[simp, grind =] lemma unitEquiv_functor : (unitEquiv C).functor = forget (𝟙_ C) := rfl

@[simp, grind =] lemma unitEquiv_inverse : (unitEquiv C).inverse = ofTensorUnit C := rfl

end TrivialUnit

end YetterDrinfeld

end YetterDrinfeld

/-! ### 3. Pre-Braiding and the Categorical Yang–Baxter Equation -/

section Prebraiding

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- Unbundled pre-braiding `X ⊗ Y ⟶ Y ⊗ X` for a left `B`-comodule `X` and left `B`-module `Y`. -/
@[expose] def YetterDrinfeldObj.prebraiding (B : C) [BimonObj B] (X Y : C)
    [ComodObj B X] [ModObj B Y] : X ⊗ Y ⟶ Y ⊗ X :=
  ComodObj.coact (B := B) (X := X) ▷ Y ≫
    (α_ B X Y).hom ≫ B ◁ (β_ X Y).hom ≫ (α_ B Y X).inv ≫ γ[B,Y] ▷ X

/-- Unfolding formula for `YetterDrinfeldObj.prebraiding`. -/
lemma YetterDrinfeldObj.prebraiding_def (B : C) [BimonObj B] (X Y : C)
    [ComodObj B X] [ModObj B Y] :
    YetterDrinfeldObj.prebraiding B X Y =
      ComodObj.coact (B := B) (X := X) ▷ Y ≫
        (α_ B X Y).hom ≫ B ◁ (β_ X Y).hom ≫ (α_ B Y X).inv ≫ γ[B,Y] ▷ X := rfl

namespace YetterDrinfeldObj

/-- Naturality of `YetterDrinfeldObj.prebraiding` in the left argument under `[IsComodHom B f]`. -/
@[reassoc] theorem prebraiding_naturality_left {B : C} [BimonObj B] {X X' : C}
    [ComodObj B X] [ComodObj B X'] (f : X ⟶ X') [IsComodHom B f] (Y : C) [ModObj B Y] :
    f ▷ Y ≫ prebraiding B X' Y = prebraiding B X Y ≫ Y ◁ f := by
  dsimp [prebraiding]
  rw [← comp_whiskerRight_assoc, ← IsComodHom.coact_hom (B := B) (f := f), comp_whiskerRight_assoc]
  slice_lhs 2 3 => rw [associator_naturality_middle]
  slice_lhs 3 4 => rw [← whiskerLeft_comp, braiding_naturality_left, whiskerLeft_comp]
  slice_lhs 4 5 => rw [associator_inv_naturality_right]
  slice_lhs 5 6 => rw [whisker_exchange]
  simp only [assoc]

/-- Naturality of `YetterDrinfeldObj.prebraiding` in the right argument under `[IsModHom B g]`. -/
@[reassoc] theorem prebraiding_naturality_right {B : C} [BimonObj B] (X : C) [ComodObj B X]
    {Y Y' : C} [ModObj B Y] [ModObj B Y'] (g : Y ⟶ Y') [IsModHom B g] :
    X ◁ g ≫ prebraiding B X Y' = prebraiding B X Y ≫ g ▷ X := by
  have hsmul : γ[B,Y] ≫ g = B ◁ g ≫ γ[B,Y'] := IsModHom.smul_hom (A := B) (f := g)
  dsimp [prebraiding]
  slice_lhs 1 2 => rw [whisker_exchange]
  slice_lhs 2 3 => rw [associator_naturality_right]
  slice_lhs 3 4 => rw [← whiskerLeft_comp, braiding_naturality_right, whiskerLeft_comp]
  slice_lhs 4 5 => rw [associator_inv_naturality_middle]
  simp only [assoc, ← comp_whiskerRight, ← hsmul]

/-- Right hexagon identity for `YetterDrinfeldObj.prebraiding` under `ModObj.tensorObj`. -/
theorem prebraiding_tensor_right {B : C} [BimonObj B] (X Y Z : C)
    [ComodObj B X] [ModObj B Y] [ModObj B Z] :
    prebraiding B X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ prebraiding B X Z ≫ (α_ Y Z X).inv =
      (α_ X Y Z).hom ≫
        (let _ : ModObj B (Y ⊗ Z) := ModObj.tensorObj B Y Z; prebraiding B X (Y ⊗ Z)) := by
  let γY : B ⊗ Y ⟶ Y := γ[B,Y]
  let γZ : B ⊗ Z ⟶ Z := γ[B,Z]
  let δX : X ⟶ B ⊗ X := ComodObj.coact (B := B) (X := X)
  have hcoact : δX ≫ B ◁ δX = δX ≫ Δ[B] ▷ X ≫ (α_ B B X).hom := ComodObj.coact_coact_flip B X
  change (δX ▷ Y ≫ (α_ B X Y).hom ≫ B ◁ (β_ X Y).hom ≫ (α_ B Y X).inv ≫ γY ▷ X) ▷ Z ≫
      (α_ Y X Z).hom ≫
      Y ◁ (δX ▷ Z ≫ (α_ B X Z).hom ≫ B ◁ (β_ X Z).hom ≫ (α_ B Z X).inv ≫ γZ ▷ X) ≫
      (α_ Y Z X).inv =
    (α_ X Y Z).hom ≫ δX ▷ (Y ⊗ Z) ≫ (α_ B X (Y ⊗ Z)).hom ≫ B ◁ (β_ X (Y ⊗ Z)).hom ≫
      (α_ B (Y ⊗ Z) X).inv ≫ (Δ[B] ▷ (Y ⊗ Z) ≫ tensorμ B B Y Z ≫ (γY ⊗ₘ γZ)) ▷ X
  dsimp [tensorμ]
  -- Step 1: Normalize outer associators and pull `Y ◁ δX` past `γY ▷ X`.
  calc _ = 𝟙 _ ⊗≫ δX ▷ Y ▷ Z ⊗≫ B ◁ (β_ X Y).hom ▷ Z ⊗≫
          (γY ▷ X ≫ Y ◁ δX) ▷ Z ⊗≫ Y ◁ B ◁ (β_ X Z).hom ⊗≫ Y ◁ γZ ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ δX ▷ Y ▷ Z ⊗≫ (B ◁ ((β_ X Y).hom ≫ Y ◁ δX)) ▷ Z ⊗≫
          γY ▷ (B ⊗ X) ▷ Z ⊗≫ Y ◁ B ◁ (β_ X Z).hom ⊗≫ Y ◁ γZ ▷ X ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    -- Step 2: Slide `δX` left past `(β_ X Y).hom` and apply left coassociativity `hcoact`.
    _ = 𝟙 _ ⊗≫ (δX ≫ B ◁ δX) ▷ Y ▷ Z ⊗≫ B ◁ B ◁ (β_ X Y).hom ▷ Z ⊗≫
          B ◁ (β_ B Y).hom ▷ X ▷ Z ⊗≫ ((γY ▷ B) ▷ (X ⊗ Z) ≫ (Y ⊗ B) ◁ (β_ X Z).hom) ⊗≫
          Y ◁ γZ ▷ X ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_left, braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ δX ▷ Y ▷ Z ⊗≫ (Δ[B] ▷ (X ⊗ Y) ≫ (B ⊗ B) ◁ (β_ X Y).hom) ▷ Z ⊗≫
          B ◁ ((β_ B Y).hom ▷ (X ⊗ Z) ≫ (Y ⊗ B) ◁ (β_ X Z).hom) ⊗≫
          (γY ▷ (B ⊗ Z) ≫ Y ◁ γZ) ▷ X ⊗≫ 𝟙 _ := by
      rw [hcoact, ← whisker_exchange]; monoidal
    -- Step 3: Reassemble the braiding hexagon on `X` against `Y ⊗ Z` and `tensorμ B B Y Z`.
    _ = 𝟙 _ ⊗≫ δX ▷ Y ▷ Z ⊗≫ B ◁ (β_ X Y).hom ▷ Z ⊗≫
          (Δ[B] ▷ (Y ⊗ (X ⊗ Z)) ≫ (B ⊗ B) ◁ (Y ◁ (β_ X Z).hom)) ⊗≫
          B ◁ (β_ B Y).hom ▷ (Z ⊗ X) ⊗≫ (γY ▷ (B ⊗ Z) ≫ Y ◁ γZ) ▷ X ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange, braiding_tensor_right_hom, tensorHom_def γY γZ]; monoidal

/-- When `Y` is a Yetter–Drinfeld module over `B` and `Z` is a left `B`-module, `prebraiding B Y Z`
is left `B`-linear with respect to `ModObj.tensorObj B Y Z` and `ModObj.tensorObj B Z Y`. -/
theorem isModHom_prebraiding {B : C} [BimonObj B] (Y Z : C)
    [YetterDrinfeldObj B Y] [ModObj B Z] :
    let _ : ModObj B (Y ⊗ Z) := ModObj.tensorObj B Y Z
    let _ : ModObj B (Z ⊗ Y) := ModObj.tensorObj B Z Y
    IsModHom B (prebraiding B Y Z) := by
  let _ : ModObj B (Y ⊗ Z) := ModObj.tensorObj B Y Z
  let _ : ModObj B (Z ⊗ Y) := ModObj.tensorObj B Z Y
  refine ⟨?_⟩
  let γY : B ⊗ Y ⟶ Y := γ[B,Y]
  let γZ : B ⊗ Z ⟶ Z := γ[B,Z]
  let δY : Y ⟶ B ⊗ Y := ComodObj.coact (B := B) (X := Y)
  have hmulZ : μ[B] ▷ Z ≫ γZ = (α_ B B Z).hom ≫ B ◁ γZ ≫ γZ := ModObj.mul_smul_self B Z
  have hmulZ_flip : B ◁ γZ ≫ γZ = (α_ B B Z).inv ≫ μ[B] ▷ Z ≫ γZ := ModObj.mul_smul_self_flip Z
  have hyd : Δ[B] ▷ Y ≫ (α_ B B Y).hom ≫ B ◁ (β_ B Y).hom ≫ (α_ B Y B).inv ≫
      γY ▷ B ≫ δY ▷ B ≫ (α_ B Y B).hom ≫ B ◁ (β_ Y B).hom ≫ (α_ B B Y).inv ≫ μ[B] ▷ Y =
      (Δ[B] ⊗ₘ δY) ≫ tensorμ B B B Y ≫ (μ[B] ⊗ₘ γY) :=
    YetterDrinfeldObj.yd_comm (B := B) (X := Y)
  dsimp [tensorμ] at hyd
  change (Δ[B] ▷ (Y ⊗ Z) ≫ tensorμ B B Y Z ≫ (γY ⊗ₘ γZ)) ≫
      (δY ▷ Z ≫ (α_ B Y Z).hom ≫ B ◁ (β_ Y Z).hom ≫ (α_ B Z Y).inv ≫ γZ ▷ Y) =
    B ◁ (δY ▷ Z ≫ (α_ B Y Z).hom ≫ B ◁ (β_ Y Z).hom ≫ (α_ B Z Y).inv ≫ γZ ▷ Y) ≫
      (Δ[B] ▷ (Z ⊗ Y) ≫ tensorμ B B Z Y ≫ (γZ ⊗ₘ γY))
  dsimp [tensorμ]
  -- Step 1: Push `γZ` past `δY` and `(β_ Y Z).hom`, then use associativity on `Z` (`hmulZ_flip`).
  calc _ = 𝟙 _ ⊗≫ Δ[B] ▷ (Y ⊗ Z) ⊗≫ B ◁ (β_ B Y).hom ▷ Z ⊗≫ γY ▷ (B ⊗ Z) ⊗≫
          (Y ◁ γZ ≫ δY ▷ Z) ⊗≫ B ◁ (β_ Y Z).hom ⊗≫ γZ ▷ Y ⊗≫ 𝟙 _ := by
        rw [tensorHom_def γY γZ]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (Y ⊗ Z) ⊗≫ B ◁ (β_ B Y).hom ▷ Z ⊗≫ γY ▷ (B ⊗ Z) ⊗≫
          δY ▷ (B ⊗ Z) ⊗≫ B ◁ (Y ◁ γZ ≫ (β_ Y Z).hom) ⊗≫ γZ ▷ Y ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (Y ⊗ Z) ⊗≫ B ◁ (β_ B Y).hom ▷ Z ⊗≫ γY ▷ (B ⊗ Z) ⊗≫
          δY ▷ (B ⊗ Z) ⊗≫ B ◁ (β_ Y B).hom ▷ Z ⊗≫ B ◁ B ◁ (β_ Y Z).hom ⊗≫
          (B ◁ γZ ≫ γZ) ▷ Y ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_right, braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[B] ▷ (Y ⊗ Z) ⊗≫ B ◁ (β_ B Y).hom ▷ Z ⊗≫ γY ▷ (B ⊗ Z) ⊗≫
          δY ▷ (B ⊗ Z) ⊗≫ B ◁ (β_ Y B).hom ▷ Z ⊗≫
          ((B ⊗ B) ◁ (β_ Y Z).hom ≫ μ[B] ▷ (Z ⊗ Y)) ⊗≫ γZ ▷ Y ⊗≫ 𝟙 _ := by
      rw [hmulZ_flip]; monoidal
    -- Step 2: Isolate the Yetter–Drinfeld left-hand side on `Y` and rewrite via `hyd`.
    _ = 𝟙 _ ⊗≫
          (Δ[B] ▷ Y ≫ (α_ B B Y).hom ≫ B ◁ (β_ B Y).hom ≫ (α_ B Y B).inv ≫
            γY ▷ B ≫ δY ▷ B ≫ (α_ B Y B).hom ≫ B ◁ (β_ Y B).hom ≫
            (α_ B B Y).inv ≫ μ[B] ▷ Y) ▷ Z ⊗≫ B ◁ (β_ Y Z).hom ⊗≫ γZ ▷ Y ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ⊗ₘ δY) ▷ Z ⊗≫ B ◁ (β_ B B).hom ▷ Y ▷ Z ⊗≫
          μ[B] ▷ (B ⊗ Y) ▷ Z ⊗≫ B ◁ (γY ▷ Z ≫ (β_ Y Z).hom) ⊗≫ γZ ▷ Y ⊗≫ 𝟙 _ := by
      rw [hyd, tensorHom_def μ[B] γY]; monoidal
    -- Step 3: Push `γY` and `μ[B]` across braidings, regroup on `Z` via `hmulZ`, and factor `δY`.
    _ = 𝟙 _ ⊗≫ (Δ[B] ⊗ₘ δY) ▷ Z ⊗≫ B ◁ (β_ B B).hom ▷ Y ▷ Z ⊗≫
          (μ[B] ▷ (B ⊗ (Y ⊗ Z)) ≫ B ◁ (B ◁ (β_ Y Z).hom)) ⊗≫
          B ◁ (β_ B Z).hom ▷ Y ⊗≫ ((B ⊗ Z) ◁ γY ≫ γZ ▷ Y) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left, braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ⊗ₘ δY) ▷ Z ⊗≫ B ◁ ((β_ B B).hom ▷ (Y ⊗ Z) ≫ (B ⊗ B) ◁ (β_ Y Z).hom) ⊗≫
          (μ[B] ▷ (B ⊗ Z) ≫ B ◁ (β_ B Z).hom) ▷ Y ⊗≫ γZ ▷ (B ⊗ Y) ⊗≫ Z ◁ γY ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange μ[B] (B ◁ (β_ Y Z).hom), whisker_exchange γZ γY]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ⊗ₘ δY) ▷ Z ⊗≫ (B ⊗ B) ◁ B ◁ (β_ Y Z).hom ⊗≫
          B ◁ (β_ B B).hom ▷ Z ▷ Y ⊗≫ (B ⊗ B) ◁ (β_ B Z).hom ▷ Y ⊗≫
          (μ[B] ▷ Z ≫ γZ) ▷ (B ⊗ Y) ⊗≫ Z ◁ γY ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (β_ B B).hom (β_ Y Z).hom, ← whisker_exchange μ[B] (β_ B Z).hom]
      monoidal
    _ = 𝟙 _ ⊗≫ (Δ[B] ⊗ₘ δY) ▷ Z ⊗≫ (B ⊗ B) ◁ B ◁ (β_ Y Z).hom ⊗≫
          B ◁ ((β_ B (B ⊗ Z)).hom ≫ γZ ▷ B) ▷ Y ⊗≫ γZ ▷ (B ⊗ Y) ⊗≫ Z ◁ γY ⊗≫ 𝟙 _ := by
      rw [hmulZ, braiding_tensor_right_hom B B Z]; monoidal
    _ = 𝟙 _ ⊗≫ (B ◁ δY ≫ Δ[B] ▷ (B ⊗ Y)) ▷ Z ⊗≫ (B ⊗ B) ◁ B ◁ (β_ Y Z).hom ⊗≫
          (B ⊗ B) ◁ (γZ ▷ Y) ⊗≫ B ◁ (β_ B Z).hom ▷ Y ⊗≫ (γZ ⊗ₘ γY) ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_right, tensorHom_def' Δ[B] δY, tensorHom_def γZ γY]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ (δY ▷ Z) ⊗≫
          (Δ[B] ▷ ((B ⊗ Y) ⊗ Z) ≫
            (B ⊗ B) ◁ ((α_ B Y Z).hom ≫ B ◁ (β_ Y Z).hom ≫ (α_ B Z Y).inv ≫ γZ ▷ Y)) ⊗≫
          B ◁ (β_ B Z).hom ▷ Y ⊗≫ (γZ ⊗ₘ γY) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end YetterDrinfeldObj

namespace YetterDrinfeld

/-- The canonical pre-braiding `X.V ⊗ Y.V ⟶ Y.V ⊗ X.V` on bundled Yetter–Drinfeld modules. -/
@[expose] def prebraiding {B : C} [BimonObj B] (X Y : YetterDrinfeld B) :
    X.V ⊗ Y.V ⟶ Y.V ⊗ X.V :=
  ComodObj.coact (B := B) (X := X.V) ▷ Y.V ≫
    (α_ B X.V Y.V).hom ≫ B ◁ (β_ X.V Y.V).hom ≫ (α_ B Y.V X.V).inv ≫ γ[B,Y.V] ▷ X.V

/-- Unfolding formula for `YetterDrinfeld.prebraiding`. -/
lemma prebraiding_def {B : C} [BimonObj B] (X Y : YetterDrinfeld B) :
    prebraiding X Y =
      ComodObj.coact (B := B) (X := X.V) ▷ Y.V ≫
        (α_ B X.V Y.V).hom ≫ B ◁ (β_ X.V Y.V).hom ≫ (α_ B Y.V X.V).inv ≫ γ[B,Y.V] ▷ X.V := rfl

/-- Relates bundled `YetterDrinfeld.prebraiding` to unbundled `YetterDrinfeldObj.prebraiding`. -/
lemma prebraiding_eq_obj {B : C} [BimonObj B] (X Y : YetterDrinfeld B) :
    prebraiding X Y = YetterDrinfeldObj.prebraiding B X.V Y.V := rfl

/-- Naturality of `YetterDrinfeld.prebraiding` in its first argument. -/
@[reassoc (attr := simp)] theorem prebraiding_naturality_left {B : C} [BimonObj B]
    {X X' : YetterDrinfeld B} (f : X ⟶ X') (Y : YetterDrinfeld B) :
    f.hom ▷ Y.V ≫ prebraiding X' Y = prebraiding X Y ≫ Y.V ◁ f.hom :=
  YetterDrinfeldObj.prebraiding_naturality_left f.hom Y.V

/-- Naturality of `YetterDrinfeld.prebraiding` in its second argument. -/
@[reassoc (attr := simp)] theorem prebraiding_naturality_right {B : C} [BimonObj B]
    (X : YetterDrinfeld B) {Y Y' : YetterDrinfeld B} (g : Y ⟶ Y') :
    X.V ◁ g.hom ≫ prebraiding X Y' = prebraiding X Y ≫ g.hom ▷ X.V :=
  YetterDrinfeldObj.prebraiding_naturality_right X.V g.hom

/-- Bifunctorial naturality of `YetterDrinfeld.prebraiding`. -/
@[reassoc (attr := simp)] theorem prebraiding_naturality {B : C} [BimonObj B]
    {X X' Y Y' : YetterDrinfeld B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f.hom ⊗ₘ g.hom) ≫ prebraiding X' Y' = prebraiding X Y ≫ (g.hom ⊗ₘ f.hom) := by
  rw [tensorHom_def' f.hom g.hom, tensorHom_def g.hom f.hom, assoc,
    prebraiding_naturality_left, prebraiding_naturality_right_assoc]

/-- The pre-braiding on `YetterDrinfeld B` satisfies the categorical Yang–Baxter equation on
`(X.V ⊗ Y.V) ⊗ Z.V ⟶ (Z.V ⊗ Y.V) ⊗ X.V` in any braided monoidal category `C` (without assuming an
antipode on `B` or strictness of `C`). -/
@[reassoc] theorem prebraiding_yang_baxter {B : C} [BimonObj B] (X Y Z : YetterDrinfeld B) :
    prebraiding X Y ▷ Z.V ≫ (α_ Y.V X.V Z.V).hom ≫
        Y.V ◁ prebraiding X Z ≫ (α_ Y.V Z.V X.V).inv ≫ prebraiding Y Z ▷ X.V =
      (α_ X.V Y.V Z.V).hom ≫ X.V ◁ prebraiding Y Z ≫ (α_ X.V Z.V Y.V).inv ≫
        prebraiding X Z ▷ Y.V ≫ (α_ Z.V X.V Y.V).hom ≫
        Z.V ◁ prebraiding X Y ≫ (α_ Z.V Y.V X.V).inv := by
  simp only [prebraiding_eq_obj]
  have hhex₁ := YetterDrinfeldObj.prebraiding_tensor_right (B := B) X.V Y.V Z.V
  have hhex₂ := YetterDrinfeldObj.prebraiding_tensor_right (B := B) X.V Z.V Y.V
  let _ : ModObj B (Y.V ⊗ Z.V) := ModObj.tensorObj B Y.V Z.V
  let _ : ModObj B (Z.V ⊗ Y.V) := ModObj.tensorObj B Z.V Y.V
  have _ : IsModHom B (YetterDrinfeldObj.prebraiding B Y.V Z.V) :=
    YetterDrinfeldObj.isModHom_prebraiding Y.V Z.V
  rw [reassoc_of% hhex₁, ← YetterDrinfeldObj.prebraiding_naturality_right X.V
    (YetterDrinfeldObj.prebraiding B Y.V Z.V)]
  slice_rhs 4 7 => rw [hhex₂]
  simp only [Iso.inv_hom_id_assoc]

end YetterDrinfeld

end Prebraiding

/-! ### 4. Concrete Group/Monoid Bimonoid and Yetter–Drinfeld Witnesses in `Type u` -/

section TypeWitnesses

/-- Canonical `MonObj M` structure in `Type u` attached to any monoid `M`. -/
@[expose, instance_reducible, simps] def MonObj.ofTypeMonoid (M : Type u) [Monoid M] :
    MonObj M where
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  one_mul := by ext ⟨⟨⟩, m⟩; exact _root_.one_mul m
  mul_one := by ext ⟨m, ⟨⟩⟩; exact _root_.mul_one m
  mul_assoc := by ext ⟨⟨a, b⟩, c⟩; exact _root_.mul_assoc a b c

/-- Canonical Cartesian `BimonObj M` structure in `Type u` attached to any monoid `M`. -/
@[expose, instance_reducible] def BimonObj.ofTypeMonoid (M : Type u) [Monoid M] :
    BimonObj M where
  toMonObj := MonObj.ofTypeMonoid M
  counit := ↾fun _ ↦ PUnit.unit
  comul := ↾fun m ↦ (m, m)
  counit_comul := by apply ConcreteCategory.hom_ext; intro; rfl
  comul_counit := by apply ConcreteCategory.hom_ext; intro; rfl
  comul_assoc := by ext <;> rfl
  mul_comul := by ext <;> rfl
  one_comul := by ext <;> rfl
  mul_counit := by ext
  one_counit := by ext

@[simp, grind =] lemma BimonObj.ofTypeMonoid_one_apply (M : Type u) [Monoid M] (u : PUnit) :
    (BimonObj.ofTypeMonoid M).one u = 1 := rfl

@[simp, grind =] lemma BimonObj.ofTypeMonoid_mul_apply (M : Type u) [Monoid M] (p : M × M) :
    (BimonObj.ofTypeMonoid M).mul p = p.1 * p.2 := rfl

@[simp, grind =] lemma BimonObj.ofTypeMonoid_counit_apply (M : Type u) [Monoid M] (m : M) :
    (BimonObj.ofTypeMonoid M).counit m = PUnit.unit := rfl

@[simp, grind =] lemma BimonObj.ofTypeMonoid_comul_apply (M : Type u) [Monoid M] (m : M) :
    (BimonObj.ofTypeMonoid M).comul m = (m, m) := rfl

section GroupConjugation

attribute [local instance] BimonObj.ofTypeMonoid

/-- Conjugation Yetter–Drinfeld module on `G` in `Type u`: `(g, x) ↦ g * x * g⁻¹`,
`x ↦ (x, x)`. -/
@[expose, instance_reducible] def YetterDrinfeldObj.conjGroup (G : Type u) [Group G] :
    YetterDrinfeldObj G G where
  smul := ↾fun p ↦ p.1 * p.2 * p.1⁻¹
  one_smul := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, x⟩
    change 1 * x * (1 : G)⁻¹ = x
    simp
  mul_smul := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨g, h⟩, x⟩
    change (g * h) * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹
    simp [_root_.mul_assoc]
  coact := ↾fun x ↦ (x, x)
  counit_coact := by apply ConcreteCategory.hom_ext; intro; rfl
  coact_coact := by ext <;> rfl
  yd_comm := by
    apply ConcreteCategory.hom_ext
    rintro ⟨g, x⟩
    change ((g * x * g⁻¹) * g, g * x * g⁻¹) = (g * x, g * x * g⁻¹)
    simp [_root_.mul_assoc]

/-- Bundled conjugation Yetter–Drinfeld module on `G` itself in `Type u` for any group `G`. -/
@[expose, simps V] def YetterDrinfeld.conjGroup (G : Type u) [Group G] : YetterDrinfeld G :=
  let _ : YetterDrinfeldObj G G := YetterDrinfeldObj.conjGroup G
  ⟨G⟩

@[grind =] lemma YetterDrinfeld.conjGroup_smul_apply (G : Type u) [Group G] (g x : G) :
    γ[G,(YetterDrinfeld.conjGroup G).V] (g, x) = g * x * g⁻¹ := rfl

@[simp, grind =] lemma YetterDrinfeld.conjGroup_coact_apply (G : Type u) [Group G] (x : G) :
    ComodObj.coact (B := G) (X := (YetterDrinfeld.conjGroup G).V) x = (x, x) := rfl

@[simp, grind =] lemma YetterDrinfeld.prebraiding_conjGroup_apply (G : Type u) [Group G] (x y : G) :
    YetterDrinfeld.prebraiding (YetterDrinfeld.conjGroup G) (YetterDrinfeld.conjGroup G) (x, y) =
      (x * y * x⁻¹, x) := rfl

/-- For `YetterDrinfeld.conjGroup G`, the pre-braiding `(x, y) ↦ (x * y * x⁻¹, x)` is invertible. -/
theorem YetterDrinfeld.isIso_prebraiding_conjGroup (G : Type u) [Group G] :
    IsIso (YetterDrinfeld.prebraiding (YetterDrinfeld.conjGroup G)
      (YetterDrinfeld.conjGroup G)) := by
  let invMap : (YetterDrinfeld.conjGroup G).V ⊗ (YetterDrinfeld.conjGroup G).V ⟶
      (YetterDrinfeld.conjGroup G).V ⊗ (YetterDrinfeld.conjGroup G).V :=
    ↾fun (p : G × G) ↦ (p.2, p.2⁻¹ * p.1 * p.2)
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply ConcreteCategory.hom_ext
    rintro ⟨(x : G), (y : G)⟩
    change (x, x⁻¹ * (x * y * x⁻¹) * x) = (x, y)
    simp [_root_.mul_assoc]
  · apply ConcreteCategory.hom_ext
    rintro ⟨(u : G), (v : G)⟩
    change (v * (v⁻¹ * u * v) * v⁻¹, v) = (u, v)
    simp [_root_.mul_assoc]

/-- Non-degeneracy on `Equiv.Perm (Fin 3)`: conjugation left action is non-trivial. -/
theorem YetterDrinfeld.conjGroup_perm_fin3_smul_nontrivial : ∃ g x : Equiv.Perm (Fin 3),
    γ[Equiv.Perm (Fin 3),(YetterDrinfeld.conjGroup (Equiv.Perm (Fin 3))).V] (g, x) ≠ x := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, fun h ↦ ?_⟩
  have h0 := Equiv.Perm.ext_iff.mp
    (h : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ = Equiv.swap 1 2) 0
  revert h0
  decide

/-- Non-degeneracy on `Equiv.Perm (Fin 3)`: diagonal left coaction differs from `x ↦ (1, x)`. -/
theorem YetterDrinfeld.conjGroup_perm_fin3_coact_nontrivial : ∃ x : Equiv.Perm (Fin 3),
    ComodObj.coact (B := Equiv.Perm (Fin 3))
        (X := (YetterDrinfeld.conjGroup (Equiv.Perm (Fin 3))).V) x ≠
      ((1 : Equiv.Perm (Fin 3)), x) := by
  refine ⟨Equiv.swap 0 1, fun h ↦ ?_⟩
  have h0 := Equiv.Perm.ext_iff.mp (congrArg (·.1) h : Equiv.swap (0 : Fin 3) 1 = 1) 0
  revert h0
  decide

/-- Negative benchmark 1: on `Equiv.Perm (Fin 3)`, left translation `ModObj.regular` and diagonal
`ComodObj.regular` satisfy `ModObj` and `ComodObj`, yet refute Yetter–Drinfeld compatibility. -/
theorem YetterDrinfeldObj.not_yd_comm_leftMul_perm_fin3 :
    let G := Equiv.Perm (Fin 3)
    let _ : ModObj G G := ModObj.regular G
    let _ : ComodObj G G := ComodObj.regular G
    Δ[G] ▷ G ≫ (α_ G G G).hom ≫ G ◁ (β_ G G).hom ≫ (α_ G G G).inv ≫
        γ[G,G] ▷ G ≫ ComodObj.coact (B := G) ▷ G ≫
        (α_ G G G).hom ≫ G ◁ (β_ G G).hom ≫ (α_ G G G).inv ≫ μ[G] ▷ G ≠
      (Δ[G] ⊗ₘ ComodObj.coact (B := G)) ≫ tensorμ G G G G ≫ (μ[G] ⊗ₘ γ[G,G]) := by
  intro G _ _ h
  let p : G ⊗ G := (Equiv.swap (0 : Fin 3) 1, (1 : Equiv.Perm (Fin 3)))
  have hfst : Equiv.swap (0 : Fin 3) 1 * 1 * Equiv.swap 0 1 = Equiv.swap 0 1 * 1 :=
    congrArg (·.1) (ConcreteCategory.congr_hom h p)
  have h0 := Equiv.Perm.ext_iff.mp hfst 0
  revert h0
  decide

end GroupConjugation

section MonoidNonIsoPrebraiding

attribute [local instance] BimonObj.ofTypeMonoid

/-- Yetter–Drinfeld module on `Multiplicative ℕ` with regular action and degree-`1` coaction. -/
@[expose, instance_reducible] def YetterDrinfeldObj.shiftMultiplicativeNat :
    YetterDrinfeldObj (Multiplicative ℕ) (Multiplicative ℕ) where
  toModObj := ModObj.regular (Multiplicative ℕ)
  coact := ↾fun x ↦ (Multiplicative.ofAdd 1, x)
  counit_coact := by apply ConcreteCategory.hom_ext; intro; rfl
  coact_coact := by apply ConcreteCategory.hom_ext; intro; rfl
  yd_comm := by
    apply ConcreteCategory.hom_ext
    rintro ⟨m, x⟩
    change (Multiplicative.ofAdd 1 * m, m * x) = (m * Multiplicative.ofAdd 1, m * x)
    exact _root_.Prod.ext (Multiplicative.toAdd.injective (by simp [Nat.add_comm])) rfl

/-- Bundled Yetter–Drinfeld module on `Multiplicative ℕ` with degree-`1` shift coaction. -/
@[expose, simps V] def YetterDrinfeld.shiftMultiplicativeNat :
    YetterDrinfeld (Multiplicative ℕ) :=
  let _ : YetterDrinfeldObj (Multiplicative ℕ) (Multiplicative ℕ) :=
    YetterDrinfeldObj.shiftMultiplicativeNat
  ⟨Multiplicative ℕ⟩

@[simp, grind =]
lemma YetterDrinfeld.prebraiding_shiftMultiplicativeNat_apply (x y : Multiplicative ℕ) :
    YetterDrinfeld.prebraiding YetterDrinfeld.shiftMultiplicativeNat
        YetterDrinfeld.shiftMultiplicativeNat (x, y) = (Multiplicative.ofAdd 1 * y, x) := rfl

/-- Negative benchmark 2 (antipode sharpness): over `Multiplicative ℕ` in `Type 0`, the pre-braiding
`(x, y) ↦ (y + 1, x)` on `YetterDrinfeld.shiftMultiplicativeNat` is NOT an isomorphism. -/
theorem YetterDrinfeld.not_isIso_prebraiding_shiftMultiplicativeNat :
    ¬ IsIso (YetterDrinfeld.prebraiding YetterDrinfeld.shiftMultiplicativeNat
      YetterDrinfeld.shiftMultiplicativeNat) := by
  intro hIso
  let f := YetterDrinfeld.prebraiding YetterDrinfeld.shiftMultiplicativeNat
    YetterDrinfeld.shiftMultiplicativeNat
  let z : Multiplicative ℕ × Multiplicative ℕ := (Multiplicative.ofAdd 0, Multiplicative.ofAdd 0)
  have hsurj : (inv f ≫ f) z = z := by
    rw [IsIso.inv_hom_id]
    rfl
  let w : Multiplicative ℕ × Multiplicative ℕ := inv f z
  have hf : Multiplicative.ofAdd 1 * w.2 = Multiplicative.ofAdd 0 := congrArg (·.1) hsurj
  have hnat : 1 + Multiplicative.toAdd w.2 = 0 := by
    simpa using congrArg Multiplicative.toAdd hf
  omega

end MonoidNonIsoPrebraiding

end TypeWitnesses

/-! ### 5. Braided Hopf Bimodules over a Bimonoid -/

section HopfBimod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- Unbundled braided Hopf bimodule structure over an internal bimonoid `B` in `C`: a two-sided
`B`-bimodule and `B`-bicomodule satisfying `middle_assoc`, `middle_coassoc`, and the four braided
bimodule-bicolinearity laws (without assuming an antipode on `B`). -/
class HopfBimodObj (B : C) [BimonObj B] (X : C) extends
    ModObj B X, RightModObj B X, ComodObj B X, RightComodObj B X where
  middle_assoc : γ[B,X] ▷ B ≫ RightModObj.rsmul (B := B) =
    (α_ B X B).hom ≫ B ◁ RightModObj.rsmul (B := B) ≫ γ[B,X] := by cat_disch
  middle_coassoc : ComodObj.coact (B := B) ≫ B ◁ RightComodObj.coaction (H := B) =
    RightComodObj.coaction (H := B) ≫ ComodObj.coact (B := B) ▷ B ≫ (α_ B X B).hom := by
    cat_disch
  smul_coact : γ[B,X] ≫ ComodObj.coact (B := B) =
    (Δ[B] ⊗ₘ ComodObj.coact (B := B)) ≫ tensorμ B B B X ≫ (μ[B] ⊗ₘ γ[B,X]) := by cat_disch
  rsmul_coact : RightModObj.rsmul (B := B) ≫ ComodObj.coact (B := B) =
    (ComodObj.coact (B := B) ⊗ₘ Δ[B]) ≫ tensorμ B X B B ≫
      (μ[B] ⊗ₘ RightModObj.rsmul (B := B)) := by cat_disch
  rsmul_rcoact : RightModObj.rsmul (B := B) ≫ RightComodObj.coaction (H := B) =
    (RightComodObj.coaction (H := B) ⊗ₘ Δ[B]) ≫ tensorμ X B B B ≫
      (RightModObj.rsmul (B := B) ⊗ₘ μ[B]) := by cat_disch
  smul_rcoact : γ[B,X] ≫ RightComodObj.coaction (H := B) =
    (Δ[B] ⊗ₘ RightComodObj.coaction (H := B)) ≫ tensorμ B B X B ≫ (γ[B,X] ⊗ₘ μ[B]) := by
    cat_disch

namespace HopfBimodObj

attribute [reassoc] middle_assoc middle_coassoc smul_coact rsmul_coact rsmul_rcoact smul_rcoact

/-- Two `HopfBimodObj B X` structures coincide when their four underlying (co)modules agree. -/
@[ext] theorem ext {B X : C} [BimonObj B] {h₁ h₂ : HopfBimodObj B X}
    (hlm : h₁.toModObj = h₂.toModObj) (hrm : h₁.toRightModObj = h₂.toRightModObj)
    (hlc : h₁.toComodObj = h₂.toComodObj) (hrc : h₁.toRightComodObj = h₂.toRightComodObj) :
    h₁ = h₂ := by
  cases h₁
  cases h₂
  cases hlm
  cases hrm
  cases hlc
  cases hrc
  rfl

/-- Any braided bimonoid `B` is canonically a braided Hopf bimodule over itself via `μ[B]` and
`Δ[B]`. -/
@[expose, instance_reducible] def regular (B : C) [BimonObj B] : HopfBimodObj B B :=
  { toModObj := ModObj.regular B
    toRightModObj := RightModObj.regular B
    toComodObj := ComodObj.regular B
    toRightComodObj := RightComodObj.regular B
    middle_assoc := MonObj.mul_assoc B
    middle_coassoc := ComonObj.comul_assoc B
    smul_coact := BimonObj.mul_comul B
    rsmul_coact := BimonObj.mul_comul B
    rsmul_rcoact := BimonObj.mul_comul B
    smul_rcoact := BimonObj.mul_comul B }

end HopfBimodObj

/-- Bundled category of braided Hopf bimodules over a braided bimonoid `B` in `C`. -/
structure HopfBimod (B : C) [BimonObj B] where
  /-- The underlying object in `C`. -/
  V : C
  [hopfBimod : HopfBimodObj B V]

attribute [instance] HopfBimod.hopfBimod

namespace HopfBimod

variable {B : C} [BimonObj B]

/-- A morphism of braided Hopf bimodules preserves both `B`-actions and both `B`-coactions. -/
@[ext] structure Hom (M N : HopfBimod B) where
  /-- The underlying morphism in `C`. -/
  hom : M.V ⟶ N.V
  [isModHom : IsModHom B hom]
  [isRightModHom : IsRightModHom B hom]
  [isComodHom : IsComodHom B hom]
  [isRightComodHom : IsRightComodHom B hom]

attribute [instance] Hom.isModHom Hom.isRightModHom Hom.isComodHom Hom.isRightComodHom

/-- Construct a morphism in `HopfBimod B` from an arrow and its four (co)linearity proofs. -/
@[expose, simps] def Hom.mk' {M N : HopfBimod B} (f : M.V ⟶ N.V)
    (hlm : γ[B,M.V] ≫ f = B ◁ f ≫ γ[B,N.V] := by cat_disch)
    (hrm : RightModObj.rsmul (B := B) ≫ f = f ▷ B ≫ RightModObj.rsmul (B := B) := by cat_disch)
    (hlc : ComodObj.coact (B := B) ≫ B ◁ f = f ≫ ComodObj.coact (B := B) := by cat_disch)
    (hrc : f ≫ RightComodObj.coaction (H := B) = RightComodObj.coaction (H := B) ≫ f ▷ B := by
      cat_disch) : Hom M N :=
  let _ : IsModHom B f := ⟨hlm⟩
  let _ : IsRightModHom B f := ⟨hrm⟩
  let _ : IsComodHom B f := ⟨hlc⟩
  let _ : IsRightComodHom B f := ⟨hrc⟩
  ⟨f⟩

instance instCategory : Category (HopfBimod B) where
  Hom := Hom
  id M := ⟨𝟙 M.V⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

/-- Morphisms in `HopfBimod B` are determined by their underlying morphisms in `C`. -/
@[ext] lemma hom_ext {M N : HopfBimod B} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp, grind =] lemma id_hom (M : HopfBimod B) : (𝟙 M : M ⟶ M).hom = 𝟙 M.V := rfl

@[simp, reassoc, grind =] lemma comp_hom {M N K : HopfBimod B} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

instance instIsModHomHom {M N : HopfBimod B} (f : M ⟶ N) : IsModHom B f.hom :=
  f.isModHom

instance instIsRightModHomHom {M N : HopfBimod B} (f : M ⟶ N) :
    IsRightModHom B f.hom :=
  f.isRightModHom

instance instIsComodHomHom {M N : HopfBimod B} (f : M ⟶ N) : IsComodHom B f.hom :=
  f.isComodHom

instance instIsRightComodHomHom {M N : HopfBimod B} (f : M ⟶ N) :
    IsRightComodHom B f.hom :=
  f.isRightComodHom

/-- Construct an isomorphism in `HopfBimod B` from an iso in `C` preserving all four (co)actions. -/
@[expose, simps] def isoMk {M N : HopfBimod B} (e : M.V ≅ N.V)
    [IsModHom B e.hom] [IsRightModHom B e.hom] [IsComodHom B e.hom] [IsRightComodHom B e.hom] :
    M ≅ N :=
  ⟨⟨e.hom⟩, ⟨e.inv⟩, by ext; simp, by ext; simp⟩

variable (B)

/-- The regular braided Hopf bimodule on `B` itself, with actions `μ[B]` and coactions `Δ[B]`. -/
@[expose, simps] def regular : HopfBimod B :=
  let _ : HopfBimodObj B B := HopfBimodObj.regular B
  ⟨B⟩

instance instInhabited : Inhabited (HopfBimod B) := ⟨regular B⟩

/-- The forgetful functor `HopfBimod B ⥤ C`. -/
@[expose, simps] def forget : HopfBimod B ⥤ C where
  obj M := M.V
  map f := f.hom

instance instFaithfulForget : (forget B).Faithful where

instance instReflectsIsomorphismsForget : (forget B).ReflectsIsomorphisms where
  reflects f (_ : IsIso f.hom) := by
    have _ : IsModHom B (asIso f.hom).hom := f.isModHom
    have _ : IsRightModHom B (asIso f.hom).hom := f.isRightModHom
    have _ : IsComodHom B (asIso f.hom).hom := f.isComodHom
    have _ : IsRightComodHom B (asIso f.hom).hom := f.isRightComodHom
    exact ⟨⟨(isoMk (asIso f.hom)).inv, by ext; simp, by ext; simp⟩⟩

/-- Forgetful functor `HopfBimod B ⥤ Bimod (Mon.mk B) (Mon.mk B)` retaining the `B`-bimodule
structure. -/
@[expose, simps] def toBimod : HopfBimod B ⥤ Bimod (Mon.mk B) (Mon.mk B) where
  obj M :=
    { X := M.V
      actLeft := γ[B,M.V]
      one_actLeft := ModObj.one_smul_self B M.V
      left_assoc := ModObj.mul_smul_self B M.V
      actRight := RightModObj.rsmul (B := B) (X := M.V)
      actRight_one := RightModObj.rsmul_one (B := B) (X := M.V)
      right_assoc := RightModObj.rsmul_mul (B := B) (X := M.V)
      middle_assoc := HopfBimodObj.middle_assoc (B := B) (X := M.V) }
  map f :=
    { hom := f.hom
      left_act_hom := IsModHom.smul_hom (A := B) (f := f.hom)
      right_act_hom := IsRightModHom.rsmul_hom (B := B) (f := f.hom) }

instance instFaithfulToBimod : (toBimod B).Faithful where
  map_injective h := hom_ext (congrArg Bimod.Hom.hom h)

@[simp, grind =] lemma toBimod_forget : toBimod B ⋙ Bimod.forget (Mon.mk B) = forget B := rfl

end HopfBimod

end HopfBimod

end CategoryTheory
