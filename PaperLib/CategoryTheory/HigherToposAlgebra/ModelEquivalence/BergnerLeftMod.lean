module

public import PaperLib.AlgebraicTopology.SimplicialCategory.DwyerKan.Whiskering
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.FixedObjModel
import PaperLib.AlgebraicTopology.ModelCategory.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Left Simplicial Modules Over a One-Object Simplicial Category

This module develops left simplicial modules `SimplicialLeftMod M` over a one-object simplicial
category `M : FixedObjCat.{u} PUnit.{u + 1}`, their enriched hom-spaces and endomorphism
categories, and their projective weak factorization systems:

* Basic constructions for two-object fixed-object simplicial categories: `restrictSrc`, `dupCat`,
  and the codiscrete walking isomorphism `codiscreteTwoObj`.
* The category `SimplicialLeftMod M` with its free–forgetful adjunction `freeAdj`, colimits
  lifted from `SSet.{u}`, simplicial tensoring `tensorSSet`, cotensoring `cotensorSSet`, enriched
  hom-spaces `modHom`, two-object enriched endomorphism categories `endCat`, and the comparison
  isomorphism `endCatFreeUnitIsoDup : endCat (freeUnit M) (freeUnit M) ≅ dupCat M`.
* Generating projective cofibrations `leftModI` and trivial cofibrations `leftModJ` satisfying
  the small object argument, `anodyne_of_mem_llp_rlp_leftModJ`, projective cofibrancy
  `IsProjectiveCofibrant`, and `rlp_I_modHomPostcomp` showing that postcomposition by a
  projective trivial fibration induces a Kan trivial fibration on `modHom`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace CategoryTheory.EnrichedCat.FixedObjCat

/-! ### 1. Restriction to `src`, Duplication, and Codiscrete Two-Object Category -/

section TwoObjHelpers

/-- Match-based choice on `TwoObj.{u}` (code-generator friendly). -/
@[reducible] def twoObjChoose {α : Sort*} (L₀ L₁ : α) (a : TwoObj.{u}) : α :=
  match a with
  | .src => L₀
  | .tgt => L₁

/-- Restrict a two-object fixed-object simplicial category to its endomorphism monoid at `.src`. -/
abbrev restrictSrc (X : FixedObjCat.{u} TwoObj.{u}) : FixedObjCat.{u} PUnit.{u + 1} :=
  (changeObjRight (fun _ : PUnit.{u + 1} ↦ TwoObj.src)).obj X

/-- Duplicate a one-object simplicial category across `TwoObj.{u}` with all four hom-spaces equal
to `M.Hom ⟨⟩ ⟨⟩`. -/
abbrev dupCat (M : FixedObjCat.{u} PUnit.{u + 1}) : FixedObjCat.{u} TwoObj.{u} :=
  (changeObjRight (fun _ : TwoObj.{u} ↦ PUnit.unit)).obj M

/-- Functorial action of `dupCat` on morphisms of one-object simplicial categories. -/
def dupCatMap {M N : FixedObjCat.{u} PUnit.{u + 1}} (f : M ⟶ N) :
    dupCat M ⟶ dupCat N :=
  (changeObjRight (fun _ : TwoObj.{u} ↦ PUnit.unit)).map f

@[simp] lemma dupCatMap_map {M N : FixedObjCat.{u} PUnit.{u + 1}} (f : M ⟶ N)
    (a b : TwoObj.{u}) :
    (dupCatMap f).map a b = f.map PUnit.unit PUnit.unit := rfl

lemma isLocallyKan_dupCat (M : FixedObjCat.{u} PUnit.{u + 1})
    [SimplicialCategory.IsLocallyKan ((toEnrichedCat PUnit.{u + 1}).obj M)] :
    SimplicialCategory.IsLocallyKan ((toEnrichedCat TwoObj.{u}).obj (dupCat M)) :=
  ⟨fun _ _ ↦ SimplicialCategory.IsLocallyKan.kanComplex_sHom
    (C := (toEnrichedCat PUnit.{u + 1}).obj M) PUnit.unit PUnit.unit⟩

/-- Unitality of `EnrichedCategory` in direct form `(id ▷ _) ≫ comp = (λ_ _).hom`. -/
lemma idHom_whiskerRight_comp {O : Type u} (C : FixedObjCat.{u} O) (x y : O) :
    (C.idHom x ▷ C.Hom x y) ≫ C.compHom x x y = (λ_ (C.Hom x y)).hom := by
  rw [← Category.comp_id (λ_ (C.Hom x y)).hom, ← Iso.inv_comp_eq]
  exact C.str.id_comp x y

/-- Right unitality of `EnrichedCategory` in direct form `(_ ◁ id) ≫ comp = (ρ_ _).hom`. -/
lemma whiskerLeft_idHom_comp {O : Type u} (C : FixedObjCat.{u} O) (x y : O) :
    (C.Hom x y ◁ C.idHom y) ≫ C.compHom x y y = (ρ_ (C.Hom x y)).hom := by
  rw [← Category.comp_id (ρ_ (C.Hom x y)).hom, ← Iso.inv_comp_eq]
  exact C.str.comp_id x y

/-- Associativity of `EnrichedCategory` in direct form
`(comp ▷ _) ≫ comp = (α_ _ _ _).hom ≫ (_ ◁ comp) ≫ comp`. -/
lemma compHom_whiskerRight_comp {O : Type u} (C : FixedObjCat.{u} O) (x y z w : O) :
    (C.compHom x y z ▷ C.Hom z w) ≫ C.compHom x z w =
      (α_ (C.Hom x y) (C.Hom y z) (C.Hom z w)).hom ≫
        (C.Hom x y ◁ C.compHom y z w) ≫ C.compHom x y w := by
  rw [← Iso.inv_comp_eq]; exact C.str.assoc x y z w

/-- The discrete terminal one-object simplicial category `PUnit.{u + 1}` with hom-space `𝟙_ SSet`.
-/
def unitFixedObjCat : FixedObjCat.{u} PUnit.{u + 1} where
  str :=
    { Hom _ _ := 𝟙_ SSet.{u}
      id _ := 𝟙 _
      comp _ _ _ := toUnit _
      id_comp _ _ := toUnit_unique _ _
      comp_id _ _ := toUnit_unique _ _
      assoc _ _ _ _ := toUnit_unique _ _ }

/-- The codiscrete walking isomorphism `𝕀` as a `FixedObjCat.{u} TwoObj.{u}`. -/
abbrev codiscreteTwoObj : FixedObjCat.{u} TwoObj.{u} :=
  dupCat unitFixedObjCat

/-- Canonical morphism `codiscreteTwoObj ⟶ dupCat M` sending every hom-space to `M.idHom ⟨⟩`. -/
def codiscreteTwoObjToDup (M : FixedObjCat.{u} PUnit.{u + 1}) :
    codiscreteTwoObj ⟶ dupCat M where
  map _ _ := M.idHom PUnit.unit
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    change toUnit _ ≫ M.idHom PUnit.unit =
      (M.idHom PUnit.unit ⊗ₘ M.idHom PUnit.unit) ≫ M.compHom PUnit.unit PUnit.unit PUnit.unit
    have h1 : (M.idHom PUnit.unit ⊗ₘ M.idHom PUnit.unit) =
        (𝟙_ SSet.{u} ◁ M.idHom PUnit.unit) ≫ (M.idHom PUnit.unit ▷ M.Hom ⟨⟩ ⟨⟩) := by
      rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    rw [h1, Category.assoc, idHom_whiskerRight_comp M ⟨⟩ ⟨⟩, leftUnitor_naturality]
    congr 1

end TwoObjHelpers

/-! ### 2. Left Simplicial Modules Over a One-Object Simplicial Category -/

/-- A left simplicial module over a one-object simplicial category `M : FixedObjCat PUnit`. -/
structure SimplicialLeftMod (M : FixedObjCat.{u} PUnit.{u + 1}) where
  /-- Underlying simplicial set. -/
  obj : SSet.{u}
  /-- Left action `M ⊗ obj ⟶ obj`. -/
  act : M.Hom PUnit.unit PUnit.unit ⊗ obj ⟶ obj
  /-- Unitality of the action. -/
  id_act : (M.idHom PUnit.unit ▷ obj) ≫ act = (λ_ obj).hom
  /-- Associativity of the action. -/
  mul_act : (M.compHom PUnit.unit PUnit.unit PUnit.unit ▷ obj) ≫ act =
    (α_ (M.Hom PUnit.unit PUnit.unit) (M.Hom PUnit.unit PUnit.unit) obj).hom ≫
      (M.Hom PUnit.unit PUnit.unit ◁ act) ≫ act

namespace SimplicialLeftMod

variable {M : FixedObjCat.{u} PUnit.{u + 1}}

/-- Equivariant morphism of left `M`-simplicial modules. -/
@[ext] structure Hom (L₁ L₂ : SimplicialLeftMod M) where
  /-- Underlying morphism of simplicial sets. -/
  hom : L₁.obj ⟶ L₂.obj
  /-- Equivariance with respect to the left `M`-action. -/
  act_hom : L₁.act ≫ hom = (M.Hom PUnit.unit PUnit.unit ◁ hom) ≫ L₂.act

instance instCategory : Category.{u} (SimplicialLeftMod M) where
  Hom := Hom
  id L := { hom := 𝟙 L.obj, act_hom := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      act_hom := by
        rw [← Category.assoc, f.act_hom, Category.assoc, g.act_hom, ← whiskerLeft_comp_assoc] }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp] lemma id_hom (L : SimplicialLeftMod M) : (𝟙 L : L ⟶ L).hom = 𝟙 L.obj := rfl

@[simp] lemma comp_hom {L₁ L₂ L₃ : SimplicialLeftMod M} (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Evaluate an equality of `SSet` morphisms at degree `d` and simplex `x`. -/
lemma sset_app_eq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g)
    (d : SimplexCategoryᵒᵖ) (x : X.obj d) : f.app d x = g.app d x :=
  congrArg (fun φ : X ⟶ Y ↦ φ.app d x) h

/-- Evaluate naturality of a morphism in `SSet.{u}` at a simplex `x : X.obj d₁`. -/
lemma sset_nat_eq {X Y : SSet.{u}} (f : X ⟶ Y) {d₁ d₂ : SimplexCategoryᵒᵖ} (φ : d₁ ⟶ d₂)
    (x : X.obj d₁) : f.app d₂ (X.map φ x) = Y.map φ (f.app d₁ x) :=
  ConcreteCategory.congr_hom (f.naturality φ) x

lemma sset_ext {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d), f.app d x = g.app d x) : f = g := by
  ext d x; exact h d x

lemma type_ext {X Y : Type u} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g := by
  ext x; exact h x

lemma sset_tensor_map_apply {X Y : SSet.{u}} {d₁ d₂ : SimplexCategoryᵒᵖ}
    (φ : d₁ ⟶ d₂) (x : X.obj d₁) (y : Y.obj d₁) :
    (X ⊗ Y).map φ (x, y) = (X.map φ x, Y.map φ y) :=
  Prod.ext (sset_nat_eq (fst X Y) φ (x, y)) (sset_nat_eq (snd X Y) φ (x, y))

private lemma sset_whiskerLeft_app {X Y Z : SSet.{u}} (g : Y ⟶ Z)
    (d : SimplexCategoryᵒᵖ) (x : X.obj d) (y : Y.obj d) :
    (X ◁ g).app d (x, y) = (x, g.app d y) :=
  Prod.ext (sset_app_eq (whiskerLeft_fst X g) d (x, y))
    (sset_app_eq (whiskerLeft_snd X g) d (x, y))

private lemma sset_whiskerRight_app {X Y Z : SSet.{u}} (f : X ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (x : X.obj d) (z : Z.obj d) :
    (f ▷ Z).app d (x, z) = (f.app d x, z) :=
  Prod.ext (sset_app_eq (whiskerRight_fst f Z) d (x, z))
    (sset_app_eq (whiskerRight_snd f Z) d (x, z))

private lemma sset_tensorHom_app {X₁ Y₁ X₂ Y₂ : SSet.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (d : SimplexCategoryᵒᵖ) (x₁ : X₁.obj d) (x₂ : X₂.obj d) :
    (f ⊗ₘ g).app d (x₁, x₂) = (f.app d x₁, g.app d x₂) :=
  Prod.ext (sset_app_eq (tensorHom_fst f g) d (x₁, x₂))
    (sset_app_eq (tensorHom_snd f g) d (x₁, x₂))

lemma sset_leftUnitor_inv_app (X : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) : (λ_ X).inv.app d x = (PUnit.unit, x) :=
  Prod.ext rfl (sset_app_eq (Iso.inv_hom_id (λ_ X)) d x)

lemma sset_rightUnitor_inv_app (X : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) : (ρ_ X).inv.app d x = (x, PUnit.unit) :=
  Prod.ext (sset_app_eq (Iso.inv_hom_id (ρ_ X)) d x) rfl

private lemma sset_associator_hom_app (X Y Z : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) (y : Y.obj d) (z : Z.obj d) :
    (α_ X Y Z).hom.app d ((x, y), z) = (x, (y, z)) := rfl

lemma sset_associator_inv_app (X Y Z : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) (y : Y.obj d) (z : Z.obj d) :
    (α_ X Y Z).inv.app d (x, (y, z)) = ((x, y), z) := rfl

lemma hom_act_apply {L₁ L₂ : SimplicialLeftMod M} (f : L₁ ⟶ L₂)
    (n : SimplexCategoryᵒᵖ) (m : (M.Hom PUnit.unit PUnit.unit).obj n) (x : L₁.obj.obj n) :
    f.hom.app n (L₁.act.app n (m, x)) = L₂.act.app n (m, f.hom.app n x) := by
  let mx : (M.Hom PUnit.unit PUnit.unit ⊗ L₁.obj).obj n := (m, x)
  have h := sset_app_eq f.act_hom n mx
  simp only [NatTrans.comp_app, types_comp_apply] at h
  exact h.trans (congrArg (L₂.act.app n) (sset_whiskerLeft_app f.hom n m x))

lemma act_comp_apply (L : SimplicialLeftMod M) (n : SimplexCategoryᵒᵖ)
    (m₁ m₂ : (M.Hom PUnit.unit PUnit.unit).obj n) (x : L.obj.obj n) :
    L.act.app n ((M.compHom PUnit.unit PUnit.unit PUnit.unit).app n (m₁, m₂), x) =
      L.act.app n (m₁, L.act.app n (m₂, x)) := by
  let m12 : (M.Hom PUnit.unit PUnit.unit ⊗ M.Hom PUnit.unit PUnit.unit).obj n := (m₁, m₂)
  let mmx : ((M.Hom PUnit.unit PUnit.unit ⊗ M.Hom PUnit.unit PUnit.unit) ⊗ L.obj).obj n :=
    (m12, x)
  have h := sset_app_eq L.mul_act n mmx
  simp only [NatTrans.comp_app, types_comp_apply] at h
  have hL := congrArg (L.act.app n) (sset_whiskerRight_app (M.compHom ⟨⟩ ⟨⟩ ⟨⟩) n m12 x)
  have hR1 := sset_associator_hom_app (M.Hom ⟨⟩ ⟨⟩) (M.Hom ⟨⟩ ⟨⟩) L.obj n m₁ m₂ x
  have hR2 := sset_whiskerLeft_app L.act n m₁ (m₂, x)
  exact hL.symm.trans (h.trans
    (congrArg (L.act.app n) ((congrArg ((M.Hom ⟨⟩ ⟨⟩ ◁ L.act).app n) hR1).trans hR2)))

lemma act_id_apply (L : SimplicialLeftMod M) (n : SimplexCategoryᵒᵖ) (x : L.obj.obj n) :
    L.act.app n ((M.idHom PUnit.unit).app n PUnit.unit, x) = x := by
  let ux : (𝟙_ SSet.{u} ⊗ L.obj).obj n := (PUnit.unit, x)
  have h := sset_app_eq L.id_act n ux
  simp only [NatTrans.comp_app, types_comp_apply] at h
  have hL := congrArg (L.act.app n) (sset_whiskerRight_app (M.idHom ⟨⟩) n PUnit.unit x)
  exact hL.symm.trans h

lemma comp_id_right_apply (M : FixedObjCat.{u} PUnit.{u + 1}) (n : SimplexCategoryᵒᵖ)
    (m : (M.Hom PUnit.unit PUnit.unit).obj n) :
    (M.compHom PUnit.unit PUnit.unit PUnit.unit).app n (m, (M.idHom PUnit.unit).app n PUnit.unit) =
      m := by
  let mu : (M.Hom PUnit.unit PUnit.unit ⊗ 𝟙_ SSet.{u}).obj n := (m, PUnit.unit)
  have h := sset_app_eq (whiskerLeft_idHom_comp M ⟨⟩ ⟨⟩) n mu
  simp only [NatTrans.comp_app, types_comp_apply] at h
  have hL := congrArg ((M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app n)
    (sset_whiskerLeft_app (M.idHom ⟨⟩) n m PUnit.unit)
  exact hL.symm.trans h

lemma eq_of_uncurry_eq {K X Y : SSet.{u}} {f g : X ⟶ (ihom K).obj Y}
    (h : MonoidalClosed.uncurry f = MonoidalClosed.uncurry g) : f = g := by
  rw [← MonoidalClosed.curry_uncurry f, ← MonoidalClosed.curry_uncurry g, h]

/-- Forgetful functor from left `M`-simplicial modules to `SSet.{u}`. -/
def forget (M : FixedObjCat.{u} PUnit.{u + 1}) : SimplicialLeftMod M ⥤ SSet.{u} where
  obj L := L.obj
  map f := f.hom

/-- Free left `M`-simplicial module functor `K ↦ M ⊗ K`. -/
def free (M : FixedObjCat.{u} PUnit.{u + 1}) : SSet.{u} ⥤ SimplicialLeftMod M where
  obj K :=
    { obj := M.Hom PUnit.unit PUnit.unit ⊗ K
      act := (α_ _ _ _).inv ≫ (M.compHom PUnit.unit PUnit.unit PUnit.unit ▷ K)
      id_act := by
        have hid := idHom_whiskerRight_comp M PUnit.unit PUnit.unit
        apply CartesianMonoidalCategory.hom_ext
        · ext d ⟨u, m, k⟩
          exact sset_app_eq hid d (u, m)
        · ext d ⟨u, m, k⟩; rfl
      mul_act := by
        have hassoc := compHom_whiskerRight_comp M ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩
        apply CartesianMonoidalCategory.hom_ext
        · ext d ⟨⟨m₁, m₂⟩, m₃, k⟩
          exact sset_app_eq hassoc d ((m₁, m₂), m₃)
        · ext d ⟨⟨m₁, m₂⟩, m₃, k⟩; rfl }
  map {A B} f :=
    { hom := M.Hom PUnit.unit PUnit.unit ◁ f
      act_hom := by
        apply CartesianMonoidalCategory.hom_ext <;> (ext d ⟨m₁, m₂, a⟩; rfl) }
  map_id A := Hom.ext (by simp)
  map_comp f g := Hom.ext (by simp [whiskerLeft_comp])

/-- Free–forgetful adjunction `free M ⊣ forget M`. -/
def freeAdj (M : FixedObjCat.{u} PUnit.{u + 1}) : free M ⊣ forget M :=
  Adjunction.mkOfHomEquiv
    { homEquiv K L :=
        { toFun f := (λ_ K).inv ≫ (M.idHom PUnit.unit ▷ K) ≫ f.hom
          invFun g :=
            { hom := (M.Hom PUnit.unit PUnit.unit ◁ g) ≫ L.act
              act_hom := by
                ext d ⟨m₁, m₂, k⟩
                exact sset_app_eq L.mul_act d ((m₁, m₂), g.app d k) }
          left_inv f := by
            apply Hom.ext
            ext d ⟨m, k⟩
            have hact := sset_app_eq f.act_hom d (m, ((M.idHom ⟨⟩).app d PUnit.unit, k))
            have hrid := sset_app_eq (whiskerLeft_idHom_comp M ⟨⟩ ⟨⟩) d (m, PUnit.unit)
            exact hact.symm.trans (congrArg (f.hom.app d) (Prod.ext hrid rfl))
          right_inv g := by
            ext d k
            exact sset_app_eq L.id_act d (PUnit.unit, g.app d k) }
      homEquiv_naturality_left_symm {K₁ K₂ L} f g := Hom.ext (by ext d ⟨m, k⟩; rfl)
      homEquiv_naturality_right {K L₁ L₂} f g := by
        let fhom : M.Hom ⟨⟩ ⟨⟩ ⊗ K ⟶ L₁.obj := f.hom
        change (λ_ K).inv ≫ (M.idHom ⟨⟩ ▷ K) ≫ (fhom ≫ g.hom) =
          ((λ_ K).inv ≫ (M.idHom ⟨⟩ ▷ K) ≫ fhom) ≫ g.hom
        rw [Category.assoc, Category.assoc] }

/-- Colimit cocone in `SimplicialLeftMod M` lifted from `SSet.{u}` via `forget M`. -/
noncomputable def colimitCoconeOfForget {J : Type u} [Category.{u} J]
    (D : J ⥤ SimplicialLeftMod M) : ColimitCocone D := by
  let U := D ⋙ forget M
  let c : Cocone U := colimit.cocone U
  have hc : IsColimit c := colimit.isColimit U
  let T : SSet.{u} ⥤ SSet.{u} := tensorLeft (M.Hom PUnit.unit PUnit.unit)
  have hcT : IsColimit (T.mapCocone c) := isColimitOfPreserves T hc
  let actCocone : Cocone (U ⋙ T) :=
    { pt := c.pt
      ι :=
        { app j := (D.obj j).act ≫ c.ι.app j
          naturality j₁ j₂ u := by
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
              Functor.const_obj_map, T, U, forget, curriedTensor_obj_obj, curriedTensor_obj_map]
            rw [Category.comp_id, ← Category.assoc, ← (D.map u).act_hom, Category.assoc]
            exact congrArg ((D.obj j₁).act ≫ ·) (c.w u) } }
  let act : M.Hom PUnit.unit PUnit.unit ⊗ c.pt ⟶ c.pt := hcT.desc actCocone
  have hact_fac (j : J) : (M.Hom PUnit.unit PUnit.unit ◁ c.ι.app j) ≫ act =
      (D.obj j).act ≫ c.ι.app j := hcT.fac actCocone j
  let L : SimplicialLeftMod M :=
    { obj := c.pt
      act := act
      id_act := by
        let T0 : SSet.{u} ⥤ SSet.{u} := tensorLeft (𝟙_ SSet.{u})
        have hcT0 : IsColimit (T0.mapCocone c) := isColimitOfPreserves T0 hc
        apply hcT0.hom_ext
        intro j
        dsimp only [Functor.mapCocone_ι_app, T0, curriedTensor_obj_map]
        let ιj : (D.obj j).obj ⟶ c.pt := c.ι.app j
        have hf : (M.Hom ⟨⟩ ⟨⟩ ◁ ιj) ≫ act = (D.obj j).act ≫ ιj := hact_fac j
        change (𝟙_ SSet.{u} ◁ ιj) ≫ (M.idHom ⟨⟩ ▷ c.pt) ≫ act =
          (𝟙_ SSet.{u} ◁ ιj) ≫ (λ_ c.pt).hom
        rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, hf,
          ← Category.assoc, (D.obj j).id_act, leftUnitor_naturality]
      mul_act := by
        let Tmul : SSet.{u} ⥤ SSet.{u} :=
          tensorLeft (M.Hom PUnit.unit PUnit.unit ⊗ M.Hom PUnit.unit PUnit.unit)
        have hcTmul : IsColimit (Tmul.mapCocone c) := isColimitOfPreserves Tmul hc
        apply hcTmul.hom_ext
        intro j
        dsimp only [Functor.mapCocone_ι_app, Tmul, curriedTensor_obj_map]
        let ιj : (D.obj j).obj ⟶ c.pt := c.ι.app j
        have hf : (M.Hom ⟨⟩ ⟨⟩ ◁ ιj) ≫ act = (D.obj j).act ≫ ιj := hact_fac j
        change ((M.Hom ⟨⟩ ⟨⟩ ⊗ M.Hom ⟨⟩ ⟨⟩) ◁ ιj) ≫ (M.compHom ⟨⟩ ⟨⟩ ⟨⟩ ▷ c.pt) ≫ act =
          ((M.Hom ⟨⟩ ⟨⟩ ⊗ M.Hom ⟨⟩ ⟨⟩) ◁ ιj) ≫
            (α_ (M.Hom ⟨⟩ ⟨⟩) (M.Hom ⟨⟩ ⟨⟩) c.pt).hom ≫ (M.Hom ⟨⟩ ⟨⟩ ◁ act) ≫ act
        rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, hf,
          ← Category.assoc, (D.obj j).mul_act, associator_naturality_right_assoc,
          ← whiskerLeft_comp_assoc, hf, whiskerLeft_comp_assoc, hf,
          Category.assoc, Category.assoc] }
  let cMod : Cocone D :=
    { pt := L
      ι :=
        { app j := { hom := c.ι.app j, act_hom := (hact_fac j).symm }
          naturality j₁ j₂ u := Hom.ext ((c.w u).trans (Category.comp_id _).symm) } }
  refine ⟨cMod, ⟨fun s ↦
    { hom := hc.desc ((forget M).mapCocone s)
      act_hom := hcT.hom_ext fun j ↦ by
        dsimp only [Functor.mapCocone_ι_app, T, curriedTensor_obj_map]
        let ιj : (D.obj j).obj ⟶ c.pt := c.ι.app j
        let descS : c.pt ⟶ s.pt.obj := hc.desc ((forget M).mapCocone s)
        have hf : (M.Hom ⟨⟩ ⟨⟩ ◁ ιj) ≫ act = (D.obj j).act ≫ ιj := hact_fac j
        have hfac : ιj ≫ descS = (s.ι.app j).hom := hc.fac ((forget M).mapCocone s) j
        change (M.Hom ⟨⟩ ⟨⟩ ◁ ιj) ≫ act ≫ descS =
          (M.Hom ⟨⟩ ⟨⟩ ◁ ιj) ≫ (M.Hom ⟨⟩ ⟨⟩ ◁ descS) ≫ s.pt.act
        rw [← Category.assoc, hf, Category.assoc, hfac, ← whiskerLeft_comp_assoc, hfac]
        exact (s.ι.app j).act_hom },
    fun s j ↦ Hom.ext (hc.fac ((forget M).mapCocone s) j),
    fun s m hm ↦ Hom.ext (hc.uniq ((forget M).mapCocone s) m.hom
      fun j ↦ congrArg Hom.hom (hm j))⟩⟩

noncomputable instance instHasColimitsOfSize :
    HasColimitsOfSize.{u, u} (SimplicialLeftMod M) where
  has_colimits_of_shape _ _ := ⟨fun D ↦ ⟨⟨colimitCoconeOfForget D⟩⟩⟩

noncomputable instance instPreservesColimitsOfSizeForget :
    PreservesColimitsOfSize.{u, u} (forget M) where
  preservesColimitsOfShape :=
    { preservesColimit := fun {D} ↦
        preservesColimit_of_preserves_colimit_cocone (colimitCoconeOfForget D).isColimit
          (colimit.isColimit (D ⋙ forget M)) }

/-- Tensoring a left `M`-simplicial module on the left by a simplicial set `K`. -/
def tensorSSet (K : SSet.{u}) (L : SimplicialLeftMod M) : SimplicialLeftMod M where
  obj := K ⊗ L.obj
  act :=
    { app d := ↾fun p ↦ (p.2.1, L.act.app d (p.1, p.2.2))
      naturality d₁ d₂ φ := by
        ext ⟨m, k, x⟩
        exact Prod.ext rfl (sset_nat_eq L.act φ (m, x)) }
  id_act := by
    apply CartesianMonoidalCategory.hom_ext
    · ext d ⟨u, k, x⟩; rfl
    · ext d ⟨u, k, x⟩; exact sset_app_eq L.id_act d (u, x)
  mul_act := by
    apply CartesianMonoidalCategory.hom_ext
    · ext d ⟨⟨m₁, m₂⟩, k, x⟩; rfl
    · ext d ⟨⟨m₁, m₂⟩, k, x⟩; exact sset_app_eq L.mul_act d ((m₁, m₂), x)

/-- Functorial action of `tensorSSet` in both variables. -/
def tensorSSetMap {K₁ K₂ : SSet.{u}} {L₁ L₂ : SimplicialLeftMod M}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) : tensorSSet K₁ L₁ ⟶ tensorSSet K₂ L₂ where
  hom := f ⊗ₘ g.hom
  act_hom := by
    apply CartesianMonoidalCategory.hom_ext
    · ext d ⟨m, k, x⟩; rfl
    · ext d ⟨m, k, x⟩; exact sset_app_eq g.act_hom d (m, x)

@[simp] lemma tensorSSetMap_id (K : SSet.{u}) (L : SimplicialLeftMod M) :
    tensorSSetMap (𝟙 K) (𝟙 L) = 𝟙 (tensorSSet K L) :=
  Hom.ext (by
    change (𝟙 K ⊗ₘ 𝟙 L.obj) = 𝟙 (K ⊗ L.obj)
    simp)

@[simp] lemma tensorSSetMap_comp {K₁ K₂ K₃ : SSet.{u}} {L₁ L₂ L₃ : SimplicialLeftMod M}
    (f₁ : K₁ ⟶ K₂) (f₂ : K₂ ⟶ K₃) (g₁ : L₁ ⟶ L₂) (g₂ : L₂ ⟶ L₃) :
    tensorSSetMap (f₁ ≫ f₂) (g₁ ≫ g₂) = tensorSSetMap f₁ g₁ ≫ tensorSSetMap f₂ g₂ :=
  Hom.ext (by
    change ((f₁ ≫ f₂) ⊗ₘ (g₁.hom ≫ g₂.hom)) = (f₁ ⊗ₘ g₁.hom) ≫ (f₂ ⊗ₘ g₂.hom)
    rw [tensorHom_comp_tensorHom])

/-- Cotensoring a left `M`-simplicial module by a simplicial set `K`, with underlying simplicial
set `(ihom K).obj L.obj`. -/
noncomputable def cotensorSSet (K : SSet.{u}) (L : SimplicialLeftMod M) :
    SimplicialLeftMod M where
  obj := (ihom K).obj L.obj
  act := MonoidalClosed.curry
    ((α_ K (M.Hom ⟨⟩ ⟨⟩) ((ihom K).obj L.obj)).inv ≫
      ((β_ K (M.Hom ⟨⟩ ⟨⟩)).hom ▷ ((ihom K).obj L.obj)) ≫
      (α_ (M.Hom ⟨⟩ ⟨⟩) K ((ihom K).obj L.obj)).hom ≫
      (M.Hom ⟨⟩ ⟨⟩ ◁ (ihom.ev K).app L.obj) ≫ L.act)
  id_act := by
    apply eq_of_uncurry_eq (K := K)
    let actMap : K ⊗ (M.Hom ⟨⟩ ⟨⟩ ⊗ (ihom K).obj L.obj) ⟶ L.obj :=
      (α_ K (M.Hom ⟨⟩ ⟨⟩) ((ihom K).obj L.obj)).inv ≫
        ((β_ K (M.Hom ⟨⟩ ⟨⟩)).hom ▷ ((ihom K).obj L.obj)) ≫
        (α_ (M.Hom ⟨⟩ ⟨⟩) K ((ihom K).obj L.obj)).hom ≫
        (M.Hom ⟨⟩ ⟨⟩ ◁ (ihom.ev K).app L.obj) ≫ L.act
    change MonoidalClosed.uncurry ((M.idHom ⟨⟩ ▷ (ihom K).obj L.obj) ≫
        MonoidalClosed.curry actMap) =
      MonoidalClosed.uncurry (λ_ ((ihom K).obj L.obj)).hom
    rw [MonoidalClosed.uncurry_eq, whiskerLeft_comp, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    ext d ⟨k, u, φ⟩
    exact sset_app_eq L.id_act d (u, ((ihom.ev K).app L.obj).app d (k, φ))
  mul_act := by
    apply eq_of_uncurry_eq (K := K)
    let actMap : K ⊗ (M.Hom ⟨⟩ ⟨⟩ ⊗ (ihom K).obj L.obj) ⟶ L.obj :=
      (α_ K (M.Hom ⟨⟩ ⟨⟩) ((ihom K).obj L.obj)).inv ≫
        ((β_ K (M.Hom ⟨⟩ ⟨⟩)).hom ▷ ((ihom K).obj L.obj)) ≫
        (α_ (M.Hom ⟨⟩ ⟨⟩) K ((ihom K).obj L.obj)).hom ≫
        (M.Hom ⟨⟩ ⟨⟩ ◁ (ihom.ev K).app L.obj) ≫ L.act
    change MonoidalClosed.uncurry ((M.compHom ⟨⟩ ⟨⟩ ⟨⟩ ▷ (ihom K).obj L.obj) ≫
        MonoidalClosed.curry actMap) =
      MonoidalClosed.uncurry ((α_ _ _ _).hom ≫ (M.Hom ⟨⟩ ⟨⟩ ◁ MonoidalClosed.curry actMap) ≫
        MonoidalClosed.curry actMap)
    have h1 : ∀ (Y : SSet.{u}) (g : Y ⟶ M.Hom ⟨⟩ ⟨⟩ ⊗ (ihom K).obj L.obj),
        MonoidalClosed.uncurry (g ≫ MonoidalClosed.curry actMap) = (K ◁ g) ≫ actMap := by
      intro Y g
      rw [MonoidalClosed.uncurry_eq, whiskerLeft_comp, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    rw [h1, ← Category.assoc (α_ _ _ _).hom, h1]
    ext d ⟨k, ⟨m₁, m₂⟩, φ⟩
    have hev : ((ihom.ev K).app L.obj).app d
        (k, (MonoidalClosed.curry actMap).app d (m₂, φ)) =
        L.act.app d (m₂, ((ihom.ev K).app L.obj).app d (k, φ)) :=
      sset_app_eq (MonoidalClosed.uncurry_curry actMap) d (k, (m₂, φ))
    have hmul := sset_app_eq L.mul_act d ((m₁, m₂), ((ihom.ev K).app L.obj).app d (k, φ))
    change L.act.app d ((M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app d (m₁, m₂),
        ((ihom.ev K).app L.obj).app d (k, φ)) =
      L.act.app d (m₁, ((ihom.ev K).app L.obj).app d
        (k, (MonoidalClosed.curry actMap).app d (m₂, φ)))
    rw [hev]
    exact hmul

/-- Cotensoring is functorial contravariantly in `K` and covariantly in `L`. -/
noncomputable def cotensorSSetMap {K₁ K₂ : SSet.{u}} {L₁ L₂ : SimplicialLeftMod M}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) : cotensorSSet K₂ L₁ ⟶ cotensorSSet K₁ L₂ where
  hom := (MonoidalClosed.pre f).app L₁.obj ≫ (ihom K₁).map g.hom
  act_hom := by
    apply eq_of_uncurry_eq (K := K₁)
    let act1 := (α_ K₂ (M.Hom ⟨⟩ ⟨⟩) ((ihom K₂).obj L₁.obj)).inv ≫
      ((β_ K₂ (M.Hom ⟨⟩ ⟨⟩)).hom ▷ ((ihom K₂).obj L₁.obj)) ≫
      (α_ (M.Hom ⟨⟩ ⟨⟩) K₂ ((ihom K₂).obj L₁.obj)).hom ≫
      (M.Hom ⟨⟩ ⟨⟩ ◁ (ihom.ev K₂).app L₁.obj) ≫ L₁.act
    let act2 := (α_ K₁ (M.Hom ⟨⟩ ⟨⟩) ((ihom K₁).obj L₂.obj)).inv ≫
      ((β_ K₁ (M.Hom ⟨⟩ ⟨⟩)).hom ▷ ((ihom K₁).obj L₂.obj)) ≫
      (α_ (M.Hom ⟨⟩ ⟨⟩) K₁ ((ihom K₁).obj L₂.obj)).hom ≫
      (M.Hom ⟨⟩ ⟨⟩ ◁ (ihom.ev K₁).app L₂.obj) ≫ L₂.act
    have hpre : (K₁ ◁ (MonoidalClosed.pre f).app L₁.obj) ≫ (ihom.ev K₁).app L₁.obj =
        (f ▷ (ihom K₂).obj L₁.obj) ≫ (ihom.ev K₂).app L₁.obj := by
      simp [MonoidalClosed.pre]
    have hmap : (K₁ ◁ (ihom K₁).map g.hom) ≫ (ihom.ev K₁).app L₂.obj =
        (ihom.ev K₁).app L₁.obj ≫ g.hom := by
      simp
    have hL : MonoidalClosed.uncurry (MonoidalClosed.curry act1 ≫
        (MonoidalClosed.pre f).app L₁.obj ≫ (ihom K₁).map g.hom) =
        (f ▷ (M.Hom ⟨⟩ ⟨⟩ ⊗ (ihom K₂).obj L₁.obj)) ≫ act1 ≫ g.hom := by
      rw [MonoidalClosed.uncurry_eq, whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
        Category.assoc, hmap, ← Category.assoc (K₁ ◁ (MonoidalClosed.pre f).app L₁.obj), hpre,
        Category.assoc, ← Category.assoc (K₁ ◁ MonoidalClosed.curry act1),
        MonoidalCategory.whisker_exchange,
        Category.assoc, ← Category.assoc _ ((ihom.ev K₂).app L₁.obj),
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, Category.assoc]
    have hR : MonoidalClosed.uncurry
        ((M.Hom ⟨⟩ ⟨⟩ ◁ ((MonoidalClosed.pre f).app L₁.obj ≫ (ihom K₁).map g.hom)) ≫
          MonoidalClosed.curry act2) =
        (K₁ ◁ (M.Hom ⟨⟩ ⟨⟩ ◁ ((MonoidalClosed.pre f).app L₁.obj ≫ (ihom K₁).map g.hom))) ≫
          act2 := by
      rw [MonoidalClosed.uncurry_eq, whiskerLeft_comp, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    change MonoidalClosed.uncurry (MonoidalClosed.curry act1 ≫
        (MonoidalClosed.pre f).app L₁.obj ≫ (ihom K₁).map g.hom) =
      MonoidalClosed.uncurry
        ((M.Hom ⟨⟩ ⟨⟩ ◁ ((MonoidalClosed.pre f).app L₁.obj ≫ (ihom K₁).map g.hom)) ≫
          MonoidalClosed.curry act2)
    rw [hL, hR]
    ext d ⟨k₁, m, φ⟩
    have h1 := sset_app_eq hpre d (k₁, φ)
    have h2 := sset_app_eq hmap d (k₁, ((MonoidalClosed.pre f).app L₁.obj).app d φ)
    have h3 := sset_app_eq g.act_hom d (m, ((ihom.ev K₂).app L₁.obj).app d (f.app d k₁, φ))
    exact h3.trans (congrArg (fun z ↦ L₂.act.app d (m, z))
      ((congrArg (g.hom.app d) h1.symm).trans h2.symm))

@[simp] lemma cotensorSSetMap_id (K : SSet.{u}) (L : SimplicialLeftMod M) :
    cotensorSSetMap (𝟙 K) (𝟙 L) = 𝟙 (cotensorSSet K L) := by
  apply Hom.ext
  change (MonoidalClosed.pre (𝟙 K)).app L.obj ≫ (ihom K).map (𝟙 L.obj) = 𝟙 _
  simp

/-- Adjunction equivalence `(tensorSSet K A ⟶ E) ≃ (A ⟶ cotensorSSet K E)`. -/
noncomputable def tensorCotensorEquiv (K : SSet.{u}) (A E : SimplicialLeftMod M) :
    (tensorSSet K A ⟶ E) ≃ (A ⟶ cotensorSSet K E) where
  toFun f :=
    { hom := MonoidalClosed.curry (f.hom : K ⊗ A.obj ⟶ E.obj)
      act_hom := by
        let fhom : K ⊗ A.obj ⟶ E.obj := f.hom
        let actE : M.Hom ⟨⟩ ⟨⟩ ⊗ (ihom K).obj E.obj ⟶ (ihom K).obj E.obj :=
          (cotensorSSet K E).act
        apply eq_of_uncurry_eq (K := K)
        change MonoidalClosed.uncurry (A.act ≫ MonoidalClosed.curry fhom) =
          MonoidalClosed.uncurry ((M.Hom ⟨⟩ ⟨⟩ ◁ MonoidalClosed.curry fhom) ≫ actE)
        rw [MonoidalClosed.uncurry_eq, whiskerLeft_comp, Category.assoc,
          ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
        rw [MonoidalClosed.uncurry_eq, whiskerLeft_comp, Category.assoc,
          ← MonoidalClosed.uncurry_eq]
        rw [show MonoidalClosed.uncurry actE = _ from MonoidalClosed.uncurry_curry _]
        ext d ⟨k, m, a⟩
        have hf := sset_app_eq f.act_hom d (m, (k, a))
        have hu := sset_app_eq (MonoidalClosed.uncurry_curry fhom) d (k, a)
        exact hf.trans (congrArg (fun z ↦ E.act.app d (m, z)) hu.symm) }
  invFun g :=
    { hom := MonoidalClosed.uncurry g.hom
      act_hom := by
        ext d ⟨m, k, a⟩
        have hg := congrArg (fun ψ : M.Hom ⟨⟩ ⟨⟩ ⊗ A.obj ⟶ (ihom K).obj E.obj ↦
          ((ihom.ev K).app E.obj).app d (k, ψ.app d (m, a))) g.act_hom
        have hact := sset_app_eq
          (MonoidalClosed.uncurry_curry
            ((α_ K (M.Hom ⟨⟩ ⟨⟩) ((ihom K).obj E.obj)).inv ≫
              ((β_ K (M.Hom ⟨⟩ ⟨⟩)).hom ▷ ((ihom K).obj E.obj)) ≫
              (α_ (M.Hom ⟨⟩ ⟨⟩) K ((ihom K).obj E.obj)).hom ≫
              (M.Hom ⟨⟩ ⟨⟩ ◁ (ihom.ev K).app E.obj) ≫ E.act)) d
          (k, (m, g.hom.app d a))
        exact hg.trans hact }
  left_inv f := Hom.ext (MonoidalClosed.uncurry_curry f.hom)
  right_inv g := Hom.ext (MonoidalClosed.curry_uncurry g.hom)

lemma tensorCotensorEquiv_naturality {K₁ K₂ : SSet.{u}} {A₁ A₂ E₁ E₂ : SimplicialLeftMod M}
    (u : K₁ ⟶ K₂) (v : A₁ ⟶ A₂) (w : E₁ ⟶ E₂) (f : tensorSSet K₂ A₂ ⟶ E₁) :
    tensorCotensorEquiv K₁ A₁ E₂ (tensorSSetMap u v ≫ f ≫ w) =
      v ≫ tensorCotensorEquiv K₂ A₂ E₁ f ≫ cotensorSSetMap u w := by
  apply Hom.ext
  apply eq_of_uncurry_eq (K := K₁)
  have hpre : (K₁ ◁ (MonoidalClosed.pre u).app E₁.obj) ≫ (ihom.ev K₁).app E₁.obj =
      (u ▷ (ihom K₂).obj E₁.obj) ≫ (ihom.ev K₂).app E₁.obj := by
    simp [MonoidalClosed.pre]
  have hmap : (K₁ ◁ (ihom K₁).map w.hom) ≫ (ihom.ev K₁).app E₂.obj =
      (ihom.ev K₁).app E₁.obj ≫ w.hom := by
    simp
  let fhom : K₂ ⊗ A₂.obj ⟶ E₁.obj := f.hom
  change MonoidalClosed.uncurry (MonoidalClosed.curry ((u ⊗ₘ v.hom) ≫ fhom ≫ w.hom)) =
    MonoidalClosed.uncurry
      (v.hom ≫ MonoidalClosed.curry fhom ≫ (MonoidalClosed.pre u).app E₁.obj ≫
        (ihom K₁).map w.hom)
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq,
    whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp,
    Category.assoc, Category.assoc, Category.assoc, hmap,
    ← Category.assoc _ ((ihom.ev K₁).app E₁.obj), hpre,
    Category.assoc, ← Category.assoc (K₁ ◁ MonoidalClosed.curry fhom),
    MonoidalCategory.whisker_exchange,
    Category.assoc, ← Category.assoc _ ((ihom.ev K₂).app E₁.obj),
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
    ← Category.assoc, ← Category.assoc, MonoidalCategory.whisker_exchange,
    Category.assoc, Category.assoc]
  rfl

/-- Enriched hom simplicial set `modHom L₁ L₂` of equivariant maps `Δ[d] ⊗ L₁ ⟶ L₂`. -/
def modHom (L₁ L₂ : SimplicialLeftMod M) : SSet.{u} where
  obj d := tensorSSet Δ[d.unop.len] L₁ ⟶ L₂
  map {d₁ d₂} φ := ↾fun α ↦ tensorSSetMap (SSet.stdSimplex.map φ.unop) (𝟙 L₁) ≫ α
  map_id d := by
    ext α; apply Hom.ext; ext n ⟨θ, x⟩
    change α.hom.app n ((SSet.stdSimplex.map (𝟙 d.unop)).app n θ, x) = α.hom.app n (θ, x)
    rw [Functor.map_id]; rfl
  map_comp φ₁ φ₂ := by
    ext α; apply Hom.ext; ext n ⟨θ, x⟩
    change α.hom.app n ((SSet.stdSimplex.map (φ₂.unop ≫ φ₁.unop)).app n θ, x) = _
    rw [Functor.map_comp]; rfl

/-- Tautological simplex `id_d ∈ Δ[d] _d`. -/
abbrev stdId (d : SimplexCategoryᵒᵖ) : (Δ[d.unop.len] : SSet.{u}).obj d :=
  SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)

/-- Adjunction equivalence `(K ⟶ modHom L₁ L₂) ≃ (tensorSSet K L₁ ⟶ L₂)`. -/
def modHomEquiv (K : SSet.{u}) (L₁ L₂ : SimplicialLeftMod M) :
    (K ⟶ modHom L₁ L₂) ≃ (tensorSSet K L₁ ⟶ L₂) where
  toFun g :=
    { hom :=
        { app d := ↾fun ⟨k, x⟩ ↦ (g.app d k).hom.app d (stdId d, x)
          naturality d₁ d₂ φ := by
            ext ⟨k, x⟩
            have hnat := sset_nat_eq g φ k
            have hα := sset_nat_eq (g.app d₁ k).hom φ (stdId d₁, x)
            have hmap : (SSet.stdSimplex.map φ.unop).app d₂ (stdId d₂) =
                (Δ[d₁.unop.len] : SSet.{u}).map φ (stdId d₁) :=
              congrArg SSet.stdSimplex.objEquiv.symm
                ((Category.id_comp φ.unop).trans (Category.comp_id φ.unop).symm)
            have hnat' := congrArg (fun β : tensorSSet Δ[d₂.unop.len] L₁ ⟶ L₂ ↦
              β.hom.app d₂ (stdId d₂, L₁.obj.map φ x)) hnat
            dsimp only [tensorSSet, sset_tensor_map_apply] at hα
            exact hnat'.trans ((congrArg ((g.app d₁ k).hom.app d₂) (Prod.ext hmap rfl)).trans hα) }
      act_hom := by
        ext d ⟨m, k, x⟩
        exact sset_app_eq (g.app d k).act_hom d (m, (stdId d, x)) }
  invFun α :=
    { app d := ↾fun k ↦ tensorSSetMap (SSet.yonedaEquiv.symm k) (𝟙 L₁) ≫ α
      naturality d₁ d₂ φ := by
        ext k; apply Hom.ext; ext n ⟨θ, x⟩
        dsimp only [types_comp_apply, TypeCat.Fun.toFun_apply, TypeCat.hom_ofHom,
          modHom, tensorSSetMap, comp_hom, NatTrans.comp_app, tensorHom,
          SSet.yonedaEquiv_symm_app]
        have hcomp : K.map (SSet.stdSimplex.objEquiv θ).op (K.map φ k) =
            K.map (SSet.stdSimplex.objEquiv θ ≫ φ.unop).op k := by
          rw [op_comp, K.map_comp]; rfl
        exact congrArg (fun y ↦ α.hom.app n (y, x)) hcomp }
  left_inv g := by
    ext d k; apply Hom.ext; ext n ⟨θ, x⟩
    have hnat := sset_nat_eq g (SSet.stdSimplex.objEquiv θ).op k
    have hnat' := congrArg (fun β : tensorSSet Δ[n.unop.len] L₁ ⟶ L₂ ↦
      β.hom.app n (stdId n, x)) hnat
    have hθ : (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv θ)).app n (stdId n) = θ := by
      apply SSet.stdSimplex.objEquiv.injective
      exact Category.id_comp (SSet.stdSimplex.objEquiv θ)
    exact hnat'.trans (congrArg ((g.app d k).hom.app n) (Prod.ext hθ rfl))
  right_inv α := by
    apply Hom.ext; ext d ⟨k, x⟩
    change α.hom.app d (K.map (𝟙 d) k, x) = α.hom.app d (k, x)
    rw [K.map_id]; rfl

/-- Postcomposition on `modHom`. -/
def modHomPostcomp (L : SimplicialLeftMod M) {E₁ E₂ : SimplicialLeftMod M}
    (q : E₁ ⟶ E₂) : modHom L E₁ ⟶ modHom L E₂ where
  app _ := ↾fun α ↦ α ≫ q
  naturality _ _ _ := by
    ext α
    change (tensorSSetMap _ (𝟙 L) ≫ α) ≫ q = tensorSSetMap _ (𝟙 L) ≫ α ≫ q
    exact Category.assoc _ _ _

/-- Precomposition on `modHom`. -/
def modHomPrecomp {L₁ L₂ : SimplicialLeftMod M} (f : L₁ ⟶ L₂)
    (E : SimplicialLeftMod M) : modHom L₂ E ⟶ modHom L₁ E where
  app d := ↾fun α ↦ tensorSSetMap (𝟙 Δ[d.unop.len]) f ≫ α
  naturality _ _ _ := by
    ext α; apply Hom.ext; ext n ⟨θ, x⟩; rfl

@[simp] lemma modHomPostcomp_id (L E : SimplicialLeftMod M) :
    modHomPostcomp L (𝟙 E) = 𝟙 (modHom L E) :=
  sset_ext fun d α ↦ Category.comp_id (α : tensorSSet Δ[d.unop.len] L ⟶ E)

@[simp] lemma modHomPrecomp_id (L E : SimplicialLeftMod M) :
    modHomPrecomp (𝟙 L) E = 𝟙 (modHom L E) :=
  sset_ext fun d α ↦ by
    let α' : tensorSSet Δ[d.unop.len] L ⟶ E := α
    exact (congrArg (· ≫ α') (tensorSSetMap_id Δ[d.unop.len] L)).trans (Category.id_comp α')

lemma modHomEquiv_naturality {K₁ K₂ : SSet.{u}} {L₁ L₂ E₁ E₂ : SimplicialLeftMod M}
    (u : K₁ ⟶ K₂) (f : L₁ ⟶ L₂) (q : E₁ ⟶ E₂) (g : K₂ ⟶ modHom L₂ E₁) :
    modHomEquiv K₁ L₁ E₂ (u ≫ g ≫ modHomPrecomp f E₁ ≫ modHomPostcomp L₁ q) =
      tensorSSetMap u f ≫ modHomEquiv K₂ L₂ E₁ g ≫ q := by
  apply Hom.ext; ext d ⟨k, x⟩; rfl

/-- Composition morphism `modHom L₁ L₂ ⊗ modHom L₂ L₃ ⟶ modHom L₁ L₃`. -/
def modComp (L₁ L₂ L₃ : SimplicialLeftMod M) :
    modHom L₁ L₂ ⊗ modHom L₂ L₃ ⟶ modHom L₁ L₃ where
  app d := ↾fun p ↦
    { hom :=
        { app n := ↾fun q ↦ p.2.hom.app n (q.1, p.1.hom.app n q)
          naturality n₁ n₂ φ := type_ext fun ⟨θ, x⟩ ↦ by
            let f₁ : Δ[d.unop.len] ⊗ L₁.obj ⟶ L₂.obj := p.1.hom
            let f₂ : Δ[d.unop.len] ⊗ L₂.obj ⟶ L₃.obj := p.2.hom
            have hα := sset_nat_eq f₁ φ (θ, x)
            have hβ := sset_nat_eq f₂ φ (θ, f₁.app n₁ (θ, x))
            have htm1 := sset_tensor_map_apply (X := Δ[d.unop.len]) (Y := L₁.obj) φ θ x
            have htm2 := sset_tensor_map_apply (X := Δ[d.unop.len]) (Y := L₂.obj)
              φ θ (f₁.app n₁ (θ, x))
            change f₂.app n₂ (((Δ[d.unop.len] ⊗ L₁.obj).map φ (θ, x)).1,
                f₁.app n₂ ((Δ[d.unop.len] ⊗ L₁.obj).map φ (θ, x))) =
              L₃.obj.map φ (f₂.app n₁ (θ, f₁.app n₁ (θ, x)))
            rw [htm1] at hα ⊢
            rw [htm2] at hβ
            dsimp only
            exact (congrArg (fun z ↦ f₂.app n₂ ((Δ[d.unop.len] : SSet.{u}).map φ θ, z)) hα).trans
              hβ }
      act_hom := sset_ext fun n q ↦ by
        rcases q with ⟨m, θ, x⟩
        change p.2.hom.app n (θ, p.1.hom.app n (θ, L₁.act.app n (m, x))) =
          L₃.act.app n (m, p.2.hom.app n (θ, p.1.hom.app n (θ, x)))
        have hα := hom_act_apply p.1 n m (θ, x)
        have hβ := hom_act_apply p.2 n m (θ, p.1.hom.app n (θ, x))
        exact (congrArg (fun z ↦ p.2.hom.app n (θ, z)) hα).trans hβ }
  naturality d₁ d₂ φ := type_ext fun p ↦ by
    simp only [types_comp_apply]
    rcases p with ⟨α, β⟩
    rw [sset_tensor_map_apply]
    apply Hom.ext; refine sset_ext fun n ⟨θ, x⟩ ↦ ?_
    change β.hom.app n ((SSet.stdSimplex.map φ.unop).app n θ,
        α.hom.app n ((SSet.stdSimplex.map φ.unop).app n θ, x)) =
      β.hom.app n (((SSet.stdSimplex.map φ.unop ⊗ₘ 𝟙 L₁.obj).app n (θ, x)).1,
        α.hom.app n ((SSet.stdSimplex.map φ.unop ⊗ₘ 𝟙 L₁.obj).app n (θ, x)))
    rw [sset_tensorHom_app]; rfl

/-- Identity element `𝟙_ SSet ⟶ modHom L L`. -/
def modId (L : SimplicialLeftMod M) : 𝟙_ SSet.{u} ⟶ modHom L L where
  app d := ↾fun _ ↦
    { hom := snd Δ[d.unop.len] L.obj
      act_hom := by ext n ⟨m, θ, x⟩; rfl }
  naturality _ _ _ := by ext _; apply Hom.ext; ext n ⟨θ, x⟩; rfl

/-- The two-object enriched endomorphism category `endCat L₀ L₁` of a pair of left `M`-modules. -/
def endCat (L₀ L₁ : SimplicialLeftMod M) : FixedObjCat.{u} TwoObj.{u} where
  str :=
    { Hom a b := modHom (twoObjChoose L₀ L₁ a) (twoObjChoose L₀ L₁ b)
      id a := modId (twoObjChoose L₀ L₁ a)
      comp a b c := modComp (twoObjChoose L₀ L₁ a) (twoObjChoose L₀ L₁ b) (twoObjChoose L₀ L₁ c)
      id_comp a b := sset_ext fun d α ↦ by
        simp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply]
        rw [sset_leftUnitor_inv_app, sset_whiskerRight_app]
        apply Hom.ext; refine sset_ext fun n ⟨θ, x⟩ ↦ ?_
        dsimp only [modComp, modId, TypeCat.ofHom_apply]
        rfl
      comp_id a b := sset_ext fun d α ↦ by
        simp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply]
        rw [sset_rightUnitor_inv_app, sset_whiskerLeft_app]
        apply Hom.ext; refine sset_ext fun n ⟨θ, x⟩ ↦ ?_
        dsimp only [modComp, modId, TypeCat.ofHom_apply]
        rfl
      assoc a b c e := sset_ext fun d p ↦ by
        simp only [NatTrans.comp_app, types_comp_apply]
        rcases p with ⟨α, β, γ⟩
        let A := modHom (twoObjChoose L₀ L₁ a) (twoObjChoose L₀ L₁ b)
        let B := modHom (twoObjChoose L₀ L₁ b) (twoObjChoose L₀ L₁ c)
        let C := modHom (twoObjChoose L₀ L₁ c) (twoObjChoose L₀ L₁ e)
        let ab : (A ⊗ B).obj d := (α, β)
        let bc : (B ⊗ C).obj d := (β, γ)
        have h1 : (α_ A B C).inv.app d (α, bc) = (ab, γ) :=
          sset_associator_inv_app A B C d α β γ
        have h2 : (modComp (twoObjChoose L₀ L₁ a) (twoObjChoose L₀ L₁ b)
            (twoObjChoose L₀ L₁ c) ▷ C).app d (ab, γ) =
            ((modComp _ _ _).app d ab, γ) :=
          sset_whiskerRight_app (modComp _ _ _) d ab γ
        have h3 : (A ◁ modComp (twoObjChoose L₀ L₁ b) (twoObjChoose L₀ L₁ c)
            (twoObjChoose L₀ L₁ e)).app d (α, bc) =
            (α, (modComp _ _ _).app d bc) :=
          sset_whiskerLeft_app (modComp _ _ _) d α bc
        have hL : (modComp (twoObjChoose L₀ L₁ a) (twoObjChoose L₀ L₁ c)
              (twoObjChoose L₀ L₁ e)).app d
            ((modComp _ _ _ ▷ C).app d ((α_ A B C).inv.app d (α, bc))) =
            (modComp _ _ _).app d ((modComp _ _ _).app d ab, γ) :=
          congrArg ((modComp _ _ _).app d) ((congrArg ((modComp _ _ _ ▷ C).app d) h1).trans h2)
        have hR : (modComp (twoObjChoose L₀ L₁ a) (twoObjChoose L₀ L₁ b)
              (twoObjChoose L₀ L₁ e)).app d
            ((A ◁ modComp _ _ _).app d (α, bc)) =
            (modComp _ _ _).app d (α, (modComp _ _ _).app d bc) :=
          congrArg ((modComp _ _ _).app d) h3
        have hmid : (modComp (twoObjChoose L₀ L₁ a) (twoObjChoose L₀ L₁ c)
              (twoObjChoose L₀ L₁ e)).app d
            ((modComp (twoObjChoose L₀ L₁ a) (twoObjChoose L₀ L₁ b)
              (twoObjChoose L₀ L₁ c)).app d ab, γ) =
            (modComp (twoObjChoose L₀ L₁ a) (twoObjChoose L₀ L₁ b)
              (twoObjChoose L₀ L₁ e)).app d
            (α, (modComp (twoObjChoose L₀ L₁ b) (twoObjChoose L₀ L₁ c)
              (twoObjChoose L₀ L₁ e)).app d bc) :=
          Hom.ext <| sset_ext fun _ ⟨_, _⟩ ↦ by
            dsimp only [modComp, TypeCat.ofHom_apply]
            rfl
        exact hL.trans (hmid.trans hR.symm) }

/-- The free rank-1 left `M`-module `M` acting on itself by composition. -/
def freeUnit (M : FixedObjCat.{u} PUnit.{u + 1}) : SimplicialLeftMod M where
  obj := M.Hom PUnit.unit PUnit.unit
  act := M.compHom PUnit.unit PUnit.unit PUnit.unit
  id_act := idHom_whiskerRight_comp M PUnit.unit PUnit.unit
  mul_act := compHom_whiskerRight_comp M PUnit.unit PUnit.unit PUnit.unit PUnit.unit

/-- `freeUnit M` is isomorphic to `(free M).obj (𝟙_ SSet.{u})`. -/
def freeUnitIsoFree (M : FixedObjCat.{u} PUnit.{u + 1}) :
    freeUnit M ≅ (free M).obj (𝟙_ SSet.{u}) where
  hom :=
    { hom := (ρ_ (M.Hom PUnit.unit PUnit.unit)).inv
      act_hom := by
        apply CartesianMonoidalCategory.hom_ext
        · ext d ⟨m₁, m₂⟩; rfl
        · ext d ⟨m₁, m₂⟩; rfl }
  inv :=
    { hom := (ρ_ (M.Hom PUnit.unit PUnit.unit)).hom
      act_hom := by ext d ⟨m₁, m₂, _⟩; rfl }
  hom_inv_id := Hom.ext (by ext d m; rfl)
  inv_hom_id := Hom.ext (by
    apply CartesianMonoidalCategory.hom_ext
    · ext d ⟨m, _⟩; rfl
    · exact toUnit_unique _ _)

/-- Yoneda isomorphism `modHom (freeUnit M) L ≅ L.obj`. -/
def modHomFreeUnitIso (L : SimplicialLeftMod M) : modHom (freeUnit M) L ≅ L.obj where
  hom :=
    { app d := ↾fun α ↦ α.hom.app d (stdId d, (M.idHom ⟨⟩).app d PUnit.unit)
      naturality d₁ d₂ φ := type_ext fun α ↦ by
        let fα : Δ[d₁.unop.len] ⊗ M.Hom PUnit.unit PUnit.unit ⟶ L.obj := α.hom
        have hid := sset_nat_eq (M.idHom PUnit.unit) φ PUnit.unit
        have hα := sset_nat_eq fα φ (stdId d₁, (M.idHom ⟨⟩).app d₁ PUnit.unit)
        have htm := sset_tensor_map_apply (X := Δ[d₁.unop.len]) (Y := M.Hom PUnit.unit PUnit.unit)
          φ (stdId d₁) ((M.idHom ⟨⟩).app d₁ PUnit.unit)
        have hmap : (SSet.stdSimplex.map φ.unop).app d₂ (stdId d₂) =
            (Δ[d₁.unop.len] : SSet.{u}).map φ (stdId d₁) :=
          congrArg SSet.stdSimplex.objEquiv.symm
            ((Category.id_comp φ.unop).trans (Category.comp_id φ.unop).symm)
        rw [htm] at hα
        change fα.app d₂ ((SSet.stdSimplex.map φ.unop ⊗ₘ 𝟙 (M.Hom ⟨⟩ ⟨⟩)).app d₂
            (stdId d₂, (M.idHom ⟨⟩).app d₂ PUnit.unit)) =
          L.obj.map φ (fα.app d₁ (stdId d₁, (M.idHom ⟨⟩).app d₁ PUnit.unit))
        rw [sset_tensorHom_app, NatTrans.id_app, types_id_apply]
        exact (congrArg (fα.app d₂) (Prod.ext hmap hid)).trans hα }
  inv :=
    { app d := ↾fun x ↦
        { hom :=
            { app n := ↾fun ⟨θ, m⟩ ↦ L.act.app n (m, L.obj.map (SSet.stdSimplex.objEquiv θ).op x)
              naturality n₁ n₂ φ := type_ext fun ⟨θ, m⟩ ↦ by
                have hact := sset_nat_eq L.act φ (m, L.obj.map (SSet.stdSimplex.objEquiv θ).op x)
                have htm1 := sset_tensor_map_apply (X := M.Hom PUnit.unit PUnit.unit) (Y := L.obj)
                  φ m (L.obj.map (SSet.stdSimplex.objEquiv θ).op x)
                have htm2 := sset_tensor_map_apply (X := Δ[d.unop.len])
                  (Y := M.Hom PUnit.unit PUnit.unit) φ θ m
                have hmap : L.obj.map (SSet.stdSimplex.objEquiv
                      ((Δ[d.unop.len] : SSet.{u}).map φ θ)).op x =
                    L.obj.map φ (L.obj.map (SSet.stdSimplex.objEquiv θ).op x) := by
                  change L.obj.map (φ.unop ≫ SSet.stdSimplex.objEquiv θ).op x = _
                  rw [op_comp, L.obj.map_comp]; rfl
                rw [htm1] at hact
                change L.act.app n₂ (((Δ[d.unop.len] ⊗ M.Hom ⟨⟩ ⟨⟩).map φ (θ, m)).2,
                    L.obj.map (SSet.stdSimplex.objEquiv
                      (((Δ[d.unop.len] ⊗ M.Hom ⟨⟩ ⟨⟩).map φ (θ, m)).1)).op x) =
                  L.obj.map φ (L.act.app n₁ (m, L.obj.map (SSet.stdSimplex.objEquiv θ).op x))
                rw [htm2]
                dsimp only
                exact (congrArg (fun z ↦ L.act.app n₂ ((M.Hom ⟨⟩ ⟨⟩).map φ m, z)) hmap).trans
                  hact }
          act_hom := sset_ext fun n q ↦ by
            rcases q with ⟨m₁, θ, m₂⟩
            change L.act.app n ((M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app n (m₁, m₂),
                L.obj.map (SSet.stdSimplex.objEquiv θ).op x) =
              L.act.app n (m₁, L.act.app n (m₂, L.obj.map (SSet.stdSimplex.objEquiv θ).op x))
            exact act_comp_apply L n m₁ m₂
              (L.obj.map (SSet.stdSimplex.objEquiv θ).op x) }
      naturality d₁ d₂ φ := type_ext fun x ↦ Hom.ext <| sset_ext fun n ⟨θ, m⟩ ↦ by
        let m' : (M.Hom PUnit.unit PUnit.unit).obj n := m
        have hmap : L.obj.map (SSet.stdSimplex.objEquiv θ ≫ φ.unop).op x =
            L.obj.map (SSet.stdSimplex.objEquiv θ).op (L.obj.map φ x) := by
          rw [op_comp, L.obj.map_comp]; rfl
        change L.act.app n (m', L.obj.map (SSet.stdSimplex.objEquiv θ).op (L.obj.map φ x)) =
          L.act.app n (m', L.obj.map (SSet.stdSimplex.objEquiv θ ≫ φ.unop).op x)
        exact congrArg (fun z ↦ L.act.app n (m', z)) hmap.symm }
  hom_inv_id := sset_ext fun d α ↦ by
    simp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply]
    refine Hom.ext <| sset_ext fun n ⟨θ, m⟩ ↦ ?_
    let θ' := (SSet.stdSimplex.objEquiv θ).op
    have hact := hom_act_apply α n m (θ, (M.idHom ⟨⟩).app n PUnit.unit)
    let fα : Δ[d.unop.len] ⊗ M.Hom PUnit.unit PUnit.unit ⟶ L.obj := α.hom
    have hα := sset_nat_eq fα θ' (stdId d, (M.idHom ⟨⟩).app d PUnit.unit)
    have htm := sset_tensor_map_apply (X := Δ[d.unop.len]) (Y := M.Hom PUnit.unit PUnit.unit)
      θ' (stdId d) ((M.idHom ⟨⟩).app d PUnit.unit)
    rw [htm] at hα
    have hid := sset_nat_eq (M.idHom PUnit.unit) θ' PUnit.unit
    have hrid := comp_id_right_apply M n m
    have hθ : (Δ[d.unop.len] : SSet.{u}).map θ' (stdId d) = θ := by
      apply SSet.stdSimplex.objEquiv.injective
      exact Category.comp_id (SSet.stdSimplex.objEquiv θ)
    have h1 : L.obj.map θ' (fα.app d (stdId d, (M.idHom ⟨⟩).app d PUnit.unit)) =
        fα.app n (θ, (M.idHom ⟨⟩).app n PUnit.unit) :=
      hα.symm.trans (congrArg (fα.app n) (Prod.ext hθ hid.symm))
    exact (congrArg (fun z ↦ L.act.app n (m, z)) h1).trans
      (hact.symm.trans (congrArg (fun z ↦ fα.app n (θ, z)) hrid))
  inv_hom_id := sset_ext fun d x ↦ by
    simp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply]
    change L.act.app d ((M.idHom ⟨⟩).app d PUnit.unit, L.obj.map (𝟙 d) x) = x
    rw [L.obj.map_id]
    exact act_id_apply L d x

lemma modHomFreeUnitIso_naturality {L₁ L₂ : SimplicialLeftMod M} (f : L₁ ⟶ L₂) :
    modHomPostcomp (freeUnit M) f ≫ (modHomFreeUnitIso L₂).hom =
      (modHomFreeUnitIso L₁).hom ≫ f.hom :=
  sset_ext fun _ _ ↦ by
    simp only [NatTrans.comp_app, types_comp_apply, modHomPostcomp, modHomFreeUnitIso]
    rfl

/-- Isomorphism `endCat (freeUnit M) (freeUnit M) ≅ dupCat M` in `FixedObjCat TwoObj`. -/
def endCatFreeUnitIsoDup (M : FixedObjCat.{u} PUnit.{u + 1}) :
    endCat (freeUnit M) (freeUnit M) ≅ dupCat M where
  hom :=
    { map a b := by cases a <;> cases b <;> exact (modHomFreeUnitIso (freeUnit M)).hom
      map_id a := by
        cases a <;>
        · refine sset_ext fun d _ ↦ ?_
          rfl
      map_comp a b c := by
        cases a <;> cases b <;> cases c <;>
        · refine sset_ext fun d p ↦ ?_
          simp only [NatTrans.comp_app, types_comp_apply]
          rcases p with ⟨α, β⟩
          have hth := sset_tensorHom_app (modHomFreeUnitIso (freeUnit M)).hom
            (modHomFreeUnitIso (freeUnit M)).hom d α β
          have hact := hom_act_apply β d
            (α.hom.app d (stdId d, (M.idHom ⟨⟩).app d PUnit.unit))
            (stdId d, (M.idHom ⟨⟩).app d PUnit.unit)
          have hrid := comp_id_right_apply M d
            (α.hom.app d (stdId d, (M.idHom ⟨⟩).app d PUnit.unit))
          have hL : β.hom.app d (stdId d, α.hom.app d (stdId d, (M.idHom ⟨⟩).app d PUnit.unit)) =
              (M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app d (α.hom.app d (stdId d, (M.idHom ⟨⟩).app d PUnit.unit),
                β.hom.app d (stdId d, (M.idHom ⟨⟩).app d PUnit.unit)) :=
            (congrArg (fun z ↦ β.hom.app d (stdId d, z)) hrid.symm).trans hact
          exact hL.trans (congrArg ((M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app d) hth.symm) }
  inv :=
    { map a b := by cases a <;> cases b <;> exact (modHomFreeUnitIso (freeUnit M)).inv
      map_id a := by
        cases a <;>
        · refine sset_ext fun d _ ↦ ?_
          refine Hom.ext <| sset_ext fun n ⟨θ, m⟩ ↦ ?_
          let θ' := (SSet.stdSimplex.objEquiv θ).op
          have hid := sset_nat_eq (M.idHom PUnit.unit) θ' PUnit.unit
          have hrid := comp_id_right_apply M n m
          change (M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app n (m, (M.Hom ⟨⟩ ⟨⟩).map θ' ((M.idHom ⟨⟩).app d ⟨⟩)) =
            (snd Δ[d.unop.len] (M.Hom ⟨⟩ ⟨⟩)).app n (θ, m)
          exact (congrArg (fun z ↦ (M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app n (m, z)) hid.symm).trans hrid
      map_comp a b c := by
        cases a <;> cases b <;> cases c <;>
        · refine sset_ext fun d p ↦ ?_
          simp only [NatTrans.comp_app, types_comp_apply]
          rcases p with ⟨x, y⟩
          have hth := sset_tensorHom_app (modHomFreeUnitIso (freeUnit M)).inv
            (modHomFreeUnitIso (freeUnit M)).inv d x y
          refine Eq.trans ?_
            (congrArg ((modComp (freeUnit M) (freeUnit M) (freeUnit M)).app d) hth.symm)
          refine Hom.ext <| sset_ext fun n ⟨θ, m⟩ ↦ ?_
          let θ' := (SSet.stdSimplex.objEquiv θ).op
          have hmc := sset_nat_eq (M.compHom PUnit.unit PUnit.unit PUnit.unit) θ' (x, y)
          have htm := sset_tensor_map_apply (X := M.Hom ⟨⟩ ⟨⟩) (Y := M.Hom ⟨⟩ ⟨⟩) θ' x y
          rw [htm] at hmc
          have hassoc := act_comp_apply (freeUnit M) n
            m ((M.Hom ⟨⟩ ⟨⟩).map θ' x) ((M.Hom ⟨⟩ ⟨⟩).map θ' y)
          change (M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app n
              (m, (M.Hom ⟨⟩ ⟨⟩).map θ' ((M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app d (x, y))) =
            (M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app n
              ((M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app n (m, (M.Hom ⟨⟩ ⟨⟩).map θ' x), (M.Hom ⟨⟩ ⟨⟩).map θ' y)
          exact (congrArg (fun z ↦ (M.compHom ⟨⟩ ⟨⟩ ⟨⟩).app n (m, z)) hmc.symm).trans hassoc.symm }
  hom_inv_id := hom_ext fun a b ↦ by
    cases a <;> cases b <;> exact (modHomFreeUnitIso (freeUnit M)).hom_inv_id
  inv_hom_id := hom_ext fun a b ↦ by
    cases a <;> cases b <;> exact (modHomFreeUnitIso (freeUnit M)).inv_hom_id

/-! ### 3. Projective Weak Factorization Systems on `SimplicialLeftMod M` -/

/-- Generating projective cofibrations of `SimplicialLeftMod M`. -/
def leftModI (M : FixedObjCat.{u} PUnit.{u + 1}) :
    MorphismProperty (SimplicialLeftMod M) :=
  MorphismProperty.ofHoms fun n : ULift.{u} ℕ ↦
    (free M).map (∂Δ[n.down] : (Δ[n.down] : SSet.{u}).Subcomplex).ι

/-- Generating projective trivial cofibrations of `SimplicialLeftMod M`. -/
def leftModJ (M : FixedObjCat.{u} PUnit.{u + 1}) :
    MorphismProperty (SimplicialLeftMod M) :=
  MorphismProperty.ofHoms fun p : Σ n : ULift.{u} ℕ, Fin (n.down + 2) ↦
    (free M).map (Λ[p.1.down + 1, p.2] : (Δ[p.1.down + 1] : SSet.{u}).Subcomplex).ι

lemma hasLiftingProperty_free_iff {A B : SSet.{u}} (i : A ⟶ B)
    {E F : SimplicialLeftMod M} (p : E ⟶ F) :
    HasLiftingProperty ((free M).map i) p ↔ HasLiftingProperty i ((forget M).map p) :=
  (freeAdj M).hasLiftingProperty_iff i p

lemma mem_rlp_leftModI_iff {E F : SimplicialLeftMod M} (p : E ⟶ F) :
    (leftModI M).rlp p ↔ SSet.modelCategoryQuillen.I.rlp p.hom := by
  constructor
  · intro hp _ _ _ ⟨n⟩
    exact (hasLiftingProperty_free_iff ∂Δ[n].ι p).1
      (hp _ (MorphismProperty.ofHoms.mk (ULift.up n)))
  · intro hp _ _ _ ⟨n⟩
    exact (hasLiftingProperty_free_iff ∂Δ[n.down].ι p).2
      (hp _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n.down))

lemma mem_rlp_leftModJ_iff {E F : SimplicialLeftMod M} (p : E ⟶ F) :
    (leftModJ M).rlp p ↔ SSet.modelCategoryQuillen.J.rlp p.hom := by
  constructor
  · intro hp _ _ _ h
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
    rcases h with ⟨n, ⟨k⟩⟩
    exact (hasLiftingProperty_free_iff Λ[n + 1, k].ι p).1
      (hp _ (MorphismProperty.ofHoms.mk (⟨ULift.up n, k⟩ : Σ m : ULift.{u} ℕ, Fin (m.down + 2))))
  · intro hp _ _ _ ⟨⟨n, k⟩⟩
    exact (hasLiftingProperty_free_iff Λ[n.down + 1, k].ι p).2
      (hp _ (SSet.modelCategoryQuillen.horn_ι_mem_J (n.down + 1) k))

private lemma isCardinalPresentable_free (K : SSet.{u}) (κ : Cardinal.{u}) [Fact κ.IsRegular]
    [IsCardinalPresentable K κ] :
    IsCardinalPresentable ((free M).obj K) κ := by
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have hc' : IsColimit ((forget M).mapCocone c) := isColimitOfPreserves (forget M) hc
  constructor
  · intro g
    obtain ⟨j, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc'
      ((freeAdj M).homEquiv K c.pt g)
    refine ⟨j, ((freeAdj M).homEquiv K (F.obj j)).symm f, ?_⟩
    apply ((freeAdj M).homEquiv K c.pt).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact hf
  · intro j f₁ f₂ hf
    have hf' : (freeAdj M).homEquiv K (F.obj j) f₁ ≫ ((forget M).mapCocone c).ι.app j =
        (freeAdj M).homEquiv K (F.obj j) f₂ ≫ ((forget M).mapCocone c).ι.app j := by
      rw [Functor.mapCocone_ι_app, ← Adjunction.homEquiv_naturality_right,
        ← Adjunction.homEquiv_naturality_right, hf]
    obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc'
      ((freeAdj M).homEquiv K (F.obj j) f₁) ((freeAdj M).homEquiv K (F.obj j) f₂) hf'
    refine ⟨j', a, ((freeAdj M).homEquiv K (F.obj j')).injective ?_⟩
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
    exact ha

lemma hasSmallObjectArgument_ofHoms_free {ι : Type u} (A B : ι → SSet.{u}) (g : ∀ i, A i ⟶ B i)
    (hfin : ∀ i, IsFinitelyPresentable.{u} (A i)) :
    MorphismProperty.HasSmallObjectArgument.{u}
      (MorphismProperty.ofHoms fun i ↦ (free M).map (g i)) := by
  let P := MorphismProperty.ofHoms fun i ↦ (free M).map (g i)
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let _ : OrderBot Cardinal.aleph0.{u}.ord.ToType := Cardinal.orderBotAleph0OrdToType
  have : MorphismProperty.IsSmall.{u} P := MorphismProperty.isSmall_ofHoms ..
  have : MorphismProperty.IsCardinalForSmallObjectArgument P Cardinal.aleph0.{u} :=
    { preservesColimit := fun {X₁ Y₁ X₂ Y₂} i hi f hf ↦ by
        rcases hi with ⟨k⟩
        have : IsFinitelyPresentable.{u} (A k) := hfin k
        have : IsCardinalPresentable ((free M).obj (A k)) Cardinal.aleph0.{u} :=
          isCardinalPresentable_free (A k) Cardinal.aleph0.{u}
        infer_instance }
  exact ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

instance instHasSmallObjectArgumentLeftModI :
    MorphismProperty.HasSmallObjectArgument.{u} (leftModI M) :=
  hasSmallObjectArgument_ofHoms_free
    (fun n : ULift.{u} ℕ ↦ (∂Δ[n.down] : SSet.{u})) (fun n ↦ Δ[n.down])
    (fun n ↦ (∂Δ[n.down] : (Δ[n.down] : SSet.{u}).Subcomplex).ι) (fun _ ↦ inferInstance)

instance instHasSmallObjectArgumentLeftModJ :
    MorphismProperty.HasSmallObjectArgument.{u} (leftModJ M) :=
  hasSmallObjectArgument_ofHoms_free
    (fun p : Σ n : ULift.{u} ℕ, Fin (n.down + 2) ↦ (Λ[p.1.down + 1, p.2] : SSet.{u}))
    (fun p ↦ Δ[p.1.down + 1])
    (fun p ↦ (Λ[p.1.down + 1, p.2] : (Δ[p.1.down + 1] : SSet.{u}).Subcomplex).ι)
    (fun _ ↦ inferInstance)

/-- Every map in `(leftModJ M).rlp.llp` has anodyne underlying morphism of simplicial sets. -/
lemma anodyne_of_mem_llp_rlp_leftModJ {A B : SimplicialLeftMod M} {j : A ⟶ B}
    (hj : (leftModJ M).rlp.llp j) : SSet.anodyneExtensions j.hom := by
  let Q : MorphismProperty (SimplicialLeftMod M) := fun _ _ f ↦ SSet.anodyneExtensions f.hom
  have hQ_sub : leftModJ M ≤ Q := by
    rintro _ _ _ ⟨⟨n, k⟩⟩
    exact (SSet.anodyneExtensions.horn_ι k).whiskerLeft (M.Hom PUnit.unit PUnit.unit)
  have hQ_eq : Q = SSet.anodyneExtensions.inverseImage (forget M) := rfl
  have : Q.IsStableUnderRetracts := hQ_eq ▸ inferInstance
  have : Q.IsStableUnderCobaseChange :=
    { of_isPushout := fun hpo hf ↦
        SSet.anodyneExtensions.of_isPushout (hpo.map (forget M)) hf }
  have : Q.IsStableUnderTransfiniteComposition.{u} :=
    { isStableUnderTransfiniteCompositionOfShape := fun J _ _ _ _ ↦
        { le := fun _ _ f hf ↦ by
            rcases hf with ⟨c⟩
            have hcf : SSet.anodyneExtensions.TransfiniteCompositionOfShape J f.hom :=
              { F := c.F ⋙ forget M
                isoBot := (forget M).mapIso c.isoBot
                incl := Functor.whiskerRight c.incl (forget M)
                isColimit := isColimitOfPreserves (forget M) c.isColimit
                fac := congrArg Hom.hom c.fac
                isWellOrderContinuous :=
                  { nonempty_isColimit := fun m hm ↦
                      ⟨isColimitOfPreserves (forget M)
                        (c.F.isColimitOfIsWellOrderContinuous m hm)⟩ }
                map_mem := fun j hj ↦ c.map_mem j hj }
            exact MorphismProperty.transfiniteCompositionsOfShape_le SSet.anodyneExtensions J _
              ⟨hcf⟩ } }
  have hPush : (leftModJ M).pushouts ≤ Q :=
    (MorphismProperty.pushouts_monotone hQ_sub).trans Q.pushouts_le
  have hCopPush : (leftModJ M).coproducts.pushouts ≤ Q :=
    (MorphismProperty.pushouts_coproducts_le_transfiniteCompositions_pushouts
      (leftModJ M)).trans ((MorphismProperty.transfiniteCompositions_monotone hPush).trans
        Q.transfiniteCompositions_le)
  have hTC : (leftModJ M).coproducts.pushouts.transfiniteCompositions ≤ Q :=
    (MorphismProperty.transfiniteCompositions_monotone hCopPush).trans Q.transfiniteCompositions_le
  rw [MorphismProperty.llp_rlp_of_hasSmallObjectArgument.{u} (leftModJ M)] at hj
  exact ((MorphismProperty.retracts_monotone hTC).trans Q.retracts_le) _ hj

/-- The empty left `M`-module (initial object). -/
noncomputable def emptyMod (M : FixedObjCat.{u} PUnit.{u + 1}) : SimplicialLeftMod M :=
  (free M).obj (⊥_ SSet.{u})

/-- Unique morphism from `emptyMod M` to any left `M`-module `L`. -/
noncomputable def emptyModTo (L : SimplicialLeftMod M) : emptyMod M ⟶ L :=
  ((freeAdj M).homEquiv (⊥_ SSet.{u}) L).symm (initial.to L.obj)

lemma emptyModTo_eq {L : SimplicialLeftMod M} (f : emptyMod M ⟶ L) : f = emptyModTo L := by
  apply ((freeAdj M).homEquiv (⊥_ SSet.{u}) L).injective
  exact initial.hom_ext _ _

/-- `L` is projectively cofibrant if `emptyModTo L ∈ (leftModI M).rlp.llp`. -/
def IsProjectiveCofibrant (L : SimplicialLeftMod M) : Prop :=
  (leftModI M).rlp.llp (emptyModTo L)

lemma isProjectiveCofibrant_freeUnit (M : FixedObjCat.{u} PUnit.{u + 1}) :
    IsProjectiveCofibrant (freeUnit M) := by
  intro E F p hp
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hpi : SSet.modelCategoryQuillen.I.rlp p.hom := (mem_rlp_leftModI_iff p).1 hp
  have : HasLiftingProperty (initial.to (𝟙_ SSet.{u})) ((forget M).map p) :=
    (SSet.rlp_monomorphisms ▸ hpi) _ (MorphismProperty.monomorphisms.infer_property _)
  let g' : 𝟙_ SSet.{u} ⟶ (forget M).obj F :=
    (freeAdj M).homEquiv (𝟙_ SSet.{u}) F ((freeUnitIsoFree M).inv ≫ g)
  let sq0 : CommSq (initial.to ((forget M).obj E)) (initial.to (𝟙_ SSet.{u}))
      ((forget M).map p) g' := ⟨initial.hom_ext _ _⟩
  let l0 : 𝟙_ SSet.{u} ⟶ (forget M).obj E := sq0.lift
  refine ⟨⟨{
    l := (freeUnitIsoFree M).hom ≫ ((freeAdj M).homEquiv (𝟙_ SSet.{u}) E).symm l0
    fac_left := (emptyModTo_eq _).trans (emptyModTo_eq _).symm
    fac_right := by
      rw [Category.assoc]
      have hl : ((freeAdj M).homEquiv (𝟙_ SSet.{u}) E).symm l0 ≫ p =
          ((freeAdj M).homEquiv (𝟙_ SSet.{u}) F).symm g' := by
        apply ((freeAdj M).homEquiv (𝟙_ SSet.{u}) F).injective
        rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact sq0.fac_right
      rw [hl, Equiv.symm_apply_apply, Iso.hom_inv_id_assoc] }⟩⟩

/-- Pushout-product of two monomorphisms in `SSet.{u}` is a monomorphism. -/
private lemma mono_pushoutProduct_sset {X₁ Y₁ X₂ Y₂ : SSet.{u}} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    [Mono f₁] [Mono f₂] :
    Mono (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f₁ f₂).ι := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f₁ f₂
  let sqd := Functor.PushoutObjObj.ofHasPushout (curriedTensor (Type u)) (f₁.app d) (f₂.app d)
  let inlE : ((curriedTensor (Type u)).obj (Y₁.obj d)).obj (X₂.obj d) ⟶ E.obj sq.pt :=
    E.map sq.inl
  let inrE : ((curriedTensor (Type u)).obj (X₁.obj d)).obj (Y₂.obj d) ⟶ E.obj sq.pt :=
    E.map sq.inr
  have hpo : IsPushout (((curriedTensor (Type u)).map (f₁.app d)).app (X₂.obj d))
      (((curriedTensor (Type u)).obj (X₁.obj d)).map (f₂.app d)) inlE inrE := sq.isPushout.map E
  let e : sqd.pt ≅ E.obj sq.pt := sqd.isPushout.isoIsPushout _ _ hpo
  let ιE : E.obj sq.pt ⟶ Y₁.obj d ⊗ Y₂.obj d := E.map sq.ι
  have hfac : e.hom ≫ ιE = sqd.ι := sqd.isPushout.hom_ext
    (by
      rw [← Category.assoc]
      dsimp only [e]
      rw [sqd.isPushout.inl_isoIsPushout_hom]
      have h := congrArg (E.map ·) sq.inl_ι
      rw [E.map_comp] at h
      exact h.trans sqd.inl_ι.symm)
    (by
      rw [← Category.assoc]
      dsimp only [e]
      rw [sqd.isPushout.inr_isoIsPushout_hom]
      have h := congrArg (E.map ·) sq.inr_ι
      rw [E.map_comp] at h
      exact h.trans sqd.inr_ι.symm)
  have : Mono (f₁.app d) := (NatTrans.mono_iff_mono_app f₁).1 inferInstance d
  have : Mono (f₂.app d) := (NatTrans.mono_iff_mono_app f₂).1 inferInstance d
  have hmono : Mono sqd.ι :=
    PaperLib.HomotopicalAlgebra.mono_pushoutProduct_hom (f₁.app d) (f₂.app d)
  have hcomp : Mono (e.hom ≫ ιE) := by rwa [hfac]
  change Mono ιE
  rw [← Iso.inv_hom_id_assoc e ιE]
  exact mono_comp e.inv (e.hom ≫ ιE)

/-- Lifting helper: `tensorSSetMap g (𝟙 A)` lifts against `q ∈ (leftModI M).rlp` when `Mono g`
and `A` is projectively cofibrant. -/
lemma hasLiftingProperty_tensorSSet_of_mono_rlpI {K L : SSet.{u}} (g : K ⟶ L) [Mono g]
    {A : SimplicialLeftMod M} (hA : IsProjectiveCofibrant A)
    {E F : SimplicialLeftMod M} {q : E ⟶ F} (hq : (leftModI M).rlp q) :
    HasLiftingProperty (tensorSSetMap g (𝟙 A)) q := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  let t' : A ⟶ cotensorSSet K E := tensorCotensorEquiv K A E t
  let b' : A ⟶ cotensorSSet L F := tensorCotensorEquiv L A F b
  have hcomm : t' ≫ cotensorSSetMap (𝟙 K) q = b' ≫ cotensorSSetMap g (𝟙 F) := by
    have h1 := tensorCotensorEquiv_naturality (𝟙 K) (𝟙 A) q t
    have h2 := tensorCotensorEquiv_naturality g (𝟙 A) (𝟙 F) b
    simp only [tensorSSetMap_id, Category.id_comp, Category.comp_id] at h1 h2
    rw [← h1, ← h2, sq.w]
  let P_obj : SSet.{u} := pullback (cotensorSSetMap (𝟙 K) q).hom (cotensorSSetMap g (𝟙 F)).hom
  let pb : SimplicialLeftMod M :=
    { obj := P_obj
      act := pullback.lift
        ((M.Hom ⟨⟩ ⟨⟩ ◁ pullback.fst _ _) ≫ (cotensorSSet K E).act)
        ((M.Hom ⟨⟩ ⟨⟩ ◁ pullback.snd _ _) ≫ (cotensorSSet L F).act) (by
          rw [Category.assoc, Category.assoc, (cotensorSSetMap (𝟙 K) q).act_hom,
            (cotensorSSetMap g (𝟙 F)).act_hom, ← Category.assoc, ← Category.assoc,
            ← whiskerLeft_comp, ← whiskerLeft_comp, pullback.condition])
      id_act := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
            ← MonoidalCategory.whisker_exchange, Category.assoc, (cotensorSSet K E).id_act,
            leftUnitor_naturality]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
            ← MonoidalCategory.whisker_exchange, Category.assoc, (cotensorSSet L F).id_act,
            leftUnitor_naturality]
      mul_act := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
            ← MonoidalCategory.whisker_exchange, Category.assoc, (cotensorSSet K E).mul_act,
            Category.assoc, Category.assoc, pullback.lift_fst, ← whiskerLeft_comp_assoc,
            pullback.lift_fst, whiskerLeft_comp_assoc, associator_naturality_right_assoc]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
            ← MonoidalCategory.whisker_exchange, Category.assoc, (cotensorSSet L F).mul_act,
            Category.assoc, Category.assoc, pullback.lift_snd, ← whiskerLeft_comp_assoc,
            pullback.lift_snd, whiskerLeft_comp_assoc, associator_naturality_right_assoc] }
  have hp_cond : (cotensorSSetMap g (𝟙 E)).hom ≫ (cotensorSSetMap (𝟙 K) q).hom =
      (cotensorSSetMap (𝟙 L) q).hom ≫ (cotensorSSetMap g (𝟙 F)).hom := by
    have h : cotensorSSetMap g (𝟙 E) ≫ cotensorSSetMap (𝟙 K) q =
        cotensorSSetMap (𝟙 L) q ≫ cotensorSSetMap g (𝟙 F) := by
      apply Hom.ext; apply eq_of_uncurry_eq (K := K)
      change MonoidalClosed.uncurry (((MonoidalClosed.pre g).app E.obj ≫
          (ihom K).map (𝟙 E.obj)) ≫ (MonoidalClosed.pre (𝟙 K)).app E.obj ≫
          (ihom K).map q.hom) =
        MonoidalClosed.uncurry (((MonoidalClosed.pre (𝟙 L)).app E.obj ≫
          (ihom L).map q.hom) ≫ (MonoidalClosed.pre g).app F.obj ≫
          (ihom K).map (𝟙 F.obj))
      simp only [Functor.map_id, Category.comp_id, MonoidalClosed.pre_id,
        NatTrans.id_app, Category.id_comp, MonoidalClosed.uncurry_eq, whiskerLeft_comp,
        Category.assoc, ihom.ev_naturality]
      have hpreE : (K ◁ (MonoidalClosed.pre g).app E.obj) ≫ (ihom.ev K).app E.obj =
          (g ▷ (ihom L).obj E.obj) ≫ (ihom.ev L).app E.obj := by simp [MonoidalClosed.pre]
      have hpreF : (K ◁ (MonoidalClosed.pre g).app F.obj) ≫ (ihom.ev K).app F.obj =
          (g ▷ (ihom L).obj F.obj) ≫ (ihom.ev L).app F.obj := by simp [MonoidalClosed.pre]
      rw [← Category.assoc _ ((ihom.ev K).app E.obj), hpreE, hpreF,
        ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
        Category.assoc, ihom.ev_naturality]
    exact congrArg Hom.hom h
  let p_map : cotensorSSet L E ⟶ pb :=
    { hom := pullback.lift (cotensorSSetMap g (𝟙 E)).hom (cotensorSSetMap (𝟙 L) q).hom hp_cond
      act_hom := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.assoc]
          dsimp only [pb]
          rw [pullback.lift_fst, ← whiskerLeft_comp_assoc, pullback.lift_fst]
          exact (cotensorSSetMap g (𝟙 E)).act_hom
        · rw [Category.assoc, pullback.lift_snd, Category.assoc]
          dsimp only [pb]
          rw [pullback.lift_snd, ← whiskerLeft_comp_assoc, pullback.lift_snd]
          exact (cotensorSSetMap (𝟙 L) q).act_hom }
  have hp_rlp : (leftModI M).rlp p_map := by
    rw [mem_rlp_leftModI_iff]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {u v} sqp ↦ ?_⟩
    have hq_mono : (MorphismProperty.monomorphisms SSet.{u}).rlp q.hom :=
      SSet.rlp_monomorphisms ▸ (mem_rlp_leftModI_iff q).1 hq
    let u' : (∂Δ[n] : SSet.{u}) ⟶ (ihom L).obj E.obj := u
    let vfst : Δ[n] ⟶ (ihom K).obj E.obj := v ≫ pullback.fst _ _
    let vsnd : Δ[n] ⟶ (ihom L).obj F.obj := v ≫ pullback.snd _ _
    let u₁ : K ⊗ Δ[n] ⟶ E.obj := MonoidalClosed.uncurry vfst
    let u₂ : L ⊗ (∂Δ[n] : SSet.{u}) ⟶ E.obj := MonoidalClosed.uncurry u'
    let v₂ : L ⊗ Δ[n] ⟶ F.obj := MonoidalClosed.uncurry vsnd
    have hpreE : (K ◁ (MonoidalClosed.pre g).app E.obj) ≫ (ihom.ev K).app E.obj =
        (g ▷ (ihom L).obj E.obj) ≫ (ihom.ev L).app E.obj := by simp [MonoidalClosed.pre]
    have hpreF : (K ◁ (MonoidalClosed.pre g).app F.obj) ≫ (ihom.ev K).app F.obj =
        (g ▷ (ihom L).obj F.obj) ≫ (ihom.ev L).app F.obj := by simp [MonoidalClosed.pre]
    have hcond : (g ▷ (∂Δ[n] : SSet.{u})) ≫ u₂ = (K ◁ ∂Δ[n].ι) ≫ u₁ := by
      have h1 : u' ≫ (MonoidalClosed.pre g).app E.obj = ∂Δ[n].ι ≫ vfst := by
        have h := congrArg (· ≫ pullback.fst _ _) sqp.w
        rw [Category.assoc, Category.assoc] at h
        dsimp only [p_map] at h
        rw [pullback.lift_fst] at h
        have h' : u' ≫ (MonoidalClosed.pre g).app E.obj ≫ (ihom K).map (𝟙 E.obj) =
            ∂Δ[n].ι ≫ vfst := h
        simpa only [Functor.map_id, Category.comp_id] using h'
      have h2 := congrArg MonoidalClosed.uncurry h1
      rw [MonoidalClosed.uncurry_eq (u' ≫ _), whiskerLeft_comp, Category.assoc, hpreE,
        ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq (∂Δ[n].ι ≫ vfst),
        whiskerLeft_comp, Category.assoc, ← MonoidalClosed.uncurry_eq] at h2
      exact h2
    let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) g ∂Δ[n].ι
    have hpo_inl : po.inl ≫ po.ι = L ◁ ∂Δ[n].ι := po.inl_ι
    have hpo_inr : po.inr ≫ po.ι = g ▷ Δ[n] := po.inr_ι
    have : Mono po.ι := mono_pushoutProduct_sset g ∂Δ[n].ι
    have : HasLiftingProperty po.ι q.hom :=
      hq_mono _ (MorphismProperty.monomorphisms.infer_property _)
    let topPo : po.pt ⟶ E.obj := po.isPushout.desc u₂ u₁ hcond
    have hsq_po : CommSq topPo po.ι q.hom v₂ :=
      ⟨po.isPushout.hom_ext
        (by
          rw [← Category.assoc, po.isPushout.inl_desc, ← Category.assoc, hpo_inl]
          have h1 : u' ≫ (ihom L).map q.hom = ∂Δ[n].ι ≫ vsnd := by
            have h := congrArg (· ≫ pullback.snd _ _) sqp.w
            rw [Category.assoc, Category.assoc] at h
            dsimp only [p_map] at h
            rw [pullback.lift_snd] at h
            have h' : u' ≫ (MonoidalClosed.pre (𝟙 L)).app E.obj ≫ (ihom L).map q.hom =
                ∂Δ[n].ι ≫ vsnd := h
            simpa only [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp] using h'
          have h2 := congrArg MonoidalClosed.uncurry h1
          rw [MonoidalClosed.uncurry_eq (u' ≫ _), whiskerLeft_comp, Category.assoc,
            ihom.ev_naturality, ← Category.assoc, ← MonoidalClosed.uncurry_eq,
            MonoidalClosed.uncurry_eq (∂Δ[n].ι ≫ vsnd), whiskerLeft_comp, Category.assoc,
            ← MonoidalClosed.uncurry_eq] at h2
          exact h2)
        (by
          rw [← Category.assoc, po.isPushout.inr_desc, ← Category.assoc, hpo_inr]
          have h1 : vfst ≫ (ihom K).map q.hom = vsnd ≫ (MonoidalClosed.pre g).app F.obj := by
            have h := congrArg (v ≫ ·) pullback.condition
            rw [← Category.assoc, ← Category.assoc] at h
            have h' : vfst ≫ (MonoidalClosed.pre (𝟙 K)).app E.obj ≫ (ihom K).map q.hom =
                vsnd ≫ (MonoidalClosed.pre g).app F.obj ≫ (ihom K).map (𝟙 F.obj) := h
            simpa only [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp,
              Functor.map_id, Category.comp_id] using h'
          have h2 := congrArg MonoidalClosed.uncurry h1
          rw [MonoidalClosed.uncurry_eq (vfst ≫ _), whiskerLeft_comp, Category.assoc,
            ihom.ev_naturality, ← Category.assoc, ← MonoidalClosed.uncurry_eq,
            MonoidalClosed.uncurry_eq (vsnd ≫ _), whiskerLeft_comp, Category.assoc, hpreF,
            ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
            ← MonoidalClosed.uncurry_eq] at h2
          exact h2)⟩
    let l_sset : Δ[n] ⟶ (ihom L).obj E.obj := MonoidalClosed.curry hsq_po.lift
    let l_mod : Δ[n] ⟶ (cotensorSSet L E).obj := l_sset
    refine ⟨⟨{
      l := l_mod
      fac_left := by
        apply eq_of_uncurry_eq (K := L)
        change MonoidalClosed.uncurry (∂Δ[n].ι ≫ l_sset) = u₂
        rw [MonoidalClosed.uncurry_eq, whiskerLeft_comp, Category.assoc,
          ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
          ← hpo_inl, Category.assoc, hsq_po.fac_left, po.isPushout.inl_desc]
      fac_right := by
        apply pullback.hom_ext
        · change (l_mod ≫ p_map.hom) ≫ pullback.fst _ _ = vfst
          rw [Category.assoc]
          dsimp only [p_map]
          rw [pullback.lift_fst]
          apply eq_of_uncurry_eq (K := K)
          change MonoidalClosed.uncurry (l_sset ≫ (MonoidalClosed.pre g).app E.obj ≫
              (ihom K).map (𝟙 E.obj)) = u₁
          rw [Functor.map_id, Category.comp_id, MonoidalClosed.uncurry_eq, whiskerLeft_comp,
            Category.assoc, hpreE, ← Category.assoc, MonoidalCategory.whisker_exchange,
            Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
            ← hpo_inr, Category.assoc, hsq_po.fac_left, po.isPushout.inr_desc]
        · change (l_mod ≫ p_map.hom) ≫ pullback.snd _ _ = vsnd
          rw [Category.assoc]
          dsimp only [p_map]
          rw [pullback.lift_snd]
          apply eq_of_uncurry_eq (K := L)
          change MonoidalClosed.uncurry (l_sset ≫ (MonoidalClosed.pre (𝟙 L)).app E.obj ≫
              (ihom L).map q.hom) = v₂
          rw [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp,
            MonoidalClosed.uncurry_eq, whiskerLeft_comp, Category.assoc,
            ihom.ev_naturality, ← Category.assoc, ← MonoidalClosed.uncurry_eq,
            MonoidalClosed.uncurry_curry, hsq_po.fac_right] }⟩⟩
  let botA : A ⟶ pb :=
    { hom := pullback.lift t'.hom b'.hom (congrArg Hom.hom hcomm)
      act_hom := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
            ← whiskerLeft_comp_assoc, pullback.lift_fst, t'.act_hom]
        · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
            ← whiskerLeft_comp_assoc, pullback.lift_snd, b'.act_hom] }
  have : HasLiftingProperty (emptyModTo A) p_map := hA p_map hp_rlp
  let sqA : CommSq (emptyModTo (cotensorSSet L E)) (emptyModTo A) p_map botA :=
    ⟨(emptyModTo_eq _).trans (emptyModTo_eq _).symm⟩
  let lA : A ⟶ cotensorSSet L E := sqA.lift
  refine ⟨⟨{
    l := (tensorCotensorEquiv L A E).symm lA
    fac_left := by
      apply (tensorCotensorEquiv K A E).injective
      have h1 := tensorCotensorEquiv_naturality g (𝟙 A) (𝟙 E)
        ((tensorCotensorEquiv L A E).symm lA)
      simp only [Category.id_comp, Category.comp_id, Equiv.apply_symm_apply] at h1
      rw [h1]
      apply Hom.ext
      have := congrArg (fun φ : A ⟶ pb ↦ φ.hom ≫ pullback.fst _ _) sqA.fac_right
      simpa only [comp_hom, p_map, botA, Category.assoc, pullback.lift_fst] using this
    fac_right := by
      apply (tensorCotensorEquiv L A F).injective
      have h1 := tensorCotensorEquiv_naturality (𝟙 L) (𝟙 A) q
        ((tensorCotensorEquiv L A E).symm lA)
      simp only [tensorSSetMap_id, Category.id_comp, Equiv.apply_symm_apply] at h1
      rw [h1]
      apply Hom.ext
      have := congrArg (fun φ : A ⟶ pb ↦ φ.hom ≫ pullback.snd _ _) sqA.fac_right
      simpa only [comp_hom, p_map, botA, Category.assoc, pullback.lift_snd] using this }⟩⟩

/-- If `A` is projectively cofibrant and `q ∈ (leftModI M).rlp`, then
`modHomPostcomp A q : modHom A E ⟶ modHom A F` is a Kan trivial fibration (`I_Kan.rlp`). -/
lemma rlp_I_modHomPostcomp {A E F : SimplicialLeftMod M} (hA : IsProjectiveCofibrant A)
    {q : E ⟶ F} (hq : (leftModI M).rlp q) :
    SSet.modelCategoryQuillen.I.rlp (modHomPostcomp A q) := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  have : HasLiftingProperty (tensorSSetMap ∂Δ[n].ι (𝟙 A)) q :=
    hasLiftingProperty_tensorSSet_of_mono_rlpI ∂Δ[n].ι hA hq
  let sq' : CommSq (modHomEquiv ∂Δ[n] A E f) (tensorSSetMap ∂Δ[n].ι (𝟙 A)) q
      (modHomEquiv Δ[n] A F g) :=
    ⟨by
      have h1 := modHomEquiv_naturality (𝟙 (∂Δ[n] : SSet.{u})) (𝟙 A) q f
      have h2 := modHomEquiv_naturality ∂Δ[n].ι (𝟙 A) (𝟙 F) g
      simp only [modHomPrecomp_id, modHomPostcomp_id, tensorSSetMap_id,
        Category.id_comp, Category.comp_id] at h1 h2
      rw [← h1, ← h2, sq.w]⟩
  refine ⟨⟨{
    l := (modHomEquiv Δ[n] A E).symm sq'.lift
    fac_left := by
      apply (modHomEquiv ∂Δ[n] A E).injective
      have h := modHomEquiv_naturality ∂Δ[n].ι (𝟙 A) (𝟙 E) ((modHomEquiv Δ[n] A E).symm sq'.lift)
      simp only [modHomPrecomp_id, modHomPostcomp_id, Category.comp_id,
        Equiv.apply_symm_apply] at h
      exact h.trans sq'.fac_left
    fac_right := by
      apply (modHomEquiv Δ[n] A F).injective
      have h := modHomEquiv_naturality (𝟙 Δ[n]) (𝟙 A) q ((modHomEquiv Δ[n] A E).symm sq'.lift)
      simp only [modHomPrecomp_id, tensorSSetMap_id, Category.id_comp,
        Equiv.apply_symm_apply] at h
      exact h.trans sq'.fac_right }⟩⟩

end SimplicialLeftMod

end CategoryTheory.EnrichedCat.FixedObjCat
