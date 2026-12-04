module

public import PaperLib.CategoryTheory.ModularTensorExtension.ModuleFunctorAveraging
public import TauCeti.CategoryTheory.Semisimple.Split
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-!
# Semisimplicity and Finiteness of Module Functor Categories

Establishes Maschke-type semisimplicity and finiteness for the category
`LeftLinearFunctor B M₁ M₂` of strong left `B`-module functors over a `ℂ`-linear finite
semisimple pivotal rigid category `B` with simple tensor unit and finitely many simple classes:

* `LeftLinearFunctor.isFiniteSemisimpleCategory`: `LeftLinearFunctor B M₁ M₂` is finite semisimple,
  via `TauCeti.IsFiniteSemisimpleCategory.of_natTrans` and the evaluation functor at
  `Q = ⨁ a, a.repr`.
* `LeftLinearFunctor.finite_simpleClasses`: `LeftLinearFunctor B M₁ M₂` has finitely many simple
  isomorphism classes.
* `LeftLinearFunctor.exists_nonzero` and `LeftLinearFunctor.exists_simple`: nonzeroness when both
  `M₁` and `M₂` are nonzero.
-/

public section

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory MonoidalLeftAction Module TauCeti HasRightDual

section ElemSum

variable {M₁ : Type u₂} [Category.{v₂} M₁] [Abelian M₁] [Linear ℂ M₁]
  [Finite (SimpleClasses M₁)] [∀ X Y : M₁, FiniteDimensional ℂ (X ⟶ Y)]
variable {M₂ : Type u₃} [Category.{v₃} M₂] [Abelian M₂] [Linear ℂ M₂]

/-- The finite index set of a basis of morphisms from simple representatives of `M₁` into `m`. -/
private abbrev elemIdx (m : M₁) :=
  Σ a : SimpleClasses M₁, Fin (finrank ℂ (a.repr ⟶ m))

private abbrev elemSumObj (Y : M₂) : M₁ ⥤ M₂ :=
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let _ := Classical.decEq (SimpleClasses M₁)
  let cbas (m : M₁) (a : SimpleClasses M₁) := finBasis ℂ (a.repr ⟶ m)
  { obj := fun m ↦ ⨁ fun _ : elemIdx m ↦ Y
    map := fun {m₁ m₂} f ↦
      biproduct.desc fun p : elemIdx m₁ ↦ biproduct.lift fun q : elemIdx m₂ ↦
        if h : p.1 = q.1 then
          ((cbas m₂ q.1).repr
            (eqToHom (congrArg SimpleClasses.repr h.symm) ≫ cbas m₁ p.1 p.2 ≫ f) q.2) • 𝟙 Y
        else 0
    map_id := fun m ↦ by
      refine biproduct.hom_ext' _ _ fun p ↦ biproduct.hom_ext _ _ fun q ↦ ?_
      rw [biproduct.ι_desc, biproduct.lift_π, comp_id, comp_id]
      rcases p with ⟨a, i⟩; rcases q with ⟨b, j⟩; dsimp only
      by_cases hab : a = b
      · subst hab
        simp only [dite_true, eqToHom_refl, id_comp, Basis.repr_self, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨a, i⟩ : elemIdx m) ≠ ⟨a, j⟩ := fun h ↦ hij (by cases h; rfl)
          rw [biproduct.ι_π_ne _ hne]; simp [hij]
      · have hne : (⟨a, i⟩ : elemIdx m) ≠ ⟨b, j⟩ := fun h ↦ hab (congrArg Sigma.fst h)
        rw [biproduct.ι_π_ne _ hne]; simp [hab]
    map_comp := fun {m₁ m₂ m₃} f g ↦ by
      refine biproduct.hom_ext' _ _ fun p ↦ biproduct.hom_ext _ _ fun r ↦ ?_
      have hcomp :
          biproduct.ι (fun _ : elemIdx m₁ ↦ Y) p ≫
            (biproduct.desc fun p' : elemIdx m₁ ↦ biproduct.lift fun q : elemIdx m₂ ↦
              if h : p'.1 = q.1 then
                ((cbas m₂ q.1).repr
                  (eqToHom (congrArg SimpleClasses.repr h.symm) ≫
                    cbas m₁ p'.1 p'.2 ≫ f) q.2) • 𝟙 Y
              else 0) ≫
            (biproduct.desc fun q : elemIdx m₂ ↦ biproduct.lift fun r' : elemIdx m₃ ↦
              if h : q.1 = r'.1 then
                ((cbas m₃ r'.1).repr
                  (eqToHom (congrArg SimpleClasses.repr h.symm) ≫
                    cbas m₂ q.1 q.2 ≫ g) r'.2) • 𝟙 Y
              else 0) ≫
            biproduct.π (fun _ : elemIdx m₃ ↦ Y) r =
          ∑ q : elemIdx m₂,
            (if h : p.1 = q.1 then
              ((cbas m₂ q.1).repr
                (eqToHom (congrArg SimpleClasses.repr h.symm) ≫ cbas m₁ p.1 p.2 ≫ f) q.2) • 𝟙 Y
            else 0) ≫
            (if h : q.1 = r.1 then
              ((cbas m₃ r.1).repr
                (eqToHom (congrArg SimpleClasses.repr h.symm) ≫ cbas m₂ q.1 q.2 ≫ g) r.2) • 𝟙 Y
            else 0) := by
        rw [biproduct.ι_desc_assoc]
        have hd : (biproduct.desc fun q : elemIdx m₂ ↦ biproduct.lift fun r' : elemIdx m₃ ↦
              if h : q.1 = r'.1 then
                ((cbas m₃ r'.1).repr
                  (eqToHom (congrArg SimpleClasses.repr h.symm) ≫
                    cbas m₂ q.1 q.2 ≫ g) r'.2) • 𝟙 Y
              else 0) ≫ biproduct.π (fun _ : elemIdx m₃ ↦ Y) r =
            biproduct.desc fun q : elemIdx m₂ ↦
              if h : q.1 = r.1 then
                ((cbas m₃ r.1).repr
                  (eqToHom (congrArg SimpleClasses.repr h.symm) ≫ cbas m₂ q.1 q.2 ≫ g) r.2) • 𝟙 Y
              else 0 :=
          biproduct.hom_ext' _ _ fun q ↦ by
            rw [biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_desc]
        rw [hd, biproduct.lift_desc]
      rw [assoc, assoc, assoc, hcomp, biproduct.ι_desc_assoc, biproduct.lift_π]
      rcases p with ⟨a, i⟩; rcases r with ⟨c, l⟩; dsimp only
      by_cases hac : a = c
      · subst hac
        rw [Fintype.sum_sigma, Finset.sum_eq_single a]
        · simp only [dite_true, eqToHom_refl, id_comp, Linear.smul_comp, Linear.comp_smul,
            smul_smul, ← Finset.sum_smul]
          congr 1
          have hexp := ((cbas m₂ a).sum_repr (cbas m₁ a i ≫ f)).symm
          calc
            ((cbas m₃ a).repr (cbas m₁ a i ≫ f ≫ g)) l =
                ((cbas m₃ a).repr ((cbas m₁ a i ≫ f) ≫ g)) l := by rw [assoc]
            _ = ((cbas m₃ a).repr
                  ((∑ k, ((cbas m₂ a).repr (cbas m₁ a i ≫ f) k) • cbas m₂ a k) ≫ g)) l := by
              rw [← hexp]
            _ = ∑ k, ((cbas m₃ a).repr (cbas m₂ a k ≫ g) l) *
                  ((cbas m₂ a).repr (cbas m₁ a i ≫ f) k) := by
              simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul,
                Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
              exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        · intro b _ hb
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [Ne.symm hb]
        · simp
      · simp only [hac, dite_false]
        symm
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases h1 : a = q.1
        · have h2 : q.1 ≠ c := h1 ▸ hac
          simp [h1, h2]
        · simp [h1] }

private instance elemSumObj_additive (Y : M₂) : (elemSumObj (M₁ := M₁) Y).Additive :=
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let _ := Classical.decEq (SimpleClasses M₁)
  ⟨fun {m₁ m₂} f g ↦ biproduct.hom_ext' _ _ fun p ↦ biproduct.hom_ext _ _ fun q ↦ by
    simp only [assoc, Preadditive.comp_add, Preadditive.add_comp, biproduct.ι_desc_assoc,
      biproduct.lift_π]
    split_ifs <;> simp [add_smul]⟩

private instance elemSumObj_linear (Y : M₂) : Functor.Linear ℂ (elemSumObj (M₁ := M₁) Y) :=
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let _ := Classical.decEq (SimpleClasses M₁)
  ⟨fun {m₁ m₂} f r ↦ biproduct.hom_ext' _ _ fun p ↦ biproduct.hom_ext _ _ fun q ↦ by
    simp only [assoc, Linear.comp_smul, Linear.smul_comp, biproduct.ι_desc_assoc, biproduct.lift_π]
    split_ifs <;> simp [smul_smul]⟩

private def elemSumMap {Y Y' : M₂} (g : Y ⟶ Y') :
    elemSumObj (M₁ := M₁) Y ⟶ elemSumObj (M₁ := M₁) Y' :=
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let _ := Classical.decEq (SimpleClasses M₁)
  { app := fun m ↦ biproduct.map fun _ : elemIdx m ↦ g
    naturality := fun {m₁ m₂} f ↦ biproduct.hom_ext' _ _ fun p ↦ biproduct.hom_ext _ _ fun q ↦ by
      dsimp [elemSumObj]
      simp only [assoc, biproduct.ι_map_assoc, biproduct.ι_desc_assoc, biproduct.map_π,
        biproduct.lift_π_assoc, biproduct.lift_π]
      split_ifs <;> simp }

private lemma elemSumMap_id (Y : M₂) : elemSumMap (M₁ := M₁) (𝟙 Y) = 𝟙 (elemSumObj Y) := by
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  refine NatTrans.ext (funext fun m ↦ ?_)
  refine biproduct.hom_ext _ _ fun p ↦ ?_
  simp [elemSumMap]

private lemma elemSumMap_comp {Y₁ Y₂ Y₃ : M₂} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    elemSumMap (M₁ := M₁) (f ≫ g) = elemSumMap f ≫ elemSumMap g := by
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  refine NatTrans.ext (funext fun m ↦ ?_)
  refine biproduct.hom_ext _ _ fun p ↦ ?_
  simp [elemSumMap]

private lemma elemSumMap_add {Y Y' : M₂} (f g : Y ⟶ Y') :
    elemSumMap (M₁ := M₁) (f + g) = elemSumMap f + elemSumMap g := by
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  refine NatTrans.ext (funext fun m ↦ ?_)
  change biproduct.map (fun _ : elemIdx m ↦ f + g) =
    biproduct.map (fun _ : elemIdx m ↦ f) + biproduct.map (fun _ : elemIdx m ↦ g)
  refine biproduct.hom_ext _ _ fun p ↦ ?_
  simp [Preadditive.add_comp, Preadditive.comp_add]

/-- The generator `Q = ⨁ a, a.repr` of `M₁`. -/
private abbrev simpleSum : M₁ :=
  let _ : HasFiniteBiproducts M₁ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  ⨁ fun a : SimpleClasses M₁ ↦ a.repr

/-- Canonical embedding `F ⟶ elemSumObj (F.obj simpleSum)`. -/
private def elemUnit [IsFiniteSemisimpleCategory M₁]
    (F : M₁ ⥤ M₂) [F.Additive] [Functor.Linear ℂ F] :
    F ⟶ elemSumObj (F.obj (simpleSum (M₁ := M₁))) :=
  let _ : HasFiniteBiproducts M₁ := Abelian.hasFiniteBiproducts
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let _ := Classical.decEq (SimpleClasses M₁)
  let cbas (m : M₁) (a : SimpleClasses M₁) := finBasis ℂ (a.repr ⟶ m)
  { app := fun m ↦ biproduct.lift fun p : elemIdx m ↦
      F.map ((cbas m p.1).homDual p.2 ≫ biproduct.ι (fun a : SimpleClasses M₁ ↦ a.repr) p.1)
    naturality := fun {m₁ m₂} f ↦ biproduct.hom_ext _ _ fun q ↦ by
      dsimp [elemSumObj]
      rw [assoc, biproduct.lift_π, ← F.map_comp]
      have hd : (biproduct.desc fun p : elemIdx m₁ ↦ biproduct.lift fun q' : elemIdx m₂ ↦
            if h : p.1 = q'.1 then
              ((cbas m₂ q'.1).repr
                (eqToHom (congrArg SimpleClasses.repr h.symm) ≫
                  cbas m₁ p.1 p.2 ≫ f) q'.2) • 𝟙 (F.obj (simpleSum (M₁ := M₁)))
            else 0) ≫ biproduct.π (fun _ : elemIdx m₂ ↦ F.obj (simpleSum (M₁ := M₁))) q =
          biproduct.desc fun p : elemIdx m₁ ↦
            if h : p.1 = q.1 then
              ((cbas m₂ q.1).repr
                (eqToHom (congrArg SimpleClasses.repr h.symm) ≫
                  cbas m₁ p.1 p.2 ≫ f) q.2) • 𝟙 (F.obj (simpleSum (M₁ := M₁)))
            else 0 :=
        biproduct.hom_ext' _ _ fun p ↦ by
          rw [biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_desc]
      rw [assoc, hd, biproduct.lift_desc]
      rcases q with ⟨b, j⟩; dsimp only
      rw [Fintype.sum_sigma, Finset.sum_eq_single b]
      · simp only [dite_true, eqToHom_refl, id_comp, Linear.comp_smul, comp_id]
        simp_rw [← F.map_smul]
        rw [← F.map_sum]
        congr 1
        simp_rw [← Linear.smul_comp]
        rw [← Preadditive.sum_comp, ← assoc]
        congr 1
        have hrepr (i : Fin (finrank ℂ (b.repr ⟶ m₁))) :
            (cbas m₂ b).repr (cbas m₁ b i ≫ f) j =
              (cbas m₁ b).homDual.repr (f ≫ (cbas m₂ b).homDual j) i := by
          rw [Basis.homDual_repr, ← Basis.homPairing_homDual, homPairing_comp]
        simp_rw [hrepr]
        exact ((cbas m₁ b).homDual.sum_repr (f ≫ (cbas m₂ b).homDual j)).symm
      · intro a _ ha
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [ha]
      · simp }

/-- Canonical retraction `elemSumObj (F.obj simpleSum) ⟶ F`. -/
private def elemRetract
    (F : M₁ ⥤ M₂) [F.Additive] [Functor.Linear ℂ F] :
    elemSumObj (F.obj (simpleSum (M₁ := M₁))) ⟶ F :=
  let _ : HasFiniteBiproducts M₁ := Abelian.hasFiniteBiproducts
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let _ := Classical.decEq (SimpleClasses M₁)
  let cbas (m : M₁) (a : SimpleClasses M₁) := finBasis ℂ (a.repr ⟶ m)
  { app := fun m ↦ biproduct.desc fun p : elemIdx m ↦
      F.map (biproduct.π (fun a : SimpleClasses M₁ ↦ a.repr) p.1 ≫ cbas m p.1 p.2)
    naturality := fun {m₁ m₂} f ↦ biproduct.hom_ext' _ _ fun p ↦ by
      dsimp [elemSumObj]
      rw [biproduct.ι_desc_assoc, biproduct.ι_desc_assoc, ← F.map_comp, biproduct.lift_desc]
      rcases p with ⟨a, i⟩; dsimp only
      rw [Fintype.sum_sigma, Finset.sum_eq_single a]
      · simp only [dite_true, eqToHom_refl, id_comp, Linear.smul_comp]
        simp_rw [← F.map_smul]
        rw [← F.map_sum]
        congr 1
        simp_rw [← Linear.comp_smul]
        rw [assoc, ← Preadditive.comp_sum]
        congr 1
        exact (cbas m₂ a).sum_repr (cbas m₁ a i ≫ f)
      · intro b _ hb
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Ne.symm hb]
      · simp }

private lemma elemUnit_comp_elemRetract [IsFiniteSemisimpleCategory M₁]
    (F : M₁ ⥤ M₂) [F.Additive] [Functor.Linear ℂ F] :
    elemUnit F ≫ elemRetract F = 𝟙 F := by
  let _ : HasFiniteBiproducts M₁ := Abelian.hasFiniteBiproducts
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let cbas (m : M₁) (a : SimpleClasses M₁) := finBasis ℂ (a.repr ⟶ m)
  ext m
  dsimp [elemUnit, elemRetract, elemSumObj]
  rw [biproduct.lift_desc]
  simp only [← F.map_comp, assoc, biproduct.ι_π_self_assoc]
  rw [← F.map_sum, Fintype.sum_sigma, sum_sum_homDual_comp_eq_id (k := ℂ) m (cbas m), F.map_id]

private lemma elemUnit_naturality [IsFiniteSemisimpleCategory M₁]
    {F G : M₁ ⥤ M₂} [F.Additive] [Functor.Linear ℂ F] [G.Additive] [Functor.Linear ℂ G]
    (τ : F ⟶ G) :
    τ ≫ elemUnit G = elemUnit F ≫ elemSumMap (τ.app (simpleSum (M₁ := M₁))) := by
  let _ : HasFiniteBiproducts M₁ := Abelian.hasFiniteBiproducts
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  refine NatTrans.ext (funext fun m ↦ ?_)
  dsimp [elemUnit, elemSumMap]
  refine biproduct.hom_ext _ _ fun p ↦ ?_
  simp only [assoc, biproduct.lift_π, biproduct.map_π, biproduct.lift_π_assoc, τ.naturality]

end ElemSum

section SemisimpleAndFinite

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [RigidCategory B] [PivotalCategory B]
  [Simple (𝟙_ B)] [Finite (SimpleClasses B)] [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)]
variable {M₁ : Type u₂} [Category.{v₂} M₁] [Abelian M₁] [Linear ℂ M₁]
  [IsFiniteSemisimpleCategory M₁] [Finite (SimpleClasses M₁)]
  [∀ X Y : M₁, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalLeftAction B M₁]
variable {M₂ : Type u₃} [Category.{v₃} M₂] [Abelian M₂] [Linear ℂ M₂]
  [IsFiniteSemisimpleCategory M₂] [Finite (SimpleClasses M₂)]
  [∀ X Y : M₂, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalLeftAction B M₂]

/-- Evaluation of a module functor at `simpleSum`. -/
private abbrev evalSimpleSum :
    LeftLinearFunctor B M₁ M₂ ⥤ M₂ :=
  LeftLinearFunctor.forgetToFunctor ⋙ (evaluation M₁ M₂).obj (simpleSum (M₁ := M₁))

/-- The functor `M₂ ⥤ LeftLinearFunctor B M₁ M₂` sending `Y` to `avgFunctor (elemSumObj Y)`. -/
private abbrev avgElemFunctor
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂) :
    M₂ ⥤ LeftLinearFunctor B M₁ M₂ where
  obj Y := LeftLinearFunctor.avgFunctor hb₁ hb₂ (elemSumObj Y)
  map g := LeftLinearFunctor.avgMap hb₁ hb₂ (elemSumMap g)
  map_id Y :=
    (congrArg (LeftLinearFunctor.avgMap hb₁ hb₂) (elemSumMap_id (M₁ := M₁) Y)).trans
      (LeftLinearFunctor.avgMap_id hb₁ hb₂ (elemSumObj Y))
  map_comp f g :=
    (congrArg (LeftLinearFunctor.avgMap hb₁ hb₂) (elemSumMap_comp (M₁ := M₁) f g)).trans
      (LeftLinearFunctor.avgMap_comp hb₁ hb₂ (elemSumMap f) (elemSumMap g))

end SemisimpleAndFinite

end CategoryTheory

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Category Limits MonoidalCategory MonoidalLeftAction Module TauCeti HasRightDual

section SemisimpleAndFinite

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [RigidCategory B] [PivotalCategory B]
  [Simple (𝟙_ B)] [Finite (SimpleClasses B)] [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)]
variable {M₁ : Type u₂} [Category.{v₂} M₁] [Abelian M₁] [Linear ℂ M₁]
  [IsFiniteSemisimpleCategory M₁] [Finite (SimpleClasses M₁)]
  [∀ X Y : M₁, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalLeftAction B M₁]
variable {M₂ : Type u₃} [Category.{v₃} M₂] [Abelian M₂] [Linear ℂ M₂]
  [IsFiniteSemisimpleCategory M₂] [Finite (SimpleClasses M₂)]
  [∀ X Y : M₂, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalLeftAction B M₂]

omit [Finite (SimpleClasses M₂)] [∀ X Y : M₂, FiniteDimensional ℂ (X ⟶ Y)] in
/-- The category `LeftLinearFunctor B M₁ M₂` of strong left `B`-module functors is finite
semisimple whenever `B` is a complex pivotal fusion category and `M₁, M₂` are finite semisimple
`ℂ`-linear abelian module categories with finitely many simple classes and bilinear actions. -/
theorem LeftLinearFunctor.isFiniteSemisimpleCategory
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
    IsFiniteSemisimpleCategory (LeftLinearFunctor B M₁ M₂) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let _ := LeftLinearFunctor.additive_forgetToFunctor (B := B) (M₁ := M₁) (M₂ := M₂) hb₂
  let _ := LeftLinearFunctor.preservesFiniteLimits_forget (B := B) (M₁ := M₁) (M₂ := M₂)
  let _ : (evalSimpleSum (B := B) (M₁ := M₁) (M₂ := M₂)).Additive := inferInstance
  let _ : PreservesFiniteLimits (evalSimpleSum (B := B) (M₁ := M₁) (M₂ := M₂)) :=
    comp_preservesFiniteLimits LeftLinearFunctor.forgetToFunctor
      ((evaluation M₁ M₂).obj (simpleSum (M₁ := M₁)))
  let G : M₂ ⥤ LeftLinearFunctor B M₁ M₂ := avgElemFunctor hb₁ hb₂
  let i : 𝟭 (LeftLinearFunctor B M₁ M₂) ⟶
      evalSimpleSum (B := B) (M₁ := M₁) (M₂ := M₂) ⋙ G :=
    { app := fun F ↦
        let _ := leftLinearFunctor_additive hb₁ hb₂ F
        let _ := leftLinearFunctor_linear hb₁ hb₂ F
        LeftLinearFunctor.avgUnit hb₁ hb₂ F ≫
          LeftLinearFunctor.avgMap hb₁ hb₂ (elemUnit F.toFunctor)
      naturality := fun {F F'} τ ↦ by
        let _ := leftLinearFunctor_additive hb₁ hb₂ F
        let _ := leftLinearFunctor_linear hb₁ hb₂ F
        let _ := leftLinearFunctor_additive hb₁ hb₂ F'
        let _ := leftLinearFunctor_linear hb₁ hb₂ F'
        change τ ≫ LeftLinearFunctor.avgUnit hb₁ hb₂ F' ≫
            LeftLinearFunctor.avgMap hb₁ hb₂ (elemUnit F'.toFunctor) =
          (LeftLinearFunctor.avgUnit hb₁ hb₂ F ≫
            LeftLinearFunctor.avgMap hb₁ hb₂ (elemUnit F.toFunctor)) ≫
            LeftLinearFunctor.avgMap hb₁ hb₂ (elemSumMap (τ.hom.app (simpleSum (M₁ := M₁))))
        rw [← assoc, LeftLinearFunctor.avgUnit_naturality hb₁ hb₂ τ, assoc,
          ← LeftLinearFunctor.avgMap_comp, elemUnit_naturality τ.hom,
          LeftLinearFunctor.avgMap_comp, assoc] }
  let _ (F : LeftLinearFunctor B M₁ M₂) : IsSplitMono (i.app F) := by
    let _ := leftLinearFunctor_additive hb₁ hb₂ F
    let _ := leftLinearFunctor_linear hb₁ hb₂ F
    refine IsSplitMono.mk'
      ⟨LeftLinearFunctor.avgMap hb₁ hb₂ (elemRetract F.toFunctor) ≫
        LeftLinearFunctor.avgRetract hb₁ hb₂ F, ?_⟩
    change (LeftLinearFunctor.avgUnit hb₁ hb₂ F ≫
          LeftLinearFunctor.avgMap hb₁ hb₂ (elemUnit F.toFunctor)) ≫
        LeftLinearFunctor.avgMap hb₁ hb₂ (elemRetract F.toFunctor) ≫
        LeftLinearFunctor.avgRetract hb₁ hb₂ F = 𝟙 F
    rw [assoc, ← assoc (LeftLinearFunctor.avgMap hb₁ hb₂ (elemUnit F.toFunctor)),
      ← LeftLinearFunctor.avgMap_comp, elemUnit_comp_elemRetract,
      LeftLinearFunctor.avgMap_id, id_comp, LeftLinearFunctor.avgUnit_comp_avgRetract]
  exact IsFiniteSemisimpleCategory.of_natTrans
    (evalSimpleSum (B := B) (M₁ := M₁) (M₂ := M₂)) G i

/-- The category `LeftLinearFunctor B M₁ M₂` has finitely many simple isomorphism classes. -/
theorem LeftLinearFunctor.finite_simpleClasses
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.isFiniteSemisimpleCategory (B := B) (M₁ := M₁) (M₂ := M₂) hb₁ hb₂
    Finite (SimpleClasses (LeftLinearFunctor B M₁ M₂)) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.isFiniteSemisimpleCategory (B := B) (M₁ := M₁) (M₂ := M₂) hb₁ hb₂
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let _ := Fintype.ofFinite (SimpleClasses M₂)
  let G : M₂ ⥤ LeftLinearFunctor B M₁ M₂ := avgElemFunctor hb₁ hb₂
  let _ : G.Additive := ⟨fun {Y Y'} f g ↦
    (congrArg (LeftLinearFunctor.avgMap hb₁ hb₂) (elemSumMap_add (M₁ := M₁) f g)).trans
      (LeftLinearFunctor.avgMap_add hb₁ hb₂ (elemSumMap f) (elemSumMap g))⟩
  refine finite_simpleClasses_of_forall_simple_exists_hom_ne_zero
    (fun T : SimpleClasses M₂ ↦ G.obj T.repr) fun F _ ↦ ?_
  let _ := leftLinearFunctor_additive hb₁ hb₂ F
  let _ := leftLinearFunctor_linear hb₁ hb₂ F
  let iF : F ⟶ LeftLinearFunctor.avgFunctor hb₁ hb₂
      (elemSumObj (F.toFunctor.obj (simpleSum (M₁ := M₁)))) :=
    LeftLinearFunctor.avgUnit hb₁ hb₂ F ≫ LeftLinearFunctor.avgMap hb₁ hb₂ (elemUnit F.toFunctor)
  have hiF_ne : iF ≠ 0 := by
    intro h0
    have h1 : iF ≫
        LeftLinearFunctor.avgMap hb₁ hb₂ (elemRetract F.toFunctor) ≫
        LeftLinearFunctor.avgRetract hb₁ hb₂ F = 𝟙 F := by
      dsimp only [iF]
      rw [assoc, ← assoc (LeftLinearFunctor.avgMap hb₁ hb₂ (elemUnit F.toFunctor)),
        ← LeftLinearFunctor.avgMap_comp, elemUnit_comp_elemRetract,
        LeftLinearFunctor.avgMap_id, id_comp, LeftLinearFunctor.avgUnit_comp_avgRetract]
    rw [h0, zero_comp] at h1
    exact CategoryTheory.id_ne_zero F h1.symm
  let b (T : SimpleClasses M₂) := finBasis ℂ (T.repr ⟶ F.toFunctor.obj (simpleSum (M₁ := M₁)))
  have hdecomp : iF = ∑ T : SimpleClasses M₂, ∑ j,
      iF ≫ G.map ((b T).homDual j) ≫ G.map (b T j) := by
    conv_lhs => rw [← comp_id iF, ← G.map_id,
      ← sum_sum_homDual_comp_eq_id (k := ℂ) (F.toFunctor.obj (simpleSum (M₁ := M₁))) b]
    simp only [G.map_sum, Preadditive.comp_sum, G.map_comp]
  by_contra! hall
  apply hiF_ne
  rw [hdecomp]
  refine Finset.sum_eq_zero fun T _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← assoc, hall T (iF ≫ G.map ((b T).homDual j)), zero_comp]

omit [IsFiniteSemisimpleCategory M₂] [Finite (SimpleClasses M₂)]
  [∀ X Y : M₂, FiniteDimensional ℂ (X ⟶ Y)] in
/-- When both `M₁` and `M₂` contain nonzero objects, `LeftLinearFunctor B M₁ M₂` contains a
nonzero object. -/
theorem LeftLinearFunctor.exists_nonzero
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (hM₁ : ∃ m₁ : M₁, ¬IsZero m₁) (hM₂ : ∃ m₂ : M₂, ¬IsZero m₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
    ∃ F : LeftLinearFunctor B M₁ M₂, ¬IsZero F := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ := Fintype.ofFinite (SimpleClasses M₁)
  let _ : HasFiniteBiproducts M₂ := Abelian.hasFiniteBiproducts
  obtain ⟨m₁, hm₁⟩ := hM₁
  obtain ⟨m₂, hm₂⟩ := hM₂
  obtain ⟨a₀, ha₀, _, _⟩ := exists_simple_hom_ne_zero hm₁
  let _ := ha₀
  refine ⟨LeftLinearFunctor.avgFunctor hb₁ hb₂ (elemSumObj m₂), fun hZ ↦ hm₂ ?_⟩
  have hid : (𝟙 (LeftLinearFunctor.avgFunctor hb₁ hb₂ (elemSumObj m₂))) = 0 := hZ.eq_of_src _ _
  have hid_app :
      𝟙 ((LeftLinearFunctor.avgFunctor hb₁ hb₂ (elemSumObj m₂)).toFunctor.obj a₀) = 0 := by
    have h := congrArg (fun τ : LeftLinearFunctor.avgFunctor hb₁ hb₂ (elemSumObj m₂) ⟶
      LeftLinearFunctor.avgFunctor hb₁ hb₂ (elemSumObj m₂) ↦ τ.hom.app a₀) hid
    simpa using h
  let S₀ : SimpleClasses B := SimpleClasses.classOf (𝟙_ B)
  let e₀ : S₀.repr ≅ 𝟙_ B := SimpleClasses.classOfReprIso (𝟙_ B)
  let e₀d : rightDual S₀.repr ≅ 𝟙_ B :=
    (e₀.rightAdjointMate.symm) ≪≫ rightDualIso HasRightDual.exact exactPairingUnit
  let isoObj := LeftLinearFunctor.avgFunctorObjIso hb₁ hb₂ (elemSumObj m₂) a₀
  have hS₀_zero : 𝟙 (rightDual S₀.repr ⊙ₗ (elemSumObj (M₁ := M₁) m₂).obj (S₀.repr ⊙ₗ a₀)) = 0 := by
    have h := congrArg (fun f ↦
      biproduct.ι (fun S : SimpleClasses B ↦
        rightDual S.repr ⊙ₗ (elemSumObj (M₁ := M₁) m₂).obj (S.repr ⊙ₗ a₀)) S₀ ≫
        isoObj.inv ≫ f ≫ isoObj.hom ≫
      biproduct.π (fun S : SimpleClasses B ↦
        rightDual S.repr ⊙ₗ (elemSumObj (M₁ := M₁) m₂).obj (S.repr ⊙ₗ a₀)) S₀) hid_app
    simpa [isoObj] using h
  let isoAct :
      rightDual S₀.repr ⊙ₗ (elemSumObj (M₁ := M₁) m₂).obj (S₀.repr ⊙ₗ a₀) ≅
        (elemSumObj (M₁ := M₁) m₂).obj (S₀.repr ⊙ₗ a₀) :=
    (actionRight B ((elemSumObj (M₁ := M₁) m₂).obj (S₀.repr ⊙ₗ a₀))).mapIso e₀d ≪≫ λₗ _
  have hElem_zero : 𝟙 (⨁ fun _ : elemIdx (S₀.repr ⊙ₗ a₀) ↦ m₂) = 0 := by
    have h := congrArg (fun f ↦ isoAct.inv ≫ f ≫ isoAct.hom) hS₀_zero
    simpa using h
  let c₀ : SimpleClasses M₁ := SimpleClasses.classOf a₀
  let isoA : c₀.repr ≅ S₀.repr ⊙ₗ a₀ :=
    SimpleClasses.classOfReprIso a₀ ≪≫ (λₗ a₀).symm ≪≫ (actionRight B a₀).mapIso e₀.symm
  have hpos : 0 < finrank ℂ (c₀.repr ⟶ S₀.repr ⊙ₗ a₀) := by
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨isoA.hom, fun h ↦ ?_⟩
    have h0 : 𝟙 c₀.repr = 0 := by rw [← isoA.hom_inv_id, h, zero_comp]
    exact CategoryTheory.id_ne_zero c₀.repr h0
  let p₀ : elemIdx (S₀.repr ⊙ₗ a₀) := ⟨c₀, ⟨0, hpos⟩⟩
  have hm₂_id : 𝟙 m₂ = 0 := by
    have h := congrArg (fun f ↦ biproduct.ι (fun _ : elemIdx (S₀.repr ⊙ₗ a₀) ↦ m₂) p₀ ≫ f ≫
      biproduct.π (fun _ : elemIdx (S₀.repr ⊙ₗ a₀) ↦ m₂) p₀) hElem_zero
    simpa using h
  exact (IsZero.iff_id_eq_zero m₂).2 hm₂_id

omit [Finite (SimpleClasses M₂)] [∀ X Y : M₂, FiniteDimensional ℂ (X ⟶ Y)] in
/-- When both `M₁` and `M₂` contain nonzero objects, `LeftLinearFunctor B M₁ M₂` contains a
simple object. -/
theorem LeftLinearFunctor.exists_simple
    (hb₁ : IsBilinearLeftAction ℂ B M₁) (hb₂ : IsBilinearLeftAction ℂ B M₂)
    (hM₁ : ∃ m₁ : M₁, ¬IsZero m₁) (hM₂ : ∃ m₂ : M₂, ¬IsZero m₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
    ∃ F : LeftLinearFunctor B M₁ M₂, Simple F := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.abelianOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.isFiniteSemisimpleCategory (B := B) (M₁ := M₁) (M₂ := M₂) hb₁ hb₂
  obtain ⟨F, hF⟩ := LeftLinearFunctor.exists_nonzero (B := B) hb₁ hb₂ hM₁ hM₂
  obtain ⟨S, hS, _, _⟩ := exists_simple_hom_ne_zero hF
  exact ⟨S, hS⟩

end SemisimpleAndFinite

end PaperLib.CategoryTheory
