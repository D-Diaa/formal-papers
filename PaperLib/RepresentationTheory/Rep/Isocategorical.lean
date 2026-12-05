module

public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Isocategorical Monoids, Drinfeld Centers, and Categorical Rigidity of Finite Abelian Groups

This module formalizes isocategorical monoids and groups over commutative rings and fields,
monoidally invertible objects in monoidal and representation categories, braided equivalences of
Drinfeld centers, induced character-group isomorphisms, categorical rigidity of finite abelian
groups over algebraically closed fields of characteristic zero, and character weight projectors.

## Main declarations

* `CategoryTheory.MonoidalCategory.IsMonoidallyInvertible`,
  `CategoryTheory.Functor.Monoidal.isMonoidallyInvertible_obj`,
  `CategoryTheory.Equivalence.isMonoidallyInvertible_functor_obj_iff`: monoidal invertibility API.
* `CategoryTheory.Center.mkIsoOfIso`, `CategoryTheory.Center.mapHalfBraidingIso`,
  `CategoryTheory.Center.mapHalfBraiding`, `CategoryTheory.Center.mapEquivFunctor`,
  `CategoryTheory.Center.mapEquivalence`: braided monoidal equivalence `Center C ≌ Center D`.
* `Action.instMonoidalRes`, `FDRep.resEquiv`, `FDRep.AreIsocategorical`,
  `FDRep.AreIsocategorical.exists_braided_centerEquivalence`: restriction equivalence and
  isocategoricality of monoids over `R`.
* `FDRep.ofLinearCharacterTensorIso`, `FDRep.ofLinearCharacterOneIso`,
  `FDRep.isMonoidallyInvertible_iff_finrank_eq_one`,
  `FDRep.isMonoidallyInvertible_iff_existsUnique_linearCharacter`, `FDRep.charGroupMulEquiv`:
  invertible representations and induced character-group isomorphism `(G →* kˣ) ≃* (H →* kˣ)`.
* `FDRep.areIsocategorical_iff_nonempty_mulEquiv_of_comm`,
  `FDRep.not_areIsocategorical_multiplicativeZModSix_dihedralThree`,
  `FDRep.areIsocategorical_multiplicativeZModSix_prod`: categorical rigidity of finite abelian
  groups and nontrivial order-`6` witnesses.
* `Representation.charWeightProjector`, `Representation.sum_charWeightProjector`: isotypic weight
  projectors bridged to `TauCeti.charIdempotent`.
-/

public section

section MonoidallyInvertible
universe v₁ v₂ u₁ u₂
namespace CategoryTheory.MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- An object `X` in a monoidal category `C` is *monoidally invertible* if `∃ Y, X ⊗ Y ≅ 𝟙_ C`. -/
def IsMonoidallyInvertible (X : C) : Prop := ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C)

/-- Unfolding equivalence for `CategoryTheory.MonoidalCategory.IsMonoidallyInvertible`. -/
@[simp, grind =] theorem isMonoidallyInvertible_iff {X : C} :
    IsMonoidallyInvertible X ↔ ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) := Iff.rfl

/-- The monoidal unit `𝟙_ C` is monoidally invertible via the left unitor `𝟙_ C ⊗ 𝟙_ C ≅ 𝟙_ C`. -/
theorem IsMonoidallyInvertible.tensorUnit : IsMonoidallyInvertible (𝟙_ C) := ⟨𝟙_ C, ⟨λ_ (𝟙_ C)⟩⟩

/-- Monoidal invertibility transfers forward along any isomorphism in `C`. -/
theorem IsMonoidallyInvertible.of_iso {X X' : C} (e : X ≅ X') (h : IsMonoidallyInvertible X) :
    IsMonoidallyInvertible X' := let ⟨Y, ⟨i⟩⟩ := h; ⟨Y, ⟨whiskerRightIso e.symm Y ≪≫ i⟩⟩

/-- Isomorphic objects in a monoidal category have equivalent monoidal invertibility. -/
theorem isMonoidallyInvertible_congr {X X' : C} (e : X ≅ X') :
    IsMonoidallyInvertible X ↔ IsMonoidallyInvertible X' :=
  ⟨IsMonoidallyInvertible.of_iso e, IsMonoidallyInvertible.of_iso e.symm⟩

end CategoryTheory.MonoidalCategory
namespace CategoryTheory
open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Every strong monoidal functor `F : C ⥤ D` preserves monoidally invertible objects. -/
theorem Functor.Monoidal.isMonoidallyInvertible_obj (F : C ⥤ D) [F.Monoidal] {X : C}
    (hX : IsMonoidallyInvertible X) : IsMonoidallyInvertible (F.obj X) :=
  let ⟨Y, ⟨i⟩⟩ := hX
  ⟨F.obj Y, ⟨Functor.Monoidal.μIso F X Y ≪≫ F.mapIso i ≪≫ (Functor.Monoidal.εIso F).symm⟩⟩

/-- A strong monoidal equivalence `E : C ≌ D` preserves and reflects monoidal invertibility. -/
theorem Equivalence.isMonoidallyInvertible_functor_obj_iff (E : C ≌ D) [E.functor.Monoidal]
    {X : C} : IsMonoidallyInvertible (E.functor.obj X) ↔ IsMonoidallyInvertible X := by
  refine ⟨fun h ↦ ?_, Functor.Monoidal.isMonoidallyInvertible_obj E.functor⟩
  let _ : E.inverse.Monoidal := E.inverseMonoidal
  exact (Functor.Monoidal.isMonoidallyInvertible_obj E.inverse h).of_iso (E.unitIso.app X).symm

end CategoryTheory
end MonoidallyInvertible
section DrinfeldCenter
universe v₁ v₂ u₁ u₂
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
namespace CategoryTheory.Center

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Isomorphism in `Center C` from an underlying isomorphism commuting with half-braidings. -/
@[expose] def mkIsoOfIso {X Y : Center C} (i : X.1 ≅ Y.1)
    (comm : ∀ U : C, (i.hom ▷ U) ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ (U ◁ i.hom)) : X ≅ Y where
  hom := ⟨i.hom, comm⟩
  inv := ⟨i.inv, fun U ↦ by
    rcases X with ⟨X₀, bX⟩; rcases Y with ⟨Y₀, bY⟩
    change (i.inv ▷ U) ≫ (bX.β U).hom = (bY.β U).hom ≫ (U ◁ i.inv)
    have hc : (i.hom ▷ U) ≫ (bY.β U).hom = (bX.β U).hom ≫ (U ◁ i.hom) := comm U
    rw [← cancel_epi (i.hom ▷ U), ← comp_whiskerRight_assoc, i.hom_inv_id, id_whiskerRight,
      Category.id_comp, reassoc_of% hc, ← whiskerLeft_comp, i.hom_inv_id,
      whiskerLeft_id, Category.comp_id]⟩
  hom_inv_id := by ext; exact i.hom_inv_id
  inv_hom_id := by ext; exact i.inv_hom_id

/-- Underlying forward morphism of `CategoryTheory.Center.mkIsoOfIso`. -/
@[simp, grind =] theorem mkIsoOfIso_hom_f {X Y : Center C} (i : X.1 ≅ Y.1) (comm) :
    (mkIsoOfIso i comm).hom.f = i.hom := rfl

/-- Underlying inverse morphism of `CategoryTheory.Center.mkIsoOfIso`. -/
@[simp, grind =] theorem mkIsoOfIso_inv_f {X Y : Center C} (i : X.1 ≅ Y.1) (comm) :
    (mkIsoOfIso i comm).inv.f = i.inv := rfl

private theorem halfBraiding_monoidal_of_iso {Y : D} (β : ∀ V : D, Y ⊗ V ≅ V ⊗ Y)
    (hnat : ∀ {V₁ V₂ : D} (f : V₁ ⟶ V₂), (Y ◁ f) ≫ (β V₂).hom = (β V₁).hom ≫ (f ▷ Y))
    {U₁ U₂ V₁ V₂ : D} (i₁ : U₁ ≅ V₁) (i₂ : U₂ ≅ V₂)
    (hU : (β (U₁ ⊗ U₂)).hom = (α_ Y U₁ U₂).inv ≫ ((β U₁).hom ▷ U₂) ≫ (α_ U₁ Y U₂).hom ≫
      (U₁ ◁ (β U₂).hom) ≫ (α_ U₁ U₂ Y).inv) :
    (β (V₁ ⊗ V₂)).hom = (α_ Y V₁ V₂).inv ≫ ((β V₁).hom ▷ V₂) ≫ (α_ V₁ Y V₂).hom ≫
      (V₁ ◁ (β V₂).hom) ≫ (α_ V₁ V₂ Y).inv := by
  rw [← cancel_epi (Y ◁ (i₁.hom ⊗ₘ i₂.hom)), hnat (i₁.hom ⊗ₘ i₂.hom), hU]
  simp only [tensorHom_def, whiskerLeft_comp_assoc, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, ← associator_inv_naturality_middle,
    ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc U₁, ← hnat i₂.hom,
    whiskerLeft_comp_assoc U₁, whisker_exchange_assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← hnat i₁.hom, comp_whiskerRight_assoc, ← associator_inv_naturality_right_assoc,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc Y,
    whisker_exchange, whiskerLeft_comp_assoc Y]

private theorem comm_halfBraiding_of_functor {C₀ : Type u₁} [Category.{v₁} C₀] (E : C₀ ≌ D)
    {Y₁ Y₂ : D} (b₁ : HalfBraiding Y₁) (b₂ : HalfBraiding Y₂) (g : Y₁ ⟶ Y₂)
    (hU : ∀ U : C₀, (g ▷ E.functor.obj U) ≫ (b₂.β (E.functor.obj U)).hom =
      (b₁.β (E.functor.obj U)).hom ≫ (E.functor.obj U ◁ g)) (V : D) :
    (g ▷ V) ≫ (b₂.β V).hom = (b₁.β V).hom ≫ (V ◁ g) := by
  let cu : E.functor.obj (E.inverse.obj V) ⟶ V := (E.counitIso.app V).hom
  have : Epi (Y₁ ◁ cu) := inferInstance
  rw [← cancel_epi (Y₁ ◁ cu), whisker_exchange_assoc, b₂.naturality cu,
    reassoc_of% (hU (E.inverse.obj V)), b₁.naturality_assoc cu, ← whisker_exchange]

section MonoidalEquiv

variable (E : C ≌ D) [E.functor.Monoidal]

/-- Half-braiding isomorphism `E.functor.obj X ⊗ V ≅ V ⊗ E.functor.obj X` transported along `E`. -/
@[expose] noncomputable def mapHalfBraidingIso {X : C} (b : HalfBraiding X) (V : D) :
    E.functor.obj X ⊗ V ≅ V ⊗ E.functor.obj X :=
  whiskerLeftIso (E.functor.obj X) (E.counitIso.app V).symm ≪≫
    Functor.Monoidal.μIso E.functor X (E.inverse.obj V) ≪≫
    E.functor.mapIso (b.β (E.inverse.obj V)) ≪≫
    (Functor.Monoidal.μIso E.functor (E.inverse.obj V) X).symm ≪≫
    whiskerRightIso (E.counitIso.app V) (E.functor.obj X)

/-- Defining formula for `CategoryTheory.Center.mapHalfBraidingIso`. -/
theorem mapHalfBraidingIso_def {X : C} (b : HalfBraiding X) (V : D) :
    mapHalfBraidingIso E b V = whiskerLeftIso (E.functor.obj X) (E.counitIso.app V).symm ≪≫
      Functor.Monoidal.μIso E.functor X (E.inverse.obj V) ≪≫
      E.functor.mapIso (b.β (E.inverse.obj V)) ≪≫
      (Functor.Monoidal.μIso E.functor (E.inverse.obj V) X).symm ≪≫
      whiskerRightIso (E.counitIso.app V) (E.functor.obj X) := rfl

/-- Naturality of `CategoryTheory.Center.mapHalfBraidingIso`. -/
theorem mapHalfBraidingIso_hom_naturality {X : C} (b : HalfBraiding X) {V₁ V₂ : D}
    (f : V₁ ⟶ V₂) : (E.functor.obj X ◁ f) ≫ (mapHalfBraidingIso E b V₂).hom =
      (mapHalfBraidingIso E b V₁).hom ≫ (f ▷ E.functor.obj X) := by
  have hcinv : f ≫ (E.counitIso.app V₂).inv =
      (E.counitIso.app V₁).inv ≫ E.functor.map (E.inverse.map f) := E.counitIso.inv.naturality f
  have hchom : E.functor.map (E.inverse.map f) ≫ (E.counitIso.app V₂).hom =
      (E.counitIso.app V₁).hom ≫ f := E.counitIso.hom.naturality f
  simp only [mapHalfBraidingIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_inv,
    whiskerRightIso_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, hcinv, whiskerLeft_comp_assoc, μ_natural_right_assoc,
    ← E.functor.map_comp_assoc, b.naturality, E.functor.map_comp_assoc, ← δ_natural_left_assoc,
    ← comp_whiskerRight, hchom, comp_whiskerRight]

/-- Evaluation of `CategoryTheory.Center.mapHalfBraidingIso` on objects in the essential image of
`E.functor`. -/
@[simp, grind =] theorem mapHalfBraidingIso_app_functor {X : C} (b : HalfBraiding X) (U : C) :
    (mapHalfBraidingIso E b (E.functor.obj U)).hom =
      μ E.functor X U ≫ E.functor.map (b.β U).hom ≫ δ E.functor U X := by
  let uHom : U ⟶ E.inverse.obj (E.functor.obj U) := (E.unitIso.app U).hom
  let cuHom : E.functor.obj (E.inverse.obj (E.functor.obj U)) ⟶ E.functor.obj U :=
    (E.counitIso.app (E.functor.obj U)).hom
  have htri : E.functor.map uHom ≫ cuHom = 𝟙 (E.functor.obj U) := E.functor_unitIso_comp U
  have hcu : (E.counitIso.app (E.functor.obj U)).inv = E.functor.map uHom := by
    rw [← cancel_mono cuHom, Iso.inv_hom_id]; exact htri.symm
  simp only [mapHalfBraidingIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_inv,
    whiskerRightIso_hom, hcu]
  change (E.functor.obj X ◁ E.functor.map uHom) ≫ _ ≫ _ ≫ _ ≫ (cuHom ▷ E.functor.obj X) = _
  rw [μ_natural_right_assoc, ← E.functor.map_comp_assoc, b.naturality,
    E.functor.map_comp_assoc, ← δ_natural_left_assoc, ← comp_whiskerRight,
    htri, id_whiskerRight, Category.comp_id]

/-- Hexagon coherence of `CategoryTheory.Center.mapHalfBraidingIso`. -/
theorem mapHalfBraidingIso_monoidal {X : C} (b : HalfBraiding X) (V₁ V₂ : D) :
    (mapHalfBraidingIso E b (V₁ ⊗ V₂)).hom =
      (α_ (E.functor.obj X) V₁ V₂).inv ≫ ((mapHalfBraidingIso E b V₁).hom ▷ V₂) ≫
        (α_ V₁ (E.functor.obj X) V₂).hom ≫ (V₁ ◁ (mapHalfBraidingIso E b V₂).hom) ≫
        (α_ V₁ V₂ (E.functor.obj X)).inv := by
  refine halfBraiding_monoidal_of_iso (mapHalfBraidingIso E b)
    (mapHalfBraidingIso_hom_naturality E b) (E.counitIso.app V₁) (E.counitIso.app V₂) ?_
  dsimp only [Functor.comp_obj]; set U₁ := E.inverse.obj V₁; set U₂ := E.inverse.obj V₂
  rw [← cancel_mono (μ E.functor U₁ U₂ ▷ E.functor.obj X),
    ← mapHalfBraidingIso_hom_naturality E b (μ E.functor U₁ U₂),
    mapHalfBraidingIso_app_functor E b (U₁ ⊗ U₂), mapHalfBraidingIso_app_functor E b U₁,
    mapHalfBraidingIso_app_functor E b U₂, b.monoidal U₁ U₂]
  simp only [Functor.map_comp, Category.assoc]
  rw [whiskerLeft_μ_comp_μ_assoc E.functor X U₁ U₂]
  simp only [Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  rw [← cancel_mono (μ E.functor (U₁ ⊗ U₂) X)]
  simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  rw [μ_whiskerRight_comp_μ E.functor U₁ U₂ X]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_comp_assoc, comp_whiskerRight_assoc]
  rw [← comp_whiskerRight_assoc (μ E.functor X U₁) (δ E.functor X U₁),
    Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc (E.functor.obj X) (μ E.functor U₁ U₂),
    Functor.Monoidal.μ_δ, whiskerLeft_id, Category.id_comp]

/-- Half-braiding on `E.functor.obj X` transported along `E : C ≌ D`. -/
@[expose] noncomputable def mapHalfBraiding {X : C} (b : HalfBraiding X) :
    HalfBraiding (E.functor.obj X) where
  β := mapHalfBraidingIso E b
  monoidal := mapHalfBraidingIso_monoidal E b
  naturality := mapHalfBraidingIso_hom_naturality E b

/-- Component isomorphism of `CategoryTheory.Center.mapHalfBraiding`. -/
@[simp, grind =] theorem mapHalfBraiding_β {X : C} (b : HalfBraiding X) (V : D) :
    (mapHalfBraiding E b).β V = mapHalfBraidingIso E b V := rfl

/-- Morphism compatibility of `CategoryTheory.Center.mapHalfBraiding`. -/
theorem mapHalfBraiding_comm {X₁ X₂ : C} {b₁ : HalfBraiding X₁} {b₂ : HalfBraiding X₂}
    {f : X₁ ⟶ X₂} (hf : ∀ U : C, (f ▷ U) ≫ (b₂.β U).hom = (b₁.β U).hom ≫ (U ◁ f)) (V : D) :
    (E.functor.map f ▷ V) ≫ ((mapHalfBraiding E b₂).β V).hom =
      ((mapHalfBraiding E b₁).β V).hom ≫ (V ◁ E.functor.map f) :=
  comm_halfBraiding_of_functor E (mapHalfBraiding E b₁) (mapHalfBraiding E b₂) (E.functor.map f)
    (fun U ↦ by
      rw [mapHalfBraiding_β, mapHalfBraiding_β, mapHalfBraidingIso_app_functor,
        mapHalfBraidingIso_app_functor, μ_natural_left_assoc, ← E.functor.map_comp_assoc,
        hf U, E.functor.map_comp_assoc, ← δ_natural_right, Category.assoc, Category.assoc]) V

/-- Functor `Center C ⥤ Center D` induced on Drinfeld centers by `E : C ≌ D`. -/
@[expose, simps] noncomputable def mapEquivFunctor : Center C ⥤ Center D where
  obj X := ⟨E.functor.obj X.1, mapHalfBraiding E X.2⟩
  map {X Y} f :=
    { f := E.functor.map f.f
      comm := fun V ↦ by
        rcases X with ⟨_, _⟩; rcases Y with ⟨_, _⟩; exact mapHalfBraiding_comm E f.comm V }
  map_id X := by rcases X with ⟨_, _⟩; ext; exact E.functor.map_id _
  map_comp {X Y Z} f g := by
    rcases X with ⟨_, _⟩; rcases Y with ⟨_, _⟩; rcases Z with ⟨_, _⟩
    ext; exact E.functor.map_comp f.f g.f

/-- Defining equation for `CategoryTheory.Center.mapEquivFunctor` on objects. -/
theorem mapEquivFunctor_obj_def (X : Center C) :
    (mapEquivFunctor E).obj X = ⟨E.functor.obj X.1, mapHalfBraiding E X.2⟩ := rfl

private theorem mapEquivFunctor_ε_comm (V : D) :
    (ε E.functor ▷ V) ≫ (((mapEquivFunctor E).obj (𝟙_ (Center C))).2.β V).hom =
      ((𝟙_ (Center D)).2.β V).hom ≫ (V ◁ ε E.functor) := by
  let bC : HalfBraiding (𝟙_ C) := { β := fun U ↦ λ_ U ≪≫ (ρ_ U).symm }
  let bD : HalfBraiding (𝟙_ D) := { β := fun W ↦ λ_ W ≪≫ (ρ_ W).symm }
  exact comm_halfBraiding_of_functor E bD (mapHalfBraiding E bC) (ε E.functor) (fun U ↦ by
    rw [mapHalfBraiding_β, mapHalfBraidingIso_app_functor]
    change (ε E.functor ▷ E.functor.obj U) ≫ μ E.functor (𝟙_ C) U ≫
        E.functor.map ((λ_ U).hom ≫ (ρ_ U).inv) ≫ δ E.functor U (𝟙_ C) =
      ((λ_ (E.functor.obj U)).hom ≫ (ρ_ (E.functor.obj U)).inv) ≫ (E.functor.obj U ◁ ε E.functor)
    rw [Functor.map_comp, Category.assoc, ← Functor.LaxMonoidal.left_unitality_assoc,
      ← Functor.LaxMonoidal.right_unitality_inv]
    simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]) V

private theorem mapEquivFunctor_μ_comm (X Y : Center C) (V : D) :
    (μ E.functor X.1 Y.1 ▷ V) ≫ (((mapEquivFunctor E).obj (X ⊗ Y)).2.β V).hom =
      (((mapEquivFunctor E).obj X ⊗ (mapEquivFunctor E).obj Y).2.β V).hom ≫
        (V ◁ μ E.functor X.1 Y.1) := by
  rcases X with ⟨X₀, bX⟩; rcases Y with ⟨Y₀, bY⟩
  let bXY : HalfBraiding (X₀ ⊗ Y₀) := (Center.tensorObj ⟨X₀, bX⟩ ⟨Y₀, bY⟩).2
  let bEXY : HalfBraiding (E.functor.obj X₀ ⊗ E.functor.obj Y₀) :=
    (Center.tensorObj ⟨E.functor.obj X₀, mapHalfBraiding E bX⟩
      ⟨E.functor.obj Y₀, mapHalfBraiding E bY⟩).2
  exact comm_halfBraiding_of_functor E bEXY (mapHalfBraiding E bXY) (μ E.functor X₀ Y₀)
    (fun U ↦ by
      rw [mapHalfBraiding_β, mapHalfBraidingIso_app_functor]
      have hbXY : (bXY.β U).hom = (α_ X₀ Y₀ U).hom ≫ (X₀ ◁ (bY.β U).hom) ≫
          (α_ X₀ U Y₀).inv ≫ ((bX.β U).hom ▷ Y₀) ≫ (α_ U X₀ Y₀).hom := rfl
      have hbEXY : (bEXY.β (E.functor.obj U)).hom =
          (α_ (E.functor.obj X₀) (E.functor.obj Y₀) (E.functor.obj U)).hom ≫
            (E.functor.obj X₀ ◁ (mapHalfBraidingIso E bY (E.functor.obj U)).hom) ≫
            (α_ (E.functor.obj X₀) (E.functor.obj U) (E.functor.obj Y₀)).inv ≫
            ((mapHalfBraidingIso E bX (E.functor.obj U)).hom ▷ E.functor.obj Y₀) ≫
            (α_ (E.functor.obj U) (E.functor.obj X₀) (E.functor.obj Y₀)).hom := rfl
      rw [hbXY, hbEXY]; simp only [Functor.map_comp, Category.assoc]
      rw [mapHalfBraidingIso_app_functor E bX U, mapHalfBraidingIso_app_functor E bY U,
        Functor.LaxMonoidal.associativity_assoc E.functor X₀ Y₀ U]
      simp only [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator_inv,
        Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator, Category.assoc,
        Functor.Monoidal.μ_δ_assoc, whiskerLeft_comp_assoc, comp_whiskerRight_assoc,
        Functor.Monoidal.μ_δ, Category.comp_id]) V

/-- Strong monoidal structure on `CategoryTheory.Center.mapEquivFunctor E`. -/
noncomputable instance instMonoidalMapEquivFunctor : (mapEquivFunctor E).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := mkIsoOfIso (Functor.Monoidal.εIso E.functor) (by exact mapEquivFunctor_ε_comm E)
      μIso := fun X Y ↦ mkIsoOfIso (Functor.Monoidal.μIso E.functor X.1 Y.1)
        (by exact mapEquivFunctor_μ_comm E X Y)
      μIso_hom_natural_left := fun f Z ↦ by ext; exact μ_natural_left E.functor f.f Z.1
      μIso_hom_natural_right := fun Z f ↦ by ext; exact μ_natural_right E.functor Z.1 f.f
      associativity := fun X Y Z ↦ by
        ext; exact Functor.LaxMonoidal.associativity E.functor X.1 Y.1 Z.1
      left_unitality := fun X ↦ by ext; exact Functor.LaxMonoidal.left_unitality E.functor X.1
      right_unitality := fun X ↦ by ext; exact Functor.LaxMonoidal.right_unitality E.functor X.1 }

/-- Underlying unit constraint morphism of `CategoryTheory.Center.mapEquivFunctor`. -/
@[simp, grind =] theorem mapEquivFunctor_ε_f : (ε (mapEquivFunctor E)).f = ε E.functor := rfl

/-- Underlying tensor constraint morphism of `CategoryTheory.Center.mapEquivFunctor`. -/
@[simp, grind =] theorem mapEquivFunctor_μ_f (X Y : Center C) :
    (μ (mapEquivFunctor E) X Y).f = μ E.functor X.1 Y.1 := rfl

/-- Braided monoidal functor structure on `CategoryTheory.Center.mapEquivFunctor E`. -/
noncomputable instance instBraidedMapEquivFunctor : (mapEquivFunctor E).Braided :=
  Functor.Braided.mk fun X Y ↦ by
    apply Center.ext
    let X₀ : C := (Center.forget C).obj X; let Y₀ : C := (Center.forget C).obj Y
    let bX : HalfBraiding X₀ := X.2
    change μ E.functor X₀ Y₀ ≫ E.functor.map (bX.β Y₀).hom =
      (mapHalfBraidingIso E bX (E.functor.obj Y₀)).hom ≫ μ E.functor Y₀ X₀
    rw [mapHalfBraidingIso_app_functor E bX Y₀, Category.assoc, Category.assoc,
      Functor.Monoidal.δ_μ, Category.comp_id]

private theorem isMonoidal_of_inverseMonoidal :
    let _ : E.inverse.Monoidal := E.inverseMonoidal; E.IsMonoidal := by
  let _ : E.inverse.Monoidal := E.inverseMonoidal; refine ⟨?_, fun X Y ↦ ?_⟩
  · change E.toAdjunction.rightAdjointLaxMonoidal.ε = _
    simp [Adjunction.rightAdjointLaxMonoidal_ε, Adjunction.homEquiv_unit]
  · change E.toAdjunction.rightAdjointLaxMonoidal.μ X Y = _
    simp [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]

end MonoidalEquiv

private theorem unit_comm_center_aux (E : C ≌ D) [E.functor.Monoidal] [E.inverse.Monoidal]
    [E.IsMonoidal] (X : Center C) (U : C) :
    ((E.unitIso.app X.1).hom ▷ U) ≫
      (((mapEquivFunctor E.symm).obj ((mapEquivFunctor E).obj X)).2.β U).hom =
      (X.2.β U).hom ≫ (U ◁ (E.unitIso.app X.1).hom) := by
  rcases X with ⟨X₀, bX⟩
  let uX : X₀ ⟶ E.inverse.obj (E.functor.obj X₀) := E.unitIso.hom.app X₀
  let uU : U ⟶ E.inverse.obj (E.functor.obj U) := E.unitIso.hom.app U
  have : Mono (uU ▷ E.inverse.obj (E.functor.obj X₀)) := inferInstance
  change (uX ▷ U) ≫ (mapHalfBraidingIso E.symm (mapHalfBraiding E bX) U).hom =
    (bX.β U).hom ≫ (U ◁ uX)
  have h1 := mapHalfBraidingIso_hom_naturality E.symm (mapHalfBraiding E bX) uU
  have happ := mapHalfBraidingIso_app_functor E.symm (mapHalfBraiding E bX) (E.functor.obj U)
  dsimp only [Equivalence.symm_functor] at h1 happ
  rw [← cancel_mono (uU ▷ E.inverse.obj (E.functor.obj X₀)), Category.assoc, ← h1,
    ← whisker_exchange_assoc, ← tensorHom_def'_assoc, happ,
    mapHalfBraiding_β, mapHalfBraidingIso_app_functor E bX U]
  simp only [Category.assoc]
  have hu1 := (E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor X₀ U).symm
  have hu2 := E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor U X₀
  have hnat_u := E.unitIso.hom.naturality (bX.β U).hom
  dsimp only [Functor.id_map, Functor.comp_map] at hnat_u
  rw [reassoc_of% hu1]; simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, Functor.Monoidal.δ_μ, Functor.map_id, Category.id_comp,
    ← reassoc_of% hnat_u, reassoc_of% hu2, Functor.Monoidal.μ_δ, Category.comp_id,
    ← tensorHom_def']

section CenterEquivalence

variable (E : C ≌ D) [E.functor.Monoidal]

/-- Braided strong monoidal equivalence `Center C ≌ Center D` induced by `E : C ≌ D`. -/
@[expose] noncomputable def mapEquivalence : Center C ≌ Center D where
  functor := mapEquivFunctor E
  inverse := let _ : E.inverse.Monoidal := E.inverseMonoidal; mapEquivFunctor E.symm
  unitIso :=
    NatIso.ofComponents (fun X ↦ mkIsoOfIso (E.unitIso.app X.1) (by
      let _ : E.inverse.Monoidal := E.inverseMonoidal
      have _ : E.IsMonoidal := isMonoidal_of_inverseMonoidal E
      exact unit_comm_center_aux E X)) fun f ↦ by ext; exact E.unitIso.hom.naturality f.f
  counitIso :=
    NatIso.ofComponents (fun Y ↦ (mkIsoOfIso (E.symm.unitIso.app Y.1) (by
      let _ : E.inverse.Monoidal := E.inverseMonoidal
      have _ : E.IsMonoidal := isMonoidal_of_inverseMonoidal E
      exact unit_comm_center_aux E.symm Y)).symm) fun g ↦ by
        ext; exact E.counitIso.hom.naturality g.f
  functor_unitIso_comp X := by ext; exact E.functor_unitIso_comp ((Center.forget C).obj X)

/-- Forward functor of `CategoryTheory.Center.mapEquivalence`. -/
@[simp, grind =] theorem mapEquivalence_functor :
    (mapEquivalence E).functor = mapEquivFunctor E := rfl

/-- Forward and inverse functor characterization of `CategoryTheory.Center.mapEquivalence`. -/
theorem mapEquivalence_def : (mapEquivalence E).functor = mapEquivFunctor E ∧
    (mapEquivalence E).inverse =
      (let _ : E.inverse.Monoidal := E.inverseMonoidal; mapEquivFunctor E.symm) := ⟨rfl, rfl⟩

/-- Underlying unit isomorphism component of `CategoryTheory.Center.mapEquivalence`. -/
@[simp, grind =] theorem mapEquivalence_unitIso_hom_app_f (X : Center C) :
    ((mapEquivalence E).unitIso.hom.app X).f = (E.unitIso.app X.1).hom := rfl

/-- Underlying counit isomorphism component of `CategoryTheory.Center.mapEquivalence`. -/
@[simp, grind =] theorem mapEquivalence_counitIso_hom_app_f (Y : Center D) :
    ((mapEquivalence E).counitIso.hom.app Y).f = (E.counitIso.app Y.1).hom := rfl

/-- Strong monoidal structure on `(CategoryTheory.Center.mapEquivalence E).functor`. -/
noncomputable instance instMonoidalMapEquivalenceFunctor :
    (mapEquivalence E).functor.Monoidal := instMonoidalMapEquivFunctor E

/-- Braided monoidal functor structure on `(CategoryTheory.Center.mapEquivalence E).functor`. -/
noncomputable instance instBraidedMapEquivalenceFunctor :
    (mapEquivalence E).functor.Braided := instBraidedMapEquivFunctor E

end CenterEquivalence
end CategoryTheory.Center
end DrinfeldCenter
section Isocategorical
universe u v₁ v₂ v₃ v₄
open CategoryTheory MonoidalCategory

namespace Action

/-- Restriction `Action.res V f` along a monoid homomorphism `f : G →* H` is strict monoidal. -/
instance instMonoidalRes {V : Type*} [Category* V] [MonoidalCategory V]
    {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) : (Action.res V f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl (𝟙_ V)) fun g ↦ by
        change 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) ≫ ((𝟙_ (Action V H)).ρ (f g)).asHom; simp
      μIso := fun X Y ↦ Action.mkIso (Iso.refl (X.V ⊗ Y.V)) fun g ↦ by
        change ((X.ρ (f g)).asHom ⊗ₘ (Y.ρ (f g)).asHom) ≫ 𝟙 _ = 𝟙 _ ≫ ((X ⊗ Y).ρ (f g)).asHom
        simp
      μIso_hom_natural_left := fun _ _ ↦ by ext; dsimp [Action.res, Action.mkIso]; simp
      μIso_hom_natural_right := fun _ _ ↦ by ext; dsimp [Action.res, Action.mkIso]; simp
      associativity := fun _ _ _ ↦ by ext; dsimp [Action.res, Action.mkIso]; simp
      left_unitality := fun _ ↦ by ext; dsimp [Action.res, Action.mkIso]; simp
      right_unitality := fun _ ↦ by ext; dsimp [Action.res, Action.mkIso]; simp }

end Action

namespace FDRep
section Basic

variable (R : Type u) [CommRing R]

/-- Two monoids `G` and `H` are *isocategorical* over `R` if there exists an equivalence
`E : FDRep R G ≌ FDRep R H` whose forward functor is `R`-linear and strong monoidal. -/
def AreIsocategorical (G : Type v₁) [Monoid G] (H : Type v₂) [Monoid H] : Prop :=
  ∃ (E : FDRep R G ≌ FDRep R H) (_ : E.functor.Linear R), Nonempty E.functor.Monoidal

/-- Unfolding equivalence for `FDRep.AreIsocategorical`. -/
@[simp, grind =] theorem areIsocategorical_iff (G : Type v₁) [Monoid G] (H : Type v₂) [Monoid H] :
    AreIsocategorical R G H ↔
      ∃ (E : FDRep R G ≌ FDRep R H) (_ : E.functor.Linear R), Nonempty E.functor.Monoidal :=
  Iff.rfl

/-- Isocategoricality over `R` is reflexive. -/
theorem AreIsocategorical.refl (G : Type v₁) [Monoid G] : AreIsocategorical R G G :=
  ⟨CategoryTheory.Equivalence.refl, inferInstanceAs ((𝟭 (FDRep R G)).Linear R),
    ⟨inferInstanceAs (𝟭 (FDRep R G)).Monoidal⟩⟩

variable {G : Type v₁} [Monoid G] {H : Type v₂} [Monoid H]

/-- Restriction equivalence `FDRep R H ≌ FDRep R G` induced by a monoid isomorphism `φ : G ≃* H`. -/
@[expose] def resEquiv (φ : G ≃* H) : FDRep R H ≌ FDRep R G :=
  Action.resEquiv (FGModuleCat.{u} R) φ

/-- Defining equation for `FDRep.resEquiv`. -/
theorem resEquiv_def (φ : G ≃* H) : resEquiv R φ = Action.resEquiv (FGModuleCat.{u} R) φ := rfl

/-- Forward functor of `FDRep.resEquiv`. -/
@[simp, grind =] theorem resEquiv_functor (φ : G ≃* H) :
    (resEquiv R φ).functor = Action.res (FGModuleCat.{u} R) φ.toMonoidHom := rfl

/-- Inverse functor of `FDRep.resEquiv`. -/
@[simp, grind =] theorem resEquiv_inverse (φ : G ≃* H) :
    (resEquiv R φ).inverse = Action.res (FGModuleCat.{u} R) φ.symm.toMonoidHom := rfl

/-- Additivity of `(FDRep.resEquiv R φ).functor`. -/
instance instAdditiveResEquivFunctor (φ : G ≃* H) : (resEquiv R φ).functor.Additive :=
  inferInstanceAs (Action.res (FGModuleCat.{u} R) φ.toMonoidHom).Additive

/-- `R`-linearity of `(FDRep.resEquiv R φ).functor`. -/
instance instLinearResEquivFunctor (φ : G ≃* H) : (resEquiv R φ).functor.Linear R :=
  inferInstanceAs ((Action.res (FGModuleCat.{u} R) φ.toMonoidHom).Linear R)

/-- Strong monoidal structure on `(FDRep.resEquiv R φ).functor`. -/
instance instMonoidalResEquivFunctor (φ : G ≃* H) : (resEquiv R φ).functor.Monoidal :=
  Action.instMonoidalRes (V := FGModuleCat.{u} R) φ.toMonoidHom

variable {R}

/-- Construct `FDRep.AreIsocategorical R G H` from an `R`-linear strong monoidal equivalence. -/
theorem AreIsocategorical.of_equivalence (E : FDRep R G ≌ FDRep R H) [E.functor.Linear R]
    [E.functor.Monoidal] : AreIsocategorical R G H := ⟨E, inferInstance, ⟨inferInstance⟩⟩

/-- Isocategoricality over `R` is symmetric. -/
@[symm] theorem AreIsocategorical.symm (h : AreIsocategorical R G H) : AreIsocategorical R H G := by
  rcases h with ⟨E, _, ⟨_⟩⟩; let _ : E.inverse.Monoidal := E.inverseMonoidal
  exact ⟨E.symm, inferInstanceAs (E.inverse.Linear R), ⟨inferInstanceAs E.inverse.Monoidal⟩⟩

/-- Symmetry of `FDRep.AreIsocategorical` as a logical equivalence. -/
theorem areIsocategorical_comm : AreIsocategorical R G H ↔ AreIsocategorical R H G :=
  ⟨AreIsocategorical.symm, AreIsocategorical.symm⟩

/-- Isocategoricality over `R` is transitive. -/
@[trans] theorem AreIsocategorical.trans {K : Type v₃} [Monoid K] (h₁ : AreIsocategorical R G H)
    (h₂ : AreIsocategorical R H K) : AreIsocategorical R G K := by
  rcases h₁ with ⟨E₁, _, ⟨_⟩⟩; rcases h₂ with ⟨E₂, _, ⟨_⟩⟩
  exact ⟨E₁.trans E₂, inferInstanceAs ((E₁.functor ⋙ E₂.functor).Linear R),
    ⟨inferInstanceAs (E₁.functor ⋙ E₂.functor).Monoidal⟩⟩

variable (R) in
/-- Isomorphic monoids are isocategorical over any commutative ring `R`. -/
theorem AreIsocategorical.of_mulEquiv (φ : G ≃* H) : AreIsocategorical R G H :=
  AreIsocategorical.of_equivalence (resEquiv R φ.symm)

/-- Isocategorical monoids over `R` have braided-monoidally equivalent Drinfeld centers. -/
theorem AreIsocategorical.exists_braided_centerEquivalence (h : AreIsocategorical R G H) :
    ∃ (E : Center (FDRep R G) ≌ Center (FDRep R H)) (_ : E.functor.Monoidal),
      Nonempty E.functor.Braided :=
  let ⟨E, _, ⟨_⟩⟩ := h; ⟨Center.mapEquivalence E, inferInstance, ⟨inferInstance⟩⟩

end Basic

/-- Isocategoricality over `R` is invariant under monoid isomorphisms on both arguments. -/
theorem areIsocategorical_congr {R : Type u} [CommRing R]
    {G₁ : Type v₁} [Monoid G₁] {G₂ : Type v₂} [Monoid G₂]
    {H₁ : Type v₃} [Monoid H₁] {H₂ : Type v₄} [Monoid H₂] (eG : G₁ ≃* G₂) (eH : H₁ ≃* H₂) :
    AreIsocategorical R G₁ H₁ ↔ AreIsocategorical R G₂ H₂ :=
  ⟨fun h ↦ (AreIsocategorical.of_mulEquiv R eG.symm).trans
      (h.trans (AreIsocategorical.of_mulEquiv R eH)),
    fun h ↦ (AreIsocategorical.of_mulEquiv R eG).trans
      (h.trans (AreIsocategorical.of_mulEquiv R eH.symm))⟩

end FDRep
end Isocategorical
section PicardAndCharacterGroup
universe u v₁ v₂ v₃
open CategoryTheory MonoidalCategory
namespace FDRep
section CommRing

variable {R : Type u} [CommRing R] {G : Type v₁} [Monoid G]

/-- Canonical tensor isomorphism for `FDRep.ofLinearCharacter`. -/
noncomputable def ofLinearCharacterTensorIso (χ ψ : G →* Rˣ) :
    ofLinearCharacter χ ⊗ ofLinearCharacter ψ ≅ ofLinearCharacter (χ * ψ) :=
  tensorIso (eqToIso (ofLinearCharacter_def χ)) (eqToIso (ofLinearCharacter_def ψ)) ≪≫
    LinearEquiv.toFDRepIso (TensorProduct.lid R R) (fun g x ↦ TensorProduct.inductionOn x
      (fun a b ↦ by
        change TensorProduct.lid R R (TensorProduct.map (Representation.ofLinearCharacter χ g)
            (Representation.ofLinearCharacter ψ g) (a ⊗ₜ[R] b)) =
          Representation.ofLinearCharacter (χ * ψ) g (TensorProduct.lid R R (a ⊗ₜ[R] b))
        simp [Representation.ofLinearCharacter_apply, smul_eq_mul, mul_mul_mul_comm])
      fun _ _ hu hv ↦ by simp only [map_add, hu, hv]) ≪≫
    (eqToIso (ofLinearCharacter_def (χ * ψ))).symm

/-- Canonical isomorphism `ofLinearCharacter 1 ≅ 𝟙_ (FDRep R G)`. -/
noncomputable def ofLinearCharacterOneIso : ofLinearCharacter (1 : G →* Rˣ) ≅ 𝟙_ (FDRep R G) :=
  eqToIso (by rw [ofLinearCharacter_def, Representation.ofLinearCharacter_one]; rfl)

/-- Every character representation `FDRep.ofLinearCharacter χ` is monoidally invertible. -/
theorem isMonoidallyInvertible_ofLinearCharacter (χ : G →* Rˣ) :
    IsMonoidallyInvertible (ofLinearCharacter χ) :=
  ⟨ofLinearCharacter χ⁻¹, ⟨ofLinearCharacterTensorIso χ χ⁻¹ ≪≫
    eqToIso (congrArg ofLinearCharacter (by ext g; simp)) ≪≫ ofLinearCharacterOneIso⟩⟩

end CommRing
section FieldGroup

variable {k : Type u} [Field k] {G : Type v₁} [Group G] {H : Type v₂} [Group H]

private theorem finrank_eq_one_of_isMonoidallyInvertible {M : Type v₁} [Monoid M]
    {V : FDRep k M} (hV : IsMonoidallyInvertible V) : Module.finrank k V = 1 := by
  rcases hV with ⟨W, ⟨i⟩⟩
  have hvw : Module.finrank k (V ⊗ W : FDRep k M) = 1 :=
    (LinearEquiv.finrank_eq (isoToLinearEquiv i)).trans (Module.finrank_self k)
  exact (mul_eq_one.mp (Module.finrank_tensorProduct.symm.trans hvw)).1

private theorem exists_iso_ofLinearCharacter_of_finrank_eq_one {V : FDRep k G}
    (hfin : Module.finrank k V = 1) : ∃ χ : G →* kˣ, Nonempty (V ≅ ofLinearCharacter χ) := by
  have hirr : Representation.IsIrreducible V.ρ :=
    Representation.isIrreducible_of_finrank_eq_one V.ρ hfin
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hfin
  choose c hc using fun g : G ↦ hspan (V.ρ g v)
  have hact (g : G) (w : V) : V.ρ g w = c g • w := by
    obtain ⟨a, rfl⟩ := hspan w; rw [map_smul, ← hc g, smul_comm]
  have hone : c 1 = 1 := smul_left_injective k hv (by simp [hc 1])
  have hmul (g₁ g₂ : G) : c (g₁ * g₂) = c g₁ * c g₂ := smul_left_injective k hv <| by
    calc c (g₁ * g₂) • v = V.ρ (g₁ * g₂) v := hc (g₁ * g₂)
      _ = V.ρ g₁ (V.ρ g₂ v) := by rw [map_mul, mul_apply_eq_comp]
      _ = V.ρ g₁ (c g₂ • v) := by rw [hc g₂]
      _ = (c g₁ * c g₂) • v := by rw [map_smul, ← hc g₁, smul_smul, mul_comm]
  let χ : G →* kˣ := MonoidHom.toHomUnits { toFun := c, map_one' := hone, map_mul' := hmul }
  have hρ : ∀ g : G, V.ρ g = (χ g : k) • (1 : Module.End k V) := fun g ↦
    LinearMap.ext fun w ↦ by simpa [χ] using hact g w
  obtain ⟨e⟩ := (Representation.IsIrreducible.nonempty_equiv_ofLinearCharacter_iff hirr χ).mpr hρ
  exact ⟨χ, ⟨LinearEquiv.toFDRepIso (X := V) (Y := of (Representation.ofLinearCharacter χ))
    e.toLinearEquiv (fun g x ↦ LinearMap.congr_fun (e.isIntertwining' g) x) ≪≫
    (eqToIso (ofLinearCharacter_def χ)).symm⟩⟩

/-- Over a field `k` and a group `G`, `Module.finrank k V = 1` iff `V` is isomorphic to
`FDRep.ofLinearCharacter χ` for a unique `χ : G →* kˣ`. -/
theorem finrank_eq_one_iff_existsUnique_linearCharacter {V : FDRep k G} :
    Module.finrank k V = 1 ↔ ∃! χ : G →* kˣ, Nonempty (V ≅ ofLinearCharacter χ) := by
  refine ⟨fun hfin ↦ ?_, fun ⟨χ, ⟨i⟩, _⟩ ↦ ?_⟩
  · obtain ⟨χ, ⟨i⟩⟩ := exists_iso_ofLinearCharacter_of_finrank_eq_one hfin
    exact ⟨χ, ⟨i⟩, fun ψ ⟨j⟩ ↦ (nonempty_iso_ofLinearCharacter_iff ψ χ).mp ⟨j.symm ≪≫ i⟩⟩
  · exact (LinearEquiv.finrank_eq (isoToLinearEquiv i)).trans (finrank_ofLinearCharacter χ)

/-- Over a field `k` and a group `G`, `V : FDRep k G` is monoidally invertible iff
`Module.finrank k V = 1`. -/
theorem isMonoidallyInvertible_iff_finrank_eq_one {V : FDRep k G} :
    IsMonoidallyInvertible V ↔ Module.finrank k V = 1 := by
  refine ⟨finrank_eq_one_of_isMonoidallyInvertible, fun hfin ↦ ?_⟩
  obtain ⟨χ, ⟨i⟩⟩ := exists_iso_ofLinearCharacter_of_finrank_eq_one hfin
  exact (isMonoidallyInvertible_ofLinearCharacter χ).of_iso i.symm

/-- Over a field `k` and a group `G`, `V : FDRep k G` is monoidally invertible iff `V` is
isomorphic to `FDRep.ofLinearCharacter χ` for a unique `χ : G →* kˣ`. -/
theorem isMonoidallyInvertible_iff_existsUnique_linearCharacter {V : FDRep k G} :
    IsMonoidallyInvertible V ↔ ∃! χ : G →* kˣ, Nonempty (V ≅ ofLinearCharacter χ) :=
  isMonoidallyInvertible_iff_finrank_eq_one.trans finrank_eq_one_iff_existsUnique_linearCharacter

variable (k) in
/-- Non-vacuity witness: `FDRep k (Multiplicative (ZMod 6))` contains both monoidally invertible
and non-monoidally-invertible representations over any field `k`. -/
theorem exists_isMonoidallyInvertible_and_not :
    (∃ V : FDRep k (Multiplicative (ZMod 6)), IsMonoidallyInvertible V) ∧
      (∃ W : FDRep k (Multiplicative (ZMod 6)), ¬ IsMonoidallyInvertible W) := by
  refine ⟨⟨ofLinearCharacter 1, isMonoidallyInvertible_ofLinearCharacter 1⟩,
    ⟨of (Representation.trivial k (Multiplicative (ZMod 6)) (Fin 2 → k)), ?_⟩⟩
  rw [isMonoidallyInvertible_iff_finrank_eq_one]
  change Module.finrank k (Fin 2 → k) ≠ 1; simp

private theorem existsUnique_charImage (E : FDRep k G ≌ FDRep k H) [E.functor.Monoidal]
    (χ : G →* kˣ) :
    ∃! ψ : H →* kˣ, Nonempty (E.functor.obj (ofLinearCharacter χ) ≅ ofLinearCharacter ψ) :=
  isMonoidallyInvertible_iff_existsUnique_linearCharacter.mp
    (Functor.Monoidal.isMonoidallyInvertible_obj E.functor
      (isMonoidallyInvertible_ofLinearCharacter χ))

private theorem choose_charImage_eq_iff (E : FDRep k G ≌ FDRep k H) [E.functor.Monoidal]
    (χ : G →* kˣ) (ψ : H →* kˣ) : (existsUnique_charImage E χ).choose = ψ ↔
      Nonempty (E.functor.obj (ofLinearCharacter χ) ≅ ofLinearCharacter ψ) :=
  ⟨fun h ↦ h ▸ (existsUnique_charImage E χ).choose_spec.1,
    fun h ↦ ((existsUnique_charImage E χ).choose_spec.2 ψ h).symm⟩

/-- Group isomorphism `(G →* kˣ) ≃* (H →* kˣ)` on linear character groups induced by any strong
monoidal equivalence `E : FDRep k G ≌ FDRep k H` over a field `k`. -/
noncomputable def charGroupMulEquiv (E : FDRep k G ≌ FDRep k H) [E.functor.Monoidal] :
    (G →* kˣ) ≃* (H →* kˣ) where
  toFun χ := (existsUnique_charImage E χ).choose
  invFun ψ := let _ : E.inverse.Monoidal := E.inverseMonoidal
    (existsUnique_charImage E.symm ψ).choose
  left_inv χ := by
    let _ : E.inverse.Monoidal := E.inverseMonoidal; rw [choose_charImage_eq_iff]
    obtain ⟨i⟩ := (existsUnique_charImage E χ).choose_spec.1
    exact ⟨(E.symm.functor.mapIso i).symm ≪≫ (E.unitIso.app (ofLinearCharacter χ)).symm⟩
  right_inv ψ := by
    let _ : E.inverse.Monoidal := E.inverseMonoidal; rw [choose_charImage_eq_iff]
    obtain ⟨j⟩ := (existsUnique_charImage E.symm ψ).choose_spec.1
    exact ⟨(E.functor.mapIso j).symm ≪≫ E.counitIso.app (ofLinearCharacter ψ)⟩
  map_mul' χ₁ χ₂ := by
    rw [choose_charImage_eq_iff]
    obtain ⟨i₁⟩ := (existsUnique_charImage E χ₁).choose_spec.1
    obtain ⟨i₂⟩ := (existsUnique_charImage E χ₂).choose_spec.1
    exact ⟨E.functor.mapIso (ofLinearCharacterTensorIso χ₁ χ₂).symm ≪≫
      (Functor.Monoidal.μIso E.functor (ofLinearCharacter χ₁) (ofLinearCharacter χ₂)).symm ≪≫
      tensorIso i₁ i₂ ≪≫ ofLinearCharacterTensorIso _ _⟩

/-- Defining characterization of `FDRep.charGroupMulEquiv`. -/
theorem charGroupMulEquiv_spec (E : FDRep k G ≌ FDRep k H) [E.functor.Monoidal] (χ : G →* kˣ) :
    Nonempty (E.functor.obj (ofLinearCharacter χ) ≅ ofLinearCharacter (charGroupMulEquiv E χ)) :=
  (existsUnique_charImage E χ).choose_spec.1

/-- Uniqueness characterization of `FDRep.charGroupMulEquiv E χ`. -/
theorem charGroupMulEquiv_eq_iff (E : FDRep k G ≌ FDRep k H) [E.functor.Monoidal]
    (χ : G →* kˣ) (ψ : H →* kˣ) : charGroupMulEquiv E χ = ψ ↔
      Nonempty (E.functor.obj (ofLinearCharacter χ) ≅ ofLinearCharacter ψ) :=
  choose_charImage_eq_iff E χ ψ

/-- Inversion formula for `FDRep.charGroupMulEquiv`. -/
@[simp] theorem charGroupMulEquiv_symm (E : FDRep k G ≌ FDRep k H) [E.functor.Monoidal] :
    (charGroupMulEquiv E).symm =
      (let _ : E.inverse.Monoidal := E.inverseMonoidal; charGroupMulEquiv E.symm) := by ext; rfl

/-- Inverse characterization of `FDRep.charGroupMulEquiv`. -/
theorem charGroupMulEquiv_symm_spec (E : FDRep k G ≌ FDRep k H) [E.functor.Monoidal]
    (ψ : H →* kˣ) : Nonempty (E.inverse.obj (ofLinearCharacter ψ) ≅
      ofLinearCharacter ((charGroupMulEquiv E).symm ψ)) := by
  let _ : E.inverse.Monoidal := E.inverseMonoidal; rw [charGroupMulEquiv_symm]
  exact charGroupMulEquiv_spec E.symm ψ

/-- `FDRep.charGroupMulEquiv` on the identity equivalence is the identity isomorphism. -/
@[simp] theorem charGroupMulEquiv_refl :
    charGroupMulEquiv (CategoryTheory.Equivalence.refl : FDRep k G ≌ FDRep k G) =
      MulEquiv.refl (G →* kˣ) := by
  refine MulEquiv.ext fun χ ↦ ?_
  rw [charGroupMulEquiv_eq_iff, MulEquiv.refl_apply]; exact ⟨Iso.refl _⟩

/-- Functoriality of `FDRep.charGroupMulEquiv` under composition of strong monoidal equivalences. -/
theorem charGroupMulEquiv_trans {K : Type v₃} [Group K]
    (E₁ : FDRep k G ≌ FDRep k H) [E₁.functor.Monoidal]
    (E₂ : FDRep k H ≌ FDRep k K) [E₂.functor.Monoidal] :
    charGroupMulEquiv (E₁.trans E₂) =
      (charGroupMulEquiv E₁).trans (charGroupMulEquiv E₂) := by
  refine MulEquiv.ext fun χ ↦ ?_; rw [charGroupMulEquiv_eq_iff]
  obtain ⟨i₁⟩ := charGroupMulEquiv_spec E₁ χ
  obtain ⟨i₂⟩ := charGroupMulEquiv_spec E₂ (charGroupMulEquiv E₁ χ)
  exact ⟨E₂.functor.mapIso i₁ ≪≫ i₂⟩

/-- Evaluation of `FDRep.charGroupMulEquiv` on a restriction equivalence `FDRep.resEquiv`. -/
@[simp] theorem charGroupMulEquiv_resEquiv (φ : G ≃* H) (χ : H →* kˣ) :
    charGroupMulEquiv (resEquiv k φ) χ = χ.comp φ.toMonoidHom := by
  rw [charGroupMulEquiv_eq_iff, resEquiv_functor, actionRes_obj_ofLinearCharacter]
  exact ⟨Iso.refl _⟩

/-- Isocategorical groups over any field `k` have isomorphic linear character groups. -/
theorem AreIsocategorical.nonempty_charGroupMulEquiv (h : AreIsocategorical k G H) :
    Nonempty ((G →* kˣ) ≃* (H →* kˣ)) := let ⟨E, _, ⟨_⟩⟩ := h; ⟨charGroupMulEquiv E⟩

end FieldGroup
end FDRep
end PicardAndCharacterGroup
section AbelianCategoricalRigidity
universe u v₁ v₂
open CategoryTheory MonoidalCategory
open scoped MonoidAlgebra
namespace FDRep

/-- Over an algebraically closed field `k`, simple objects of `FDRep k G` for commutative `G` are
one-dimensional. -/
theorem finrank_eq_one_of_simple_of_comm {k : Type u} [Field k] [IsAlgClosed k]
    {G : Type v₁} [CommGroup G] (X : FDRep k G) [Simple X] : Module.finrank k X = 1 :=
  have hirr : Representation.IsIrreducible X.ρ := isIrreducible_of_simple X
  @Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative G k X _ _ _ _ X.ρ hirr _ _ _

/-- Over an algebraically closed field `k`, simple objects of `FDRep k G` for commutative `G` are
monoidally invertible. -/
theorem isMonoidallyInvertible_of_simple_of_comm {k : Type u} [Field k] [IsAlgClosed k]
    {G : Type v₁} [CommGroup G] (X : FDRep k G) [Simple X] : IsMonoidallyInvertible X :=
  isMonoidallyInvertible_iff_finrank_eq_one.mpr (finrank_eq_one_of_simple_of_comm X)

private theorem end_comm_of_finrank_eq_one {k : Type u} [Field k] {W : Type*}
    [AddCommGroup W] [Module k W] (hW : Module.finrank k W = 1)
    (f g : Module.End k W) (w : W) : f (g w) = g (f w) := by
  obtain ⟨v, _, hspan⟩ := finrank_eq_one_iff'.mp hW
  obtain ⟨a, ha⟩ := hspan (f v); obtain ⟨b, hb⟩ := hspan (g v); obtain ⟨c, rfl⟩ := hspan w
  calc f (g (c • v)) = c • f (b • v) := by rw [map_smul, ← hb, map_smul]
    _ = (c * b * a) • v := by rw [map_smul, ← ha, smul_smul, smul_smul]
    _ = (c * a * b) • v := by rw [mul_right_comm]
    _ = g (f (c • v)) := by rw [map_smul, ← ha, map_smul, map_smul, ← hb, smul_smul, smul_smul]

private theorem mul_comm_of_forall_simple_finrank_eq_one {k : Type u} [Field k] [CharZero k]
    {H : Type v₂} [Group H] [Finite H]
    (hsimple : ∀ (Y : FDRep k H) [Simple Y], Module.finrank k Y = 1) (x y : H) :
    x * y = y * x := by
  have : NeZero (Nat.card H : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ : Fintype H := Fintype.ofFinite H
  let ρH : Representation k H k[H] := Representation.leftRegular k H
  let Usub : Submodule k k[H] :=
    ⨅ (a : H) (b : H) (g : H), LinearMap.ker (ρH (a * b * g) - ρH (b * a * g))
  let U : Subrepresentation ρH :=
    { toSubmodule := Usub
      apply_mem_toSubmodule := fun h v hv ↦ by
        simp only [Usub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
          sub_eq_zero] at hv ⊢
        intro a b g; simpa only [mul_assoc, map_mul, mul_apply_eq_comp] using hv a b (g * h) }
  have hatom : ∀ τ : Subrepresentation ρH, IsAtom τ → τ ≤ U := by
    intro τ hτ
    have hirr : Representation.IsIrreducible τ.toRepresentation :=
      Representation.isIrreducible_toRepresentation_of_isAtom hτ
    have heqv := ofShrinkEquiv τ.toRepresentation
    have hirrShrink : Representation.IsIrreducible (ofShrink τ.toRepresentation).ρ :=
      Representation.isIrreducible_of_linearEquiv heqv.symm.toLinearEquiv
        (fun g w ↦ LinearMap.congr_fun (heqv.symm.isIntertwining' g) w) hirr
    have : Simple (ofShrink τ.toRepresentation) := @simple_of_isIrreducible k H _ _ _ hirrShrink
    have hfin : Module.finrank k τ.toSubmodule = 1 := by
      rw [← finrank_ofShrink τ.toRepresentation]; exact hsimple (ofShrink τ.toRepresentation)
    intro v hv; change v ∈ Usub
    simp only [Usub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    intro a b g
    let u : τ.toSubmodule := ⟨ρH g v, τ.apply_mem_toSubmodule g hv⟩
    have hval : ρH a (ρH b (ρH g v)) = ρH b (ρH a (ρH g v)) :=
      congrArg Subtype.val (end_comm_of_finrank_eq_one hfin (τ.toRepresentation a)
        (τ.toRepresentation b) u)
    simpa only [map_mul, mul_apply_eq_comp] using hval
  obtain ⟨C, hUC⟩ := exists_isCompl U
  have hCbot : C = ⊥ := by
    by_contra hCne
    obtain ⟨τ, hτC, hτatom⟩ := Representation.exists_isAtom_le hCne
    exact hτatom.1 (le_bot_iff.mp (hUC.disjoint (hatom τ hτatom) hτC))
  have hUtop : U = ⊤ := top_unique (by rw [← hUC.sup_eq_top, hCbot, sup_bot_eq])
  have hmem : MonoidAlgebra.single (1 : H) (1 : k) ∈ Usub := by
    change MonoidAlgebra.single (1 : H) (1 : k) ∈ U; rw [hUtop]; trivial
  simp only [Usub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hmem
  have hxy := hmem x y 1
  simp only [mul_one, ρH, Representation.leftRegular, Representation.ofMulAction_single,
    smul_eq_mul, mul_one] at hxy
  exact MonoidAlgebra.single_left_injective one_ne_zero hxy

/-- Over `[IsAlgClosed k] [CharZero k]`, any finite group `H` isocategorical to a commutative group
`G` is commutative. -/
theorem mul_comm_of_areIsocategorical_of_comm {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type v₁} [CommGroup G] {H : Type v₂} [Group H] [Finite H]
    (hGH : AreIsocategorical k G H) (x y : H) : x * y = y * x := by
  rcases hGH with ⟨E, _, ⟨_⟩⟩
  refine mul_comm_of_forall_simple_finrank_eq_one (k := k) (fun Y _ ↦ ?_) x y
  have : Simple (E.inverse.obj Y) := simple_obj E.inverse Y
  have hinvG : IsMonoidallyInvertible (E.inverse.obj Y) :=
    isMonoidallyInvertible_of_simple_of_comm (E.inverse.obj Y)
  have hinvH : IsMonoidallyInvertible Y :=
    (Functor.Monoidal.isMonoidallyInvertible_obj E.functor hinvG).of_iso (E.counitIso.app Y)
  exact isMonoidallyInvertible_iff_finrank_eq_one.mp hinvH

/-- **Categorical rigidity of finite abelian groups**: over `[IsAlgClosed k] [CharZero k]`, a
finite abelian group `G` and any finite group `H` are isocategorical iff `G ≃* H`. -/
theorem areIsocategorical_iff_nonempty_mulEquiv_of_comm
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type v₁} [CommGroup G] [Finite G] {H : Type v₂} [Group H] [Finite H] :
    AreIsocategorical k G H ↔ Nonempty (G ≃* H) := by
  refine ⟨fun hGH ↦ ?_, fun ⟨φ⟩ ↦ AreIsocategorical.of_mulEquiv k φ⟩
  let instCommH : CommGroup H := { ‹Group H› with
    mul_comm := mul_comm_of_areIsocategorical_of_comm hGH }
  have hexpG : NeZero ((Monoid.exponent G : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hexpH : NeZero ((@Monoid.exponent H instCommH.toMonoid : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨eG⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G k
  obtain ⟨eH⟩ := @CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H k instCommH ‹Finite H›
    _ (@IsSepClosed.hasEnoughRootsOfUnity k _ _ hexpH inferInstance)
  obtain ⟨eChar⟩ := hGH.nonempty_charGroupMulEquiv
  exact ⟨eG.symm.trans (eChar.trans eH)⟩

/-- Equal-order witness: `Multiplicative (ZMod 6)` and `DihedralGroup 3` both have order `6`, yet
are not isocategorical over any algebraically closed field `k` of characteristic zero. -/
theorem not_areIsocategorical_multiplicativeZModSix_dihedralThree
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    Fintype.card (Multiplicative (ZMod 6)) = 6 ∧ Fintype.card (DihedralGroup 3) = 6 ∧
      ¬ AreIsocategorical k (Multiplicative (ZMod 6)) (DihedralGroup 3) := by
  refine ⟨by simp, by simp [DihedralGroup.card], ?_⟩
  rw [areIsocategorical_iff_nonempty_mulEquiv_of_comm]; rintro ⟨e⟩
  have hnc : (DihedralGroup.r 1 : DihedralGroup 3) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide
  exact hnc (e.symm.injective (by rw [map_mul, map_mul, mul_comm]))

/-- Positive nontrivial witness: `Multiplicative (ZMod 6)` and `Multiplicative (ZMod 2 × ZMod 3)`
are isocategorical over every commutative ring `R`. -/
theorem areIsocategorical_multiplicativeZModSix_prod (R : Type u) [CommRing R] :
    Nontrivial (Multiplicative (ZMod 6)) ∧
      AreIsocategorical R (Multiplicative (ZMod 6)) (Multiplicative (ZMod 2 × ZMod 3)) :=
  ⟨by have : Fact (1 < 6) := ⟨by decide⟩; infer_instance,
    AreIsocategorical.of_mulEquiv R
      (AddEquiv.toMultiplicative (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toAddEquiv)⟩

end FDRep
end AbelianCategoricalRigidity
section CharacterWeightProjectors
namespace Representation

variable {k : Type*} [Field k] {A : Type*} [Fintype A]
  {M : Type*} [AddCommMonoid M] [Module k M]

/-- The `φ`-isotypic character weight projector
`(#A)⁻¹ • ∑ a : A, φ(a)⁻¹ • ρ(a) : Module.End k M` associated to `ρ` and `φ : A →* kˣ`. -/
noncomputable def charWeightProjector [Monoid A] (ρ : Representation k A M) (φ : A →* kˣ) :
    Module.End k M := (Fintype.card A : k)⁻¹ • ∑ a : A, (((φ a)⁻¹ : kˣ) : k) • ρ a

/-- Defining formula for `Representation.charWeightProjector`. -/
theorem charWeightProjector_def [Monoid A] (ρ : Representation k A M) (φ : A →* kˣ) :
    charWeightProjector ρ φ = (Fintype.card A : k)⁻¹ • ∑ a : A, (((φ a)⁻¹ : kˣ) : k) • ρ a :=
  (rfl)

/-- Pointwise evaluation of `Representation.charWeightProjector`. -/
@[simp, grind =] theorem charWeightProjector_apply [Monoid A] (ρ : Representation k A M)
    (φ : A →* kˣ) (m : M) : charWeightProjector ρ φ m =
      (Fintype.card A : k)⁻¹ • ∑ a : A, (((φ a)⁻¹ : kˣ) : k) • ρ a m := by
  simp [charWeightProjector_def, LinearMap.sum_apply]

/-- For a finite group `A`, `Representation.charWeightProjector ρ φ` is the action of
`TauCeti.charIdempotent φ` under `ρ.asAlgebraHom`. -/
theorem charWeightProjector_eq_asAlgebraHom_charIdempotent [Group A]
    (ρ : Representation k A M) (φ : A →* kˣ) :
    charWeightProjector ρ φ = ρ.asAlgebraHom (TauCeti.charIdempotent φ) := by
  rw [TauCeti.charIdempotent_eq_sum, map_smul, map_sum]
  simp [charWeightProjector_def, Nat.card_eq_fintype_card, Ring.inverse_eq_inv']

/-- Equivariance of the `φ`-weight projector: `ρ(a₀) ∘ₗ P_φ = φ(a₀) • P_φ`. -/
@[simp] theorem comp_charWeightProjector [Group A] (ρ : Representation k A M) (φ : A →* kˣ)
    (a₀ : A) : ρ a₀ ∘ₗ charWeightProjector ρ φ = (φ a₀ : k) • charWeightProjector ρ φ := by
  rw [charWeightProjector_eq_asAlgebraHom_charIdempotent, ← asAlgebraHom_single_one,
    ← Module.End.mul_eq_comp, ← map_mul, TauCeti.single_mul_charIdempotent, map_smul]

/-- Right equivariance of the `φ`-weight projector: `P_φ ∘ₗ ρ(a₀) = φ(a₀) • P_φ`. -/
@[simp] theorem charWeightProjector_comp_apply_group [Group A] (ρ : Representation k A M)
    (φ : A →* kˣ) (a₀ : A) :
    charWeightProjector ρ φ ∘ₗ ρ a₀ = (φ a₀ : k) • charWeightProjector ρ φ := by
  rw [charWeightProjector_eq_asAlgebraHom_charIdempotent, ← asAlgebraHom_single_one,
    ← Module.End.mul_eq_comp, ← map_mul, TauCeti.charIdempotent_mul_single, map_smul]

/-- Idempotence of the `φ`-weight projector: `P_φ ∘ₗ P_φ = P_φ`. -/
@[simp] theorem charWeightProjector_comp_self [Group A] (ρ : Representation k A M) (φ : A →* kˣ) :
    charWeightProjector ρ φ ∘ₗ charWeightProjector ρ φ = charWeightProjector ρ φ := by
  rw [charWeightProjector_eq_asAlgebraHom_charIdempotent, ← Module.End.mul_eq_comp, ← map_mul,
    TauCeti.isIdempotentElem_charIdempotent φ]

/-- Orthogonality of distinct character weight projectors: `φ ≠ ψ → P_φ ∘ₗ P_ψ = 0`. -/
theorem charWeightProjector_comp_of_ne [Group A] (ρ : Representation k A M) {φ ψ : A →* kˣ}
    (hφψ : φ ≠ ψ) : charWeightProjector ρ φ ∘ₗ charWeightProjector ρ ψ = 0 := by
  rw [charWeightProjector_eq_asAlgebraHom_charIdempotent,
    charWeightProjector_eq_asAlgebraHom_charIdempotent, ← Module.End.mul_eq_comp, ← map_mul,
    TauCeti.charIdempotent_mul_charIdempotent_of_ne hφψ, map_zero]

/-- Completeness of character weight projectors under enough roots of unity and invertible `#A`. -/
theorem sum_charWeightProjector_of_hasEnoughRootsOfUnity [CommGroup A]
    [HasEnoughRootsOfUnity k (Monoid.exponent A)] [NeZero (Nat.card A : k)]
    (ρ : Representation k A M) : ∑ φ : A →* kˣ, charWeightProjector ρ φ = LinearMap.id := by
  simp_rw [charWeightProjector_eq_asAlgebraHom_charIdempotent, ← map_sum,
    TauCeti.sum_charIdempotent (NeZero.ne (Nat.card A : k)).isUnit, map_one, Module.End.one_eq_id]

/-- Completeness of character weight projectors over `[IsAlgClosed k] [CharZero k]`. -/
@[simp] theorem sum_charWeightProjector [IsAlgClosed k] [CharZero k] [CommGroup A]
    (ρ : Representation k A M) : ∑ φ : A →* kˣ, charWeightProjector ρ φ = LinearMap.id :=
  have : NeZero (Nat.card A : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have : NeZero ((Monoid.exponent A : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  sum_charWeightProjector_of_hasEnoughRootsOfUnity ρ

/-- Non-vacuity witness: on the trivial representation of `Multiplicative (ZMod 6)` over any field
`k` of characteristic zero, the trivial-character weight projector is nonzero. -/
theorem charWeightProjector_trivial_zmodSix_ne_zero [CharZero k] :
    charWeightProjector (trivial k (Multiplicative (ZMod 6)) k) 1 ≠ 0 := by
  intro h0
  have happ := congrArg (fun f : Module.End k k ↦ f 1) h0
  simp only [charWeightProjector_apply, MonoidHom.one_apply, inv_one, Units.val_one,
    trivial_apply, Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative,
    ZMod.card, nsmul_eq_mul, mul_one, smul_eq_mul, LinearMap.zero_apply] at happ
  exact one_ne_zero ((inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by decide : 6 ≠ 0))).symm.trans happ)

end Representation
end CharacterWeightProjectors
