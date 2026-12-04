module

public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import TauCeti.CategoryTheory.Enriched.TensorProduct
public import TauCeti.CategoryTheory.Enriched.NaturalTransformation

/-!
# Enriched Monoidal and Symmetric Monoidal Categories

Building on `TauCeti.CategoryTheory.Enriched.TensorProduct` and
`TauCeti.CategoryTheory.Enriched.NaturalTransformation`, this module formalizes monoidal and
symmetric monoidal categories enriched over a symmetric monoidal category `V`, together with their
underlying monoidal and symmetric monoidal structures on `ForgetEnrichment V C`:
1. **Enriched Functor Tensor Products & Unit-Graded Transformations**:
   Tensor product `CategoryTheory.EnrichedFunctor.tensorProd` of `V`-functors on `TauCeti`'s
   tensor-product enrichment `TauCeti.tensorEnrichedCategory`, structural `V`-functors
   (`constLeft`, `constRight`, `leftUnitorObj`, `rightUnitorObj`, `assocProd`, `associatorLeft`,
   `associatorRight`, `braidingSwap`), and left whiskering of `TauCeti.UnitGradedNatTrans`.
2. **Enriched Monoidal & Symmetric Monoidal Categories**:
   Typeclasses `CategoryTheory.EnrichedMonoidalCategory` and
   `CategoryTheory.EnrichedSymmetricMonoidalCategory` over a symmetric monoidal category `V`,
   enriched tensor operations `CategoryTheory.eTensorObj` and `CategoryTheory.eTensorHom`, and the
   induced `MonoidalCategory (ForgetEnrichment V C)` and `SymmetricCategory (ForgetEnrichment V C)`
   instances (`CategoryTheory.instMonoidalCategoryForgetEnrichment`,
   `CategoryTheory.instSymmetricCategoryForgetEnrichment`).

## Main declarations
- `CategoryTheory.EnrichedFunctor.tensorProd`, `CategoryTheory.EnrichedFunctor.constLeft`,
  `CategoryTheory.EnrichedFunctor.constRight`, `CategoryTheory.EnrichedFunctor.leftUnitorObj`,
  `CategoryTheory.EnrichedFunctor.rightUnitorObj`, `CategoryTheory.EnrichedFunctor.assocProd`,
  `CategoryTheory.EnrichedFunctor.associatorLeft`,
  `CategoryTheory.EnrichedFunctor.associatorRight`,
  `CategoryTheory.EnrichedFunctor.braidingSwap`
- `CategoryTheory.unitGradedApp`, `CategoryTheory.whiskerLeftUnitGradedNatTrans`
- `CategoryTheory.EnrichedMonoidalCategory`, `CategoryTheory.EnrichedSymmetricMonoidalCategory`,
  `CategoryTheory.eTensorObj`, `CategoryTheory.eTensorHom`,
  `CategoryTheory.instMonoidalCategoryForgetEnrichment`,
  `CategoryTheory.instSymmetricCategoryForgetEnrichment`

References: G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Cambridge Univ. Press,
1982, Ch. 1; G. S. H. Cruttwell, *Normed Spaces and the Change of Base for Enriched Categories*,
Ph.D. thesis, Dalhousie Univ., 2008, Ch. 4–5.
All labels below refer:
- `\label{def:em:enriched-functor-tensor}`: `CategoryTheory.EnrichedFunctor.tensorProd`,
  `CategoryTheory.EnrichedFunctor.constLeft`, `CategoryTheory.EnrichedFunctor.constRight`,
  `CategoryTheory.EnrichedFunctor.leftUnitorObj`,
  `CategoryTheory.EnrichedFunctor.rightUnitorObj`, `CategoryTheory.EnrichedFunctor.assocProd`,
  `CategoryTheory.EnrichedFunctor.associatorLeft`,
  `CategoryTheory.EnrichedFunctor.associatorRight`,
  `CategoryTheory.EnrichedFunctor.braidingSwap`, `CategoryTheory.unitGradedApp`,
  `CategoryTheory.whiskerLeftUnitGradedNatTrans`.
- `\label{def:em:enriched-monoidal-category}`: `CategoryTheory.eTensorObj`,
  `CategoryTheory.eTensorHom`, `CategoryTheory.eTensorHom_def`, `CategoryTheory.eTensorHom_id`,
  `CategoryTheory.eTensorHom_comp`, `CategoryTheory.EnrichedMonoidalCategory`,
  `CategoryTheory.EnrichedSymmetricMonoidalCategory`.
- `\label{prop:em:forget-monoidal}`: `CategoryTheory.instMonoidalCategoryForgetEnrichment`,
  `CategoryTheory.ForgetEnrichment.tensorObj_of`, `CategoryTheory.ForgetEnrichment.tensorUnit_eq`,
  `CategoryTheory.ForgetEnrichment.homTo_tensorHom`,
  `CategoryTheory.instSymmetricCategoryForgetEnrichment`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory SymmetricCategory

namespace CategoryTheory

section EnrichedFunctorTensor

universe w w' v v' u₁ u₂ u₃ u₄

@[reassoc]
private lemma tensorμ_braiding {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] (A B D E : C) :
    tensorμ A B D E ≫ (β_ (A ⊗ D) (B ⊗ E)).hom =
      ((β_ A B).hom ⊗ₘ (β_ D E).hom) ≫ tensorμ B A E D := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding D B,
    SymmetricCategory.braiding_swap_eq_inv_braiding E A, tensorHom_def]

namespace EnrichedFunctor

/-- Tensor product `F₁ ⊗ₑ F₂ : EnrichedFunctor V (C₁ × C₂) (D₁ × D₂)` of two `V`-functors
with respect to `TauCeti.tensorEnrichedCategory`. -/
@[simps]
def tensorProd {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {C₁ : Type u₁} [EnrichedCategory V C₁] {C₂ : Type u₂} [EnrichedCategory V C₂]
    {D₁ : Type u₃} [EnrichedCategory V D₁] {D₂ : Type u₄} [EnrichedCategory V D₂]
    (F₁ : EnrichedFunctor V C₁ D₁) (F₂ : EnrichedFunctor V C₂ D₂) :
    EnrichedFunctor V (C₁ × C₂) (D₁ × D₂) where
  obj X := (F₁.obj X.1, F₂.obj X.2)
  map X Y := F₁.map X.1 Y.1 ⊗ₘ F₂.map X.2 Y.2
  map_id X := by
    rw [TauCeti.eId_tensor_eq, TauCeti.eId_tensor_eq, Category.assoc, tensorHom_comp_tensorHom,
      F₁.map_id, F₂.map_id]
  map_comp X Y Z := by
    rw [TauCeti.eComp_tensor_eq, TauCeti.eComp_tensor_eq, Category.assoc, tensorHom_comp_tensorHom,
      F₁.map_comp, F₂.map_comp, ← tensorHom_comp_tensorHom, ← tensorμ_natural_assoc]

/-- The `V`-functor `C ⥤ C × C` inserting a fixed object `I` in the left slot (`X ↦ (I, X)`). -/
@[simps]
def constLeft (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type u₁} [EnrichedCategory V C] (I : C) : EnrichedFunctor V C (C × C) where
  obj X := (I, X)
  map X Y := (λ_ (X ⟶[V] Y)).inv ≫ (eId V I ▷ (X ⟶[V] Y))
  map_id X := by
    rw [TauCeti.eId_tensor_eq]
    dsimp only
    rw [← tensorHom_id, leftUnitor_inv_naturality_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  map_comp X Y Z := by
    rw [TauCeti.eComp_tensor_eq]
    dsimp only
    rw [← tensorHom_id, ← tensorHom_id, ← tensorHom_id, ← tensorHom_comp_tensorHom_assoc]
    have hcoh : ((λ_ (X ⟶[V] Y)).inv ⊗ₘ (λ_ (Y ⟶[V] Z)).inv) ≫
        tensorμ (𝟙_ V) (X ⟶[V] Y) (𝟙_ V) (Y ⟶[V] Z) =
        (λ_ ((X ⟶[V] Y) ⊗ (Y ⟶[V] Z))).inv ≫
          ((λ_ (𝟙_ V)).inv ▷ ((X ⟶[V] Y) ⊗ (Y ⟶[V] Z))) := by
      simp only [tensorμ, tensorHom_def, braiding_tensorUnit_right]
      monoidal
    have hid : (λ_ (𝟙_ V)).inv ≫ (eId V I ⊗ₘ eId V I) ≫ eComp V I I I = eId V I := by
      rw [unitors_inv_equal, tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc,
        e_comp_id V I I, Category.comp_id]
    rw [tensorμ_natural_assoc, ← Category.assoc, reassoc_of% hcoh, ← tensorHom_id]
    simp only [Category.assoc, tensorHom_comp_tensorHom]
    rw [hid, id_tensorHom_id, Category.id_comp, Category.id_comp, leftUnitor_inv_naturality_assoc,
      ← id_tensorHom]
    congr 1
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- The `V`-functor `C ⥤ C × C` inserting a fixed object `I` in the right slot (`X ↦ (X, I)`). -/
@[simps]
def constRight (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type u₁} [EnrichedCategory V C] (I : C) : EnrichedFunctor V C (C × C) where
  obj X := (X, I)
  map X Y := (ρ_ (X ⟶[V] Y)).inv ≫ ((X ⟶[V] Y) ◁ eId V I)
  map_id X := by
    rw [TauCeti.eId_tensor_eq]
    dsimp only
    rw [← id_tensorHom, rightUnitor_inv_naturality_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, unitors_inv_equal]
  map_comp X Y Z := by
    rw [TauCeti.eComp_tensor_eq]
    dsimp only
    rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom, ← tensorHom_comp_tensorHom_assoc]
    have hcoh : ((ρ_ (X ⟶[V] Y)).inv ⊗ₘ (ρ_ (Y ⟶[V] Z)).inv) ≫
        tensorμ (X ⟶[V] Y) (𝟙_ V) (Y ⟶[V] Z) (𝟙_ V) =
        (ρ_ ((X ⟶[V] Y) ⊗ (Y ⟶[V] Z))).inv ≫
          (((X ⟶[V] Y) ⊗ (Y ⟶[V] Z)) ◁ (ρ_ (𝟙_ V)).inv) := by
      simp only [tensorμ, tensorHom_def, braiding_tensorUnit_left]
      monoidal
    have hid : (ρ_ (𝟙_ V)).inv ≫ (eId V I ⊗ₘ eId V I) ≫ eComp V I I I = eId V I := by
      rw [tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc,
        e_comp_id V I I, Category.comp_id]
    have hnat : ((𝟙 (X ⟶[V] Y) ⊗ₘ eId V I) ⊗ₘ (𝟙 (Y ⟶[V] Z) ⊗ₘ eId V I)) ≫
        tensorμ (X ⟶[V] Y) (I ⟶[V] I) (Y ⟶[V] Z) (I ⟶[V] I) =
        tensorμ (X ⟶[V] Y) (𝟙_ V) (Y ⟶[V] Z) (𝟙_ V) ≫
          ((𝟙 (X ⟶[V] Y) ⊗ₘ 𝟙 (Y ⟶[V] Z)) ⊗ₘ (eId V I ⊗ₘ eId V I)) :=
      tensorμ_natural (𝟙 _) (eId V I) (𝟙 _) (eId V I)
    rw [reassoc_of% hnat, ← Category.assoc, reassoc_of% hcoh, ← id_tensorHom]
    simp only [Category.assoc, tensorHom_comp_tensorHom]
    rw [hid, id_tensorHom_id, Category.id_comp, Category.id_comp, rightUnitor_inv_naturality_assoc,
      ← tensorHom_id]
    congr 1
    rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- Left-unitor endofunctor `X ↦ tensorObj.obj (I, X)` on `C`. -/
abbrev leftUnitorObj (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type u₁} [EnrichedCategory V C] (tensorObj : EnrichedFunctor V (C × C) C) (I : C) :
    EnrichedFunctor V C C :=
  (constLeft V I).comp V tensorObj

/-- Right-unitor endofunctor `X ↦ tensorObj.obj (X, I)` on `C`. -/
abbrev rightUnitorObj (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type u₁} [EnrichedCategory V C] (tensorObj : EnrichedFunctor V (C × C) C) (I : C) :
    EnrichedFunctor V C C :=
  (constRight V I).comp V tensorObj

/-- Reassociating `V`-functor `(C × C) × C ⥤ C × (C × C)` sending `((X, Y), Z) ↦ (X, (Y, Z))`. -/
@[simps]
def assocProd (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type u₁) [EnrichedCategory V C] :
    EnrichedFunctor V ((C × C) × C) (C × (C × C)) where
  obj X := (X.1.1, (X.1.2, X.2))
  map X Y := (α_ (X.1.1 ⟶[V] Y.1.1) (X.1.2 ⟶[V] Y.1.2) (X.2 ⟶[V] Y.2)).hom
  map_id X := by
    simp only [TauCeti.eId_tensor_eq, TauCeti.eHom_tensor_eq, tensorHom_def, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight]
    rw [associator_naturality_right, associator_naturality_middle_assoc,
      associator_naturality_left_assoc]
    congr 1
    monoidal
  map_comp X Y Z := by
    rw [TauCeti.eComp_tensor_eq, TauCeti.eComp_tensor_eq,
      TauCeti.eComp_tensor_eq, TauCeti.eComp_tensor_eq]
    dsimp only
    simp only [TauCeti.eHom_tensor_eq]
    have hL : ((tensorμ (X.1.1 ⟶[V] Y.1.1) (X.1.2 ⟶[V] Y.1.2)
          (Y.1.1 ⟶[V] Z.1.1) (Y.1.2 ⟶[V] Z.1.2) ≫
        (eComp V X.1.1 Y.1.1 Z.1.1 ⊗ₘ eComp V X.1.2 Y.1.2 Z.1.2)) ⊗ₘ
        eComp V X.2 Y.2 Z.2) =
      (tensorμ (X.1.1 ⟶[V] Y.1.1) (X.1.2 ⟶[V] Y.1.2)
          (Y.1.1 ⟶[V] Z.1.1) (Y.1.2 ⟶[V] Z.1.2) ▷ _) ≫
        ((eComp V X.1.1 Y.1.1 Z.1.1 ⊗ₘ eComp V X.1.2 Y.1.2 Z.1.2) ⊗ₘ
          eComp V X.2 Y.2 Z.2) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    have hR : eComp V X.1.1 Y.1.1 Z.1.1 ⊗ₘ
        (tensorμ (X.1.2 ⟶[V] Y.1.2) (X.2 ⟶[V] Y.2)
          (Y.1.2 ⟶[V] Z.1.2) (Y.2 ⟶[V] Z.2) ≫
        (eComp V X.1.2 Y.1.2 Z.1.2 ⊗ₘ eComp V X.2 Y.2 Z.2)) =
      (_ ◁ tensorμ (X.1.2 ⟶[V] Y.1.2) (X.2 ⟶[V] Y.2)
          (Y.1.2 ⟶[V] Z.1.2) (Y.2 ⟶[V] Z.2)) ≫
        (eComp V X.1.1 Y.1.1 Z.1.1 ⊗ₘ
          (eComp V X.1.2 Y.1.2 Z.1.2 ⊗ₘ eComp V X.2 Y.2 Z.2)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [hL, Category.assoc, Category.assoc, associator_naturality, hR,
      MonoidalCategory.associator_monoidal_assoc]

/-- Left-associated ternary tensor `V`-functor
`((X, Y), Z) ↦ tensorObj.obj (tensorObj.obj (X, Y), Z)`. -/
abbrev associatorLeft (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type u₁} [EnrichedCategory V C] (tensorObj : EnrichedFunctor V (C × C) C) :
    EnrichedFunctor V ((C × C) × C) C :=
  (tensorObj.tensorProd (EnrichedFunctor.id V C)).comp V tensorObj

/-- Right-associated ternary tensor `V`-functor
`((X, Y), Z) ↦ tensorObj.obj (X, tensorObj.obj (Y, Z))`. -/
abbrev associatorRight (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type u₁} [EnrichedCategory V C] (tensorObj : EnrichedFunctor V (C × C) C) :
    EnrichedFunctor V ((C × C) × C) C :=
  ((assocProd V C).comp V ((EnrichedFunctor.id V C).tensorProd tensorObj)).comp V tensorObj

/-- Symmetry swap `V`-functor `C × C ⥤ C × C` sending `(X, Y) ↦ (Y, X)`. -/
@[simps]
def braidingSwap (V : Type v) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
    (C : Type u₁) [EnrichedCategory V C] : EnrichedFunctor V (C × C) (C × C) where
  obj X := (X.2, X.1)
  map X Y := (β_ (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2)).hom
  map_id X := by
    rw [TauCeti.eId_tensor_eq, TauCeti.eId_tensor_eq, Category.assoc, braiding_naturality,
      braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.id_comp]
  map_comp X Y Z := by
    rw [TauCeti.eComp_tensor_eq, TauCeti.eComp_tensor_eq, Category.assoc, braiding_naturality,
      tensorμ_braiding_assoc]

end EnrichedFunctor

section UnitGradedOps

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

/-- Extract the component morphism `𝟙_ V ⟶ (F.obj X ⟶[V] G.obj X)` of a unit-graded `V`-natural
transformation `α : TauCeti.UnitGradedNatTrans F G`. -/
def unitGradedApp {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {F G : EnrichedFunctor V A B} (α : TauCeti.UnitGradedNatTrans F G) (X : A) :
    𝟙_ V ⟶ (F.obj X ⟶[V] G.obj X) :=
  α.app X

lemma unitGradedApp_def {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {F G : EnrichedFunctor V A B} (α : TauCeti.UnitGradedNatTrans F G) (X : A) :
    unitGradedApp α X = α.app X :=
  rfl

/-- Whisker a unit-graded `V`-natural transformation on the left by a `V`-functor `H`. -/
noncomputable def whiskerLeftUnitGradedNatTrans {A' : Type u₁} [EnrichedCategory V A']
    {A : Type u₂} [EnrichedCategory V A] {B : Type u₃} [EnrichedCategory V B]
    (H : EnrichedFunctor V A' A) {F G : EnrichedFunctor V A B}
    (α : TauCeti.UnitGradedNatTrans F G) :
    TauCeti.UnitGradedNatTrans (H.comp V F) (H.comp V G) where
  app X := α.app (H.obj X)
  naturality X Y := by
    change (β_ (𝟙_ V) (X ⟶[V] Y)).hom ≫
        ((H.map X Y ≫ F.map (H.obj X) (H.obj Y)) ⊗ₘ unitGradedApp α (H.obj Y)) ≫
        eComp V (F.obj (H.obj X)) (F.obj (H.obj Y)) (G.obj (H.obj Y)) =
      (unitGradedApp α (H.obj X) ⊗ₘ (H.map X Y ≫ G.map (H.obj X) (H.obj Y))) ≫
        eComp V (F.obj (H.obj X)) (G.obj (H.obj X)) (G.obj (H.obj Y))
    have hF : (H.map X Y ≫ F.map (H.obj X) (H.obj Y)) ⊗ₘ unitGradedApp α (H.obj Y) =
        (H.map X Y ⊗ₘ 𝟙 (𝟙_ V)) ≫
          (F.map (H.obj X) (H.obj Y) ⊗ₘ unitGradedApp α (H.obj Y)) := by
      conv_lhs => rw [← Category.id_comp (unitGradedApp α (H.obj Y)), ← tensorHom_comp_tensorHom]
    have hG : unitGradedApp α (H.obj X) ⊗ₘ (H.map X Y ≫ G.map (H.obj X) (H.obj Y)) =
        (𝟙 (𝟙_ V) ⊗ₘ H.map X Y) ≫
          (unitGradedApp α (H.obj X) ⊗ₘ G.map (H.obj X) (H.obj Y)) := by
      conv_lhs => rw [← Category.id_comp (unitGradedApp α (H.obj X)), ← tensorHom_comp_tensorHom]
    have hbr : (β_ (𝟙_ V) (X ⟶[V] Y)).hom ≫ (H.map X Y ⊗ₘ 𝟙 (𝟙_ V)) =
        (𝟙 (𝟙_ V) ⊗ₘ H.map X Y) ≫ (β_ (𝟙_ V) (H.obj X ⟶[V] H.obj Y)).hom :=
      (braiding_naturality (𝟙 (𝟙_ V)) (H.map X Y)).symm
    have hnat : (β_ (𝟙_ V) (H.obj X ⟶[V] H.obj Y)).hom ≫
        (F.map (H.obj X) (H.obj Y) ⊗ₘ unitGradedApp α (H.obj Y)) ≫
        eComp V (F.obj (H.obj X)) (F.obj (H.obj Y)) (G.obj (H.obj Y)) =
      (unitGradedApp α (H.obj X) ⊗ₘ G.map (H.obj X) (H.obj Y)) ≫
        eComp V (F.obj (H.obj X)) (G.obj (H.obj X)) (G.obj (H.obj Y)) :=
      α.naturality (H.obj X) (H.obj Y)
    rw [hF, hG]
    simp only [Category.assoc]
    rw [reassoc_of% hbr, hnat]

end UnitGradedOps

end EnrichedFunctorTensor

section EnrichedMonoidal

universe w v u

/-- Enriched tensor product of two morphisms in `ForgetEnrichment V C` with respect to a
`V`-functor `tensorObj : EnrichedFunctor V (C × C) C`. -/
def ForgetEnrichment.tensorMor (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] {C : Type u} [EnrichedCategory V C]
    (tensorObj : EnrichedFunctor V (C × C) C)
    {X₁ Y₁ X₂ Y₂ : C}
    (f : ForgetEnrichment.of V X₁ ⟶ ForgetEnrichment.of V Y₁)
    (g : ForgetEnrichment.of V X₂ ⟶ ForgetEnrichment.of V Y₂) :
    ForgetEnrichment.of V (tensorObj.obj (X₁, X₂)) ⟶
      ForgetEnrichment.of V (tensorObj.obj (Y₁, Y₂)) :=
  ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
    (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g) ≫
    tensorObj.map (X₁, X₂) (Y₁, Y₂))

lemma ForgetEnrichment.tensorMor_def (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [BraidedCategory V] {C : Type u} [EnrichedCategory V C]
    (tensorObj : EnrichedFunctor V (C × C) C)
    {X₁ Y₁ X₂ Y₂ : C}
    (f : ForgetEnrichment.of V X₁ ⟶ ForgetEnrichment.of V Y₁)
    (g : ForgetEnrichment.of V X₂ ⟶ ForgetEnrichment.of V Y₂) :
    ForgetEnrichment.tensorMor V tensorObj f g =
      ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g) ≫
        tensorObj.map (X₁, X₂) (Y₁, Y₂)) :=
  rfl

/-- A `V`-enriched monoidal category over a symmetric monoidal category `V`: a `V`-enriched
category `C` equipped with a `V`-functor `tensorObj : EnrichedFunctor V (C × C) C`, a unit object
`tensorUnit : C`, `V`-natural associator and left/right unitor isomorphisms (`UnitGradedNatTrans`
whose components in `ForgetEnrichment V C` are isomorphisms), and the pentagon and triangle
coherence axioms. -/
class EnrichedMonoidalCategory (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [SymmetricCategory V] (C : Type u) [EnrichedCategory V C] where
  /-- Enriched tensor product `V`-functor `C × C ⥤ C`. -/
  tensorObj : EnrichedFunctor V (C × C) C
  /-- Monoidal unit object of `C`. -/
  tensorUnit : C
  /-- `V`-natural associator transformation. -/
  associator :
    TauCeti.UnitGradedNatTrans (EnrichedFunctor.associatorLeft V tensorObj)
      (EnrichedFunctor.associatorRight V tensorObj)
  /-- `V`-natural left unitor transformation. -/
  leftUnitor :
    TauCeti.UnitGradedNatTrans (EnrichedFunctor.leftUnitorObj V tensorObj tensorUnit)
      (EnrichedFunctor.id V C)
  /-- `V`-natural right unitor transformation. -/
  rightUnitor :
    TauCeti.UnitGradedNatTrans (EnrichedFunctor.rightUnitorObj V tensorObj tensorUnit)
      (EnrichedFunctor.id V C)
  /-- Each component of the associator is an isomorphism in `ForgetEnrichment V C`. -/
  isIso_associator :
    ∀ X Y Z : C, IsIso (ForgetEnrichment.homOf V
      (X := tensorObj.obj (tensorObj.obj (X, Y), Z))
      (Y := tensorObj.obj (X, tensorObj.obj (Y, Z)))
      (unitGradedApp associator ((X, Y), Z)))
  /-- Each component of the left unitor is an isomorphism in `ForgetEnrichment V C`. -/
  isIso_leftUnitor :
    ∀ X : C, IsIso (ForgetEnrichment.homOf V
      (X := tensorObj.obj (tensorUnit, X)) (Y := X) (unitGradedApp leftUnitor X))
  /-- Each component of the right unitor is an isomorphism in `ForgetEnrichment V C`. -/
  isIso_rightUnitor :
    ∀ X : C, IsIso (ForgetEnrichment.homOf V
      (X := tensorObj.obj (X, tensorUnit)) (Y := X) (unitGradedApp rightUnitor X))
  /-- Pentagon coherence identity in `ForgetEnrichment V C`. -/
  pentagon :
    ∀ W X Y Z : C,
      let α (A B D : C) :
          ForgetEnrichment.of V (tensorObj.obj (tensorObj.obj (A, B), D)) ⟶
            ForgetEnrichment.of V (tensorObj.obj (A, tensorObj.obj (B, D))) :=
        ForgetEnrichment.homOf V
          (X := tensorObj.obj (tensorObj.obj (A, B), D))
          (Y := tensorObj.obj (A, tensorObj.obj (B, D)))
          (unitGradedApp associator ((A, B), D))
      ForgetEnrichment.tensorMor V tensorObj (α W X Y) (𝟙 (ForgetEnrichment.of V Z)) ≫
        α W (tensorObj.obj (X, Y)) Z ≫
        ForgetEnrichment.tensorMor V tensorObj (𝟙 (ForgetEnrichment.of V W)) (α X Y Z) =
      α (tensorObj.obj (W, X)) Y Z ≫ α W X (tensorObj.obj (Y, Z))
  /-- Triangle coherence identity in `ForgetEnrichment V C`. -/
  triangle :
    ∀ X Y : C,
      let α (A B D : C) :
          ForgetEnrichment.of V (tensorObj.obj (tensorObj.obj (A, B), D)) ⟶
            ForgetEnrichment.of V (tensorObj.obj (A, tensorObj.obj (B, D))) :=
        ForgetEnrichment.homOf V
          (X := tensorObj.obj (tensorObj.obj (A, B), D))
          (Y := tensorObj.obj (A, tensorObj.obj (B, D)))
          (unitGradedApp associator ((A, B), D))
      α X tensorUnit Y ≫
        ForgetEnrichment.tensorMor V tensorObj (𝟙 (ForgetEnrichment.of V X))
          (ForgetEnrichment.homOf V
            (X := tensorObj.obj (tensorUnit, Y)) (Y := Y) (unitGradedApp leftUnitor Y)) =
      ForgetEnrichment.tensorMor V tensorObj
        (ForgetEnrichment.homOf V
          (X := tensorObj.obj (X, tensorUnit)) (Y := X) (unitGradedApp rightUnitor X))
        (𝟙 (ForgetEnrichment.of V Y))

/-- A `V`-enriched symmetric monoidal category over a symmetric monoidal category `V`: an
enriched monoidal category equipped with a `V`-natural braiding isomorphism satisfying the forward
hexagon and symmetry axioms in `ForgetEnrichment V C`. -/
class EnrichedSymmetricMonoidalCategory (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [SymmetricCategory V] (C : Type u) [EnrichedCategory V C] extends
    EnrichedMonoidalCategory V C where
  /-- `V`-natural braiding transformation. -/
  braiding :
    TauCeti.UnitGradedNatTrans tensorObj ((EnrichedFunctor.braidingSwap V C).comp V tensorObj)
  /-- Each component of the braiding is an isomorphism in `ForgetEnrichment V C`. -/
  isIso_braiding :
    ∀ X Y : C, IsIso (ForgetEnrichment.homOf V
      (X := tensorObj.obj (X, Y)) (Y := tensorObj.obj (Y, X))
      (unitGradedApp braiding (X, Y)))
  /-- Forward hexagon axiom in `ForgetEnrichment V C`. -/
  hexagon_forward :
    ∀ X Y Z : C,
      let α (A B D : C) :
          ForgetEnrichment.of V (tensorObj.obj (tensorObj.obj (A, B), D)) ⟶
            ForgetEnrichment.of V (tensorObj.obj (A, tensorObj.obj (B, D))) :=
        ForgetEnrichment.homOf V
          (X := tensorObj.obj (tensorObj.obj (A, B), D))
          (Y := tensorObj.obj (A, tensorObj.obj (B, D)))
          (unitGradedApp associator ((A, B), D))
      let β (A B : C) :
          ForgetEnrichment.of V (tensorObj.obj (A, B)) ⟶
            ForgetEnrichment.of V (tensorObj.obj (B, A)) :=
        ForgetEnrichment.homOf V
          (X := tensorObj.obj (A, B)) (Y := tensorObj.obj (B, A))
          (unitGradedApp braiding (A, B))
      α X Y Z ≫ β X (tensorObj.obj (Y, Z)) ≫ α Y Z X =
        ForgetEnrichment.tensorMor V tensorObj (β X Y) (𝟙 (ForgetEnrichment.of V Z)) ≫
          α Y X Z ≫
          ForgetEnrichment.tensorMor V tensorObj (𝟙 (ForgetEnrichment.of V Y)) (β X Z)
  /-- Symmetry axiom `β_{X,Y} ≫ β_{Y,X} = 𝟙` in `ForgetEnrichment V C`. -/
  symmetry :
    ∀ X Y : C,
      ForgetEnrichment.homOf V
        (X := tensorObj.obj (X, Y)) (Y := tensorObj.obj (Y, X))
        (unitGradedApp braiding (X, Y)) ≫
      ForgetEnrichment.homOf V
        (X := tensorObj.obj (Y, X)) (Y := tensorObj.obj (X, Y))
        (unitGradedApp braiding (Y, X)) =
      𝟙 (ForgetEnrichment.of V (tensorObj.obj (X, Y)))

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
variable {C : Type u} [EnrichedCategory V C]

/-- Tensor product of objects in an enriched monoidal category `C`. -/
def eTensorObj [EnrichedMonoidalCategory V C] (X Y : C) : C :=
  (EnrichedMonoidalCategory.tensorObj (V := V)).obj (X, Y)

/-- Enriched tensor product on hom-objects
`eTensorHom V f g : A₁ ⊗ A₂ ⟶ (eTensorObj V X₁ X₂ ⟶[V] eTensorObj V Y₁ Y₂)`. -/
def eTensorHom [EnrichedMonoidalCategory V C] {X₁ Y₁ X₂ Y₂ : C} {A₁ A₂ : V}
    (f : A₁ ⟶ (X₁ ⟶[V] Y₁)) (g : A₂ ⟶ (X₂ ⟶[V] Y₂)) :
    A₁ ⊗ A₂ ⟶ (eTensorObj V X₁ X₂ ⟶[V] eTensorObj V Y₁ Y₂) :=
  (f ⊗ₘ g) ≫ (EnrichedMonoidalCategory.tensorObj (V := V)).map (X₁, X₂) (Y₁, Y₂)

lemma eTensorHom_def [EnrichedMonoidalCategory V C] {X₁ Y₁ X₂ Y₂ : C} {A₁ A₂ : V}
    (f : A₁ ⟶ (X₁ ⟶[V] Y₁)) (g : A₂ ⟶ (X₂ ⟶[V] Y₂)) :
    eTensorHom V f g =
      (f ⊗ₘ g) ≫ (EnrichedMonoidalCategory.tensorObj (V := V)).map (X₁, X₂) (Y₁, Y₂) :=
  rfl

@[simp]
lemma eTensorHom_id [EnrichedMonoidalCategory V C] (X₁ X₂ : C) :
    eTensorHom V (𝟙 (X₁ ⟶[V] X₁)) (𝟙 (X₂ ⟶[V] X₂)) =
      (EnrichedMonoidalCategory.tensorObj (V := V)).map (X₁, X₂) (X₁, X₂) := by
  rw [eTensorHom_def, tensorHom_id, id_whiskerRight, Category.id_comp]

@[reassoc]
lemma eTensorHom_comp [EnrichedMonoidalCategory V C] {X₁ Y₁ X₂ Y₂ : C}
    {A₁ B₁ A₂ B₂ : V}
    (f₁ : A₁ ⟶ B₁) (g₁ : B₁ ⟶ (X₁ ⟶[V] Y₁))
    (f₂ : A₂ ⟶ B₂) (g₂ : B₂ ⟶ (X₂ ⟶[V] Y₂)) :
    eTensorHom V (f₁ ≫ g₁) (f₂ ≫ g₂) = (f₁ ⊗ₘ f₂) ≫ eTensorHom V g₁ g₂ := by
  dsimp only [eTensorObj, eTensorHom]
  rw [← tensorHom_comp_tensorHom_assoc]

end EnrichedMonoidal

section EnrichedMonoidalForget

universe w v u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
variable {C : Type u} [EnrichedCategory V C]

omit [SymmetricCategory V] in
private lemma forgetEnrichment_hom_eq_of_homTo {X Y : ForgetEnrichment V C} {f g : X ⟶ Y}
    (h : ForgetEnrichment.homTo V f = ForgetEnrichment.homTo V g) : f = g :=
  congrArg (ForgetEnrichment.homOf V) h

/-- The underlying category `ForgetEnrichment V C` of an enriched monoidal category carries a
canonical `MonoidalCategory` structure compatible with `tensorObj` and `tensorUnit`. -/
noncomputable instance instMonoidalCategoryForgetEnrichment [EnrichedMonoidalCategory V C] :
    MonoidalCategory (ForgetEnrichment V C) :=
  let S : MonoidalCategoryStruct (ForgetEnrichment V C) :=
    { tensorObj := fun X Y ↦
        ForgetEnrichment.of V (eTensorObj V (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y))
      whiskerLeft := fun X {_ _} g ↦
        ForgetEnrichment.tensorMor V EnrichedMonoidalCategory.tensorObj
          (𝟙 (ForgetEnrichment.of V (ForgetEnrichment.to V X)))
          (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V g))
      whiskerRight := fun {_ _} f Y ↦
        ForgetEnrichment.tensorMor V EnrichedMonoidalCategory.tensorObj
          (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f))
          (𝟙 (ForgetEnrichment.of V (ForgetEnrichment.to V Y)))
      tensorHom := fun f g ↦
        ForgetEnrichment.tensorMor V EnrichedMonoidalCategory.tensorObj
          (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f))
          (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V g))
      tensorUnit := ForgetEnrichment.of V (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))
      associator := fun X Y Z ↦
        @asIso _ _ _ _
          (ForgetEnrichment.homOf V
            (unitGradedApp (EnrichedMonoidalCategory.associator (V := V) (C := C))
              ((ForgetEnrichment.to V X, ForgetEnrichment.to V Y), ForgetEnrichment.to V Z)))
          (EnrichedMonoidalCategory.isIso_associator _ _ _)
      leftUnitor := fun X ↦
        @asIso _ _ _ _
          (ForgetEnrichment.homOf V
            (unitGradedApp (EnrichedMonoidalCategory.leftUnitor (V := V) (C := C))
              (ForgetEnrichment.to V X)))
          (EnrichedMonoidalCategory.isIso_leftUnitor _)
      rightUnitor := fun X ↦
        @asIso _ _ _ _
          (ForgetEnrichment.homOf V
            (unitGradedApp (EnrichedMonoidalCategory.rightUnitor (V := V) (C := C))
              (ForgetEnrichment.to V X)))
          (EnrichedMonoidalCategory.isIso_rightUnitor _) }
  @MonoidalCategory.ofTensorHom (ForgetEnrichment V C) _ S
    (id_tensorHom_id := fun X₁ X₂ ↦ by
      apply forgetEnrichment_hom_eq_of_homTo
      change (λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V (𝟙 X₁) ⊗ₘ ForgetEnrichment.homTo V (𝟙 X₂)) ≫
        (EnrichedMonoidalCategory.tensorObj (V := V)).map
          (ForgetEnrichment.to V X₁, ForgetEnrichment.to V X₂)
          (ForgetEnrichment.to V X₁, ForgetEnrichment.to V X₂) =
        ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V
          (eTensorObj V (ForgetEnrichment.to V X₁) (ForgetEnrichment.to V X₂))))
      dsimp only [eTensorObj]
      simp only [ForgetEnrichment.homTo_id, ForgetEnrichment.to_of]
      rw [← Category.assoc,
        ← TauCeti.eId_tensor_eq (V := V) (ForgetEnrichment.to V X₁, ForgetEnrichment.to V X₂),
        EnrichedFunctor.map_id])
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ ↦ by
      apply forgetEnrichment_hom_eq_of_homTo
      rw [ForgetEnrichment.homTo_comp]
      change ((λ_ (𝟙_ V)).inv ≫
          (((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f₁ ⊗ₘ ForgetEnrichment.homTo V f₂) ≫
            (EnrichedMonoidalCategory.tensorObj (V := V)).map
              (ForgetEnrichment.to V X₁, ForgetEnrichment.to V X₂)
              (ForgetEnrichment.to V Y₁, ForgetEnrichment.to V Y₂)) ⊗ₘ
          ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V g₁ ⊗ₘ ForgetEnrichment.homTo V g₂) ≫
            (EnrichedMonoidalCategory.tensorObj (V := V)).map
              (ForgetEnrichment.to V Y₁, ForgetEnrichment.to V Y₂)
              (ForgetEnrichment.to V Z₁, ForgetEnrichment.to V Z₂)))) ≫
          eComp V
            ((EnrichedMonoidalCategory.tensorObj (V := V)).obj
              (ForgetEnrichment.to V X₁, ForgetEnrichment.to V X₂))
            ((EnrichedMonoidalCategory.tensorObj (V := V)).obj
              (ForgetEnrichment.to V Y₁, ForgetEnrichment.to V Y₂))
            ((EnrichedMonoidalCategory.tensorObj (V := V)).obj
              (ForgetEnrichment.to V Z₁, ForgetEnrichment.to V Z₂)) =
        (λ_ (𝟙_ V)).inv ≫
          (ForgetEnrichment.homTo V (f₁ ≫ g₁) ⊗ₘ ForgetEnrichment.homTo V (f₂ ≫ g₂)) ≫
          (EnrichedMonoidalCategory.tensorObj (V := V)).map
            (ForgetEnrichment.to V X₁, ForgetEnrichment.to V X₂)
            (ForgetEnrichment.to V Z₁, ForgetEnrichment.to V Z₂)
      rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_comp]
      simp only [Category.assoc]
      rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
        ← EnrichedFunctor.map_comp, TauCeti.eComp_tensor_eq]
      simp only [Category.assoc]
      rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
        tensorμ_natural_assoc]
      have hunit : (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ (𝟙_ V)).inv) ≫
          tensorμ (𝟙_ V) (𝟙_ V) (𝟙_ V) (𝟙_ V) =
          (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ (𝟙_ V)).inv) := by
        congr 1
        simp only [tensorμ, braiding_tensorUnit_left]
        monoidal
      rw [← Category.assoc ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ (𝟙_ V)).inv),
        ← Category.assoc (λ_ (𝟙_ V)).inv, hunit, Category.assoc])
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      let x₁ := ForgetEnrichment.to V X₁
      let x₂ := ForgetEnrichment.to V X₂
      let x₃ := ForgetEnrichment.to V X₃
      let y₁ := ForgetEnrichment.to V Y₁
      let y₂ := ForgetEnrichment.to V Y₂
      let y₃ := ForgetEnrichment.to V Y₃
      let g : ForgetEnrichment.of V (C := (C × C) × C) ((x₁, x₂), x₃) ⟶
          ForgetEnrichment.of V (C := (C × C) × C) ((y₁, y₂), y₃) :=
        ForgetEnrichment.homOf V (C := (C × C) × C)
          (X := ((x₁, x₂), x₃)) (Y := ((y₁, y₂), y₃))
          ((λ_ (𝟙_ V)).inv ≫
            (((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f₁ ⊗ₘ ForgetEnrichment.homTo V f₂)) ⊗ₘ
              ForgetEnrichment.homTo V f₃))
      have hL : (EnrichedFunctor.associatorLeft V EnrichedMonoidalCategory.tensorObj).forget.map g =
          S.tensorHom (S.tensorHom f₁ f₂) f₃ := by
        apply forgetEnrichment_hom_eq_of_homTo
        change ((λ_ (𝟙_ V)).inv ≫
            (((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f₁ ⊗ₘ ForgetEnrichment.homTo V f₂)) ⊗ₘ
              ForgetEnrichment.homTo V f₃)) ≫
          ((EnrichedMonoidalCategory.tensorObj.map (x₁, x₂) (y₁, y₂) ⊗ₘ
              𝟙 (x₃ ⟶[V] y₃)) ≫
            EnrichedMonoidalCategory.tensorObj.map
              (eTensorObj V x₁ x₂, x₃) (eTensorObj V y₁ y₂, y₃)) =
          (λ_ (𝟙_ V)).inv ≫
            (((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f₁ ⊗ₘ ForgetEnrichment.homTo V f₂) ≫
                EnrichedMonoidalCategory.tensorObj.map (x₁, x₂) (y₁, y₂)) ⊗ₘ
              ForgetEnrichment.homTo V f₃) ≫
            EnrichedMonoidalCategory.tensorObj.map
              (eTensorObj V x₁ x₂, x₃) (eTensorObj V y₁ y₂, y₃)
        dsimp only [x₁, x₂, x₃, y₁, y₂, y₃, eTensorObj]
        simp only [Category.assoc]
        rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc]
      have hR :
          (EnrichedFunctor.associatorRight V EnrichedMonoidalCategory.tensorObj).forget.map g =
            S.tensorHom f₁ (S.tensorHom f₂ f₃) := by
        apply forgetEnrichment_hom_eq_of_homTo
        change ((λ_ (𝟙_ V)).inv ≫
            (((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f₁ ⊗ₘ ForgetEnrichment.homTo V f₂)) ⊗ₘ
              ForgetEnrichment.homTo V f₃)) ≫
          (((α_ (x₁ ⟶[V] y₁) (x₂ ⟶[V] y₂) (x₃ ⟶[V] y₃)).hom ≫
            (𝟙 (x₁ ⟶[V] y₁) ⊗ₘ EnrichedMonoidalCategory.tensorObj.map (x₂, x₃) (y₂, y₃))) ≫
            EnrichedMonoidalCategory.tensorObj.map
              (x₁, eTensorObj V x₂ x₃) (y₁, eTensorObj V y₂ y₃)) =
          (λ_ (𝟙_ V)).inv ≫
            (ForgetEnrichment.homTo V f₁ ⊗ₘ
              ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f₂ ⊗ₘ ForgetEnrichment.homTo V f₃) ≫
                EnrichedMonoidalCategory.tensorObj.map (x₂, x₃) (y₂, y₃))) ≫
            EnrichedMonoidalCategory.tensorObj.map
              (x₁, eTensorObj V x₂ x₃) (y₁, eTensorObj V y₂ y₃)
        dsimp only [x₁, x₂, x₃, y₁, y₂, y₃, eTensorObj]
        simp only [Category.assoc]
        congr 1
        have hsplit1 :
            ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f₁ ⊗ₘ ForgetEnrichment.homTo V f₂)) ⊗ₘ
              ForgetEnrichment.homTo V f₃ =
            ((λ_ (𝟙_ V)).inv ⊗ₘ 𝟙 (𝟙_ V)) ≫
              ((ForgetEnrichment.homTo V f₁ ⊗ₘ ForgetEnrichment.homTo V f₂) ⊗ₘ
                ForgetEnrichment.homTo V f₃) := by
          symm
          simp only [tensorHom_comp_tensorHom, Category.id_comp]
        have hsplit2 :
            ForgetEnrichment.homTo V f₁ ⊗ₘ
              ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f₂ ⊗ₘ ForgetEnrichment.homTo V f₃) ≫
                EnrichedMonoidalCategory.tensorObj.map
                  (ForgetEnrichment.to V X₂, ForgetEnrichment.to V X₃)
                  (ForgetEnrichment.to V Y₂, ForgetEnrichment.to V Y₃)) =
            (𝟙 (𝟙_ V) ⊗ₘ (λ_ (𝟙_ V)).inv) ≫
              (ForgetEnrichment.homTo V f₁ ⊗ₘ
                (ForgetEnrichment.homTo V f₂ ⊗ₘ ForgetEnrichment.homTo V f₃)) ≫
              (𝟙 (ForgetEnrichment.to V X₁ ⟶[V] ForgetEnrichment.to V Y₁) ⊗ₘ
                EnrichedMonoidalCategory.tensorObj.map
                  (ForgetEnrichment.to V X₂, ForgetEnrichment.to V X₃)
                  (ForgetEnrichment.to V Y₂, ForgetEnrichment.to V Y₃)) := by
          symm
          simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
        rw [hsplit1, hsplit2]
        simp only [Category.assoc]
        rw [associator_naturality_assoc]
        have hunit : ((λ_ (𝟙_ V)).inv ⊗ₘ 𝟙 (𝟙_ V)) ≫ (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom =
            𝟙 (𝟙_ V) ⊗ₘ (λ_ (𝟙_ V)).inv := by
          monoidal
        rw [reassoc_of% hunit]
      rw [← hL, ← hR]
      have hnat := (TauCeti.UnitGradedNatTrans.toOrdinary
        (EnrichedMonoidalCategory.associator (V := V) (C := C))).naturality g
      rw [TauCeti.UnitGradedNatTrans.toOrdinary_app,
        TauCeti.UnitGradedNatTrans.toOrdinary_app] at hnat
      exact hnat)
    (leftUnitor_naturality := fun {X Y} f ↦ by
      let x := ForgetEnrichment.to V X
      let y := ForgetEnrichment.to V Y
      have hL :
          (EnrichedFunctor.leftUnitorObj V EnrichedMonoidalCategory.tensorObj
            (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))).forget.map f =
          S.tensorHom (𝟙 S.tensorUnit) f := by
        apply forgetEnrichment_hom_eq_of_homTo
        change ForgetEnrichment.homTo V f ≫
            ((λ_ (x ⟶[V] y)).inv ≫
              (eId V (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C)) ▷ (x ⟶[V] y))) ≫
              EnrichedMonoidalCategory.tensorObj.map
                (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C), x)
                (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C), y) =
          (λ_ (𝟙_ V)).inv ≫
            (ForgetEnrichment.homTo V (𝟙 S.tensorUnit) ⊗ₘ ForgetEnrichment.homTo V f) ≫
            EnrichedMonoidalCategory.tensorObj.map
              (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C), x)
              (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C), y)
        have hunit : ForgetEnrichment.homTo V (𝟙 S.tensorUnit) =
            eId V (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C)) :=
          ForgetEnrichment.homTo_id V S.tensorUnit
        rw [hunit]
        simp only [Category.assoc]
        rw [leftUnitor_inv_naturality_assoc,
          ← Category.assoc ((𝟙_ V) ◁ ForgetEnrichment.homTo V f)]
        congr 2
        rw [tensorHom_def']
      rw [← hL]
      have hnat := (TauCeti.UnitGradedNatTrans.toOrdinary
        (EnrichedMonoidalCategory.leftUnitor (V := V) (C := C))).naturality f
      have hX : (TauCeti.UnitGradedNatTrans.toOrdinary
          (EnrichedMonoidalCategory.leftUnitor (V := V) (C := C))).app X =
          (S.leftUnitor X).hom :=
        TauCeti.UnitGradedNatTrans.toOrdinary_app _ (ForgetEnrichment.to V X)
      have hY : (TauCeti.UnitGradedNatTrans.toOrdinary
          (EnrichedMonoidalCategory.leftUnitor (V := V) (C := C))).app Y =
          (S.leftUnitor Y).hom :=
        TauCeti.UnitGradedNatTrans.toOrdinary_app _ (ForgetEnrichment.to V Y)
      have hid : (EnrichedFunctor.id V C).forget.map f = f := by
        dsimp only [EnrichedFunctor.forget, EnrichedFunctor.id]
        rw [Category.comp_id, ForgetEnrichment.homOf_homTo]
      rw [hX, hY, hid] at hnat
      exact hnat)
    (rightUnitor_naturality := fun {X Y} f ↦ by
      let x := ForgetEnrichment.to V X
      let y := ForgetEnrichment.to V Y
      have hL :
          (EnrichedFunctor.rightUnitorObj V EnrichedMonoidalCategory.tensorObj
            (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))).forget.map f =
          S.tensorHom f (𝟙 S.tensorUnit) := by
        apply forgetEnrichment_hom_eq_of_homTo
        change ForgetEnrichment.homTo V f ≫
            ((ρ_ (x ⟶[V] y)).inv ≫
              ((x ⟶[V] y) ◁ eId V (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C)))) ≫
              EnrichedMonoidalCategory.tensorObj.map
                (x, EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))
                (y, EnrichedMonoidalCategory.tensorUnit (V := V) (C := C)) =
          (λ_ (𝟙_ V)).inv ≫
            (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V (𝟙 S.tensorUnit)) ≫
            EnrichedMonoidalCategory.tensorObj.map
              (x, EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))
              (y, EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))
        have hunit : ForgetEnrichment.homTo V (𝟙 S.tensorUnit) =
            eId V (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C)) :=
          ForgetEnrichment.homTo_id V S.tensorUnit
        rw [hunit]
        simp only [Category.assoc]
        rw [rightUnitor_inv_naturality_assoc, unitors_inv_equal,
          ← Category.assoc (ForgetEnrichment.homTo V f ▷ 𝟙_ V)]
        congr 2
        rw [← tensorHom_def]
      rw [← hL]
      have hnat := (TauCeti.UnitGradedNatTrans.toOrdinary
        (EnrichedMonoidalCategory.rightUnitor (V := V) (C := C))).naturality f
      have hX : (TauCeti.UnitGradedNatTrans.toOrdinary
          (EnrichedMonoidalCategory.rightUnitor (V := V) (C := C))).app X =
          (S.rightUnitor X).hom :=
        TauCeti.UnitGradedNatTrans.toOrdinary_app _ (ForgetEnrichment.to V X)
      have hY : (TauCeti.UnitGradedNatTrans.toOrdinary
          (EnrichedMonoidalCategory.rightUnitor (V := V) (C := C))).app Y =
          (S.rightUnitor Y).hom :=
        TauCeti.UnitGradedNatTrans.toOrdinary_app _ (ForgetEnrichment.to V Y)
      have hid : (EnrichedFunctor.id V C).forget.map f = f := by
        dsimp only [EnrichedFunctor.forget, EnrichedFunctor.id]
        rw [Category.comp_id, ForgetEnrichment.homOf_homTo]
      rw [hX, hY, hid] at hnat
      exact hnat)
    (pentagon := fun W X Y Z ↦
      EnrichedMonoidalCategory.pentagon (ForgetEnrichment.to V W) (ForgetEnrichment.to V X)
        (ForgetEnrichment.to V Y) (ForgetEnrichment.to V Z))
    (triangle := fun X Y ↦
      EnrichedMonoidalCategory.triangle (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y))

lemma ForgetEnrichment.tensorObj_of [EnrichedMonoidalCategory V C] (X Y : C) :
    (ForgetEnrichment.of V X ⊗ ForgetEnrichment.of V Y) =
      ForgetEnrichment.of V (eTensorObj V X Y) :=
  rfl

lemma ForgetEnrichment.tensorUnit_eq [EnrichedMonoidalCategory V C] :
    (𝟙_ (ForgetEnrichment V C)) =
      ForgetEnrichment.of V (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C)) :=
  rfl

lemma ForgetEnrichment.homTo_tensorHom [EnrichedMonoidalCategory V C]
    {X₁ Y₁ X₂ Y₂ : ForgetEnrichment V C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    ForgetEnrichment.homTo V (f ⊗ₘ g) =
      (λ_ (𝟙_ V)).inv ≫ eTensorHom V (ForgetEnrichment.homTo V f) (ForgetEnrichment.homTo V g) :=
  rfl

private lemma forgetEnrichment_whiskerLeft [EnrichedMonoidalCategory V C]
    (X : ForgetEnrichment V C) {Y₁ Y₂ : ForgetEnrichment V C} (f : Y₁ ⟶ Y₂) :
    X ◁ f =
      ForgetEnrichment.tensorMor V (C := C) EnrichedMonoidalCategory.tensorObj (𝟙 X) f := by
  rw [← id_tensorHom]
  change ForgetEnrichment.tensorMor V (C := C) EnrichedMonoidalCategory.tensorObj
      (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V (𝟙 X)))
      (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f)) = _
  rw [ForgetEnrichment.homOf_homTo, ForgetEnrichment.homOf_homTo]

private lemma forgetEnrichment_whiskerRight [EnrichedMonoidalCategory V C]
    {X₁ X₂ : ForgetEnrichment V C} (f : X₁ ⟶ X₂) (Y : ForgetEnrichment V C) :
    f ▷ Y =
      ForgetEnrichment.tensorMor V (C := C) EnrichedMonoidalCategory.tensorObj f (𝟙 Y) := by
  rw [← tensorHom_id]
  change ForgetEnrichment.tensorMor V (C := C) EnrichedMonoidalCategory.tensorObj
      (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f))
      (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V (𝟙 Y))) = _
  rw [ForgetEnrichment.homOf_homTo, ForgetEnrichment.homOf_homTo]

/-- The underlying category `ForgetEnrichment V C` of a symmetric enriched monoidal category carries
a canonical `SymmetricCategory` structure. -/
noncomputable instance instSymmetricCategoryForgetEnrichment
    [EnrichedSymmetricMonoidalCategory V C] :
    SymmetricCategory (ForgetEnrichment V C) where
  braiding X Y :=
    @asIso _ _ _ _
      (ForgetEnrichment.homOf V
        (X := EnrichedMonoidalCategory.tensorObj.obj
          (ForgetEnrichment.to V X, ForgetEnrichment.to V Y))
        (Y := EnrichedMonoidalCategory.tensorObj.obj
          (ForgetEnrichment.to V Y, ForgetEnrichment.to V X))
        (unitGradedApp (EnrichedSymmetricMonoidalCategory.braiding (V := V) (C := C))
          (ForgetEnrichment.to V X, ForgetEnrichment.to V Y)))
      (EnrichedSymmetricMonoidalCategory.isIso_braiding _ _)
  braiding_naturality_right X {Y₁ Y₂} f := by
    let x := ForgetEnrichment.to V X
    let y₁ := ForgetEnrichment.to V Y₁
    let y₂ := ForgetEnrichment.to V Y₂
    let g : ForgetEnrichment.of V (C := C × C) (x, y₁) ⟶
        ForgetEnrichment.of V (C := C × C) (x, y₂) :=
      ForgetEnrichment.homOf V (C := C × C) (X := (x, y₁)) (Y := (x, y₂))
        ((λ_ (𝟙_ V)).inv ≫ (eId V x ⊗ₘ ForgetEnrichment.homTo V f))
    have hL : (EnrichedMonoidalCategory.tensorObj (V := V) (C := C)).forget.map g = X ◁ f := by
      rw [forgetEnrichment_whiskerLeft]
      apply forgetEnrichment_hom_eq_of_homTo
      change ((λ_ (𝟙_ V)).inv ≫ (eId V x ⊗ₘ ForgetEnrichment.homTo V f)) ≫
          EnrichedMonoidalCategory.tensorObj.map (x, y₁) (x, y₂) =
        (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V (𝟙 X) ⊗ₘ ForgetEnrichment.homTo V f) ≫
          EnrichedMonoidalCategory.tensorObj.map (x, y₁) (x, y₂)
      rw [ForgetEnrichment.homTo_id, Category.assoc]
    have hR : ((EnrichedFunctor.braidingSwap V C).comp V
        (EnrichedMonoidalCategory.tensorObj (V := V) (C := C))).forget.map g = f ▷ X := by
      rw [forgetEnrichment_whiskerRight]
      apply forgetEnrichment_hom_eq_of_homTo
      change ((λ_ (𝟙_ V)).inv ≫ (eId V x ⊗ₘ ForgetEnrichment.homTo V f)) ≫
          ((β_ (x ⟶[V] x) (y₁ ⟶[V] y₂)).hom ≫
            EnrichedMonoidalCategory.tensorObj.map (y₁, x) (y₂, x)) =
        (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V (𝟙 X)) ≫
          EnrichedMonoidalCategory.tensorObj.map (y₁, x) (y₂, x)
      rw [ForgetEnrichment.homTo_id, Category.assoc, braiding_naturality_assoc, ← Category.assoc]
      congr 2
      rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.comp_id]
    rw [← hL, ← hR]
    have hnat := (TauCeti.UnitGradedNatTrans.toOrdinary
      (EnrichedSymmetricMonoidalCategory.braiding (V := V) (C := C))).naturality g
    rw [TauCeti.UnitGradedNatTrans.toOrdinary_app,
      TauCeti.UnitGradedNatTrans.toOrdinary_app] at hnat
    exact hnat
  braiding_naturality_left {X₁ X₂} f Z := by
    let x₁ := ForgetEnrichment.to V X₁
    let x₂ := ForgetEnrichment.to V X₂
    let z := ForgetEnrichment.to V Z
    let g : ForgetEnrichment.of V (C := C × C) (x₁, z) ⟶
        ForgetEnrichment.of V (C := C × C) (x₂, z) :=
      ForgetEnrichment.homOf V (C := C × C) (X := (x₁, z)) (Y := (x₂, z))
        ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ eId V z))
    have hL : (EnrichedMonoidalCategory.tensorObj (V := V) (C := C)).forget.map g = f ▷ Z := by
      rw [forgetEnrichment_whiskerRight]
      apply forgetEnrichment_hom_eq_of_homTo
      change ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ eId V z)) ≫
          EnrichedMonoidalCategory.tensorObj.map (x₁, z) (x₂, z) =
        (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V (𝟙 Z)) ≫
          EnrichedMonoidalCategory.tensorObj.map (x₁, z) (x₂, z)
      rw [ForgetEnrichment.homTo_id, Category.assoc]
    have hR : ((EnrichedFunctor.braidingSwap V C).comp V
        (EnrichedMonoidalCategory.tensorObj (V := V) (C := C))).forget.map g = Z ◁ f := by
      rw [forgetEnrichment_whiskerLeft]
      apply forgetEnrichment_hom_eq_of_homTo
      change ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ eId V z)) ≫
          ((β_ (x₁ ⟶[V] x₂) (z ⟶[V] z)).hom ≫
            EnrichedMonoidalCategory.tensorObj.map (z, x₁) (z, x₂)) =
        (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V (𝟙 Z) ⊗ₘ ForgetEnrichment.homTo V f) ≫
          EnrichedMonoidalCategory.tensorObj.map (z, x₁) (z, x₂)
      rw [ForgetEnrichment.homTo_id, Category.assoc, braiding_naturality_assoc, ← Category.assoc]
      congr 2
      rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.comp_id]
    rw [← hL, ← hR]
    have hnat := (TauCeti.UnitGradedNatTrans.toOrdinary
      (EnrichedSymmetricMonoidalCategory.braiding (V := V) (C := C))).naturality g
    rw [TauCeti.UnitGradedNatTrans.toOrdinary_app,
      TauCeti.UnitGradedNatTrans.toOrdinary_app] at hnat
    exact hnat
  hexagon_forward X Y Z :=
    EnrichedSymmetricMonoidalCategory.hexagon_forward (ForgetEnrichment.to V X)
      (ForgetEnrichment.to V Y) (ForgetEnrichment.to V Z)
  hexagon_reverse X Y Z := by
    let β (A B : ForgetEnrichment V C) : (A ⊗ B) ⟶ (B ⊗ A) :=
      ForgetEnrichment.homOf V
        (X := EnrichedMonoidalCategory.tensorObj.obj
          (ForgetEnrichment.to V A, ForgetEnrichment.to V B))
        (Y := EnrichedMonoidalCategory.tensorObj.obj
          (ForgetEnrichment.to V B, ForgetEnrichment.to V A))
        (unitGradedApp (EnrichedSymmetricMonoidalCategory.braiding (V := V) (C := C))
          (ForgetEnrichment.to V A, ForgetEnrichment.to V B))
    have hsym : ∀ A B : ForgetEnrichment V C, β A B ≫ β B A = 𝟙 (A ⊗ B) := fun A B ↦
      EnrichedSymmetricMonoidalCategory.symmetry (ForgetEnrichment.to V A)
        (ForgetEnrichment.to V B)
    have hhex := EnrichedSymmetricMonoidalCategory.hexagon_forward (V := V)
      (ForgetEnrichment.to V Z) (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)
    have hhex' :
        (α_ Z X Y).hom ≫ β Z (X ⊗ Y) ≫ (α_ X Y Z).hom =
          (β Z X ▷ Y) ≫ (α_ X Z Y).hom ≫ (X ◁ β Z Y) := by
      rw [forgetEnrichment_whiskerRight, forgetEnrichment_whiskerLeft]
      exact hhex
    have h2 : (X ◁ β Z Y) ≫ (X ◁ β Y Z) = 𝟙 (X ⊗ (Z ⊗ Y)) := by
      rw [← whiskerLeft_comp, hsym Z Y, whiskerLeft_id]
    have h3 : (β Z X ▷ Y) ≫ (β X Z ▷ Y) = 𝟙 ((Z ⊗ X) ⊗ Y) := by
      rw [← comp_whiskerRight, hsym Z X, id_whiskerRight]
    have hLM :
        ((α_ X Y Z).inv ≫ β (X ⊗ Y) Z ≫ (α_ Z X Y).inv) ≫
            ((α_ Z X Y).hom ≫ β Z (X ⊗ Y) ≫ (α_ X Y Z).hom) =
          𝟙 (X ⊗ (Y ⊗ Z)) := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (β (X ⊗ Y) Z), hsym (X ⊗ Y) Z, Category.id_comp, Iso.inv_hom_id]
    have hNR :
        ((β Z X ▷ Y) ≫ (α_ X Z Y).hom ≫ (X ◁ β Z Y)) ≫
            ((X ◁ β Y Z) ≫ (α_ X Z Y).inv ≫ (β X Z ▷ Y)) =
          𝟙 ((Z ⊗ X) ⊗ Y) := by
      simp only [Category.assoc]
      rw [← Category.assoc (X ◁ β Z Y), h2, Category.id_comp, Iso.hom_inv_id_assoc, h3]
    change (α_ X Y Z).inv ≫ β (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      (X ◁ β Y Z) ≫ (α_ X Z Y).inv ≫ (β X Z ▷ Y)
    calc
      (α_ X Y Z).inv ≫ β (X ⊗ Y) Z ≫ (α_ Z X Y).inv
          = ((α_ X Y Z).inv ≫ β (X ⊗ Y) Z ≫ (α_ Z X Y).inv) ≫
              (((β Z X ▷ Y) ≫ (α_ X Z Y).hom ≫ (X ◁ β Z Y)) ≫
                ((X ◁ β Y Z) ≫ (α_ X Z Y).inv ≫ (β X Z ▷ Y))) := by
            rw [hNR, Category.comp_id]
      _ = (((α_ X Y Z).inv ≫ β (X ⊗ Y) Z ≫ (α_ Z X Y).inv) ≫
              ((α_ Z X Y).hom ≫ β Z (X ⊗ Y) ≫ (α_ X Y Z).hom)) ≫
            ((X ◁ β Y Z) ≫ (α_ X Z Y).inv ≫ (β X Z ▷ Y)) := by
            rw [← hhex']
            simp only [Category.assoc]
      _ = (X ◁ β Y Z) ≫ (α_ X Z Y).inv ≫ (β X Z ▷ Y) := by
            rw [hLM, Category.id_comp]
  symmetry X Y :=
    EnrichedSymmetricMonoidalCategory.symmetry (ForgetEnrichment.to V X)
      (ForgetEnrichment.to V Y)

end EnrichedMonoidalForget

end CategoryTheory
