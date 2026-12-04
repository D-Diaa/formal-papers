module

public import PaperLib.CategoryTheory.Enriched.BaseChange
public import PaperLib.CategoryTheory.Enriched.Monoidal

/-!
# Symmetric Monoidal Change of Base for Enriched Categories

Building on `PaperLib.CategoryTheory.Enriched.BaseChange` and
`PaperLib.CategoryTheory.Enriched.Monoidal`, this module formalizes symmetric (braided) lax
monoidal change of enrichment base along a braided lax monoidal functor `N : V ⥤ W`:
1. **Transport of Unit-Graded Transformations**:
   `CategoryTheory.transportUnitGradedNatTrans`, sending a unit-graded `V`-natural
   transformation `α : F ⟹ G` to a unit-graded `W`-natural transformation
   `EnrichedFunctor.transport N F ⟹ EnrichedFunctor.transport N G`.
2. **Comparison Functor and Monoidal Change of Base**:
   Given a braided lax monoidal functor `N : V ⥤ W` (`[N.LaxBraided]`), construction of
   `EnrichedMonoidalCategory W (TransportEnrichment N C)` and
   `EnrichedSymmetricMonoidalCategory W (TransportEnrichment N C)`, together with the proof that
   `CategoryTheory.EnrichedCat.forgetChangeOfBase N C` is a strict monoidal and strict braided
   (symmetric) monoidal functor (`ε = 𝟙 _`, `η = 𝟙 _`, `μ X Y = 𝟙 _`, `δ X Y = 𝟙 _`).

## Main declarations
- `CategoryTheory.transportUnitGradedNatTrans`
- `CategoryTheory.transportObjOf`, `CategoryTheory.transportObjTo`
- `CategoryTheory.EnrichedCat.forgetChangeOfBase`,
  `CategoryTheory.EnrichedFunctor.tensorTransportComparison`,
  `CategoryTheory.TransportEnrichment.enrichedMonoidalCategory`,
  `CategoryTheory.TransportEnrichment.enrichedSymmetricMonoidalCategory`,
  `CategoryTheory.EnrichedCat.forgetChangeOfBase_monoidal`,
  `CategoryTheory.EnrichedCat.forgetChangeOfBase_braided`

References: G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Cambridge Univ. Press,
1982, Ch. 1; G. S. H. Cruttwell, *Normed Spaces and the Change of Base for Enriched Categories*,
Ph.D. thesis, Dalhousie Univ., 2008, Ch. 4–5 (Theorem 5.7.1).
All labels below refer:
- `\label{def:embc:transport-unit-graded}`: `CategoryTheory.transportUnitGradedNatTrans`.
- `\label{thm:embc:monoidal-base-change}`: `CategoryTheory.transportObjOf`,
  `CategoryTheory.transportObjTo`, `CategoryTheory.EnrichedCat.forgetChangeOfBase`,
  `CategoryTheory.EnrichedCat.forgetChangeOfBase_obj`,
  `CategoryTheory.EnrichedCat.forgetChangeOfBase_map`,
  `CategoryTheory.EnrichedFunctor.tensorTransportComparison`,
  `CategoryTheory.TransportEnrichment.enrichedMonoidalCategory`,
  `CategoryTheory.TransportEnrichment.enrichedSymmetricMonoidalCategory`,
  `CategoryTheory.EnrichedCat.forgetChangeOfBase_monoidal`,
  `CategoryTheory.EnrichedCat.forgetChangeOfBase_braided`,
  `CategoryTheory.EnrichedCat.forgetChangeOfBase_ε`,
  `CategoryTheory.EnrichedCat.forgetChangeOfBase_μ`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory SymmetricCategory

namespace CategoryTheory

section ChangeOfBase

universe w w' v v' u u₁ u₂

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
variable {W : Type v'} [Category.{w'} W] [MonoidalCategory W] [SymmetricCategory W]

/-- Transport a unit-graded `V`-natural transformation along a lax monoidal functor
`N : V ⥤ W`. -/
noncomputable def transportUnitGradedNatTrans (N : V ⥤ W) [N.LaxMonoidal]
    {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {F G : EnrichedFunctor V A B} (α : TauCeti.UnitGradedNatTrans F G) :
    TauCeti.UnitGradedNatTrans (EnrichedFunctor.transport N F) (EnrichedFunctor.transport N G) where
  app X := Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α (X : A))
  naturality X Y := by
    let x : A := X
    let y : A := Y
    change (β_ (𝟙_ W) (N.obj (x ⟶[V] y))).hom ≫
        (N.map (F.map x y) ⊗ₘ (Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α y))) ≫
        Functor.LaxMonoidal.μ N _ _ ≫ N.map (eComp V (F.obj x) (F.obj y) (G.obj y)) =
      ((Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α x)) ⊗ₘ N.map (G.map x y)) ≫
        Functor.LaxMonoidal.μ N _ _ ≫ N.map (eComp V (F.obj x) (G.obj x) (G.obj y))
    have hbrW : (β_ (𝟙_ W) (N.obj (x ⟶[V] y))).hom =
        (λ_ (N.obj (x ⟶[V] y))).hom ≫ (ρ_ (N.obj (x ⟶[V] y))).inv := by
      rw [← Category.comp_id (β_ _ _).hom, ← Iso.hom_inv_id (ρ_ (N.obj (x ⟶[V] y))),
        ← Category.assoc, braiding_rightUnitor]
    have hbrV : (ρ_ (x ⟶[V] y)).inv = (λ_ (x ⟶[V] y)).inv ≫ (β_ (𝟙_ V) (x ⟶[V] y)).hom := by
      have h1 : (λ_ (x ⟶[V] y)).inv ≫ (β_ (𝟙_ V) (x ⟶[V] y)).hom ≫ (ρ_ (x ⟶[V] y)).hom =
          𝟙 (x ⟶[V] y) := by
        rw [braiding_rightUnitor, Iso.inv_hom_id]
      rw [← Category.id_comp (ρ_ (x ⟶[V] y)).inv, ← h1, Category.assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hL : (β_ (𝟙_ W) (N.obj (x ⟶[V] y))).hom ≫
        (N.map (F.map x y) ⊗ₘ (Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α y))) ≫
        Functor.LaxMonoidal.μ N _ _ ≫ N.map (eComp V (F.obj x) (F.obj y) (G.obj y)) =
        (λ_ (N.obj (x ⟶[V] y))).hom ≫ N.map ((λ_ (x ⟶[V] y)).inv ≫
          (β_ (𝟙_ V) (x ⟶[V] y)).hom ≫ (F.map x y ⊗ₘ unitGradedApp α y) ≫
          eComp V (F.obj x) (F.obj y) (G.obj y)) := by
      have h1 : N.map (F.map x y) ⊗ₘ (Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α y)) =
          (N.obj (x ⟶[V] y) ◁ Functor.LaxMonoidal.ε N) ≫
            (N.map (F.map x y) ⊗ₘ N.map (unitGradedApp α y)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      have hru : (ρ_ (N.obj (x ⟶[V] y))).inv ≫ (N.obj (x ⟶[V] y) ◁ Functor.LaxMonoidal.ε N) ≫
          Functor.LaxMonoidal.μ N (x ⟶[V] y) (𝟙_ V) = N.map (ρ_ (x ⟶[V] y)).inv :=
        Functor.LaxMonoidal.right_unitality_inv N (x ⟶[V] y)
      rw [hbrW, h1, Category.assoc, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc,
        reassoc_of% hru, ← N.map_comp, ← N.map_comp, hbrV, Category.assoc]
    have hR : ((Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α x)) ⊗ₘ N.map (G.map x y)) ≫
        Functor.LaxMonoidal.μ N _ _ ≫ N.map (eComp V (F.obj x) (G.obj x) (G.obj y)) =
        (λ_ (N.obj (x ⟶[V] y))).hom ≫ N.map ((λ_ (x ⟶[V] y)).inv ≫
          (unitGradedApp α x ⊗ₘ G.map x y) ≫ eComp V (F.obj x) (G.obj x) (G.obj y)) := by
      have h2 : (Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α x)) ⊗ₘ N.map (G.map x y) =
          (Functor.LaxMonoidal.ε N ▷ N.obj (x ⟶[V] y)) ≫
            (N.map (unitGradedApp α x) ⊗ₘ N.map (G.map x y)) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      have hlu : (Functor.LaxMonoidal.ε N ▷ N.obj (x ⟶[V] y)) ≫
          Functor.LaxMonoidal.μ N (𝟙_ V) (x ⟶[V] y) =
          (λ_ (N.obj (x ⟶[V] y))).hom ≫ N.map (λ_ (x ⟶[V] y)).inv := by
        rw [← Functor.LaxMonoidal.left_unitality_inv, Iso.hom_inv_id_assoc]
      rw [h2, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc, reassoc_of% hlu,
        ← N.map_comp, ← N.map_comp]
    have hnat : (β_ (𝟙_ V) (x ⟶[V] y)).hom ≫ (F.map x y ⊗ₘ unitGradedApp α y) ≫
        eComp V (F.obj x) (F.obj y) (G.obj y) =
      (unitGradedApp α x ⊗ₘ G.map x y) ≫ eComp V (F.obj x) (G.obj x) (G.obj y) :=
      α.naturality x y
    rw [hL, hR, hnat]

/-- View an object of `C` as an object of `TransportEnrichment N C`. -/
@[implicit_reducible]
def transportObjOf (N : V ⥤ W) [N.LaxMonoidal] {C : Type u} (X : C) :
    TransportEnrichment N C :=
  X

/-- View an object of `TransportEnrichment N C` as an object of `C`. -/
@[implicit_reducible]
def transportObjTo (N : V ⥤ W) [N.LaxMonoidal] {C : Type u} (X : TransportEnrichment N C) :
    C :=
  X

omit [SymmetricCategory V] [SymmetricCategory W] in
@[simp]
lemma transportObjTo_of (N : V ⥤ W) [N.LaxMonoidal] {C : Type u} (X : C) :
    transportObjTo N (transportObjOf N X) = X :=
  rfl

omit [SymmetricCategory V] [SymmetricCategory W] in
@[simp]
lemma transportObjOf_to (N : V ⥤ W) [N.LaxMonoidal] {C : Type u} (X : TransportEnrichment N C) :
    transportObjOf N (transportObjTo N X) = X :=
  rfl

omit [SymmetricCategory V] [SymmetricCategory W] in
lemma transportHom_eq (N : V ⥤ W) [N.LaxMonoidal] {C : Type u} [EnrichedCategory V C]
    (X Y : TransportEnrichment N C) :
    (X ⟶[W] Y) = N.obj (transportObjTo N X ⟶[V] transportObjTo N Y) :=
  rfl

omit [SymmetricCategory V] [SymmetricCategory W] in
lemma transportId_eq (N : V ⥤ W) [N.LaxMonoidal] {C : Type u} [EnrichedCategory V C]
    (X : TransportEnrichment N C) :
    eId W X = Functor.LaxMonoidal.ε N ≫ N.map (eId V (C := C) (transportObjTo N X)) :=
  rfl

omit [SymmetricCategory V] [SymmetricCategory W] in
lemma transportComp_eq (N : V ⥤ W) [N.LaxMonoidal] {C : Type u} [EnrichedCategory V C]
    (X Y Z : TransportEnrichment N C) :
    eComp W X Y Z =
      Functor.LaxMonoidal.μ N _ _ ≫
        N.map (eComp V (C := C) (transportObjTo N X) (transportObjTo N Y) (transportObjTo N Z)) :=
  rfl

omit [SymmetricCategory V] [SymmetricCategory W] in
private lemma laxMonoidal_ε_map_leftUnitor_inv (N : V ⥤ W) [N.LaxMonoidal] :
    Functor.LaxMonoidal.ε N ≫ N.map (λ_ (𝟙_ V)).inv =
      (λ_ (𝟙_ W)).inv ≫ (Functor.LaxMonoidal.ε N ⊗ₘ Functor.LaxMonoidal.ε N) ≫
        Functor.LaxMonoidal.μ N (𝟙_ V) (𝟙_ V) := by
  rw [Functor.LaxMonoidal.ε_tensorHom_comp_μ, leftUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc]

omit [SymmetricCategory V] [SymmetricCategory W] in
private lemma laxMonoidal_comp_hom (N : V ⥤ W) [N.LaxMonoidal] {A B D : V}
    (φ : 𝟙_ V ⟶ A) (ψ : 𝟙_ V ⟶ B) (m : A ⊗ B ⟶ D) :
    Functor.LaxMonoidal.ε N ≫ N.map (((λ_ (𝟙_ V)).inv ≫ (φ ⊗ₘ ψ)) ≫ m) =
      (λ_ (𝟙_ W)).inv ≫
        ((Functor.LaxMonoidal.ε N ≫ N.map φ) ⊗ₘ (Functor.LaxMonoidal.ε N ≫ N.map ψ)) ≫
        Functor.LaxMonoidal.μ N A B ≫ N.map m := by
  rw [N.map_comp, N.map_comp, ← Category.assoc, ← Category.assoc,
    laxMonoidal_ε_map_leftUnitor_inv N]
  simp only [Category.assoc]
  congr 1
  rw [← Functor.LaxMonoidal.μ_natural_assoc, ← tensorHom_comp_tensorHom_assoc]

namespace EnrichedCat

/-- The canonical underlying change-of-base functor
`ForgetEnrichment V C ⥤ ForgetEnrichment W (TransportEnrichment N C)` induced by a lax monoidal
functor `N : V ⥤ W`, sending `X ↦ X` and `f : 𝟙_ V ⟶ (X ⟶[V] Y)` to `ε N ≫ N.map f`. -/
def forgetChangeOfBase (N : V ⥤ W) [N.LaxMonoidal] (C : Type u) [EnrichedCategory V C] :
    ForgetEnrichment V C ⥤ ForgetEnrichment W (TransportEnrichment N C) where
  obj X :=
    ForgetEnrichment.of W (C := TransportEnrichment N C)
      (transportObjOf N (ForgetEnrichment.to (C := C) V X))
  map {X Y} f :=
    ForgetEnrichment.homOf W (C := TransportEnrichment N C)
      (X := transportObjOf N (ForgetEnrichment.to (C := C) V X))
      (Y := transportObjOf N (ForgetEnrichment.to (C := C) V Y))
      (Functor.LaxMonoidal.ε N ≫ N.map (ForgetEnrichment.homTo (C := C) V f))
  map_id X := by
    let x' : TransportEnrichment N C := transportObjOf N (ForgetEnrichment.to (C := C) V X)
    rw [← ForgetEnrichment.homOf_eId W (C := TransportEnrichment N C) x']
    apply congrArg (ForgetEnrichment.homOf W (C := TransportEnrichment N C) (X := x') (Y := x'))
    rw [transportId_eq, ForgetEnrichment.homTo_id]
    rfl
  map_comp {X Y Z} f g := by
    let x' : TransportEnrichment N C := transportObjOf N (ForgetEnrichment.to (C := C) V X)
    let y' : TransportEnrichment N C := transportObjOf N (ForgetEnrichment.to (C := C) V Y)
    let z' : TransportEnrichment N C := transportObjOf N (ForgetEnrichment.to (C := C) V Z)
    let f' : 𝟙_ W ⟶ (x' ⟶[W] y') :=
      Functor.LaxMonoidal.ε N ≫ N.map (ForgetEnrichment.homTo (C := C) V f)
    let g' : 𝟙_ W ⟶ (y' ⟶[W] z') :=
      Functor.LaxMonoidal.ε N ≫ N.map (ForgetEnrichment.homTo (C := C) V g)
    refine Eq.trans ?_
      (ForgetEnrichment.homOf_comp W (C := TransportEnrichment N C)
        (X := x') (Y := y') (Z := z') f' g')
    apply congrArg (ForgetEnrichment.homOf W (C := TransportEnrichment N C) (X := x') (Y := z'))
    dsimp only [f', g']
    rw [ForgetEnrichment.homTo_comp, transportComp_eq]
    exact laxMonoidal_comp_hom N _ _ _

omit [SymmetricCategory V] [SymmetricCategory W] in
@[simp]
lemma forgetChangeOfBase_obj (N : V ⥤ W) [N.LaxMonoidal] (C : Type u) [EnrichedCategory V C]
    (X : ForgetEnrichment V C) :
    (forgetChangeOfBase N C).obj X =
      ForgetEnrichment.of W (C := TransportEnrichment N C)
        (transportObjOf N (ForgetEnrichment.to (C := C) V X)) :=
  rfl

omit [SymmetricCategory V] [SymmetricCategory W] in
@[simp]
lemma forgetChangeOfBase_map (N : V ⥤ W) [N.LaxMonoidal] (C : Type u) [EnrichedCategory V C]
    {X Y : ForgetEnrichment V C} (f : X ⟶ Y) :
    (forgetChangeOfBase N C).map f =
      ForgetEnrichment.homOf W (C := TransportEnrichment N C)
        (X := transportObjOf N (ForgetEnrichment.to (C := C) V X))
        (Y := transportObjOf N (ForgetEnrichment.to (C := C) V Y))
        (Functor.LaxMonoidal.ε N ≫ N.map (ForgetEnrichment.homTo (C := C) V f)) :=
  rfl

end EnrichedCat

namespace EnrichedFunctor

/-- Comparison `W`-functor
`TransportEnrichment N C × TransportEnrichment N C ⥤ TransportEnrichment N (C × C)`
given on hom-objects by `Functor.LaxMonoidal.μ N`. -/
@[simps]
def tensorTransportComparison (N : V ⥤ W) [N.LaxBraided]
    (C : Type u) [EnrichedCategory V C] :
    EnrichedFunctor W (TransportEnrichment N C × TransportEnrichment N C)
      (TransportEnrichment N (C × C)) where
  obj X := transportObjOf N (transportObjTo N X.1, transportObjTo N X.2)
  map X Y :=
    Functor.LaxMonoidal.μ N
      (transportObjTo N X.1 ⟶[V] transportObjTo N Y.1)
      (transportObjTo N X.2 ⟶[V] transportObjTo N Y.2)
  map_id X := by
    let x₁ : C := transportObjTo N X.1
    let x₂ : C := transportObjTo N X.2
    let X' : TransportEnrichment N (C × C) := transportObjOf N (x₁, x₂)
    rw [TauCeti.eId_tensor_eq]
    change ((λ_ (𝟙_ W)).inv ≫
        (eId W (C := TransportEnrichment N C) X.1 ⊗ₘ eId W (C := TransportEnrichment N C) X.2)) ≫
        Functor.LaxMonoidal.μ N (x₁ ⟶[V] x₁) (x₂ ⟶[V] x₂) =
      eId W (C := TransportEnrichment N (C × C)) X'
    dsimp only [X', x₁, x₂]
    simp only [transportHom_eq, transportId_eq, transportObjTo_of]
    rw [TauCeti.eId_tensor_eq (V := V) (C := C) (D := C)
      (transportObjTo N X.1, transportObjTo N X.2)]
    dsimp only
    rw [Category.assoc, ← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural,
      ← reassoc_of% (laxMonoidal_ε_map_leftUnitor_inv N), ← N.map_comp]
  map_comp X Y Z := by
    let x₁ : C := transportObjTo N X.1
    let y₁ : C := transportObjTo N Y.1
    let z₁ : C := transportObjTo N Z.1
    let x₂ : C := transportObjTo N X.2
    let y₂ : C := transportObjTo N Y.2
    let z₂ : C := transportObjTo N Z.2
    let X' : TransportEnrichment N (C × C) := transportObjOf N (x₁, x₂)
    let Y' : TransportEnrichment N (C × C) := transportObjOf N (y₁, y₂)
    let Z' : TransportEnrichment N (C × C) := transportObjOf N (z₁, z₂)
    rw [TauCeti.eComp_tensor_eq]
    change (tensorμ (N.obj (x₁ ⟶[V] y₁)) (N.obj (x₂ ⟶[V] y₂))
          (N.obj (y₁ ⟶[V] z₁)) (N.obj (y₂ ⟶[V] z₂)) ≫
        (eComp W (C := TransportEnrichment N C) X.1 Y.1 Z.1 ⊗ₘ
          eComp W (C := TransportEnrichment N C) X.2 Y.2 Z.2)) ≫
        Functor.LaxMonoidal.μ N (x₁ ⟶[V] z₁) (x₂ ⟶[V] z₂) =
      (Functor.LaxMonoidal.μ N (x₁ ⟶[V] y₁) (x₂ ⟶[V] y₂) ⊗ₘ
        Functor.LaxMonoidal.μ N (y₁ ⟶[V] z₁) (y₂ ⟶[V] z₂)) ≫
        eComp W (C := TransportEnrichment N (C × C)) X' Y' Z'
    dsimp only [X', Y', Z', x₁, y₁, z₁, x₂, y₂, z₂]
    simp only [transportHom_eq, transportComp_eq, transportObjTo_of]
    rw [TauCeti.eComp_tensor_eq (V := V) (C := C) (D := C)
      (transportObjTo N X.1, transportObjTo N X.2)
      (transportObjTo N Y.1, transportObjTo N Y.2)
      (transportObjTo N Z.1, transportObjTo N Z.2)]
    dsimp only
    rw [Category.assoc, ← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural,
      tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc, ← N.map_comp]
    simp only [TauCeti.eHom_tensor_eq]

end EnrichedFunctor

section TransportMonoidal

variable (N : V ⥤ W) [N.LaxBraided] (C : Type u) [EnrichedCategory V C]

private lemma forgetChangeOfBase_naturality_transport
    {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {F G : EnrichedFunctor V A B} (α : TauCeti.UnitGradedNatTrans F G)
    (X Y : TransportEnrichment N A) :
    (EnrichedFunctor.transport N F).map X Y ≫
        eHomWhiskerLeft W (ForgetEnrichment.of W ((EnrichedFunctor.transport N F).obj X))
          (ForgetEnrichment.homOf W
            (Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α (transportObjTo N Y)))) =
      (EnrichedFunctor.transport N G).map X Y ≫
        eHomWhiskerRight W
          (ForgetEnrichment.homOf W
            (Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α (transportObjTo N X))))
          (ForgetEnrichment.of W ((EnrichedFunctor.transport N G).obj Y)) := by
  let x := transportObjTo N X
  let y := transportObjTo N Y
  have hV := (TauCeti.unitGradedNaturality_iff F G x y
    (unitGradedApp α x) (unitGradedApp α y)).mp (α.naturality x y)
  change F.map x y ≫ (ρ_ (F.obj x ⟶[V] F.obj y)).inv ≫
      ((F.obj x ⟶[V] F.obj y) ◁ unitGradedApp α y) ≫ eComp V (F.obj x) (F.obj y) (G.obj y) =
    G.map x y ≫ (λ_ (G.obj x ⟶[V] G.obj y)).inv ≫
      (unitGradedApp α x ▷ (G.obj x ⟶[V] G.obj y)) ≫ eComp V (F.obj x) (G.obj x) (G.obj y) at hV
  change N.map (F.map x y) ≫ (ρ_ (N.obj (F.obj x ⟶[V] F.obj y))).inv ≫
      (N.obj (F.obj x ⟶[V] F.obj y) ◁ (Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α y))) ≫
      Functor.LaxMonoidal.μ N _ _ ≫ N.map (eComp V (F.obj x) (F.obj y) (G.obj y)) =
    N.map (G.map x y) ≫ (λ_ (N.obj (G.obj x ⟶[V] G.obj y))).inv ≫
      ((Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α x)) ▷ N.obj (G.obj x ⟶[V] G.obj y)) ≫
      Functor.LaxMonoidal.μ N _ _ ≫ N.map (eComp V (F.obj x) (G.obj x) (G.obj y))
  rw [MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc]
  simp only [Functor.LaxMonoidal.right_unitality_inv_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc, ← N.map_comp]
  exact congrArg N.map hV

private lemma forgetChangeOfBase_map_tensorMor [EnrichedMonoidalCategory V C]
    {X₁ Y₁ X₂ Y₂ : C}
    (f : ForgetEnrichment.of V X₁ ⟶ ForgetEnrichment.of V Y₁)
    (g : ForgetEnrichment.of V X₂ ⟶ ForgetEnrichment.of V Y₂) :
    (EnrichedCat.forgetChangeOfBase N C).map
        (ForgetEnrichment.tensorMor V (C := C) EnrichedMonoidalCategory.tensorObj f g) =
      ForgetEnrichment.tensorMor W (C := TransportEnrichment N C)
        ((EnrichedFunctor.tensorTransportComparison N C).comp W
          (EnrichedFunctor.transport N EnrichedMonoidalCategory.tensorObj))
        ((EnrichedCat.forgetChangeOfBase N C).map f)
        ((EnrichedCat.forgetChangeOfBase N C).map g) := by
  have h := laxMonoidal_comp_hom N (ForgetEnrichment.homTo V f) (ForgetEnrichment.homTo V g)
    (EnrichedMonoidalCategory.tensorObj.map (X₁, X₂) (Y₁, Y₂))
  simp only [Category.assoc] at h
  change ForgetEnrichment.homOf W
      (X := transportObjOf N ((EnrichedMonoidalCategory.tensorObj (V := V)).obj (X₁, X₂)))
      (Y := transportObjOf N ((EnrichedMonoidalCategory.tensorObj (V := V)).obj (Y₁, Y₂)))
      (Functor.LaxMonoidal.ε N ≫ N.map ((λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g) ≫
        EnrichedMonoidalCategory.tensorObj.map (X₁, X₂) (Y₁, Y₂))) =
    ForgetEnrichment.homOf W
      (X := transportObjOf N ((EnrichedMonoidalCategory.tensorObj (V := V)).obj (X₁, X₂)))
      (Y := transportObjOf N ((EnrichedMonoidalCategory.tensorObj (V := V)).obj (Y₁, Y₂)))
      ((λ_ (𝟙_ W)).inv ≫
        ((Functor.LaxMonoidal.ε N ≫ N.map (ForgetEnrichment.homTo V f)) ⊗ₘ
          (Functor.LaxMonoidal.ε N ≫ N.map (ForgetEnrichment.homTo V g))) ≫
        Functor.LaxMonoidal.μ N
          (ForgetEnrichment.to V (ForgetEnrichment.of V X₁) ⟶[V]
            ForgetEnrichment.to V (ForgetEnrichment.of V Y₁))
          (ForgetEnrichment.to V (ForgetEnrichment.of V X₂) ⟶[V]
            ForgetEnrichment.to V (ForgetEnrichment.of V Y₂)) ≫
        N.map (EnrichedMonoidalCategory.tensorObj.map (X₁, X₂) (Y₁, Y₂)))
  exact congrArg (ForgetEnrichment.homOf W
    (X := transportObjOf N ((EnrichedMonoidalCategory.tensorObj (V := V)).obj (X₁, X₂)))
    (Y := transportObjOf N ((EnrichedMonoidalCategory.tensorObj (V := V)).obj (Y₁, Y₂)))) h

private lemma forgetChangeOfBase_map_homOf {X Y : C} (f : 𝟙_ V ⟶ (X ⟶[V] Y)) :
    (EnrichedCat.forgetChangeOfBase N C).map (ForgetEnrichment.homOf V f) =
      ForgetEnrichment.homOf W (X := transportObjOf N X) (Y := transportObjOf N Y)
        (Functor.LaxMonoidal.ε N ≫ N.map f) := by
  dsimp only [EnrichedCat.forgetChangeOfBase]
  rw [ForgetEnrichment.homTo_homOf]

private lemma forgetChangeOfBase_map_id_of (X : C) :
    (EnrichedCat.forgetChangeOfBase N C).map (𝟙 (ForgetEnrichment.of V X)) =
      𝟙 (ForgetEnrichment.of W (transportObjOf N X)) :=
  (EnrichedCat.forgetChangeOfBase N C).map_id (ForgetEnrichment.of V X)

private lemma map_eHomWhiskerLeft_transport {A : V} {X Y Z : C}
    (m : A ⟶ (X ⟶[V] Y)) (a : 𝟙_ V ⟶ (Y ⟶[V] Z)) :
    N.map m ≫ eHomWhiskerLeft W (ForgetEnrichment.of W (transportObjOf N X))
        (ForgetEnrichment.homOf W (X := transportObjOf N Y) (Y := transportObjOf N Z)
          (Functor.LaxMonoidal.ε N ≫ N.map a)) =
      N.map (m ≫ eHomWhiskerLeft V (ForgetEnrichment.of V X) (ForgetEnrichment.homOf V a)) := by
  change N.map m ≫ (ρ_ (N.obj (X ⟶[V] Y))).inv ≫
      (N.obj (X ⟶[V] Y) ◁ (Functor.LaxMonoidal.ε N ≫ N.map a)) ≫
      Functor.LaxMonoidal.μ N (X ⟶[V] Y) (Y ⟶[V] Z) ≫ N.map (eComp V X Y Z) =
    N.map (m ≫ (ρ_ (X ⟶[V] Y)).inv ≫ ((X ⟶[V] Y) ◁ a) ≫ eComp V X Y Z)
  rw [MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc, ← N.map_comp, ← N.map_comp, ← N.map_comp]

private lemma map_eHomWhiskerRight_transport {A : V} {X Y Z : C}
    (m : A ⟶ (Y ⟶[V] Z)) (a : 𝟙_ V ⟶ (X ⟶[V] Y)) :
    N.map m ≫ eHomWhiskerRight W
        (ForgetEnrichment.homOf W (X := transportObjOf N X) (Y := transportObjOf N Y)
          (Functor.LaxMonoidal.ε N ≫ N.map a))
        (ForgetEnrichment.of W (transportObjOf N Z)) =
      N.map (m ≫ eHomWhiskerRight V (ForgetEnrichment.homOf V a) (ForgetEnrichment.of V Z)) := by
  change N.map m ≫ (λ_ (N.obj (Y ⟶[V] Z))).inv ≫
      ((Functor.LaxMonoidal.ε N ≫ N.map a) ▷ N.obj (Y ⟶[V] Z)) ≫
      Functor.LaxMonoidal.μ N (X ⟶[V] Y) (Y ⟶[V] Z) ≫ N.map (eComp V X Y Z) =
    N.map (m ≫ (λ_ (Y ⟶[V] Z)).inv ≫ (a ▷ (Y ⟶[V] Z)) ≫ eComp V X Y Z)
  rw [comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc, ← N.map_comp, ← N.map_comp, ← N.map_comp]

/-- Transport an enriched monoidal category structure along a braided lax monoidal functor
`N : V ⥤ W` (Cruttwell 2008, Theorem 5.7.1). -/
@[instance_reducible]
noncomputable instance TransportEnrichment.enrichedMonoidalCategory [EnrichedMonoidalCategory V C] :
    EnrichedMonoidalCategory W (TransportEnrichment N C) where
  tensorObj :=
    (EnrichedFunctor.tensorTransportComparison N C).comp W
      (EnrichedFunctor.transport N (EnrichedMonoidalCategory.tensorObj (V := V)))
  tensorUnit := transportObjOf N (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C))
  associator :=
    { app := fun X ↦
        Functor.LaxMonoidal.ε N ≫
          N.map (unitGradedApp (EnrichedMonoidalCategory.associator (V := V) (C := C))
            ((transportObjTo N X.1.1, transportObjTo N X.1.2), transportObjTo N X.2))
      naturality := fun X Y ↦ by
        apply (TauCeti.unitGradedNaturality_iff _ _ X Y _ _).mpr
        let T := EnrichedMonoidalCategory.tensorObj (V := V) (C := C)
        let TW := (EnrichedFunctor.tensorTransportComparison N C).comp W
          (EnrichedFunctor.transport N T)
        let α := EnrichedMonoidalCategory.associator (V := V) (C := C)
        let x₁ := transportObjTo N X.1.1; let x₂ := transportObjTo N X.1.2
        let x₃ := transportObjTo N X.2
        let y₁ := transportObjTo N Y.1.1; let y₂ := transportObjTo N Y.1.2
        let y₃ := transportObjTo N Y.2
        let AL := EnrichedFunctor.associatorLeft V T
        let AR := EnrichedFunctor.associatorRight V T
        have hV := (TauCeti.unitGradedNaturality_iff AL AR
          ((x₁, x₂), x₃) ((y₁, y₂), y₃)
          (unitGradedApp α ((x₁, x₂), x₃)) (unitGradedApp α ((y₁, y₂), y₃))).mp
          (α.naturality ((x₁, x₂), x₃) ((y₁, y₂), y₃))
        let P : ((N.obj (x₁ ⟶[V] y₁) ⊗ N.obj (x₂ ⟶[V] y₂)) ⊗ N.obj (x₃ ⟶[V] y₃)) ⟶
            N.obj (((x₁, x₂), x₃) ⟶[V] ((y₁, y₂), y₃)) :=
          (Functor.LaxMonoidal.μ N (x₁ ⟶[V] y₁) (x₂ ⟶[V] y₂) ▷ N.obj (x₃ ⟶[V] y₃)) ≫
            Functor.LaxMonoidal.μ N ((x₁ ⟶[V] y₁) ⊗ (x₂ ⟶[V] y₂)) (x₃ ⟶[V] y₃)
        have hmapL :
            (EnrichedFunctor.associatorLeft W TW).map X Y =
              P ≫ N.map (AL.map ((x₁, x₂), x₃) ((y₁, y₂), y₃)) := by
          change ((Functor.LaxMonoidal.μ N (x₁ ⟶[V] y₁) (x₂ ⟶[V] y₂) ≫
                N.map (T.map (x₁, x₂) (y₁, y₂))) ⊗ₘ 𝟙 (N.obj (x₃ ⟶[V] y₃))) ≫
              Functor.LaxMonoidal.μ N (T.obj (x₁, x₂) ⟶[V] T.obj (y₁, y₂)) (x₃ ⟶[V] y₃) ≫
              N.map (T.map (T.obj (x₁, x₂), x₃) (T.obj (y₁, y₂), y₃)) =
            P ≫ N.map ((T.map (x₁, x₂) (y₁, y₂) ⊗ₘ 𝟙 (x₃ ⟶[V] y₃)) ≫
              T.map (T.obj (x₁, x₂), x₃) (T.obj (y₁, y₂), y₃))
          rw [tensorHom_id, comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
            ← N.map_comp, Category.assoc]
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (P ≫ N.map ·)
              (congrArg (· ≫ T.map (T.obj (x₁, x₂), x₃) (T.obj (y₁, y₂), y₃))
                (tensorHom_id (T.map (x₁, x₂) (y₁, y₂)) (x₃ ⟶[V] y₃)).symm)).trans
              (Category.assoc _ _ _))
        have hmapR :
            (EnrichedFunctor.associatorRight W TW).map X Y =
              P ≫ N.map (AR.map ((x₁, x₂), x₃) ((y₁, y₂), y₃)) := by
          change ((α_ (N.obj (x₁ ⟶[V] y₁)) (N.obj (x₂ ⟶[V] y₂)) (N.obj (x₃ ⟶[V] y₃))).hom ≫
                (𝟙 (N.obj (x₁ ⟶[V] y₁)) ⊗ₘ
                  (Functor.LaxMonoidal.μ N (x₂ ⟶[V] y₂) (x₃ ⟶[V] y₃) ≫
                    N.map (T.map (x₂, x₃) (y₂, y₃))))) ≫
              Functor.LaxMonoidal.μ N (x₁ ⟶[V] y₁) (T.obj (x₂, x₃) ⟶[V] T.obj (y₂, y₃)) ≫
              N.map (T.map (x₁, T.obj (x₂, x₃)) (y₁, T.obj (y₂, y₃))) =
            P ≫ N.map (((α_ (x₁ ⟶[V] y₁) (x₂ ⟶[V] y₂) (x₃ ⟶[V] y₃)).hom ≫
                (𝟙 (x₁ ⟶[V] y₁) ⊗ₘ T.map (x₂, x₃) (y₂, y₃))) ≫
              T.map (x₁, T.obj (x₂, x₃)) (y₁, T.obj (y₂, y₃)))
          rw [id_tensorHom, Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
            Functor.LaxMonoidal.μ_natural_right_assoc,
            ← Functor.LaxMonoidal.associativity_assoc, ← N.map_comp, ← N.map_comp, id_tensorHom,
            Category.assoc]
          simp only [Category.assoc]
        have hLw :
            N.map (AL.map ((x₁, x₂), x₃) ((y₁, y₂), y₃)) ≫
              eHomWhiskerLeft W
                (ForgetEnrichment.of W ((EnrichedFunctor.associatorLeft W TW).obj X))
                (ForgetEnrichment.homOf W (X := (EnrichedFunctor.associatorLeft W TW).obj Y)
                  (Y := (EnrichedFunctor.associatorRight W TW).obj Y)
                  (Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α ((y₁, y₂), y₃)))) =
            N.map (AL.map ((x₁, x₂), x₃) ((y₁, y₂), y₃) ≫
              eHomWhiskerLeft V (ForgetEnrichment.of V (AL.obj ((x₁, x₂), x₃)))
                (ForgetEnrichment.homOf V (unitGradedApp α ((y₁, y₂), y₃)))) :=
          map_eHomWhiskerLeft_transport N C (AL.map ((x₁, x₂), x₃) ((y₁, y₂), y₃))
            (unitGradedApp α ((y₁, y₂), y₃))
        have hRw :
            N.map (AR.map ((x₁, x₂), x₃) ((y₁, y₂), y₃)) ≫
              eHomWhiskerRight W
                (ForgetEnrichment.homOf W (X := (EnrichedFunctor.associatorLeft W TW).obj X)
                  (Y := (EnrichedFunctor.associatorRight W TW).obj X)
                  (Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp α ((x₁, x₂), x₃))))
                (ForgetEnrichment.of W ((EnrichedFunctor.associatorRight W TW).obj Y)) =
            N.map (AR.map ((x₁, x₂), x₃) ((y₁, y₂), y₃) ≫
              eHomWhiskerRight V (ForgetEnrichment.homOf V (unitGradedApp α ((x₁, x₂), x₃)))
                (ForgetEnrichment.of V (AR.obj ((y₁, y₂), y₃)))) :=
          map_eHomWhiskerRight_transport N C (AR.map ((x₁, x₂), x₃) ((y₁, y₂), y₃))
            (unitGradedApp α ((x₁, x₂), x₃))
        exact (congrArg (· ≫ _) hmapL).trans
          ((Category.assoc P (N.map (AL.map ((x₁, x₂), x₃) ((y₁, y₂), y₃))) _).trans
          ((congrArg (P ≫ ·) hLw).trans
          ((congrArg (P ≫ N.map ·) hV).trans
          ((congrArg (P ≫ ·) hRw.symm).trans
          ((Category.assoc P (N.map (AR.map ((x₁, x₂), x₃) ((y₁, y₂), y₃))) _).symm.trans
          (congrArg (· ≫ _) hmapR.symm)))))) }
  leftUnitor :=
    { app := fun X ↦
        Functor.LaxMonoidal.ε N ≫
          N.map (unitGradedApp (EnrichedMonoidalCategory.leftUnitor (V := V) (C := C))
            (transportObjTo N X))
      naturality := fun X Y ↦ by
        apply (TauCeti.unitGradedNaturality_iff _ _ X Y _ _).mpr
        have hnat := forgetChangeOfBase_naturality_transport N
          (EnrichedMonoidalCategory.leftUnitor (V := V) (C := C)) X Y
        let T := EnrichedMonoidalCategory.tensorObj (V := V) (C := C)
        let TW := (EnrichedFunctor.tensorTransportComparison N C).comp W
          (EnrichedFunctor.transport N T)
        let i := EnrichedMonoidalCategory.tensorUnit (V := V) (C := C)
        let x := transportObjTo N X; let y := transportObjTo N Y
        have hmapL :
            (EnrichedFunctor.leftUnitorObj W TW (transportObjOf N i)).map X Y =
              (EnrichedFunctor.transport N (EnrichedFunctor.leftUnitorObj V T i)).map X Y := by
          change ((λ_ (N.obj (x ⟶[V] y))).inv ≫
              ((Functor.LaxMonoidal.ε N ≫ N.map (eId V i)) ▷ N.obj (x ⟶[V] y))) ≫
              Functor.LaxMonoidal.μ N (i ⟶[V] i) (x ⟶[V] y) ≫ N.map (T.map (i, x) (i, y)) =
            N.map (((λ_ (x ⟶[V] y)).inv ≫ (eId V i ▷ (x ⟶[V] y))) ≫ T.map (i, x) (i, y))
          simp only [Category.assoc]
          rw [comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
            Functor.LaxMonoidal.left_unitality_inv_assoc, ← N.map_comp, ← N.map_comp]
        have hmapR :
            (EnrichedFunctor.id W (TransportEnrichment N C)).map X Y =
              (EnrichedFunctor.transport N (EnrichedFunctor.id V C)).map X Y := by
          change 𝟙 (N.obj (x ⟶[V] y)) = N.map (𝟙 (x ⟶[V] y)); rw [N.map_id]
        rw [hmapL, hmapR]; exact hnat }
  rightUnitor :=
    { app := fun X ↦
        Functor.LaxMonoidal.ε N ≫
          N.map (unitGradedApp (EnrichedMonoidalCategory.rightUnitor (V := V) (C := C))
            (transportObjTo N X))
      naturality := fun X Y ↦ by
        apply (TauCeti.unitGradedNaturality_iff _ _ X Y _ _).mpr
        have hnat := forgetChangeOfBase_naturality_transport N
          (EnrichedMonoidalCategory.rightUnitor (V := V) (C := C)) X Y
        let T := EnrichedMonoidalCategory.tensorObj (V := V) (C := C)
        let TW := (EnrichedFunctor.tensorTransportComparison N C).comp W
          (EnrichedFunctor.transport N T)
        let i := EnrichedMonoidalCategory.tensorUnit (V := V) (C := C)
        let x := transportObjTo N X; let y := transportObjTo N Y
        have hmapL :
            (EnrichedFunctor.rightUnitorObj W TW (transportObjOf N i)).map X Y =
              (EnrichedFunctor.transport N (EnrichedFunctor.rightUnitorObj V T i)).map X Y := by
          change ((ρ_ (N.obj (x ⟶[V] y))).inv ≫
              (N.obj (x ⟶[V] y) ◁ (Functor.LaxMonoidal.ε N ≫ N.map (eId V i)))) ≫
              Functor.LaxMonoidal.μ N (x ⟶[V] y) (i ⟶[V] i) ≫ N.map (T.map (x, i) (y, i)) =
            N.map (((ρ_ (x ⟶[V] y)).inv ≫ ((x ⟶[V] y) ◁ eId V i)) ≫ T.map (x, i) (y, i))
          simp only [Category.assoc]
          rw [MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
            Functor.LaxMonoidal.right_unitality_inv_assoc, ← N.map_comp, ← N.map_comp]
        have hmapR :
            (EnrichedFunctor.id W (TransportEnrichment N C)).map X Y =
              (EnrichedFunctor.transport N (EnrichedFunctor.id V C)).map X Y := by
          change 𝟙 (N.obj (x ⟶[V] y)) = N.map (𝟙 (x ⟶[V] y)); rw [N.map_id]
        rw [hmapL, hmapR]; exact hnat }
  isIso_associator X Y Z := by
    let α := ForgetEnrichment.homOf V
      (X := EnrichedMonoidalCategory.tensorObj.obj
        (EnrichedMonoidalCategory.tensorObj.obj (transportObjTo N X, transportObjTo N Y),
          transportObjTo N Z))
      (Y := EnrichedMonoidalCategory.tensorObj.obj
        (transportObjTo N X,
          EnrichedMonoidalCategory.tensorObj.obj (transportObjTo N Y, transportObjTo N Z)))
      (unitGradedApp (EnrichedMonoidalCategory.associator (V := V) (C := C))
        ((transportObjTo N X, transportObjTo N Y), transportObjTo N Z))
    have : IsIso α := EnrichedMonoidalCategory.isIso_associator _ _ _
    change IsIso ((EnrichedCat.forgetChangeOfBase N C).map α)
    exact inferInstance
  isIso_leftUnitor X := by
    let l := ForgetEnrichment.homOf V
      (X := EnrichedMonoidalCategory.tensorObj.obj
        (EnrichedMonoidalCategory.tensorUnit (V := V) (C := C), transportObjTo N X))
      (Y := transportObjTo N X)
      (unitGradedApp (EnrichedMonoidalCategory.leftUnitor (V := V) (C := C))
        (transportObjTo N X))
    have : IsIso l := EnrichedMonoidalCategory.isIso_leftUnitor _
    change IsIso ((EnrichedCat.forgetChangeOfBase N C).map l)
    exact inferInstance
  isIso_rightUnitor X := by
    let r := ForgetEnrichment.homOf V
      (X := EnrichedMonoidalCategory.tensorObj.obj
        (transportObjTo N X, EnrichedMonoidalCategory.tensorUnit (V := V) (C := C)))
      (Y := transportObjTo N X)
      (unitGradedApp (EnrichedMonoidalCategory.rightUnitor (V := V) (C := C))
        (transportObjTo N X))
    have : IsIso r := EnrichedMonoidalCategory.isIso_rightUnitor _
    change IsIso ((EnrichedCat.forgetChangeOfBase N C).map r)
    exact inferInstance
  pentagon U X Y Z := by
    have hp := congrArg (EnrichedCat.forgetChangeOfBase N C).map
      (EnrichedMonoidalCategory.pentagon (V := V)
        (transportObjTo N U) (transportObjTo N X) (transportObjTo N Y) (transportObjTo N Z))
    simp only [unitGradedApp_def, Functor.map_comp, forgetChangeOfBase_map_id_of,
      forgetChangeOfBase_map_tensorMor] at hp
    simp only [EnrichedCat.forgetChangeOfBase_map] at hp
    exact hp
  triangle X Y := by
    have ht := congrArg (EnrichedCat.forgetChangeOfBase N C).map
      (EnrichedMonoidalCategory.triangle (V := V) (transportObjTo N X) (transportObjTo N Y))
    simp only [unitGradedApp_def, Functor.map_comp, forgetChangeOfBase_map_id_of,
      forgetChangeOfBase_map_tensorMor] at ht
    simp only [EnrichedCat.forgetChangeOfBase_map] at ht
    exact ht

/-- Transport a symmetric enriched monoidal category structure along a braided lax monoidal functor
`N : V ⥤ W` (Cruttwell 2008, Theorem 5.7.1). -/
@[instance_reducible]
noncomputable instance TransportEnrichment.enrichedSymmetricMonoidalCategory
    [EnrichedSymmetricMonoidalCategory V C] :
    EnrichedSymmetricMonoidalCategory W (TransportEnrichment N C) where
  toEnrichedMonoidalCategory := TransportEnrichment.enrichedMonoidalCategory N C
  braiding :=
    { app := fun X ↦
        Functor.LaxMonoidal.ε N ≫
          N.map (unitGradedApp (EnrichedSymmetricMonoidalCategory.braiding (V := V) (C := C))
            (transportObjTo N X.1, transportObjTo N X.2))
      naturality := fun X Y ↦ by
        apply (TauCeti.unitGradedNaturality_iff _ _ X Y _ _).mpr
        let T := EnrichedMonoidalCategory.tensorObj (V := V) (C := C)
        let TW := (EnrichedFunctor.tensorTransportComparison N C).comp W
          (EnrichedFunctor.transport N T)
        let β := EnrichedSymmetricMonoidalCategory.braiding (V := V) (C := C)
        let x₁ := transportObjTo N X.1; let x₂ := transportObjTo N X.2
        let y₁ := transportObjTo N Y.1; let y₂ := transportObjTo N Y.2
        let BR := (EnrichedFunctor.braidingSwap V C).comp V T
        have hV := (TauCeti.unitGradedNaturality_iff T BR
          (x₁, x₂) (y₁, y₂) (unitGradedApp β (x₁, x₂)) (unitGradedApp β (y₁, y₂))).mp
          (β.naturality (x₁, x₂) (y₁, y₂))
        let P : (N.obj (x₁ ⟶[V] y₁) ⊗ N.obj (x₂ ⟶[V] y₂)) ⟶ N.obj ((x₁, x₂) ⟶[V] (y₁, y₂)) :=
          Functor.LaxMonoidal.μ N (x₁ ⟶[V] y₁) (x₂ ⟶[V] y₂)
        have hmapL : TW.map X Y = P ≫ N.map (T.map (x₁, x₂) (y₁, y₂)) := rfl
        have hmapR :
            ((EnrichedFunctor.braidingSwap W (TransportEnrichment N C)).comp W TW).map X Y =
              P ≫ N.map (BR.map (x₁, x₂) (y₁, y₂)) := by
          change (β_ (N.obj (x₁ ⟶[V] y₁)) (N.obj (x₂ ⟶[V] y₂))).hom ≫
              Functor.LaxMonoidal.μ N (x₂ ⟶[V] y₂) (x₁ ⟶[V] y₁) ≫
              N.map (T.map (x₂, x₁) (y₂, y₁)) =
            P ≫ N.map ((β_ (x₁ ⟶[V] y₁) (x₂ ⟶[V] y₂)).hom ≫ T.map (x₂, x₁) (y₂, y₁))
          rw [← Functor.LaxBraided.braided_assoc, ← N.map_comp]
        have hLw :
            N.map (T.map (x₁, x₂) (y₁, y₂)) ≫
              eHomWhiskerLeft W (ForgetEnrichment.of W (TW.obj X))
                (ForgetEnrichment.homOf W (X := TW.obj Y)
                  (Y := ((EnrichedFunctor.braidingSwap W _).comp W TW).obj Y)
                  (Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp β (y₁, y₂)))) =
            N.map (T.map (x₁, x₂) (y₁, y₂) ≫
              eHomWhiskerLeft V (ForgetEnrichment.of V (T.obj (x₁, x₂)))
                (ForgetEnrichment.homOf V (unitGradedApp β (y₁, y₂)))) :=
          map_eHomWhiskerLeft_transport N C (T.map (x₁, x₂) (y₁, y₂)) (unitGradedApp β (y₁, y₂))
        have hRw :
            N.map (BR.map (x₁, x₂) (y₁, y₂)) ≫
              eHomWhiskerRight W
                (ForgetEnrichment.homOf W (X := TW.obj X)
                  (Y := ((EnrichedFunctor.braidingSwap W _).comp W TW).obj X)
                  (Functor.LaxMonoidal.ε N ≫ N.map (unitGradedApp β (x₁, x₂))))
                (ForgetEnrichment.of W (((EnrichedFunctor.braidingSwap W _).comp W TW).obj Y)) =
            N.map (BR.map (x₁, x₂) (y₁, y₂) ≫
              eHomWhiskerRight V (ForgetEnrichment.homOf V (unitGradedApp β (x₁, x₂)))
                (ForgetEnrichment.of V (BR.obj (y₁, y₂)))) :=
          map_eHomWhiskerRight_transport N C (BR.map (x₁, x₂) (y₁, y₂)) (unitGradedApp β (x₁, x₂))
        exact (congrArg (· ≫ _) hmapL).trans
          ((Category.assoc P (N.map (T.map (x₁, x₂) (y₁, y₂))) _).trans
          ((congrArg (P ≫ ·) hLw).trans
          ((congrArg (P ≫ N.map ·) hV).trans
          ((congrArg (P ≫ ·) hRw.symm).trans
          ((Category.assoc P (N.map (BR.map (x₁, x₂) (y₁, y₂))) _).symm.trans
          (congrArg (· ≫ _) hmapR.symm)))))) }
  isIso_braiding X Y := by
    let b := ForgetEnrichment.homOf V
      (X := EnrichedMonoidalCategory.tensorObj.obj (transportObjTo N X, transportObjTo N Y))
      (Y := EnrichedMonoidalCategory.tensorObj.obj (transportObjTo N Y, transportObjTo N X))
      (unitGradedApp (EnrichedSymmetricMonoidalCategory.braiding (V := V) (C := C))
        (transportObjTo N X, transportObjTo N Y))
    have : IsIso b := EnrichedSymmetricMonoidalCategory.isIso_braiding _ _
    change IsIso ((EnrichedCat.forgetChangeOfBase N C).map b)
    exact inferInstance
  hexagon_forward X Y Z := by
    have hh := congrArg (EnrichedCat.forgetChangeOfBase N C).map
      (EnrichedSymmetricMonoidalCategory.hexagon_forward (V := V)
        (transportObjTo N X) (transportObjTo N Y) (transportObjTo N Z))
    simp only [unitGradedApp_def, Functor.map_comp, forgetChangeOfBase_map_id_of,
      forgetChangeOfBase_map_tensorMor] at hh
    simp only [EnrichedCat.forgetChangeOfBase_map] at hh
    exact hh
  symmetry X Y := by
    have hs := congrArg (EnrichedCat.forgetChangeOfBase N C).map
      (EnrichedSymmetricMonoidalCategory.symmetry (V := V)
        (transportObjTo N X) (transportObjTo N Y))
    simp only [unitGradedApp_def, Functor.map_comp, forgetChangeOfBase_map_id_of] at hs
    simp only [EnrichedCat.forgetChangeOfBase_map] at hs
    exact hs

/-- The underlying change-of-base functor `EnrichedCat.forgetChangeOfBase N C` is a strict
monoidal functor (`ε = 𝟙 _`, `η = 𝟙 _`, `μ X Y = 𝟙 _`, `δ X Y = 𝟙 _`). -/
@[nolint defsWithUnderscore]
noncomputable instance EnrichedCat.forgetChangeOfBase_monoidal [EnrichedMonoidalCategory V C] :
    (EnrichedCat.forgetChangeOfBase N C).Monoidal where
  ε := 𝟙 (𝟙_ (ForgetEnrichment W (TransportEnrichment N C)))
  η := 𝟙 (𝟙_ (ForgetEnrichment W (TransportEnrichment N C)))
  μ X Y := 𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ Y))
  δ X Y := 𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ Y))
  ε_η := Category.comp_id _
  η_ε := Category.comp_id _
  μ_δ _ _ := Category.comp_id _
  δ_μ _ _ := Category.comp_id _
  μ_natural_left f X' := by
    have h0 :
        ForgetEnrichment.tensorMor W
            ((EnrichedFunctor.tensorTransportComparison N C).comp W
              (EnrichedFunctor.transport N EnrichedMonoidalCategory.tensorObj))
            ((EnrichedCat.forgetChangeOfBase N C).map f)
            (𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj X')) =
          (EnrichedCat.forgetChangeOfBase N C).map (f ▷ X') := by
      have h := (forgetChangeOfBase_map_tensorMor N C
        (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f))
        (𝟙 (ForgetEnrichment.of V (ForgetEnrichment.to V X')))).symm
      rw [ForgetEnrichment.homOf_homTo, forgetChangeOfBase_map_id_of] at h
      exact h
    exact (Category.comp_id _).trans (h0.trans (Category.id_comp _).symm)
  μ_natural_right X' f := by
    have h0 :
        ForgetEnrichment.tensorMor W
            ((EnrichedFunctor.tensorTransportComparison N C).comp W
              (EnrichedFunctor.transport N EnrichedMonoidalCategory.tensorObj))
            (𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj X'))
            ((EnrichedCat.forgetChangeOfBase N C).map f) =
          (EnrichedCat.forgetChangeOfBase N C).map (X' ◁ f) := by
      have h := (forgetChangeOfBase_map_tensorMor N C
        (𝟙 (ForgetEnrichment.of V (ForgetEnrichment.to V X')))
        (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f))).symm
      rw [ForgetEnrichment.homOf_homTo, forgetChangeOfBase_map_id_of] at h
      exact h
    exact (Category.comp_id _).trans (h0.trans (Category.id_comp _).symm)
  associativity X Y Z := by
    have hL :
        (𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ Y)) ▷
          (EnrichedCat.forgetChangeOfBase N C).obj Z) ≫
          𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj ((X ⊗ Y) ⊗ Z)) =
        𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj ((X ⊗ Y) ⊗ Z)) :=
      (congrArg (· ≫ 𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj ((X ⊗ Y) ⊗ Z)))
        (id_whiskerRight ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ Y))
          ((EnrichedCat.forgetChangeOfBase N C).obj Z))).trans (Category.comp_id _)
    have hR :
        ((EnrichedCat.forgetChangeOfBase N C).obj X ◁
          𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (Y ⊗ Z))) ≫
          𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ (Y ⊗ Z))) =
        𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ (Y ⊗ Z))) :=
      (congrArg (· ≫ 𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ (Y ⊗ Z))))
        (whiskerLeft_id ((EnrichedCat.forgetChangeOfBase N C).obj X)
          ((EnrichedCat.forgetChangeOfBase N C).obj (Y ⊗ Z)))).trans (Category.comp_id _)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (EnrichedCat.forgetChangeOfBase N C).map (α_ X Y Z).hom) hL).trans
        ((Category.id_comp _).trans
          ((congrArg ((α_ ((EnrichedCat.forgetChangeOfBase N C).obj X)
              ((EnrichedCat.forgetChangeOfBase N C).obj Y)
              ((EnrichedCat.forgetChangeOfBase N C).obj Z)).hom ≫ ·) hR).trans
            (Category.comp_id _)).symm))
  left_unitality X := by
    have hL :
        (𝟙 (𝟙_ (ForgetEnrichment W (TransportEnrichment N C))) ▷
          (EnrichedCat.forgetChangeOfBase N C).obj X) ≫
          𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (𝟙_ (ForgetEnrichment V C) ⊗ X)) =
        𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (𝟙_ (ForgetEnrichment V C) ⊗ X)) :=
      (congrArg (· ≫ 𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (𝟙_ (ForgetEnrichment V C) ⊗ X)))
        (id_whiskerRight (𝟙_ (ForgetEnrichment W (TransportEnrichment N C)))
          ((EnrichedCat.forgetChangeOfBase N C).obj X))).trans (Category.comp_id _)
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (EnrichedCat.forgetChangeOfBase N C).map (λ_ X).hom) hL).trans
        (Category.id_comp _))).symm
  right_unitality X := by
    have hL :
        ((EnrichedCat.forgetChangeOfBase N C).obj X ◁
          𝟙 (𝟙_ (ForgetEnrichment W (TransportEnrichment N C)))) ≫
          𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ 𝟙_ (ForgetEnrichment V C))) =
        𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ 𝟙_ (ForgetEnrichment V C))) :=
      (congrArg (· ≫ 𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ 𝟙_ (ForgetEnrichment V C))))
        (whiskerLeft_id ((EnrichedCat.forgetChangeOfBase N C).obj X)
          (𝟙_ (ForgetEnrichment W (TransportEnrichment N C))))).trans (Category.comp_id _)
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (EnrichedCat.forgetChangeOfBase N C).map (ρ_ X).hom) hL).trans
        (Category.id_comp _))).symm
  δ_natural_left f X' := by
    have h0 :
        ForgetEnrichment.tensorMor W
            ((EnrichedFunctor.tensorTransportComparison N C).comp W
              (EnrichedFunctor.transport N EnrichedMonoidalCategory.tensorObj))
            ((EnrichedCat.forgetChangeOfBase N C).map f)
            (𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj X')) =
          (EnrichedCat.forgetChangeOfBase N C).map (f ▷ X') := by
      have h := (forgetChangeOfBase_map_tensorMor N C
        (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f))
        (𝟙 (ForgetEnrichment.of V (ForgetEnrichment.to V X')))).symm
      rw [ForgetEnrichment.homOf_homTo, forgetChangeOfBase_map_id_of] at h
      exact h
    exact (Category.id_comp _).trans (h0.trans (Category.comp_id _).symm)
  δ_natural_right X' f := by
    have h0 :
        ForgetEnrichment.tensorMor W
            ((EnrichedFunctor.tensorTransportComparison N C).comp W
              (EnrichedFunctor.transport N EnrichedMonoidalCategory.tensorObj))
            (𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj X'))
            ((EnrichedCat.forgetChangeOfBase N C).map f) =
          (EnrichedCat.forgetChangeOfBase N C).map (X' ◁ f) := by
      have h := (forgetChangeOfBase_map_tensorMor N C
        (𝟙 (ForgetEnrichment.of V (ForgetEnrichment.to V X')))
        (ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f))).symm
      rw [ForgetEnrichment.homOf_homTo, forgetChangeOfBase_map_id_of] at h
      exact h
    exact (Category.id_comp _).trans (h0.trans (Category.comp_id _).symm)
  oplax_associativity X Y Z := by
    have hL1 :
        𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj ((X ⊗ Y) ⊗ Z)) ≫
          ((𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ Y)) ▷
            (EnrichedCat.forgetChangeOfBase N C).obj Z) ≫
            (α_ ((EnrichedCat.forgetChangeOfBase N C).obj X)
              ((EnrichedCat.forgetChangeOfBase N C).obj Y)
              ((EnrichedCat.forgetChangeOfBase N C).obj Z)).hom) =
        (𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ Y)) ▷
          (EnrichedCat.forgetChangeOfBase N C).obj Z) ≫
          (α_ ((EnrichedCat.forgetChangeOfBase N C).obj X)
            ((EnrichedCat.forgetChangeOfBase N C).obj Y)
            ((EnrichedCat.forgetChangeOfBase N C).obj Z)).hom :=
      Category.id_comp _
    have hL2 :
        (𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ Y)) ▷
          (EnrichedCat.forgetChangeOfBase N C).obj Z) ≫
          (α_ ((EnrichedCat.forgetChangeOfBase N C).obj X)
            ((EnrichedCat.forgetChangeOfBase N C).obj Y)
            ((EnrichedCat.forgetChangeOfBase N C).obj Z)).hom =
        (α_ ((EnrichedCat.forgetChangeOfBase N C).obj X)
          ((EnrichedCat.forgetChangeOfBase N C).obj Y)
          ((EnrichedCat.forgetChangeOfBase N C).obj Z)).hom :=
      (congrArg (· ≫ (α_ ((EnrichedCat.forgetChangeOfBase N C).obj X)
          ((EnrichedCat.forgetChangeOfBase N C).obj Y)
          ((EnrichedCat.forgetChangeOfBase N C).obj Z)).hom)
        (id_whiskerRight ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ Y))
          ((EnrichedCat.forgetChangeOfBase N C).obj Z))).trans (Category.id_comp _)
    have hR :
        𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ (Y ⊗ Z))) ≫
          ((EnrichedCat.forgetChangeOfBase N C).obj X ◁
            𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (Y ⊗ Z))) =
        𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ (Y ⊗ Z))) :=
      (Category.id_comp _).trans
        (whiskerLeft_id ((EnrichedCat.forgetChangeOfBase N C).obj X)
          ((EnrichedCat.forgetChangeOfBase N C).obj (Y ⊗ Z)))
    exact hL1.trans
      (hL2.trans
        ((congrArg ((EnrichedCat.forgetChangeOfBase N C).map (α_ X Y Z).hom ≫ ·) hR).trans
          (Category.comp_id _)).symm)
  oplax_left_unitality X := by
    apply (cancel_mono (λ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).hom).mp
    have hL :
        (λ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).inv ≫
          (λ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).hom =
        𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj X) := Iso.inv_hom_id _
    have hR1 :
        (𝟙 (𝟙_ (ForgetEnrichment W (TransportEnrichment N C))) ▷
            (EnrichedCat.forgetChangeOfBase N C).obj X) ≫
          (λ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).hom =
        (EnrichedCat.forgetChangeOfBase N C).map (λ_ X).hom :=
      (congrArg (· ≫ (λ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).hom)
        (id_whiskerRight (𝟙_ (ForgetEnrichment W (TransportEnrichment N C)))
          ((EnrichedCat.forgetChangeOfBase N C).obj X))).trans (Category.id_comp _)
    have hR2 :
        (𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (𝟙_ (ForgetEnrichment V C) ⊗ X)) ≫
            ((𝟙 (𝟙_ (ForgetEnrichment W (TransportEnrichment N C))) ▷
              (EnrichedCat.forgetChangeOfBase N C).obj X))) ≫
          (λ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).hom =
        (EnrichedCat.forgetChangeOfBase N C).map (λ_ X).hom :=
      (Category.assoc _ _ _).trans
        ((congrArg (𝟙 _ ≫ ·) hR1).trans (Category.id_comp _))
    have hR3 :
        (EnrichedCat.forgetChangeOfBase N C).map (λ_ X).inv ≫
          (EnrichedCat.forgetChangeOfBase N C).map (λ_ X).hom =
        𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj X) := by
      rw [← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
    exact hL.trans
      (hR3.symm.trans
        ((congrArg ((EnrichedCat.forgetChangeOfBase N C).map (λ_ X).inv ≫ ·) hR2.symm).trans
          (Category.assoc _ _ _).symm))
  oplax_right_unitality X := by
    apply (cancel_mono (ρ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).hom).mp
    have hL :
        (ρ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).inv ≫
          (ρ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).hom =
        𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj X) := Iso.inv_hom_id _
    have hR1 :
        ((EnrichedCat.forgetChangeOfBase N C).obj X ◁
            𝟙 (𝟙_ (ForgetEnrichment W (TransportEnrichment N C)))) ≫
          (ρ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).hom =
        (EnrichedCat.forgetChangeOfBase N C).map (ρ_ X).hom :=
      (congrArg (· ≫ (ρ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).hom)
        (whiskerLeft_id ((EnrichedCat.forgetChangeOfBase N C).obj X)
          (𝟙_ (ForgetEnrichment W (TransportEnrichment N C))))).trans (Category.id_comp _)
    have hR2 :
        (𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ 𝟙_ (ForgetEnrichment V C))) ≫
            (((EnrichedCat.forgetChangeOfBase N C).obj X ◁
              𝟙 (𝟙_ (ForgetEnrichment W (TransportEnrichment N C)))))) ≫
          (ρ_ ((EnrichedCat.forgetChangeOfBase N C).obj X)).hom =
        (EnrichedCat.forgetChangeOfBase N C).map (ρ_ X).hom :=
      (Category.assoc _ _ _).trans
        ((congrArg (𝟙 _ ≫ ·) hR1).trans (Category.id_comp _))
    have hR3 :
        (EnrichedCat.forgetChangeOfBase N C).map (ρ_ X).inv ≫
          (EnrichedCat.forgetChangeOfBase N C).map (ρ_ X).hom =
        𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj X) := by
      rw [← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
    exact hL.trans
      (hR3.symm.trans
        ((congrArg ((EnrichedCat.forgetChangeOfBase N C).map (ρ_ X).inv ≫ ·) hR2.symm).trans
          (Category.assoc _ _ _).symm))

lemma EnrichedCat.forgetChangeOfBase_ε [EnrichedMonoidalCategory V C] :
    Functor.LaxMonoidal.ε (EnrichedCat.forgetChangeOfBase N C) =
      𝟙 (𝟙_ (ForgetEnrichment W (TransportEnrichment N C))) := rfl

lemma EnrichedCat.forgetChangeOfBase_μ [EnrichedMonoidalCategory V C]
    (X Y : ForgetEnrichment V C) :
    Functor.LaxMonoidal.μ (EnrichedCat.forgetChangeOfBase N C) X Y =
      𝟙 ((EnrichedCat.forgetChangeOfBase N C).obj (X ⊗ Y)) := rfl

/-- When `C` is symmetric enriched monoidal, `EnrichedCat.forgetChangeOfBase N C` is a strict
braided (symmetric) monoidal functor. -/
@[nolint defsWithUnderscore]
noncomputable instance EnrichedCat.forgetChangeOfBase_braided
    [EnrichedSymmetricMonoidalCategory V C] :
    (EnrichedCat.forgetChangeOfBase N C).Braided where
  braided _X _Y := (Category.id_comp _).trans (Category.comp_id _).symm

end TransportMonoidal

end ChangeOfBase

end CategoryTheory
