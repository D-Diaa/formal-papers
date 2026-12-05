module

public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monad.Products

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Kleisli Universal Property, Free-Algebra Embedding, and Functoriality

This module develops the universal and structural theory of Kleisli and co-Kleisli categories at
arbitrary universe generality on `CategoryTheory.Kleisli` and `CategoryTheory.Cokleisli`:
induced (co)monad isomorphisms (`Kleisli.adjToMonadIso`, `Cokleisli.adjToComonadIso`), the initial
Kleisli comparison functor `Kleisli.comparison` and its unique factorization
(`Kleisli.existsUnique_comparison`), the fully faithful free-algebra embedding `Kleisli.toAlgebra`,
covariant pushforwards `Kleisli.mapMonadHom` and equivalences `Kleisli.equivOfIsoMonads`, colimit
and coproduct creation in `Kleisli T`, the complete dual theory in `CategoryTheory.Cokleisli`, and
`[Nontrivial]` separation witnesses on `Type 0`.

## Main declarations

- `Kleisli.adjToMonadIso`, `Cokleisli.adjToComonadIso`, `Kleisli.comparison`,
  `Kleisli.existsUnique_comparison`, `Kleisli.toAlgebra`, `Kleisli.fullyFaithfulToAlgebra`,
  `Kleisli.mem_essImage_toAlgebra_iff`, `Kleisli.comparison_comp_monadComparison`,
  `Kleisli.fullyFaithfulComparison`, `Kleisli.fullyFaithfulComparisonOfFaithful`
- `Kleisli.mapMonadHom`, `Kleisli.equivOfIsoMonads`, `Kleisli.faithful_mapMonadHom_of_mono`,
  `Kleisli.instPreservesColimitsOfSizeToKleisli`, `Kleisli.isColimitMapCoconeToKleisli`,
  `Kleisli.instHasCoproductsOfShape`, `Kleisli.instHasBinaryCoproducts`, `Kleisli.instHasInitial`
- `Cokleisli.comparison`, `Cokleisli.existsUnique_comparison`, `Cokleisli.toCoalgebra`,
  `Cokleisli.fullyFaithfulToCoalgebra`, `Cokleisli.mem_essImage_toCoalgebra_iff`,
  `Cokleisli.comparison_comp_comonadComparison`, `Cokleisli.fullyFaithfulComparison`,
  `Cokleisli.fullyFaithfulComparisonOfFaithful`, `Cokleisli.comapComonadHom`,
  `Cokleisli.equivOfIsoComonads`, `Cokleisli.faithful_comapComonadHom_of_epi`,
  `Cokleisli.instHasProductsOfShape`, `Cokleisli.instHasBinaryProducts`, `Cokleisli.instHasTerminal`
- `Kleisli.not_essSurj_toAlgebra_coprodMonad_bool`, `Kleisli.collapseCoprodBoolHom`,
  `Kleisli.not_faithful_mapMonadHom_collapseCoprodBoolHom`,
  `Kleisli.exists_adjunction_not_faithful_rightAdjoint`
-/

@[expose] public section

namespace CategoryTheory

universe w v₁ v₂ u₁ u₂

namespace Kleisli

section InducedMonad
variable {C : Type u₁} [Category.{v₁} C]

/-- Unit component of the Kleisli adjunction `Kleisli.Adjunction.adj T` at `X`. -/
@[simp, grind =] lemma adj_unit_app (T : Monad C) (X : C) :
    (Kleisli.Adjunction.adj T).unit.app X = T.η.app X := by
  simp [Kleisli.Adjunction.adj, Adjunction.mkOfHomEquiv_unit_app]

/-- Underlying morphism of the counit component of `Kleisli.Adjunction.adj T` at `X`. -/
@[simp, grind =] lemma adj_counit_app_of (T : Monad C) (X : Kleisli T) :
    ((Kleisli.Adjunction.adj T).counit.app X).of = 𝟙 (T.obj X.of) := by
  simp [Kleisli.Adjunction.adj, Adjunction.mkOfHomEquiv_counit_app]

/-- The monad induced on `C` by `Kleisli.Adjunction.adj T` is canonically isomorphic to `T`, with
identity components at every object of `C`. -/
def adjToMonadIso (T : Monad C) : (Kleisli.Adjunction.adj T).toMonad ≅ T where
  hom := { app := fun X ↦ 𝟙 (T.obj X)
           naturality := fun _ _ _ ↦ by dsimp [Adjunction.toMonad]; simp
           app_η := fun _ ↦ by dsimp [Adjunction.toMonad]; simp
           app_μ := fun _ ↦ by dsimp [Adjunction.toMonad]; simp }
  inv := { app := fun X ↦ 𝟙 (T.obj X)
           naturality := fun _ _ _ ↦ by dsimp [Adjunction.toMonad]; simp
           app_η := fun _ ↦ by dsimp [Adjunction.toMonad]; simp
           app_μ := fun _ ↦ by dsimp [Adjunction.toMonad]; simp }
  hom_inv_id := by ext X; exact Category.id_comp (𝟙 (T.obj X))
  inv_hom_id := by ext X; exact Category.id_comp (𝟙 (T.obj X))

/-- Explicit characterization of `Kleisli.adjToMonadIso`. -/
lemma adjToMonadIso_def (T : Monad C) : (Kleisli.adjToMonadIso T).hom.toNatTrans =
    { app := fun X ↦ 𝟙 (T.obj X)
      naturality := (Kleisli.adjToMonadIso T).hom.toNatTrans.naturality } := rfl

/-- Forward component of `Kleisli.adjToMonadIso T` at `X`. -/
@[simp, grind =] lemma adjToMonadIso_hom_app (T : Monad C) (X : C) :
    (Kleisli.adjToMonadIso T).hom.app X = 𝟙 (T.obj X) := rfl

/-- Inverse component of `Kleisli.adjToMonadIso T` at `X`. -/
@[simp, grind =] lemma adjToMonadIso_inv_app (T : Monad C) (X : C) :
    (Kleisli.adjToMonadIso T).inv.app X = 𝟙 (T.obj X) := rfl
end InducedMonad

section Comparison
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {U : D ⥤ C}

private lemma comparison_map_comp_aux (adj : F ⊣ U)
    {X Y Z : C} (f : X ⟶ U.obj (F.obj Y)) (g : Y ⟶ U.obj (F.obj Z)) :
    F.map (f ≫ U.map (F.map g) ≫ U.map (adj.counit.app (F.obj Z))) ≫ adj.counit.app (F.obj Z) =
      (F.map f ≫ adj.counit.app (F.obj Y)) ≫ F.map g ≫ adj.counit.app (F.obj Z) := by
  have h1 : F.map (U.map (adj.counit.app (F.obj Z))) ≫ adj.counit.app (F.obj Z) =
      adj.counit.app (F.obj (U.obj (F.obj Z))) ≫ adj.counit.app (F.obj Z) :=
    adj.counit.naturality (adj.counit.app (F.obj Z))
  have h2 : F.map (U.map (F.map g)) ≫ adj.counit.app (F.obj (U.obj (F.obj Z))) =
      adj.counit.app (F.obj Y) ≫ F.map g := adj.counit.naturality (F.map g)
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, h1,
    ← Category.assoc (F.map (U.map (F.map g))), h2]; simp only [Category.assoc]

/-- The Kleisli comparison functor `Kleisli adj.toMonad ⥤ D` associated to `adj : F ⊣ U`, sending
`X ↦ F.obj X.of` and `f ↦ F.map f.of ≫ adj.counit.app (F.obj Y.of)`. -/
def comparison (adj : F ⊣ U) : Kleisli adj.toMonad ⥤ D where
  obj X := F.obj X.of; map {_ Y} f := F.map f.of ≫ adj.counit.app (F.obj Y.of)
  map_id X := adj.left_triangle_components X.of
  map_comp f g := by exact comparison_map_comp_aux adj f.of g.of

/-- Explicit characterization of `Kleisli.comparison`. -/
lemma comparison_def (adj : F ⊣ U) : Kleisli.comparison adj =
    { obj := fun X ↦ F.obj X.of, map := fun {_ Y} f ↦ F.map f.of ≫ adj.counit.app (F.obj Y.of)
      map_id := (Kleisli.comparison adj).map_id, map_comp := (Kleisli.comparison adj).map_comp } :=
  rfl

/-- Object action of `Kleisli.comparison adj` at `X`. -/
@[simp, grind =] lemma comparison_obj (adj : F ⊣ U) (X : Kleisli adj.toMonad) :
    (Kleisli.comparison adj).obj X = F.obj X.of := rfl

/-- Morphism action of `Kleisli.comparison adj` on `f : X ⟶ Y`. -/
@[simp, grind =] lemma comparison_map (adj : F ⊣ U) {X Y : Kleisli adj.toMonad} (f : X ⟶ Y) :
    (Kleisli.comparison adj).map f = F.map f.of ≫ adj.counit.app (F.obj Y.of) := rfl

/-- Precomposing `Kleisli.comparison adj` with `toKleisli` recovers `F` strictly. -/
theorem toKleisli_comp_comparison (adj : F ⊣ U) :
    Kleisli.Adjunction.toKleisli adj.toMonad ⋙ Kleisli.comparison adj = F :=
  Functor.ext (fun _ ↦ rfl) fun X Y u ↦ (by simp : F.map (u ≫ adj.unit.app Y) ≫
    adj.counit.app (F.obj Y) = eqToHom (rfl : F.obj X = _) ≫ F.map u ≫ eqToHom (rfl : F.obj Y = _))

/-- Postcomposing `Kleisli.comparison adj` with `U` recovers `fromKleisli` strictly. -/
theorem comparison_comp_rightAdjoint (adj : F ⊣ U) :
    Kleisli.comparison adj ⋙ U = Kleisli.Adjunction.fromKleisli adj.toMonad :=
  Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
    let u₁ : F.obj X.of ⟶ F.obj (U.obj (F.obj Y.of)) := F.map (f.of : X.of ⟶ U.obj (F.obj Y.of))
    let u₂ : F.obj (U.obj (F.obj Y.of)) ⟶ F.obj Y.of := adj.counit.app (F.obj Y.of)
    exact (by simp : U.map (u₁ ≫ u₂) =
      eqToHom (rfl : U.obj (F.obj X.of) = _) ≫ (U.map u₁ ≫ U.map u₂) ≫
        eqToHom (rfl : U.obj (F.obj Y.of) = _))

/-- Any functor `H : Kleisli adj.toMonad ⥤ D` intertwining both left and right adjoints equals
`Kleisli.comparison adj`. -/
theorem comparison_eq_of_comp (adj : F ⊣ U) (H : Kleisli adj.toMonad ⥤ D)
    (hF : Kleisli.Adjunction.toKleisli adj.toMonad ⋙ H = F)
    (hU : H ⋙ U = Kleisli.Adjunction.fromKleisli adj.toMonad) : H = Kleisli.comparison adj := by
  have hobj : ∀ X : Kleisli adj.toMonad, H.obj X = (Kleisli.comparison adj).obj X := fun X ↦ by
    simpa [Kleisli.Adjunction.toKleisli] using congrArg (fun K : C ⥤ D ↦ K.obj X.of) hF
  refine Functor.ext hobj fun X Y f ↦ ?_
  have hobj' : ∀ X : Kleisli adj.toMonad, H.obj X = F.obj X.of := hobj
  have hgoal : eqToHom (hobj' X).symm ≫ H.map f ≫ eqToHom (hobj' Y) =
      (F.map (f.of : X.of ⟶ U.obj (F.obj Y.of))) ≫
        (adj.counit.app (F.obj Y.of) : F.obj (U.obj (F.obj Y.of)) ⟶ F.obj Y.of) := by
    apply (adj.homEquiv X.of (F.obj Y.of)).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    have hU_map : U.map (H.map f) =
        eqToHom (congrArg U.obj (hobj' X)) ≫
          (U.map (F.map (f.of : X.of ⟶ U.obj (F.obj Y.of))) ≫
            U.map (adj.counit.app (F.obj Y.of) : F.obj (U.obj (F.obj Y.of)) ⟶ F.obj Y.of)) ≫
          eqToHom (congrArg U.obj (hobj' Y)).symm := Functor.congr_hom hU f
    have hcomp := U.map_comp (F.map (f.of : X.of ⟶ U.obj (F.obj Y.of)))
      (adj.counit.app (F.obj Y.of) : F.obj (U.obj (F.obj Y.of)) ⟶ F.obj Y.of)
    rw [U.map_comp, U.map_comp, eqToHom_map, eqToHom_map, hU_map, hcomp]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp]
  have hgoal' : eqToHom (hobj X).symm ≫ H.map f ≫ eqToHom (hobj Y) =
      (Kleisli.comparison adj).map f := hgoal
  rw [← hgoal']
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]

/-- Initiality of the Kleisli adjunction: `Kleisli.comparison adj` is the unique functor
`H : Kleisli adj.toMonad ⥤ D` satisfying `toKleisli adj.toMonad ⋙ H = F` and
`H ⋙ U = fromKleisli adj.toMonad`. -/
theorem existsUnique_comparison (adj : F ⊣ U) :
    ∃! H : Kleisli adj.toMonad ⥤ D, Kleisli.Adjunction.toKleisli adj.toMonad ⋙ H = F ∧
      H ⋙ U = Kleisli.Adjunction.fromKleisli adj.toMonad :=
  ⟨Kleisli.comparison adj,
    ⟨Kleisli.toKleisli_comp_comparison adj, Kleisli.comparison_comp_rightAdjoint adj⟩,
    fun H ⟨hF, hU⟩ ↦ Kleisli.comparison_eq_of_comp adj H hF hU⟩
end Comparison

section ToAlgebra
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The canonical embedding `Kleisli T ⥤ T.Algebra` sending `X ↦ T.free.obj X.of` and
`f ↦ T.map f.of ≫ T.μ.app Y.of`. -/
def toAlgebra (T : Monad C) : Kleisli T ⥤ T.Algebra where
  obj X := T.free.obj X.of
  map {_ Y} f := { f := T.map f.of ≫ T.μ.app Y.of, h := by simp [← T.μ.naturality_assoc, T.assoc] }
  map_id X := by ext; exact T.right_unit X.of
  map_comp {_ _ _} f g := by ext; simp [← T.μ.naturality_assoc g.of, T.assoc]

/-- Explicit characterization of `Kleisli.toAlgebra`. -/
lemma toAlgebra_def (T : Monad C) : Kleisli.toAlgebra T =
    { obj := fun X ↦ T.free.obj X.of
      map := fun {_ Y} f ↦ { f := T.map f.of ≫ T.μ.app Y.of, h := ((Kleisli.toAlgebra T).map f).h }
      map_id := (Kleisli.toAlgebra T).map_id, map_comp := (Kleisli.toAlgebra T).map_comp } := rfl

/-- Object action of `Kleisli.toAlgebra T` at `X`. -/
@[simp, grind =] lemma toAlgebra_obj (T : Monad C) (X : Kleisli T) :
    (Kleisli.toAlgebra T).obj X = T.free.obj X.of := rfl

/-- Underlying morphism in `C` of `(Kleisli.toAlgebra T).map f`. -/
@[simp, grind =] lemma toAlgebra_map_f (T : Monad C) {X Y : Kleisli T} (f : X ⟶ Y) :
    ((Kleisli.toAlgebra T).map f).f = T.map f.of ≫ T.μ.app Y.of := rfl

/-- Precomposing `Kleisli.toAlgebra T` with `toKleisli T` recovers `T.free` strictly. -/
theorem toKleisli_comp_toAlgebra (T : Monad C) :
    Kleisli.Adjunction.toKleisli T ⋙ Kleisli.toAlgebra T = T.free :=
  Functor.ext (fun _ ↦ rfl) fun X Y u ↦ Monad.Algebra.Hom.ext
    (by simp : T.map (u ≫ T.η.app Y) ≫ T.μ.app Y =
      (eqToHom (rfl : T.free.obj X = _)).f ≫ T.map u ≫ (eqToHom (rfl : T.free.obj Y = _)).f)

/-- Postcomposing `Kleisli.toAlgebra T` with `T.forget` recovers `fromKleisli T` strictly. -/
theorem toAlgebra_comp_forget (T : Monad C) :
    Kleisli.toAlgebra T ⋙ T.forget = Kleisli.Adjunction.fromKleisli T := rfl

/-- `Kleisli.toAlgebra T` is fully faithful, with hom-set inverse `φ ↦ T.η.app X.of ≫ φ.f`. -/
def fullyFaithfulToAlgebra (T : Monad C) : (Kleisli.toAlgebra T).FullyFaithful where
  preimage {X _} φ := ⟨T.η.app X.of ≫ φ.f⟩
  map_preimage {X Y} φ := by
    ext
    let g : T.obj X.of ⟶ T.obj Y.of := φ.f
    have hh : T.map g ≫ T.μ.app Y.of = T.μ.app X.of ≫ g := φ.h
    have hru : T.map (T.η.app X.of) ≫ T.μ.app X.of = 𝟙 (T.obj X.of) := T.right_unit X.of
    change T.map (T.η.app X.of ≫ g) ≫ T.μ.app Y.of = g
    rw [T.map_comp, Category.assoc, hh, ← Category.assoc, hru]; exact Category.id_comp g
  preimage_map {_ _} f := by
    apply Kleisli.hom_ext
    simp only [toAlgebra_map_f]; rw [← T.unit_naturality_assoc, T.left_unit, Category.comp_id]

/-- `Kleisli.toAlgebra T` is faithful. -/
instance instFaithfulToAlgebra (T : Monad C) : (Kleisli.toAlgebra T).Faithful :=
  (Kleisli.fullyFaithfulToAlgebra T).faithful

/-- `Kleisli.toAlgebra T` is full. -/
instance instFullToAlgebra (T : Monad C) : (Kleisli.toAlgebra T).Full :=
  (Kleisli.fullyFaithfulToAlgebra T).full

/-- A `T`-algebra `A` lies in the essential image of `Kleisli.toAlgebra T` if and only if `A` is
isomorphic to a free `T`-algebra `T.free.obj X`. -/
theorem mem_essImage_toAlgebra_iff (T : Monad C) (A : T.Algebra) :
    (Kleisli.toAlgebra T).essImage A ↔ ∃ X : C, Nonempty (T.free.obj X ≅ A) :=
  ⟨fun ⟨X, hiso⟩ ↦ ⟨X.of, hiso⟩, fun ⟨X, hiso⟩ ↦ ⟨Kleisli.mk T X, hiso⟩⟩

/-- For any adjunction `adj : F ⊣ U`, composing `Kleisli.comparison adj` with
`Monad.comparison adj` strictly equals `Kleisli.toAlgebra adj.toMonad`. -/
theorem comparison_comp_monadComparison {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    Kleisli.comparison adj ⋙ Monad.comparison adj = Kleisli.toAlgebra adj.toMonad := by
  refine Functor.ext (fun _ ↦ rfl) fun X Y f ↦ Monad.Algebra.Hom.ext ?_
  let u₁ : F.obj X.of ⟶ F.obj (U.obj (F.obj Y.of)) := F.map (f.of : X.of ⟶ U.obj (F.obj Y.of))
  let u₂ : F.obj (U.obj (F.obj Y.of)) ⟶ F.obj Y.of := adj.counit.app (F.obj Y.of)
  exact (by rw [U.map_comp, eqToHom_refl, eqToHom_refl, Monad.Algebra.id_f, Monad.Algebra.id_f,
              Category.id_comp]; exact (Category.comp_id _).symm :
    U.map (u₁ ≫ u₂) = (eqToHom (rfl : (Kleisli.toAlgebra adj.toMonad).obj X = _)).f ≫
      (U.map u₁ ≫ U.map u₂) ≫ (eqToHom (rfl : (Kleisli.toAlgebra adj.toMonad).obj Y = _)).f)

/-- For every adjunction `adj : F ⊣ U`, `Kleisli.comparison adj` is fully faithful via
`adj.homEquiv X.of (F.obj Y.of)`. -/
def fullyFaithfulComparison {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    (Kleisli.comparison adj).FullyFaithful where
  preimage {X Y} h := ⟨adj.homEquiv X.of (F.obj Y.of) h⟩
  map_preimage {X Y} h := by
    have heq := (adj.homEquiv X.of (F.obj Y.of)).symm_apply_apply h
    rwa [Adjunction.homEquiv_counit] at heq
  preimage_map {X Y} f := by
    apply Kleisli.hom_ext
    let g : X.of ⟶ U.obj (F.obj Y.of) := f.of
    have heq := (adj.homEquiv X.of (F.obj Y.of)).apply_symm_apply g
    rwa [Adjunction.homEquiv_counit] at heq

/-- `Kleisli.comparison adj` is unconditionally faithful for every adjunction `adj : F ⊣ U`. -/
instance instFaithfulComparison {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    (Kleisli.comparison adj).Faithful := (Kleisli.fullyFaithfulComparison adj).faithful

/-- `Kleisli.comparison adj` is unconditionally full for every adjunction `adj : F ⊣ U`. -/
instance instFullComparison {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    (Kleisli.comparison adj).Full := (Kleisli.fullyFaithfulComparison adj).full

/-- Full faithfulness of `Kleisli.comparison adj` deduced via `Monad.comparison adj` when `U` is
faithful. -/
def fullyFaithfulComparisonOfFaithful {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) [U.Faithful] :
    (Kleisli.comparison adj).FullyFaithful := by
  refine Functor.FullyFaithful.ofCompFaithful (G := Monad.comparison adj) ?_
  rw [Kleisli.comparison_comp_monadComparison adj]
  exact Kleisli.fullyFaithfulToAlgebra adj.toMonad
end ToAlgebra

section Functoriality
variable {C : Type u₁} [Category.{v₁} C]

/-- Covariant pushforward functor `Kleisli T₁ ⥤ Kleisli T₂` induced by a monad morphism
`θ : T₁ ⟶ T₂`, acting as the identity on underlying objects and by `f ↦ f.of ≫ θ.app Y.of` on
Kleisli morphisms. -/
def mapMonadHom {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) : Kleisli T₁ ⥤ Kleisli T₂ where
  obj X := Kleisli.mk T₂ X.of
  map {_ Y} f := ⟨f.of ≫ θ.app Y.of⟩
  map_id X := Kleisli.hom_ext (θ.app_η X.of)
  map_comp {_ Y Z} f g := by
    apply Kleisli.hom_ext
    simp only [Kleisli.category_comp_of, Functor.map_comp, Category.assoc]
    have hnat := θ.toNatTrans.naturality (g.of ≫ θ.app Z.of)
    rw [θ.app_μ Z.of, Category.assoc, ← T₁.map_comp_assoc, reassoc_of% hnat,
      Functor.map_comp, Category.assoc]

/-- Explicit characterization of `Kleisli.mapMonadHom`. -/
lemma mapMonadHom_def {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) : Kleisli.mapMonadHom θ =
    { obj := fun X ↦ Kleisli.mk T₂ X.of, map := fun {_ Y} f ↦ ⟨f.of ≫ θ.app Y.of⟩
      map_id := (Kleisli.mapMonadHom θ).map_id, map_comp := (Kleisli.mapMonadHom θ).map_comp } :=
  rfl

/-- Object action of `Kleisli.mapMonadHom θ` at `X`. -/
@[simp, grind =] lemma mapMonadHom_obj {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) (X : Kleisli T₁) :
    (Kleisli.mapMonadHom θ).obj X = Kleisli.mk T₂ X.of := rfl

/-- Underlying morphism in `C` of `(Kleisli.mapMonadHom θ).map f`. -/
@[simp, grind =] lemma mapMonadHom_map_of {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) {X Y : Kleisli T₁}
    (f : X ⟶ Y) : ((Kleisli.mapMonadHom θ).map f).of = f.of ≫ θ.app Y.of := rfl

/-- Pushing forward along `𝟙 T` yields the identity functor on `Kleisli T`. -/
@[simp, grind =]
theorem mapMonadHom_id (T : Monad C) : Kleisli.mapMonadHom (𝟙 T) = 𝟭 (Kleisli T) :=
  Functor.ext (fun _ ↦ rfl) fun X Y f ↦ Kleisli.hom_ext (by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Category.comp_id f.of :
      f.of ≫ (𝟙 T : T ⟶ T).app Y.of = ((eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y))).of)

/-- `Kleisli.mapMonadHom` preserves composition of monad morphisms strictly. -/
theorem mapMonadHom_comp {T₁ T₂ T₃ : Monad C} (θ₁ : T₁ ⟶ T₂) (θ₂ : T₂ ⟶ T₃) :
    Kleisli.mapMonadHom (θ₁ ≫ θ₂) = Kleisli.mapMonadHom θ₁ ⋙ Kleisli.mapMonadHom θ₂ := by
  refine Functor.ext (fun _ ↦ rfl) fun X Y f ↦ Kleisli.hom_ext ?_
  let g : Kleisli.mk T₃ X.of ⟶ Kleisli.mk T₃ Y.of :=
    (Kleisli.mapMonadHom θ₂).map ((Kleisli.mapMonadHom θ₁).map f)
  exact (by rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
            exact (Category.assoc f.of (θ₁.app Y.of) (θ₂.app Y.of)).symm :
    f.of ≫ (θ₁ ≫ θ₂).app Y.of =
      (eqToHom (rfl : Kleisli.mk T₃ X.of = _) ≫ g ≫ eqToHom (rfl : Kleisli.mk T₃ Y.of = _)).of)

/-- `Kleisli.mapMonadHom θ` commutes strictly with `Kleisli.Adjunction.toKleisli`. -/
theorem toKleisli_comp_mapMonadHom {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂) :
    Kleisli.Adjunction.toKleisli T₁ ⋙ Kleisli.mapMonadHom θ = Kleisli.Adjunction.toKleisli T₂ :=
  Functor.ext (fun _ ↦ rfl) fun X Y u ↦ Kleisli.hom_ext (by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; simp :
      (u ≫ T₁.η.app Y) ≫ θ.app Y = (eqToHom (rfl : Kleisli.mk T₂ X = _) ≫
        (Kleisli.Adjunction.toKleisli T₂).map u ≫ eqToHom (rfl : Kleisli.mk T₂ Y = _)).of)

private lemma mapMonadHom_comp_cancel {T₁ T₂ : Monad C} (θ₁ : T₁ ⟶ T₂) (θ₂ : T₂ ⟶ T₁)
    (hθ : θ₁ ≫ θ₂ = 𝟙 T₁) {X Y : Kleisli T₁} (f : X ⟶ Y) :
    (Kleisli.mapMonadHom θ₂).map ((Kleisli.mapMonadHom θ₁).map f) = f := by
  apply Kleisli.hom_ext
  have happ : θ₁.app Y.of ≫ θ₂.app Y.of = 𝟙 (T₁.obj Y.of) :=
    congrArg (fun φ : T₁ ⟶ T₁ ↦ φ.app Y.of) hθ
  change (f.of ≫ θ₁.app Y.of) ≫ θ₂.app Y.of = f.of; rw [Category.assoc, happ, Category.comp_id]

/-- Equivalence of Kleisli categories `Kleisli T₁ ≌ Kleisli T₂` induced by an isomorphism of monads
`e : T₁ ≅ T₂`, with identity unit and counit components. -/
def equivOfIsoMonads {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) : Kleisli T₁ ≌ Kleisli T₂ where
  functor := Kleisli.mapMonadHom e.hom
  inverse := Kleisli.mapMonadHom e.inv
  unitIso :=
    { hom := { app := fun X ↦ 𝟙 X
               naturality := fun _ _ f ↦ by
                 exact (Category.comp_id f).trans <|
                   (mapMonadHom_comp_cancel e.hom e.inv e.hom_inv_id f).symm.trans
                     (Category.id_comp _).symm }
      inv := { app := fun X ↦ 𝟙 X
               naturality := fun _ _ f ↦ by
                 exact (Category.comp_id _).trans <|
                   (mapMonadHom_comp_cancel e.hom e.inv e.hom_inv_id f).trans
                     (Category.id_comp f).symm }
      hom_inv_id := by apply NatTrans.ext; funext X; exact Category.id_comp (𝟙 X)
      inv_hom_id := by apply NatTrans.ext; funext X; exact Category.id_comp (𝟙 X) }
  counitIso :=
    { hom := { app := fun X ↦ 𝟙 X
               naturality := fun _ _ f ↦ by
                 exact (Category.comp_id _).trans <|
                   (mapMonadHom_comp_cancel e.inv e.hom e.inv_hom_id f).trans
                     (Category.id_comp f).symm }
      inv := { app := fun X ↦ 𝟙 X
               naturality := fun _ _ f ↦ by
                 exact (Category.comp_id f).trans <|
                   (mapMonadHom_comp_cancel e.inv e.hom e.inv_hom_id f).symm.trans
                     (Category.id_comp _).symm }
      hom_inv_id := by apply NatTrans.ext; funext X; exact Category.id_comp (𝟙 X)
      inv_hom_id := by apply NatTrans.ext; funext X; exact Category.id_comp (𝟙 X) }
  functor_unitIso_comp X := by
    let Y : Kleisli T₂ := (Kleisli.mapMonadHom e.hom).obj X
    change (Kleisli.mapMonadHom e.hom).map (𝟙 X) ≫ 𝟙 Y = 𝟙 Y; rw [Functor.map_id, Category.id_comp]

/-- Forward functor of `Kleisli.equivOfIsoMonads e`. -/
@[simp, grind =] lemma equivOfIsoMonads_functor {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) :
    (Kleisli.equivOfIsoMonads e).functor = Kleisli.mapMonadHom e.hom := rfl

/-- Inverse functor of `Kleisli.equivOfIsoMonads e`. -/
@[simp, grind =] lemma equivOfIsoMonads_inverse {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) :
    (Kleisli.equivOfIsoMonads e).inverse = Kleisli.mapMonadHom e.inv := rfl

/-- Forward component of the unit isomorphism of `Kleisli.equivOfIsoMonads e`. -/
@[simp, grind =] lemma equivOfIsoMonads_unitIso_hom_app {T₁ T₂ : Monad C} (e : T₁ ≅ T₂)
    (X : Kleisli T₁) : (Kleisli.equivOfIsoMonads e).unitIso.hom.app X = 𝟙 X := rfl

/-- Inverse component of the unit isomorphism of `Kleisli.equivOfIsoMonads e`. -/
@[simp, grind =] lemma equivOfIsoMonads_unitIso_inv_app {T₁ T₂ : Monad C} (e : T₁ ≅ T₂)
    (X : Kleisli T₁) : (Kleisli.equivOfIsoMonads e).unitIso.inv.app X = 𝟙 X := rfl

/-- Forward component of the counit isomorphism of `Kleisli.equivOfIsoMonads e`. -/
@[simp, grind =] lemma equivOfIsoMonads_counitIso_hom_app {T₁ T₂ : Monad C} (e : T₁ ≅ T₂)
    (X : Kleisli T₂) : (Kleisli.equivOfIsoMonads e).counitIso.hom.app X = 𝟙 X := rfl

/-- Inverse component of the counit isomorphism of `Kleisli.equivOfIsoMonads e`. -/
@[simp, grind =] lemma equivOfIsoMonads_counitIso_inv_app {T₁ T₂ : Monad C} (e : T₁ ≅ T₂)
    (X : Kleisli T₂) : (Kleisli.equivOfIsoMonads e).counitIso.inv.app X = 𝟙 X := rfl

/-- Forward and inverse functors of `Kleisli.equivOfIsoMonads e` compose strictly to
`𝟭 (Kleisli T₁)`. -/
theorem equivOfIsoMonads_functor_comp_inverse {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) :
    (Kleisli.equivOfIsoMonads e).functor ⋙ (Kleisli.equivOfIsoMonads e).inverse = 𝟭 _ := by
  rw [equivOfIsoMonads_functor, equivOfIsoMonads_inverse, ← mapMonadHom_comp, e.hom_inv_id,
    mapMonadHom_id]

/-- Inverse and forward functors of `Kleisli.equivOfIsoMonads e` compose strictly to
`𝟭 (Kleisli T₂)`. -/
theorem equivOfIsoMonads_inverse_comp_functor {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) :
    (Kleisli.equivOfIsoMonads e).inverse ⋙ (Kleisli.equivOfIsoMonads e).functor = 𝟭 _ := by
  rw [equivOfIsoMonads_inverse, equivOfIsoMonads_functor, ← mapMonadHom_comp, e.inv_hom_id,
    mapMonadHom_id]

/-- If every component `θ.app Y` of `θ : T₁ ⟶ T₂` is a monomorphism in `C`, then
`Kleisli.mapMonadHom θ` is faithful. -/
theorem faithful_mapMonadHom_of_mono {T₁ T₂ : Monad C} (θ : T₁ ⟶ T₂)
    (hθ : ∀ Y : C, Mono (θ.app Y)) : (Kleisli.mapMonadHom θ).Faithful where
  map_injective {_ Y} _ _ h := by
    apply Kleisli.hom_ext
    have _ : Mono (θ.app Y.of) := hθ Y.of
    exact (cancel_mono (θ.app Y.of)).mp (congrArg Hom.of h)
end Functoriality

section Colimits
open Limits
variable {C : Type u₁} [Category.{v₁} C]

/-- `Kleisli.Adjunction.toKleisli T : C ⥤ Kleisli T` preserves colimits of any size. -/
instance instPreservesColimitsOfSizeToKleisli (T : Monad C) :
    PreservesColimitsOfSize.{v₂, u₂} (Kleisli.Adjunction.toKleisli T) :=
  (Kleisli.Adjunction.adj T).leftAdjoint_preservesColimits

/-- Lifting a colimit cocone in `C` to `Kleisli T` via `Kleisli.Adjunction.toKleisli T`. -/
noncomputable def isColimitMapCoconeToKleisli (T : Monad C) {J : Type u₂} [Category.{v₂} J]
    {K : J ⥤ C} {c : Cocone K} (hc : IsColimit c) :
    IsColimit ((Kleisli.Adjunction.toKleisli T).mapCocone c) :=
  isColimitOfPreserves (Kleisli.Adjunction.toKleisli T) hc

/-- Whenever `C` has `I`-indexed coproducts, `Kleisli T` has `I`-indexed coproducts lifted from `C`
along `Kleisli.Adjunction.toKleisli T`. -/
theorem hasCoproductsOfShape (T : Monad C) (I : Type w) [HasCoproductsOfShape I C] :
    HasCoproductsOfShape I (Kleisli T) where
  has_colimit F := by
    have hF : F = Discrete.functor (fun i : I ↦ (F.obj ⟨i⟩).of) ⋙ Kleisli.Adjunction.toKleisli T :=
      Functor.ext (fun ⟨_⟩ ↦ rfl) fun ⟨i⟩ ⟨j⟩ f ↦ by
        obtain rfl : i = j := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; simp
    rw [hF]
    exact ⟨⟨_, isColimitOfPreserves (Kleisli.Adjunction.toKleisli T) (colimit.isColimit _)⟩⟩

/-- `Kleisli T` inherits `I`-indexed coproducts from `C`. -/
instance instHasCoproductsOfShape (T : Monad C) (I : Type w) [HasCoproductsOfShape I C] :
    HasCoproductsOfShape I (Kleisli T) := Kleisli.hasCoproductsOfShape T I

/-- `Kleisli T` inherits binary coproducts from `C`. -/
instance instHasBinaryCoproducts (T : Monad C) [HasBinaryCoproducts C] :
    HasBinaryCoproducts (Kleisli T) := Kleisli.hasCoproductsOfShape T WalkingPair

/-- `Kleisli T` inherits an initial object from `C`. -/
instance instHasInitial (T : Monad C) [HasInitial C] :
    HasInitial (Kleisli T) := Kleisli.hasCoproductsOfShape T PEmpty.{1}
end Colimits
end Kleisli

namespace Cokleisli

section InducedComonad
variable {D : Type u₂} [Category.{v₂} D]

/-- Underlying morphism of the unit component of `Cokleisli.Adjunction.adj G` at `Y`. -/
@[simp, grind =] lemma adj_unit_app_of (G : Comonad D) (Y : Cokleisli G) :
    ((Cokleisli.Adjunction.adj G).unit.app Y).of = 𝟙 (G.obj Y.of) := by
  simp [Cokleisli.Adjunction.adj, Adjunction.mkOfHomEquiv_unit_app]

/-- Counit component of the co-Kleisli adjunction `Cokleisli.Adjunction.adj G` at `Y`. -/
@[simp, grind =] lemma adj_counit_app (G : Comonad D) (Y : D) :
    (Cokleisli.Adjunction.adj G).counit.app Y = G.ε.app Y := by
  simp [Cokleisli.Adjunction.adj, Adjunction.mkOfHomEquiv_counit_app]

/-- The comonad induced on `D` by `Cokleisli.Adjunction.adj G` is canonically isomorphic to `G`,
with identity components at every object of `D`. -/
def adjToComonadIso (G : Comonad D) : (Cokleisli.Adjunction.adj G).toComonad ≅ G where
  hom := { app := fun Y ↦ 𝟙 (G.obj Y)
           naturality := fun _ _ _ ↦ by dsimp [Adjunction.toComonad]; simp
           app_ε := fun _ ↦ by dsimp [Adjunction.toComonad]; simp
           app_δ := fun _ ↦ by dsimp [Adjunction.toComonad]; simp }
  inv := { app := fun Y ↦ 𝟙 (G.obj Y)
           naturality := fun _ _ _ ↦ by dsimp [Adjunction.toComonad]; simp
           app_ε := fun _ ↦ by dsimp [Adjunction.toComonad]; simp
           app_δ := fun _ ↦ by dsimp [Adjunction.toComonad]; simp }
  hom_inv_id := by ext Y; exact Category.id_comp (𝟙 (G.obj Y))
  inv_hom_id := by ext Y; exact Category.id_comp (𝟙 (G.obj Y))

/-- Explicit characterization of `Cokleisli.adjToComonadIso`. -/
lemma adjToComonadIso_def (G : Comonad D) : (Cokleisli.adjToComonadIso G).hom.toNatTrans =
    { app := fun Y ↦ 𝟙 (G.obj Y)
      naturality := (Cokleisli.adjToComonadIso G).hom.toNatTrans.naturality } := rfl

/-- Forward component of `Cokleisli.adjToComonadIso G` at `Y`. -/
@[simp, grind =] lemma adjToComonadIso_hom_app (G : Comonad D) (Y : D) :
    (Cokleisli.adjToComonadIso G).hom.app Y = 𝟙 (G.obj Y) := rfl

/-- Inverse component of `Cokleisli.adjToComonadIso G` at `Y`. -/
@[simp, grind =] lemma adjToComonadIso_inv_app (G : Comonad D) (Y : D) :
    (Cokleisli.adjToComonadIso G).inv.app Y = 𝟙 (G.obj Y) := rfl
end InducedComonad

section Comparison
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {U : D ⥤ C}

private lemma comparison_map_comp_aux (adj : F ⊣ U)
    {X Y Z : D} (f : F.obj (U.obj X) ⟶ Y) (g : F.obj (U.obj Y) ⟶ Z) :
    adj.unit.app (U.obj X) ≫ U.map ((F.map (adj.unit.app (U.obj X)) ≫ F.map (U.map f)) ≫ g) =
      (adj.unit.app (U.obj X) ≫ U.map f) ≫ adj.unit.app (U.obj Y) ≫ U.map g := by
  have h1 : adj.unit.app (U.obj X) ≫ U.map (F.map (adj.unit.app (U.obj X))) =
      adj.unit.app (U.obj X) ≫ adj.unit.app (U.obj (F.obj (U.obj X))) :=
    (adj.unit.naturality (adj.unit.app (U.obj X))).symm
  have h2 : adj.unit.app (U.obj (F.obj (U.obj X))) ≫ U.map (F.map (U.map f)) =
      U.map f ≫ adj.unit.app (U.obj Y) := (adj.unit.naturality (U.map f)).symm
  rw [U.map_comp, U.map_comp, ← Category.assoc, ← Category.assoc, h1,
    Category.assoc (adj.unit.app (U.obj X)), h2]; simp only [Category.assoc]

/-- The co-Kleisli comparison functor `Cokleisli adj.toComonad ⥤ C` associated to `adj : F ⊣ U`,
sending `X ↦ U.obj X.of` and `f ↦ adj.unit.app (U.obj X.of) ≫ U.map f.of`. -/
def comparison (adj : F ⊣ U) : Cokleisli adj.toComonad ⥤ C where
  obj X := U.obj X.of; map {X _} f := adj.unit.app (U.obj X.of) ≫ U.map f.of
  map_id X := adj.right_triangle_components X.of
  map_comp f g := by exact comparison_map_comp_aux adj f.of g.of

/-- Explicit characterization of `Cokleisli.comparison`. -/
lemma comparison_def (adj : F ⊣ U) : Cokleisli.comparison adj =
    { obj := fun X ↦ U.obj X.of, map := fun {X _} f ↦ adj.unit.app (U.obj X.of) ≫ U.map f.of
      map_id := (Cokleisli.comparison adj).map_id, map_comp := (Cokleisli.comparison adj).map_comp }
  := rfl

/-- Object action of `Cokleisli.comparison adj` at `X`. -/
@[simp, grind =] lemma comparison_obj (adj : F ⊣ U) (X : Cokleisli adj.toComonad) :
    (Cokleisli.comparison adj).obj X = U.obj X.of := rfl

/-- Morphism action of `Cokleisli.comparison adj` on `f : X ⟶ Y`. -/
@[simp, grind =] lemma comparison_map (adj : F ⊣ U) {X Y : Cokleisli adj.toComonad} (f : X ⟶ Y) :
    (Cokleisli.comparison adj).map f = adj.unit.app (U.obj X.of) ≫ U.map f.of := rfl

/-- Precomposing `Cokleisli.comparison adj` with `toCokleisli` recovers `U` strictly. -/
theorem toCokleisli_comp_comparison (adj : F ⊣ U) :
    Cokleisli.Adjunction.toCokleisli adj.toComonad ⋙ Cokleisli.comparison adj = U :=
  Functor.ext (fun _ ↦ rfl) fun X Y v ↦ (by simp : adj.unit.app (U.obj X) ≫
    U.map (adj.counit.app X ≫ v) = eqToHom (rfl : U.obj X = _) ≫ U.map v ≫
      eqToHom (rfl : U.obj Y = _))

/-- Postcomposing `Cokleisli.comparison adj` with `F` recovers `fromCokleisli` strictly. -/
theorem comparison_comp_leftAdjoint (adj : F ⊣ U) :
    Cokleisli.comparison adj ⋙ F = Cokleisli.Adjunction.fromCokleisli adj.toComonad :=
  Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
    let v₁ : U.obj X.of ⟶ U.obj (F.obj (U.obj X.of)) := adj.unit.app (U.obj X.of)
    let v₂ : U.obj (F.obj (U.obj X.of)) ⟶ U.obj Y.of := U.map (f.of : F.obj (U.obj X.of) ⟶ Y.of)
    exact (by simp : F.map (v₁ ≫ v₂) =
      eqToHom (rfl : F.obj (U.obj X.of) = _) ≫ (F.map v₁ ≫ F.map v₂) ≫
        eqToHom (rfl : F.obj (U.obj Y.of) = _))

/-- Any functor `H : Cokleisli adj.toComonad ⥤ C` intertwining `toCokleisli` with `U` and `F` with
`fromCokleisli` equals `Cokleisli.comparison adj`. -/
theorem comparison_eq_of_comp (adj : F ⊣ U) (H : Cokleisli adj.toComonad ⥤ C)
    (hU : Cokleisli.Adjunction.toCokleisli adj.toComonad ⋙ H = U)
    (hF : H ⋙ F = Cokleisli.Adjunction.fromCokleisli adj.toComonad) :
    H = Cokleisli.comparison adj := by
  have hobj : ∀ X : Cokleisli adj.toComonad, H.obj X = (Cokleisli.comparison adj).obj X :=
    fun X ↦ by
      simpa [Cokleisli.Adjunction.toCokleisli] using congrArg (fun K : D ⥤ C ↦ K.obj X.of) hU
  refine Functor.ext hobj fun X Y f ↦ ?_
  have hobj' : ∀ X : Cokleisli adj.toComonad, H.obj X = U.obj X.of := hobj
  have hgoal : eqToHom (hobj' X).symm ≫ H.map f ≫ eqToHom (hobj' Y) =
      (adj.unit.app (U.obj X.of) : U.obj X.of ⟶ U.obj (F.obj (U.obj X.of))) ≫
        U.map (f.of : F.obj (U.obj X.of) ⟶ Y.of) := by
    apply (adj.homEquiv (U.obj X.of) Y.of).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    have hF_map : F.map (H.map f) =
        eqToHom (congrArg F.obj (hobj' X)) ≫
          (F.map (adj.unit.app (U.obj X.of) : U.obj X.of ⟶ U.obj (F.obj (U.obj X.of))) ≫
            F.map (U.map (f.of : F.obj (U.obj X.of) ⟶ Y.of))) ≫
          eqToHom (congrArg F.obj (hobj' Y)).symm := Functor.congr_hom hF f
    have hcomp := F.map_comp (adj.unit.app (U.obj X.of) : U.obj X.of ⟶ U.obj (F.obj (U.obj X.of)))
      (U.map (f.of : F.obj (U.obj X.of) ⟶ Y.of))
    rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map, hF_map, hcomp]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp]
  have hgoal' : eqToHom (hobj X).symm ≫ H.map f ≫ eqToHom (hobj Y) =
      (Cokleisli.comparison adj).map f := hgoal
  rw [← hgoal']
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]

/-- Universal characterization of `Cokleisli.comparison adj` as the unique functor
`H : Cokleisli adj.toComonad ⥤ C` satisfying `toCokleisli adj.toComonad ⋙ H = U` and
`H ⋙ F = fromCokleisli adj.toComonad`. -/
theorem existsUnique_comparison (adj : F ⊣ U) :
    ∃! H : Cokleisli adj.toComonad ⥤ C, Cokleisli.Adjunction.toCokleisli adj.toComonad ⋙ H = U ∧
      H ⋙ F = Cokleisli.Adjunction.fromCokleisli adj.toComonad :=
  ⟨Cokleisli.comparison adj,
    ⟨Cokleisli.toCokleisli_comp_comparison adj, Cokleisli.comparison_comp_leftAdjoint adj⟩,
    fun H ⟨hU, hF⟩ ↦ Cokleisli.comparison_eq_of_comp adj H hU hF⟩
end Comparison

section ToCoalgebra
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The canonical embedding `Cokleisli G ⥤ G.Coalgebra` sending `X ↦ G.cofree.obj X.of` and
`f ↦ G.δ.app X.of ≫ G.map f.of`. -/
def toCoalgebra (G : Comonad D) : Cokleisli G ⥤ G.Coalgebra where
  obj X := G.cofree.obj X.of
  map {X _} f := { f := G.δ.app X.of ≫ G.map f.of, h := by simp [G.δ.naturality f.of] }
  map_id X := by ext; exact G.right_counit X.of
  map_comp {X _ _} f g := by ext; simp [G.δ.naturality_assoc f.of]

/-- Explicit characterization of `Cokleisli.toCoalgebra`. -/
lemma toCoalgebra_def (G : Comonad D) : Cokleisli.toCoalgebra G =
    { obj := fun X ↦ G.cofree.obj X.of
      map := fun {X _} f ↦
        { f := G.δ.app X.of ≫ G.map f.of, h := ((Cokleisli.toCoalgebra G).map f).h }
      map_id := (Cokleisli.toCoalgebra G).map_id, map_comp := (Cokleisli.toCoalgebra G).map_comp }
  := rfl

/-- Object action of `Cokleisli.toCoalgebra G` at `X`. -/
@[simp, grind =] lemma toCoalgebra_obj (G : Comonad D) (X : Cokleisli G) :
    (Cokleisli.toCoalgebra G).obj X = G.cofree.obj X.of := rfl

/-- Underlying morphism in `D` of `(Cokleisli.toCoalgebra G).map f`. -/
@[simp, grind =] lemma toCoalgebra_map_f (G : Comonad D) {X Y : Cokleisli G} (f : X ⟶ Y) :
    ((Cokleisli.toCoalgebra G).map f).f = G.δ.app X.of ≫ G.map f.of := rfl

/-- Precomposing `Cokleisli.toCoalgebra G` with `toCokleisli G` recovers `G.cofree` strictly. -/
theorem toCokleisli_comp_toCoalgebra (G : Comonad D) :
    Cokleisli.Adjunction.toCokleisli G ⋙ Cokleisli.toCoalgebra G = G.cofree :=
  Functor.ext (fun _ ↦ rfl) fun X Y v ↦ Comonad.Coalgebra.Hom.ext
    (by simp : G.δ.app X ≫ G.map (G.ε.app X ≫ v) =
      (eqToHom (rfl : G.cofree.obj X = _)).f ≫ G.map v ≫ (eqToHom (rfl : G.cofree.obj Y = _)).f)

/-- Postcomposing `Cokleisli.toCoalgebra G` with `G.forget` recovers `fromCokleisli G` strictly. -/
theorem toCoalgebra_comp_forget (G : Comonad D) :
    Cokleisli.toCoalgebra G ⋙ G.forget = Cokleisli.Adjunction.fromCokleisli G := rfl

/-- `Cokleisli.toCoalgebra G` is fully faithful, with hom-set inverse `ψ ↦ ψ.f ≫ G.ε.app Y.of`. -/
def fullyFaithfulToCoalgebra (G : Comonad D) : (Cokleisli.toCoalgebra G).FullyFaithful where
  preimage {_ Y} ψ := ⟨ψ.f ≫ G.ε.app Y.of⟩
  map_preimage {X Y} ψ := by
    ext
    let g : G.obj X.of ⟶ G.obj Y.of := ψ.f
    have hh : G.δ.app X.of ≫ G.map g = g ≫ G.δ.app Y.of := ψ.h
    have hrc : G.δ.app Y.of ≫ G.map (G.ε.app Y.of) = 𝟙 (G.obj Y.of) := G.right_counit Y.of
    change G.δ.app X.of ≫ G.map (g ≫ G.ε.app Y.of) = g
    rw [G.map_comp, ← Category.assoc, hh, Category.assoc, hrc]; exact Category.comp_id g
  preimage_map {X Y} f := by
    apply Cokleisli.hom_ext
    change (G.δ.app X.of ≫ G.map f.of) ≫ G.ε.app Y.of = f.of
    rw [Category.assoc, G.counit_naturality, ← Category.assoc, G.left_counit, Category.id_comp]

/-- `Cokleisli.toCoalgebra G` is faithful. -/
instance instFaithfulToCoalgebra (G : Comonad D) : (Cokleisli.toCoalgebra G).Faithful :=
  (Cokleisli.fullyFaithfulToCoalgebra G).faithful

/-- `Cokleisli.toCoalgebra G` is full. -/
instance instFullToCoalgebra (G : Comonad D) : (Cokleisli.toCoalgebra G).Full :=
  (Cokleisli.fullyFaithfulToCoalgebra G).full

/-- A `G`-coalgebra `B` lies in the essential image of `Cokleisli.toCoalgebra G` if and only if `B`
is isomorphic to a cofree `G`-coalgebra `G.cofree.obj Y`. -/
theorem mem_essImage_toCoalgebra_iff (G : Comonad D) (B : G.Coalgebra) :
    (Cokleisli.toCoalgebra G).essImage B ↔ ∃ Y : D, Nonempty (G.cofree.obj Y ≅ B) :=
  ⟨fun ⟨Y, hiso⟩ ↦ ⟨Y.of, hiso⟩, fun ⟨Y, hiso⟩ ↦ ⟨Cokleisli.mk G Y, hiso⟩⟩

/-- For any adjunction `adj : F ⊣ U`, composing `Cokleisli.comparison adj` with
`Comonad.comparison adj` strictly equals `Cokleisli.toCoalgebra adj.toComonad`. -/
theorem comparison_comp_comonadComparison {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    Cokleisli.comparison adj ⋙ Comonad.comparison adj = Cokleisli.toCoalgebra adj.toComonad := by
  refine Functor.ext (fun _ ↦ rfl) fun X Y f ↦ Comonad.Coalgebra.Hom.ext ?_
  let v₁ : U.obj X.of ⟶ U.obj (F.obj (U.obj X.of)) := adj.unit.app (U.obj X.of)
  let v₂ : U.obj (F.obj (U.obj X.of)) ⟶ U.obj Y.of := U.map (f.of : F.obj (U.obj X.of) ⟶ Y.of)
  exact (by rw [F.map_comp, eqToHom_refl, eqToHom_refl, Comonad.Coalgebra.id_f,
              Comonad.Coalgebra.id_f, Category.id_comp]; exact (Category.comp_id _).symm :
    F.map (v₁ ≫ v₂) = (eqToHom (rfl : (Cokleisli.toCoalgebra adj.toComonad).obj X = _)).f ≫
      (F.map v₁ ≫ F.map v₂) ≫ (eqToHom (rfl : (Cokleisli.toCoalgebra adj.toComonad).obj Y = _)).f)

/-- For every adjunction `adj : F ⊣ U`, `Cokleisli.comparison adj` is fully faithful via
`adj.homEquiv (U.obj X.of) Y.of`. -/
def fullyFaithfulComparison {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    (Cokleisli.comparison adj).FullyFaithful where
  preimage {X Y} h := ⟨(adj.homEquiv (U.obj X.of) Y.of).symm h⟩
  map_preimage {X Y} h := by
    have heq := (adj.homEquiv (U.obj X.of) Y.of).apply_symm_apply h
    rwa [Adjunction.homEquiv_unit] at heq
  preimage_map {X Y} f := by
    apply Cokleisli.hom_ext
    let g : F.obj (U.obj X.of) ⟶ Y.of := f.of
    have heq := (adj.homEquiv (U.obj X.of) Y.of).symm_apply_apply g
    rwa [Adjunction.homEquiv_unit] at heq

/-- `Cokleisli.comparison adj` is unconditionally faithful for every adjunction `adj : F ⊣ U`. -/
instance instFaithfulComparison {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    (Cokleisli.comparison adj).Faithful := (Cokleisli.fullyFaithfulComparison adj).faithful

/-- `Cokleisli.comparison adj` is unconditionally full for every adjunction `adj : F ⊣ U`. -/
instance instFullComparison {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) :
    (Cokleisli.comparison adj).Full := (Cokleisli.fullyFaithfulComparison adj).full

/-- Full faithfulness of `Cokleisli.comparison adj` deduced via `Comonad.comparison adj` when `F` is
faithful. -/
def fullyFaithfulComparisonOfFaithful {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) [F.Faithful] :
    (Cokleisli.comparison adj).FullyFaithful := by
  refine Functor.FullyFaithful.ofCompFaithful (G := Comonad.comparison adj) ?_
  rw [Cokleisli.comparison_comp_comonadComparison adj]
  exact Cokleisli.fullyFaithfulToCoalgebra adj.toComonad
end ToCoalgebra

section Functoriality
variable {D : Type u₂} [Category.{v₂} D]

/-- Contravariant pullback functor `Cokleisli G₂ ⥤ Cokleisli G₁` induced by a comonad morphism
`ϑ : G₁ ⟶ G₂`, acting as the identity on underlying objects and by `f ↦ ϑ.app X.of ≫ f.of` on
co-Kleisli morphisms. -/
def comapComonadHom {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂) : Cokleisli G₂ ⥤ Cokleisli G₁ where
  obj X := Cokleisli.mk G₁ X.of
  map {X _} f := ⟨ϑ.app X.of ≫ f.of⟩
  map_id X := Cokleisli.hom_ext (ϑ.app_ε X.of)
  map_comp {X Y _} f g := by
    apply Cokleisli.hom_ext
    simp only [Cokleisli.category_comp_of, Functor.map_comp, Category.assoc]
    have hnat : ϑ.app (G₁.obj X.of) ≫ G₂.map (ϑ.app X.of) ≫ G₂.map f.of =
        G₁.map (ϑ.app X.of) ≫ G₁.map f.of ≫ ϑ.app Y.of := by
      simpa only [Functor.map_comp, Category.assoc] using
        (ϑ.toNatTrans.naturality (ϑ.app X.of ≫ f.of)).symm
    rw [reassoc_of% (ϑ.app_δ X.of), reassoc_of% hnat]

/-- Explicit characterization of `Cokleisli.comapComonadHom`. -/
lemma comapComonadHom_def {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂) : Cokleisli.comapComonadHom ϑ =
    { obj := fun X ↦ Cokleisli.mk G₁ X.of, map := fun {X _} f ↦ ⟨ϑ.app X.of ≫ f.of⟩
      map_id := (Cokleisli.comapComonadHom ϑ).map_id
      map_comp := (Cokleisli.comapComonadHom ϑ).map_comp } := rfl

/-- Object action of `Cokleisli.comapComonadHom ϑ` at `X`. -/
@[simp, grind =] lemma comapComonadHom_obj {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂) (X : Cokleisli G₂) :
    (Cokleisli.comapComonadHom ϑ).obj X = Cokleisli.mk G₁ X.of := rfl

/-- Underlying morphism in `D` of `(Cokleisli.comapComonadHom ϑ).map f`. -/
@[simp, grind =] lemma comapComonadHom_map_of {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂)
    {X Y : Cokleisli G₂} (f : X ⟶ Y) :
    ((Cokleisli.comapComonadHom ϑ).map f).of = ϑ.app X.of ≫ f.of := rfl

/-- Pulling back along `𝟙 G` yields the identity functor on `Cokleisli G`. -/
@[simp, grind =]
theorem comapComonadHom_id (G : Comonad D) : Cokleisli.comapComonadHom (𝟙 G) = 𝟭 (Cokleisli G) :=
  Functor.ext (fun _ ↦ rfl) fun X Y f ↦ Cokleisli.hom_ext (by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Category.id_comp f.of :
      (𝟙 G : G ⟶ G).app X.of ≫ f.of = ((eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y))).of)

/-- `Cokleisli.comapComonadHom` reverses composition of comonad morphisms strictly. -/
theorem comapComonadHom_comp {G₁ G₂ G₃ : Comonad D} (ϑ₁ : G₁ ⟶ G₂) (ϑ₂ : G₂ ⟶ G₃) :
    Cokleisli.comapComonadHom (ϑ₁ ≫ ϑ₂) =
      Cokleisli.comapComonadHom ϑ₂ ⋙ Cokleisli.comapComonadHom ϑ₁ := by
  refine Functor.ext (fun _ ↦ rfl) fun X Y f ↦ Cokleisli.hom_ext ?_
  let g : Cokleisli.mk G₁ X.of ⟶ Cokleisli.mk G₁ Y.of :=
    (Cokleisli.comapComonadHom ϑ₁).map ((Cokleisli.comapComonadHom ϑ₂).map f)
  exact (by rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
            exact Category.assoc (ϑ₁.app X.of) (ϑ₂.app X.of) f.of :
    (ϑ₁ ≫ ϑ₂).app X.of ≫ f.of =
      (eqToHom (rfl : Cokleisli.mk G₁ X.of = _) ≫ g ≫ eqToHom (rfl : Cokleisli.mk G₁ Y.of = _)).of)

/-- `Cokleisli.comapComonadHom ϑ` commutes strictly with `Cokleisli.Adjunction.toCokleisli`. -/
theorem toCokleisli_comp_comapComonadHom {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂) :
    Cokleisli.Adjunction.toCokleisli G₂ ⋙ Cokleisli.comapComonadHom ϑ =
      Cokleisli.Adjunction.toCokleisli G₁ :=
  Functor.ext (fun _ ↦ rfl) fun X Y v ↦ Cokleisli.hom_ext (by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; simp :
      ϑ.app X ≫ (G₂.ε.app X ≫ v) = (eqToHom (rfl : Cokleisli.mk G₁ X = _) ≫
        (Cokleisli.Adjunction.toCokleisli G₁).map v ≫ eqToHom (rfl : Cokleisli.mk G₁ Y = _)).of)

private lemma comapComonadHom_comp_cancel {G₁ G₂ : Comonad D} (ϑ₁ : G₁ ⟶ G₂) (ϑ₂ : G₂ ⟶ G₁)
    (hϑ : ϑ₂ ≫ ϑ₁ = 𝟙 G₂) {X Y : Cokleisli G₂} (f : X ⟶ Y) :
    (Cokleisli.comapComonadHom ϑ₂).map ((Cokleisli.comapComonadHom ϑ₁).map f) = f := by
  apply Cokleisli.hom_ext
  have happ : ϑ₂.app X.of ≫ ϑ₁.app X.of = 𝟙 (G₂.obj X.of) :=
    congrArg (fun φ : G₂ ⟶ G₂ ↦ φ.app X.of) hϑ
  change ϑ₂.app X.of ≫ ϑ₁.app X.of ≫ f.of = f.of; rw [← Category.assoc, happ, Category.id_comp]

/-- Contravariant equivalence of co-Kleisli categories `Cokleisli G₂ ≌ Cokleisli G₁` induced by an
isomorphism of comonads `e : G₁ ≅ G₂`. -/
def equivOfIsoComonads {G₁ G₂ : Comonad D} (e : G₁ ≅ G₂) : Cokleisli G₂ ≌ Cokleisli G₁ where
  functor := Cokleisli.comapComonadHom e.hom
  inverse := Cokleisli.comapComonadHom e.inv
  unitIso :=
    { hom := { app := fun X ↦ 𝟙 X
               naturality := fun _ _ f ↦ by
                 exact (Category.comp_id f).trans <|
                   (comapComonadHom_comp_cancel e.hom e.inv e.inv_hom_id f).symm.trans
                     (Category.id_comp _).symm }
      inv := { app := fun X ↦ 𝟙 X
               naturality := fun _ _ f ↦ by
                 exact (Category.comp_id _).trans <|
                   (comapComonadHom_comp_cancel e.hom e.inv e.inv_hom_id f).trans
                     (Category.id_comp f).symm }
      hom_inv_id := by apply NatTrans.ext; funext X; exact Category.id_comp (𝟙 X)
      inv_hom_id := by apply NatTrans.ext; funext X; exact Category.id_comp (𝟙 X) }
  counitIso :=
    { hom := { app := fun X ↦ 𝟙 X
               naturality := fun _ _ f ↦ by
                 exact (Category.comp_id _).trans <|
                   (comapComonadHom_comp_cancel e.inv e.hom e.hom_inv_id f).trans
                     (Category.id_comp f).symm }
      inv := { app := fun X ↦ 𝟙 X
               naturality := fun _ _ f ↦ by
                 exact (Category.comp_id f).trans <|
                   (comapComonadHom_comp_cancel e.inv e.hom e.hom_inv_id f).symm.trans
                     (Category.id_comp _).symm }
      hom_inv_id := by apply NatTrans.ext; funext X; exact Category.id_comp (𝟙 X)
      inv_hom_id := by apply NatTrans.ext; funext X; exact Category.id_comp (𝟙 X) }
  functor_unitIso_comp X := by
    let Y : Cokleisli G₁ := (Cokleisli.comapComonadHom e.hom).obj X
    change (Cokleisli.comapComonadHom e.hom).map (𝟙 X) ≫ 𝟙 Y = 𝟙 Y
    rw [Functor.map_id, Category.id_comp]

/-- Forward functor of `Cokleisli.equivOfIsoComonads e`. -/
@[simp, grind =] lemma equivOfIsoComonads_functor {G₁ G₂ : Comonad D} (e : G₁ ≅ G₂) :
    (Cokleisli.equivOfIsoComonads e).functor = Cokleisli.comapComonadHom e.hom := rfl

/-- Inverse functor of `Cokleisli.equivOfIsoComonads e`. -/
@[simp, grind =] lemma equivOfIsoComonads_inverse {G₁ G₂ : Comonad D} (e : G₁ ≅ G₂) :
    (Cokleisli.equivOfIsoComonads e).inverse = Cokleisli.comapComonadHom e.inv := rfl

/-- Forward component of the unit isomorphism of `Cokleisli.equivOfIsoComonads e`. -/
@[simp, grind =] lemma equivOfIsoComonads_unitIso_hom_app {G₁ G₂ : Comonad D} (e : G₁ ≅ G₂)
    (X : Cokleisli G₂) : (Cokleisli.equivOfIsoComonads e).unitIso.hom.app X = 𝟙 X := rfl

/-- Inverse component of the unit isomorphism of `Cokleisli.equivOfIsoComonads e`. -/
@[simp, grind =] lemma equivOfIsoComonads_unitIso_inv_app {G₁ G₂ : Comonad D} (e : G₁ ≅ G₂)
    (X : Cokleisli G₂) : (Cokleisli.equivOfIsoComonads e).unitIso.inv.app X = 𝟙 X := rfl

/-- Forward component of the counit isomorphism of `Cokleisli.equivOfIsoComonads e`. -/
@[simp, grind =] lemma equivOfIsoComonads_counitIso_hom_app {G₁ G₂ : Comonad D} (e : G₁ ≅ G₂)
    (X : Cokleisli G₁) : (Cokleisli.equivOfIsoComonads e).counitIso.hom.app X = 𝟙 X := rfl

/-- Inverse component of the counit isomorphism of `Cokleisli.equivOfIsoComonads e`. -/
@[simp, grind =] lemma equivOfIsoComonads_counitIso_inv_app {G₁ G₂ : Comonad D} (e : G₁ ≅ G₂)
    (X : Cokleisli G₁) : (Cokleisli.equivOfIsoComonads e).counitIso.inv.app X = 𝟙 X := rfl

/-- Forward and inverse functors of `Cokleisli.equivOfIsoComonads e` compose strictly to
`𝟭 (Cokleisli G₂)`. -/
theorem equivOfIsoComonads_functor_comp_inverse {G₁ G₂ : Comonad D} (e : G₁ ≅ G₂) :
    (Cokleisli.equivOfIsoComonads e).functor ⋙ (Cokleisli.equivOfIsoComonads e).inverse = 𝟭 _ := by
  rw [equivOfIsoComonads_functor, equivOfIsoComonads_inverse, ← comapComonadHom_comp,
    e.inv_hom_id, comapComonadHom_id]

/-- Inverse and forward functors of `Cokleisli.equivOfIsoComonads e` compose strictly to
`𝟭 (Cokleisli G₁)`. -/
theorem equivOfIsoComonads_inverse_comp_functor {G₁ G₂ : Comonad D} (e : G₁ ≅ G₂) :
    (Cokleisli.equivOfIsoComonads e).inverse ⋙ (Cokleisli.equivOfIsoComonads e).functor = 𝟭 _ := by
  rw [equivOfIsoComonads_inverse, equivOfIsoComonads_functor, ← comapComonadHom_comp,
    e.hom_inv_id, comapComonadHom_id]

/-- If every component `ϑ.app X` of `ϑ : G₁ ⟶ G₂` is an epimorphism in `D`, then
`Cokleisli.comapComonadHom ϑ` is faithful. -/
theorem faithful_comapComonadHom_of_epi {G₁ G₂ : Comonad D} (ϑ : G₁ ⟶ G₂)
    (hϑ : ∀ X : D, Epi (ϑ.app X)) : (Cokleisli.comapComonadHom ϑ).Faithful where
  map_injective {X _} _ _ h := by
    apply Cokleisli.hom_ext
    have _ : Epi (ϑ.app X.of) := hϑ X.of
    exact (cancel_epi (ϑ.app X.of)).mp (congrArg Hom.of h)
end Functoriality

section Limits
open Limits
variable {D : Type u₂} [Category.{v₂} D]

/-- `Cokleisli.Adjunction.toCokleisli G : D ⥤ Cokleisli G` preserves limits of any size. -/
instance instPreservesLimitsOfSizeToCokleisli (G : Comonad D) :
    PreservesLimitsOfSize.{v₁, u₁} (Cokleisli.Adjunction.toCokleisli G) :=
  (Cokleisli.Adjunction.adj G).rightAdjoint_preservesLimits

/-- Lifting a limit cone in `D` to `Cokleisli G` via `Cokleisli.Adjunction.toCokleisli G`. -/
noncomputable def isLimitMapConeToCokleisli (G : Comonad D) {J : Type u₁} [Category.{v₁} J]
    {K : J ⥤ D} {c : Cone K} (hc : IsLimit c) :
    IsLimit ((Cokleisli.Adjunction.toCokleisli G).mapCone c) :=
  isLimitOfPreserves (Cokleisli.Adjunction.toCokleisli G) hc

/-- Whenever `D` has `I`-indexed products, `Cokleisli G` has `I`-indexed products lifted from `D`
along `Cokleisli.Adjunction.toCokleisli G`. -/
theorem hasProductsOfShape (G : Comonad D) (I : Type w) [HasProductsOfShape I D] :
    HasProductsOfShape I (Cokleisli G) where
  has_limit F := by
    have hF : F =
        Discrete.functor (fun i : I ↦ (F.obj ⟨i⟩).of) ⋙ Cokleisli.Adjunction.toCokleisli G :=
      Functor.ext (fun ⟨_⟩ ↦ rfl) fun ⟨i⟩ ⟨j⟩ f ↦ by
        obtain rfl : i = j := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; simp
    rw [hF]
    exact ⟨⟨_, isLimitOfPreserves (Cokleisli.Adjunction.toCokleisli G) (limit.isLimit _)⟩⟩

/-- `Cokleisli G` inherits `I`-indexed products from `D`. -/
instance instHasProductsOfShape (G : Comonad D) (I : Type w) [HasProductsOfShape I D] :
    HasProductsOfShape I (Cokleisli G) := Cokleisli.hasProductsOfShape G I

/-- `Cokleisli G` inherits binary products from `D`. -/
instance instHasBinaryProducts (G : Comonad D) [HasBinaryProducts D] :
    HasBinaryProducts (Cokleisli G) := Cokleisli.hasProductsOfShape G WalkingPair

/-- `Cokleisli G` inherits a terminal object from `D`. -/
instance instHasTerminal (G : Comonad D) [HasTerminal D] :
    HasTerminal (Cokleisli G) := Cokleisli.hasProductsOfShape G PEmpty.{1}
end Limits
end Cokleisli

namespace Kleisli
section Witnesses
open Limits

/-- Nontrivial negative witness: on `Type 0`, `Kleisli.toAlgebra (coprodMonad Bool)` is fully
faithful (`Kleisli.fullyFaithfulToAlgebra`) yet fails to be essentially surjective because the
terminal `PUnit` algebra is not isomorphic to any free algebra `Bool ⨿ X`. -/
theorem not_essSurj_toAlgebra_coprodMonad_bool :
    ¬ (Kleisli.toAlgebra (coprodMonad Bool)).EssSurj := by
  intro hsurj
  rcases (Kleisli.mem_essImage_toAlgebra_iff _ _).mp
      (hsurj.mem_essImage ((underToAlgebra Bool).obj (Under.mk (↾fun _ : Bool ↦ PUnit.unit))))
    with ⟨X, ⟨e⟩⟩
  let eSum : Bool ⊕ X ≅ PUnit :=
    (Types.binaryCoproductIso Bool X).symm ≪≫ (coprodMonad Bool).forget.mapIso e
  have hne : eSum.hom (Sum.inl true) = eSum.hom (Sum.inl false) := Subsingleton.elim _ _
  exact Bool.noConfusion (Sum.inl.inj (eSum.toEquiv.injective hne))

/-- Monad morphism `coprodMonad Bool ⟶ coprodMonad PUnit.{1}` on `Type 0` collapsing the two
boolean exception tags into `PUnit.unit`. -/
noncomputable def collapseCoprodBoolHom : coprodMonad Bool ⟶ coprodMonad PUnit.{1} where
  app X := coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 X)
  naturality {_ Y} f := by
    change coprod.map (𝟙 Bool) f ≫ coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 Y) =
      coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 _) ≫ coprod.map (𝟙 PUnit.{1}) f
    exact coprod.hom_ext (by simp) (by simp)
  app_η X := by
    change coprod.inr ≫ coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 X) = coprod.inr; simp
  app_μ X := by
    change coprod.desc coprod.inl (𝟙 (Bool ⨿ X)) ≫ coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 X) =
      (coprod.map (𝟙 Bool) (coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 X)) ≫
        coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 (PUnit.{1} ⨿ X))) ≫
        coprod.desc coprod.inl (𝟙 (PUnit.{1} ⨿ X))
    exact coprod.hom_ext (by simp) (coprod.hom_ext (by simp) (by simp))

/-- Explicit characterization of `Kleisli.collapseCoprodBoolHom`. -/
lemma collapseCoprodBoolHom_def : collapseCoprodBoolHom.toNatTrans =
    { app := fun X ↦ coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 X)
      naturality := collapseCoprodBoolHom.toNatTrans.naturality } := rfl

/-- Component of `Kleisli.collapseCoprodBoolHom` at `X : Type 0`. -/
@[simp, grind =] lemma collapseCoprodBoolHom_app (X : Type 0) :
    collapseCoprodBoolHom.app X = coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 X) := rfl

/-- Nontrivial sharpness witness for `Kleisli.faithful_mapMonadHom_of_mono`: collapsing `Bool` to
`PUnit` defines a monad morphism whose induced Kleisli pushforward functor is not faithful. -/
theorem not_faithful_mapMonadHom_collapseCoprodBoolHom :
    ¬ (Kleisli.mapMonadHom collapseCoprodBoolHom).Faithful := by
  intro hfaith
  let X : Kleisli (coprodMonad Bool) := Kleisli.mk _ Bool
  let f₁ : X ⟶ X := ⟨(↾fun _ : Bool ↦ true) ≫ coprod.inl⟩
  let f₂ : X ⟶ X := ⟨(↾fun _ : Bool ↦ false) ≫ coprod.inl⟩
  have hmap : (Kleisli.mapMonadHom collapseCoprodBoolHom).map f₁ =
      (Kleisli.mapMonadHom collapseCoprodBoolHom).map f₂ := by
    apply Kleisli.hom_ext
    change ((↾fun _ : Bool ↦ true) ≫ coprod.inl) ≫
        coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 Bool) =
      ((↾fun _ : Bool ↦ false) ≫ coprod.inl) ≫
        coprod.map (↾fun _ : Bool ↦ PUnit.unit) (𝟙 Bool)
    rw [Category.assoc, Category.assoc, coprod.inl_map, ← Category.assoc, ← Category.assoc]; rfl
  have hof := congrArg (fun k : X ⟶ X ↦ k.of ≫ (Types.binaryCoproductIso Bool Bool).hom)
    (hfaith.map_injective hmap)
  have h1 : f₁.of ≫ (Types.binaryCoproductIso Bool Bool).hom = ↾fun _ : Bool ↦ Sum.inl true := by
    change ((↾fun _ : Bool ↦ true) ≫ coprod.inl) ≫ (Types.binaryCoproductIso Bool Bool).hom = _
    rw [Category.assoc, Types.binaryCoproductIso_inl_comp_hom]; rfl
  have h2 : f₂.of ≫ (Types.binaryCoproductIso Bool Bool).hom = ↾fun _ : Bool ↦ Sum.inl false := by
    change ((↾fun _ : Bool ↦ false) ≫ coprod.inl) ≫ (Types.binaryCoproductIso Bool Bool).hom = _
    rw [Category.assoc, Types.binaryCoproductIso_inl_comp_hom]; rfl
  rw [h1, h2] at hof
  exact Bool.noConfusion (Sum.inl.inj (ConcreteCategory.congr_hom hof true))

private noncomputable def prodEmptyLeftAdjoint : Type 0 ⥤ Type 0 × Type 0 where
  obj X := (X, PEmpty); map f := (f, 𝟙 PEmpty)

private noncomputable def prodEmptyFstAdjunction :
    prodEmptyLeftAdjoint ⊣ CategoryTheory.Prod.fst (Type 0) (Type 0) :=
  Adjunction.mkOfHomEquiv { homEquiv _ _ :=
    { toFun h := h.1, invFun g := (g, ↾PEmpty.elim)
      left_inv _ := Prod.ext rfl (by ext ⟨⟩), right_inv _ := rfl } }

/-- Nontrivial adjunction witness between `[Nontrivial]` categories (`Type 0` and
`Type 0 × Type 0`) whose right adjoint `U` is not faithful (so `Monad.comparison adj` is not
faithful), while `Kleisli.comparison adj` remains fully faithful. -/
theorem exists_adjunction_not_faithful_rightAdjoint :
    ∃ (F : Type 0 ⥤ Type 0 × Type 0) (U : Type 0 × Type 0 ⥤ Type 0) (adj : F ⊣ U),
      Nontrivial (Kleisli adj.toMonad) ∧ ¬ U.Faithful ∧
      ¬ (Monad.comparison adj).Faithful ∧ Nonempty (Kleisli.comparison adj).FullyFaithful := by
  refine ⟨prodEmptyLeftAdjoint, CategoryTheory.Prod.fst (Type 0) (Type 0), prodEmptyFstAdjunction,
    ⟨⟨Kleisli.mk _ PEmpty, Kleisli.mk _ PUnit, fun h ↦
      PEmpty.elim ((congrArg Kleisli.of h).symm.mp PUnit.unit)⟩⟩, ?_, ?_,
    ⟨Kleisli.fullyFaithfulComparison prodEmptyFstAdjunction⟩⟩
  · intro hU
    let m₁ : (PUnit, Bool) ⟶ (PUnit, Bool) := (𝟙 PUnit, ↾fun _ : Bool ↦ true)
    let m₂ : (PUnit, Bool) ⟶ (PUnit, Bool) := (𝟙 PUnit, ↾fun _ : Bool ↦ false)
    have hmap : (CategoryTheory.Prod.fst (Type 0) (Type 0)).map m₁ =
        (CategoryTheory.Prod.fst (Type 0) (Type 0)).map m₂ := rfl
    have hsnd := congrArg (CategoryTheory.Prod.snd (Type 0) (Type 0)).map (hU.map_injective hmap)
    exact Bool.noConfusion (ConcreteCategory.congr_hom hsnd true)
  · intro hM
    let m₁ : (PUnit, Bool) ⟶ (PUnit, Bool) := (𝟙 PUnit, ↾fun _ : Bool ↦ true)
    let m₂ : (PUnit, Bool) ⟶ (PUnit, Bool) := (𝟙 PUnit, ↾fun _ : Bool ↦ false)
    have hmap : (Monad.comparison prodEmptyFstAdjunction).map m₁ =
        (Monad.comparison prodEmptyFstAdjunction).map m₂ := by ext; rfl
    have hsnd := congrArg (CategoryTheory.Prod.snd (Type 0) (Type 0)).map (hM.map_injective hmap)
    exact Bool.noConfusion (ConcreteCategory.congr_hom hsnd true)
end Witnesses
end Kleisli
end CategoryTheory
