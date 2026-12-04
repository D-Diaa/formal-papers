module

public import PaperLib.CategoryTheory.Enriched.Monad.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit

/-!
# Enriched Eilenberg–Moore Categories, Comparison Functors, and Creation of Enriched Limits

Building on `PaperLib.CategoryTheory.Enriched.Monad.Basic`, this module develops the
universe-polymorphic Eilenberg–Moore category of algebras over an enriched monad
`T : EnrichedMonad V C` under standard Lean axioms:

1. **Algebras over an enriched monad** (`CategoryTheory.EnrichedMonad.Algebra`,
   `CategoryTheory.EnrichedMonad.AlgebraHom`, `CategoryTheory.EnrichedMonad.Algebra.instCategory`,
   `CategoryTheory.EnrichedMonad.Algebra.equivForgetAlgebra`):
   objects `A : C` equipped with an action `a : 𝟙_ V ⟶ (T.obj A ⟶[V] A)` satisfying enriched unit
   and associativity laws, algebra morphisms, conservative reflection of isomorphisms, free
   `T`-algebras, and equivalence with `T.toForgetMonad.Algebra` (and `T.toOrdinaryMonad.Algebra`).
2. **Enriched hom-objects via equalizers in `V`**
   (`CategoryTheory.EnrichedMonad.algHomLeft`, `CategoryTheory.EnrichedMonad.algHomRight`,
   `CategoryTheory.EnrichedMonad.Algebra.instEnrichedOrdinaryCategory`):
   when `[HasEqualizers V]`, the equalizer of `T.map X.A Y.A ≫ eWhiskerLeft V (T.obj X.A) Y.a` and
   `eWhiskerRight V X.a Y.A` equips `T.Algebra` with `EnrichedCategory V T.Algebra` and
   `EnrichedOrdinaryCategory V T.Algebra`.
3. **Free–forgetful `V`-enriched adjunction and comparison `V`-functor**
   (`CategoryTheory.EnrichedMonad.forgetEnrichedFunctor`,
   `CategoryTheory.EnrichedMonad.freeEnrichedFunctor`,
   `CategoryTheory.EnrichedMonad.freeForgetEnrichedAdjunction`,
   `CategoryTheory.EnrichedAdjunction.comparisonEnrichedFunctor`):
   `V`-faithfulness of `forgetEnrichedFunctor T`, the canonical `V`-adjunction
   `freeEnrichedFunctor T ⊣_V forgetEnrichedFunctor T` generating `T`, and Kelly's Eilenberg–Moore
   comparison `V`-functor commuting strictly with the free and forgetful `V`-functors.
4. **Creation of `V`-enriched conical limits, `V`-weighted limits, and `V`-cotensors**
   (`CategoryTheory.Enriched.IsWeightedLimit`,
   `CategoryTheory.EnrichedMonad.isConicalLimit_mapCone_iff`,
   `CategoryTheory.EnrichedMonad.liftConicalCone`,
   `CategoryTheory.EnrichedMonad.isWeightedLimit_mapCone_iff`,
   `CategoryTheory.EnrichedMonad.liftWeightedCone`,
   `CategoryTheory.EnrichedMonad.mapCotensor`,
   `CategoryTheory.EnrichedMonad.cotensorOfIntertwining`,
   `CategoryTheory.EnrichedMonad.liftCotensor`):
   preservation, reflection, and lifting of enriched conical limits, weighted limits, and cotensors
   along `forgetAlgebraFunctor T`, together with concrete witnesses on `Type 0`.
-/

@[expose] public section

namespace CategoryTheory

open Category MonoidalCategory Limits Opposite

universe w w₁ v u u₁ u₂ v₁

/-! ### Algebras and Algebra Morphisms Over an Enriched Monad -/

section Algebras

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {C : Type u} [EnrichedCategory V C]

namespace EnrichedMonad

/-- An Eilenberg–Moore algebra over a `V`-enriched monad `T : EnrichedMonad V C`. -/
structure Algebra (T : EnrichedMonad V C) : Type (max w u) where
  /-- The underlying carrier object in `C`. -/
  A : C
  /-- The structure global element `𝟙_ V ⟶ (T.obj A ⟶[V] A)` in `V`. -/
  a : 𝟙_ V ⟶ (T.obj A ⟶[V] A)
  /-- Unit law `eHomComp V (T.η.app A) a = eId V A`. -/
  unit : eHomComp V (T.η.app A) a = eId V A := by cat_disch
  /-- Associativity law `eHomComp V (T(a)) a = eHomComp V (T.μ.app A) a`. -/
  assoc : eHomComp V (a ≫ T.map (T.obj A) A) a = eHomComp V (T.μ.app A) a := by cat_disch

attribute [simp] Algebra.unit

/-- Unit law of `X : T.Algebra` in `ForgetEnrichment V C`. -/
@[reassoc] lemma Algebra.unit_homOf {T : EnrichedMonad V C} (X : T.Algebra) :
    T.η.homApp X.A ≫ ForgetEnrichment.homOf V X.a = 𝟙 (ForgetEnrichment.of V X.A) :=
  (homOf_eHomComp V _ _).symm.trans
    ((congrArg (ForgetEnrichment.homOf V) X.unit).trans (ForgetEnrichment.homTo_id V _).symm)

/-- Associativity law of `X : T.Algebra` in `ForgetEnrichment V C`. -/
@[reassoc] lemma Algebra.assoc_homOf {T : EnrichedMonad V C} (X : T.Algebra) :
    T.toEnrichedFunctor.forget.map (ForgetEnrichment.homOf V X.a) ≫
        ForgetEnrichment.homOf V X.a =
      T.μ.homApp X.A ≫ ForgetEnrichment.homOf V X.a :=
  (homOf_eHomComp V _ _).symm.trans
    ((congrArg (ForgetEnrichment.homOf V) X.assoc).trans (homOf_eHomComp V _ _))

/-- Extensionality for `T.Algebra` when the underlying objects coincide. -/
@[ext (iff := false)]
lemma Algebra.ext {T : EnrichedMonad V C} {X Y : T.Algebra} (hA : X.A = Y.A)
    (ha : X.a ≫ eqToHom (by rw [hA]) = Y.a) : X = Y := by
  rcases X with ⟨A₁, a₁, _, _⟩; rcases Y with ⟨A₂, a₂, _, _⟩
  dsimp at hA; subst hA; congr; simpa using ha

/-- A morphism of `T`-algebras `X → Y` for `T : EnrichedMonad V C`. -/
@[ext]
structure AlgebraHom {T : EnrichedMonad V C} (X Y : T.Algebra) where
  /-- The underlying global element `𝟙_ V ⟶ (X.A ⟶[V] Y.A)` in `V`. -/
  f : 𝟙_ V ⟶ (X.A ⟶[V] Y.A)
  /-- Action compatibility `eHomComp V (T(f)) Y.a = eHomComp V X.a f`. -/
  h : eHomComp V (f ≫ T.map X.A Y.A) Y.a = eHomComp V X.a f := by cat_disch

/-- Action compatibility of `φ : AlgebraHom X Y` in `ForgetEnrichment V C`. -/
@[reassoc] lemma AlgebraHom.h_homOf {T : EnrichedMonad V C} {X Y : T.Algebra}
    (φ : AlgebraHom X Y) :
    T.toEnrichedFunctor.forget.map (ForgetEnrichment.homOf V φ.f) ≫
        ForgetEnrichment.homOf V Y.a =
      ForgetEnrichment.homOf V X.a ≫ ForgetEnrichment.homOf V φ.f :=
  (homOf_eHomComp V _ _).symm.trans
    ((congrArg (ForgetEnrichment.homOf V) φ.h).trans (homOf_eHomComp V _ _))

/-- Identity `T`-algebra morphism on `X : T.Algebra`. -/
def AlgebraHom.id {T : EnrichedMonad V C} (X : T.Algebra) : AlgebraHom X X where
  f := eId V X.A
  h := by rw [T.map_id, eHomComp_eId_left, eHomComp_eId_right]

/-- Composition of `T`-algebra morphisms `φ : AlgebraHom X Y` and `ψ : AlgebraHom Y Z`. -/
def AlgebraHom.comp {T : EnrichedMonad V C} {X Y Z : T.Algebra} (φ : AlgebraHom X Y)
    (ψ : AlgebraHom Y Z) : AlgebraHom X Z where
  f := eHomComp V φ.f ψ.f
  h := by
    rw [T.map_eHomComp, eHomComp_assoc, ψ.h, ← eHomComp_assoc, φ.h, eHomComp_assoc]

/-- Category structure on `T.Algebra` with morphisms `AlgebraHom`. -/
instance Algebra.instCategory (T : EnrichedMonad V C) : Category T.Algebra where
  Hom := AlgebraHom
  id := AlgebraHom.id
  comp := AlgebraHom.comp
  id_comp φ := AlgebraHom.ext (eHomComp_eId_left V φ.f)
  comp_id φ := AlgebraHom.ext (eHomComp_eId_right V φ.f)
  assoc φ ψ χ := AlgebraHom.ext (eHomComp_assoc V φ.f ψ.f χ.f)

/-- Extensionality for morphisms in `T.Algebra`. -/
@[ext] lemma Algebra.hom_ext {T : EnrichedMonad V C} {X Y : T.Algebra} {φ ψ : X ⟶ Y}
    (h : AlgebraHom.f φ = AlgebraHom.f ψ) : φ = ψ :=
  AlgebraHom.ext h

/-- Underlying global element of `𝟙 X` in `T.Algebra`. -/
@[simp, grind =] lemma Algebra.id_f {T : EnrichedMonad V C} (X : T.Algebra) :
    AlgebraHom.f (𝟙 X) = eId V X.A := rfl

/-- Underlying global element of `φ ≫ ψ` in `T.Algebra`. -/
@[simp, grind =] lemma Algebra.comp_f {T : EnrichedMonad V C} {X Y Z : T.Algebra}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    AlgebraHom.f (φ ≫ ψ) = eHomComp V (AlgebraHom.f φ) (AlgebraHom.f ψ) := rfl

/-- Conservative reflection of isomorphisms: if `ForgetEnrichment.homOf V (AlgebraHom.f φ)` is an
isomorphism in `ForgetEnrichment V C`, then `φ : X ⟶ Y` is an isomorphism in `T.Algebra`. -/
theorem Algebra.isIso_of_isIso_homOf {T : EnrichedMonad V C} {X Y : T.Algebra} (φ : X ⟶ Y)
    [IsIso (ForgetEnrichment.homOf V (AlgebraHom.f φ))] : IsIso φ := by
  let F := T.toEnrichedFunctor.forget
  let φ₀ : ForgetEnrichment.of V X.A ⟶ ForgetEnrichment.of V Y.A :=
    ForgetEnrichment.homOf V (AlgebraHom.f φ)
  let g₀ : ForgetEnrichment.of V Y.A ⟶ ForgetEnrichment.of V X.A := inv φ₀
  let xA : ForgetEnrichment.of V (T.obj X.A) ⟶ ForgetEnrichment.of V X.A :=
    ForgetEnrichment.homOf V X.a
  let yA : ForgetEnrichment.of V (T.obj Y.A) ⟶ ForgetEnrichment.of V Y.A :=
    ForgetEnrichment.homOf V Y.a
  let ψ : Y ⟶ X :=
    { f := ForgetEnrichment.homTo V g₀
      h := by
        have hφ : F.map φ₀ ≫ yA = xA ≫ φ₀ := AlgebraHom.h_homOf φ
        have h₁ : F.map g₀ ≫ (F.map φ₀ ≫ yA) ≫ g₀ = F.map g₀ ≫ (xA ≫ φ₀) ≫ g₀ :=
          congrArg (fun u ↦ F.map g₀ ≫ u ≫ g₀) hφ
        have hL : F.map g₀ ≫ (F.map φ₀ ≫ yA) ≫ g₀ = yA ≫ g₀ :=
          (congrArg (F.map g₀ ≫ ·) (Category.assoc (F.map φ₀) yA g₀)).trans <|
            (Category.assoc (F.map g₀) (F.map φ₀) (yA ≫ g₀)).symm.trans <|
            (congrArg (· ≫ (yA ≫ g₀)) (F.map_comp g₀ φ₀).symm).trans <|
            (congrArg (fun u ↦ F.map u ≫ (yA ≫ g₀)) (IsIso.inv_hom_id φ₀)).trans <|
            (congrArg (· ≫ (yA ≫ g₀)) (F.map_id _)).trans (Category.id_comp _)
        have hR : F.map g₀ ≫ (xA ≫ φ₀) ≫ g₀ = F.map g₀ ≫ xA :=
          congrArg (F.map g₀ ≫ ·) <|
            (Category.assoc xA φ₀ g₀).trans <|
            (congrArg (xA ≫ ·) (IsIso.hom_inv_id φ₀)).trans (Category.comp_id xA)
        have heq : F.map g₀ ≫ xA = yA ≫ g₀ := (hR.symm.trans h₁.symm).trans hL
        exact (homTo_comp_eq_eHomComp V (F.map g₀) xA).symm.trans
          ((congrArg (ForgetEnrichment.homTo V) heq).trans (homTo_comp_eq_eHomComp V yA g₀)) }
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · ext
    exact (homTo_comp_eq_eHomComp V φ₀ g₀).symm.trans
      ((congrArg (ForgetEnrichment.homTo V) (IsIso.hom_inv_id φ₀)).trans
        (ForgetEnrichment.homTo_id V _))
  · ext
    exact (homTo_comp_eq_eHomComp V g₀ φ₀).symm.trans
      ((congrArg (ForgetEnrichment.homTo V) (IsIso.inv_hom_id φ₀)).trans
        (ForgetEnrichment.homTo_id V _))

/-- Equivalence between `T.Algebra` and the ordinary Eilenberg–Moore category
`T.toForgetMonad.Algebra` on `ForgetEnrichment V C`. -/
def Algebra.equivForgetAlgebra (T : EnrichedMonad V C) :
    T.Algebra ≌ T.toForgetMonad.Algebra where
  functor :=
    { obj X :=
        { A := ForgetEnrichment.of V X.A
          a := ForgetEnrichment.homOf V X.a
          unit := X.unit_homOf
          assoc := X.assoc_homOf.symm }
      map φ :=
        { f := ForgetEnrichment.homOf V (AlgebraHom.f φ)
          h := AlgebraHom.h_homOf φ }
      map_id X := by ext; exact (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V X.A)).symm
      map_comp φ ψ := by ext; exact homOf_eHomComp V (AlgebraHom.f φ) (AlgebraHom.f ψ) }
  inverse :=
    { obj Y :=
        { A := ForgetEnrichment.to V Y.A
          a := ForgetEnrichment.homTo V Y.a
          unit := (homTo_comp_eq_eHomComp V _ _).symm.trans
            ((congrArg (ForgetEnrichment.homTo V) Y.unit).trans (ForgetEnrichment.homTo_id V _))
          assoc := (homTo_comp_eq_eHomComp V _ _).symm.trans
            ((congrArg (ForgetEnrichment.homTo V) Y.assoc.symm).trans
              (homTo_comp_eq_eHomComp V _ _)) }
      map ψ :=
        { f := ForgetEnrichment.homTo V ψ.f
          h := (homTo_comp_eq_eHomComp V _ _).symm.trans
            ((congrArg (ForgetEnrichment.homTo V) ψ.h).trans (homTo_comp_eq_eHomComp V _ _)) }
      map_id Y := by ext; exact ForgetEnrichment.homTo_id V Y.A
      map_comp φ ψ := by ext; exact homTo_comp_eq_eHomComp V φ.f ψ.f }
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) (fun φ ↦ by
    ext; exact (eHomComp_eId_right V φ.f).trans (eHomComp_eId_left V φ.f).symm)
  counitIso := NatIso.ofComponents (fun Y ↦ Iso.refl Y) (fun ψ ↦ by
    ext; exact (Category.comp_id ψ.f).trans (Category.id_comp ψ.f).symm)
  functor_unitIso_comp X := by
    ext; dsimp
    exact (Category.comp_id _).trans (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V X.A)).symm

/-- The free `T`-algebra on an object `X : C`, with carrier `T.obj X` and structure `T.μ.app X`. -/
@[simps]
def freeAlgebra (T : EnrichedMonad V C) (X : C) : T.Algebra where
  A := T.obj X
  a := T.μ.app X
  unit := T.left_unit X
  assoc := T.assoc X

end EnrichedMonad

end Algebras

/-! ### Enriched Hom-Objects in `T.Algebra` via Equalizers in `V` -/

section EnrichedAlgebraCategory

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
variable {C : Type u} [EnrichedCategory V C]

namespace EnrichedMonad

/-- First parallel morphism `(X.A ⟶[V] Y.A) ⟶ (T.obj X.A ⟶[V] Y.A)` defining the `T`-algebra
hom-object equalizer in `V`. -/
def algHomLeft (T : EnrichedMonad V C) (X Y : T.Algebra) :
    (X.A ⟶[V] Y.A) ⟶ (T.obj X.A ⟶[V] Y.A) :=
  T.map X.A Y.A ≫ eWhiskerLeft V (T.obj X.A) Y.a

/-- Second parallel morphism `(X.A ⟶[V] Y.A) ⟶ (T.obj X.A ⟶[V] Y.A)` defining the `T`-algebra
hom-object equalizer in `V`. -/
def algHomRight (T : EnrichedMonad V C) (X Y : T.Algebra) :
    (X.A ⟶[V] Y.A) ⟶ (T.obj X.A ⟶[V] Y.A) :=
  eWhiskerRight V X.a Y.A

omit [HasEqualizers V] in
/-- Equalizing `algHomLeft T X Y` and `algHomRight T X Y` on global elements is equivalent to the
`T`-algebra morphism condition. -/
lemma algHom_condition_iff (T : EnrichedMonad V C) (X Y : T.Algebra)
    (f : 𝟙_ V ⟶ (X.A ⟶[V] Y.A)) :
    f ≫ algHomLeft T X Y = f ≫ algHomRight T X Y ↔
      eHomComp V (f ≫ T.map X.A Y.A) Y.a = eHomComp V X.a f := by
  dsimp [algHomLeft, algHomRight]
  rw [← Category.assoc, eWhiskerLeft_comp_from_unit, eWhiskerRight_comp_from_unit]

/-- Enriched identity `𝟙_ V ⟶ equalizer (algHomLeft T X X) (algHomRight T X X)` on `X`. -/
noncomputable def algHomId (T : EnrichedMonad V C) (X : T.Algebra) :
    𝟙_ V ⟶ equalizer (algHomLeft T X X) (algHomRight T X X) :=
  equalizer.lift (eId V X.A) ((algHom_condition_iff T X X (eId V X.A)).mpr (AlgebraHom.id X).h)

/-- Enriched composition on equalizer hom-objects of `T.Algebra`. -/
noncomputable def algHomComp (T : EnrichedMonad V C) (X Y Z : T.Algebra) :
    equalizer (algHomLeft T X Y) (algHomRight T X Y) ⊗
      equalizer (algHomLeft T Y Z) (algHomRight T Y Z) ⟶
      equalizer (algHomLeft T X Z) (algHomRight T X Z) :=
  equalizer.lift
    ((equalizer.ι (algHomLeft T X Y) (algHomRight T X Y) ⊗ₘ
      equalizer.ι (algHomLeft T Y Z) (algHomRight T Y Z)) ≫ eComp V X.A Y.A Z.A)
    (by
      let ιXY := equalizer.ι (algHomLeft T X Y) (algHomRight T X Y)
      let ιYZ := equalizer.ι (algHomLeft T Y Z) (algHomRight T Y Z)
      have hYZ : ιYZ ≫ T.map Y.A Z.A ≫ eWhiskerLeft V (T.obj Y.A) Z.a =
          ιYZ ≫ eWhiskerRight V Y.a Z.A :=
        equalizer.condition (algHomLeft T Y Z) (algHomRight T Y Z)
      have hXY : ιXY ≫ T.map X.A Y.A ≫ eWhiskerLeft V (T.obj X.A) Y.a =
          ιXY ≫ eWhiskerRight V X.a Y.A :=
        equalizer.condition (algHomLeft T X Y) (algHomRight T X Y)
      change ((ιXY ⊗ₘ ιYZ) ≫ eComp V X.A Y.A Z.A) ≫
          (T.map X.A Z.A ≫ eWhiskerLeft V (T.obj X.A) Z.a) =
        ((ιXY ⊗ₘ ιYZ) ≫ eComp V X.A Y.A Z.A) ≫ eWhiskerRight V X.a Z.A
      have h0 : ((ιXY ≫ T.map X.A Y.A) ⊗ₘ (ιYZ ≫ T.map Y.A Z.A)) ≫
          (T.obj X.A ⟶[V] T.obj Y.A) ◁ eWhiskerLeft V (T.obj Y.A) Z.a =
          (ιXY ≫ T.map X.A Y.A) ⊗ₘ
            (ιYZ ≫ T.map Y.A Z.A ≫ eWhiskerLeft V (T.obj Y.A) Z.a) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
      rw [Category.assoc, T.map_comp_assoc, tensorHom_comp_tensorHom_assoc,
        eComp_eWhiskerLeft V (T.obj X.A) (T.obj Y.A) Z.a, reassoc_of% h0, hYZ]
      have h1 : ((ιXY ≫ T.map X.A Y.A) ⊗ₘ (ιYZ ≫ eWhiskerRight V Y.a Z.A)) =
          ((ιXY ≫ T.map X.A Y.A) ⊗ₘ ιYZ) ≫
            (T.obj X.A ⟶[V] T.obj Y.A) ◁ eWhiskerRight V Y.a Z.A := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      rw [reassoc_of% h1, ← eWhiskerLeft_whiskerRight_eComp V (T.obj X.A) Y.a Z.A]
      have h2 : ((ιXY ≫ T.map X.A Y.A) ⊗ₘ ιYZ) ≫
          eWhiskerLeft V (T.obj X.A) Y.a ▷ (Y.A ⟶[V] Z.A) =
          (ιXY ≫ T.map X.A Y.A ≫ eWhiskerLeft V (T.obj X.A) Y.a) ⊗ₘ ιYZ := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
      rw [reassoc_of% h2, hXY]
      have h3 : ((ιXY ≫ eWhiskerRight V X.a Y.A) ⊗ₘ ιYZ) =
          (ιXY ⊗ₘ ιYZ) ≫ eWhiskerRight V X.a Y.A ▷ (Y.A ⟶[V] Z.A) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      rw [reassoc_of% h3, ← eComp_eWhiskerRight V X.a Y.A Z.A, Category.assoc])

/-- Canonical `EnrichedOrdinaryCategory V T.Algebra` (and hence `EnrichedCategory V T.Algebra`)
structure defined by equalizers in `V`. -/
noncomputable instance Algebra.instEnrichedOrdinaryCategory (T : EnrichedMonad V C) :
    EnrichedOrdinaryCategory V T.Algebra where
  Hom X Y := equalizer (algHomLeft T X Y) (algHomRight T X Y)
  id X := algHomId T X
  comp X Y Z := algHomComp T X Y Z
  id_comp X Y := equalizer.hom_ext <| by
    dsimp [algHomComp, algHomId]
    simp only [Category.assoc, equalizer.lift_ι, Category.id_comp]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, equalizer.lift_ι, Category.id_comp,
      tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
  comp_id X Y := equalizer.hom_ext <| by
    dsimp [algHomComp, algHomId]
    simp only [Category.assoc, equalizer.lift_ι, Category.id_comp]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, equalizer.lift_ι, Category.id_comp,
      tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
  assoc W X Y Z := equalizer.hom_ext <| by
    dsimp [algHomComp]
    simp only [Category.assoc, equalizer.lift_ι]
    have hL1 : ∀ p, (equalizer.lift
          ((equalizer.ι (algHomLeft T W X) (algHomRight T W X) ⊗ₘ
            equalizer.ι (algHomLeft T X Y) (algHomRight T X Y)) ≫ eComp V W.A X.A Y.A) p ▷
          equalizer (algHomLeft T Y Z) (algHomRight T Y Z)) ≫
        (equalizer.ι (algHomLeft T W Y) (algHomRight T W Y) ⊗ₘ
          equalizer.ι (algHomLeft T Y Z) (algHomRight T Y Z)) =
        ((equalizer.ι (algHomLeft T W X) (algHomRight T W X) ⊗ₘ
          equalizer.ι (algHomLeft T X Y) (algHomRight T X Y)) ⊗ₘ
          equalizer.ι (algHomLeft T Y Z) (algHomRight T Y Z)) ≫
          (eComp V W.A X.A Y.A ▷ (Y.A ⟶[V] Z.A)) := fun _ ↦ by
      trans ((equalizer.ι (algHomLeft T W X) (algHomRight T W X) ⊗ₘ
          equalizer.ι (algHomLeft T X Y) (algHomRight T X Y)) ≫ eComp V W.A X.A Y.A) ⊗ₘ
          equalizer.ι (algHomLeft T Y Z) (algHomRight T Y Z)
      · rw [← tensorHom_id, tensorHom_comp_tensorHom, equalizer.lift_ι, Category.id_comp]
      · symm; rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have hR1 : ∀ q, (equalizer (algHomLeft T W X) (algHomRight T W X) ◁
        equalizer.lift
          ((equalizer.ι (algHomLeft T X Y) (algHomRight T X Y) ⊗ₘ
            equalizer.ι (algHomLeft T Y Z) (algHomRight T Y Z)) ≫ eComp V X.A Y.A Z.A) q) ≫
        (equalizer.ι (algHomLeft T W X) (algHomRight T W X) ⊗ₘ
          equalizer.ι (algHomLeft T X Z) (algHomRight T X Z)) =
        (equalizer.ι (algHomLeft T W X) (algHomRight T W X) ⊗ₘ
          (equalizer.ι (algHomLeft T X Y) (algHomRight T X Y) ⊗ₘ
            equalizer.ι (algHomLeft T Y Z) (algHomRight T Y Z))) ≫
          ((W.A ⟶[V] X.A) ◁ eComp V X.A Y.A Z.A) := fun _ ↦ by
      trans equalizer.ι (algHomLeft T W X) (algHomRight T W X) ⊗ₘ
          ((equalizer.ι (algHomLeft T X Y) (algHomRight T X Y) ⊗ₘ
            equalizer.ι (algHomLeft T Y Z) (algHomRight T Y Z)) ≫ eComp V X.A Y.A Z.A)
      · rw [← id_tensorHom, tensorHom_comp_tensorHom, equalizer.lift_ι, Category.id_comp]
      · symm; rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [reassoc_of% (hL1 _), reassoc_of% (hR1 _), ← associator_inv_naturality_assoc, e_assoc]
  homEquiv {X Y} :=
    { toFun φ := equalizer.lift (AlgebraHom.f φ)
        ((algHom_condition_iff T X Y (AlgebraHom.f φ)).mpr (AlgebraHom.h φ))
      invFun u :=
        { f := u ≫ equalizer.ι (algHomLeft T X Y) (algHomRight T X Y)
          h := (algHom_condition_iff T X Y _).mp
            (by rw [Category.assoc, Category.assoc, equalizer.condition]) }
      left_inv φ := Algebra.hom_ext (equalizer.lift_ι _ _)
      right_inv u := equalizer.hom_ext (equalizer.lift_ι _ _) }
  homEquiv_id _ := rfl
  homEquiv_comp φ ψ := equalizer.hom_ext <| by
    dsimp
    simp only [eComp, algHomComp, Category.assoc, equalizer.lift_ι]
    rw [tensorHom_comp_tensorHom_assoc, equalizer.lift_ι, equalizer.lift_ι]
    exact equalizer.lift_ι _ _

/-- Post-composing `eHomEquiv V φ` with `equalizer.ι` on `T.Algebra` recovers `AlgebraHom.f φ`. -/
@[reassoc (attr := simp), grind =]
lemma Algebra.eHomEquiv_comp_ι {T : EnrichedMonad V C} {X Y : T.Algebra} (φ : X ⟶ Y) :
    eHomEquiv V φ ≫ equalizer.ι (algHomLeft T X Y) (algHomRight T X Y) = AlgebraHom.f φ :=
  equalizer.lift_ι _ _

end EnrichedMonad

end EnrichedAlgebraCategory

/-! ### Free–Forgetful Enriched Adjunction and Eilenberg–Moore Comparison `V`-Functor -/

section AdjunctionAndComparison

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
variable {C : Type u} [EnrichedCategory V C]

namespace EnrichedMonad

/-- The forgetful `V`-enriched functor `T.Algebra → C` sending `X` to `X.A` and acting on enriched
hom-objects via `equalizer.ι`. -/
noncomputable def forgetEnrichedFunctor (T : EnrichedMonad V C) :
    EnrichedFunctor V T.Algebra C where
  obj X := X.A
  map X Y := equalizer.ι (algHomLeft T X Y) (algHomRight T X Y)
  map_id _ := equalizer.lift_ι _ _
  map_comp _ _ _ := equalizer.lift_ι _ _

/-- Object action of `forgetEnrichedFunctor T`. -/
@[simp, grind =] lemma forgetEnrichedFunctor_obj (T : EnrichedMonad V C) (X : T.Algebra) :
    (forgetEnrichedFunctor T).obj X = X.A := rfl

/-- Hom-object action of `forgetEnrichedFunctor T`. -/
@[simp, grind =] lemma forgetEnrichedFunctor_map (T : EnrichedMonad V C) (X Y : T.Algebra) :
    (forgetEnrichedFunctor T).map X Y = equalizer.ι (algHomLeft T X Y) (algHomRight T X Y) := rfl

/-- The forgetful `V`-functor `forgetEnrichedFunctor T` is `V`-faithful. -/
theorem isFaithful_forgetEnrichedFunctor (T : EnrichedMonad V C) :
    (forgetEnrichedFunctor T).IsFaithful V :=
  fun _ _ ↦ equalizer.ι_mono

/-- The free `V`-enriched functor `C → T.Algebra` sending `X` to `T.freeAlgebra X`. -/
noncomputable def freeEnrichedFunctor (T : EnrichedMonad V C) :
    EnrichedFunctor V C T.Algebra where
  obj X := T.freeAlgebra X
  map X Y := equalizer.lift (T.map X Y) <| by
    dsimp [algHomLeft, algHomRight]
    have h := T.μ.naturality X Y
    dsimp [EnrichedFunctor.comp] at h
    rwa [Category.assoc] at h
  map_id X := equalizer.hom_ext <|
    (Category.assoc _ _ _).trans <|
      (congrArg (eId V X ≫ ·) (equalizer.lift_ι _ _)).trans <|
        (T.map_id X).trans (equalizer.lift_ι _ _).symm
  map_comp X Y Z := equalizer.hom_ext <|
    have hL : (eComp V X Y Z ≫ _) ≫ _ =
        (T.map X Y ⊗ₘ T.map Y Z) ≫ eComp V (T.obj X) (T.obj Y) (T.obj Z) :=
      (Category.assoc _ _ _).trans <|
        (congrArg (eComp V X Y Z ≫ ·) (equalizer.lift_ι _ _)).trans (T.map_comp X Y Z)
    have hR : ((_ ⊗ₘ _) ≫ _) ≫ _ =
        (T.map X Y ⊗ₘ T.map Y Z) ≫ eComp V (T.obj X) (T.obj Y) (T.obj Z) :=
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (equalizer.lift_ι _ _)).trans <|
          (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans <|
            congrArg (· ≫ eComp V (T.obj X) (T.obj Y) (T.obj Z))
              (congrArg₂ tensorHom (equalizer.lift_ι _ _) (equalizer.lift_ι _ _))
    hL.trans hR.symm

/-- Object action of `freeEnrichedFunctor T`. -/
@[simp, grind =] lemma freeEnrichedFunctor_obj (T : EnrichedMonad V C) (X : C) :
    (freeEnrichedFunctor T).obj X = T.freeAlgebra X := rfl

/-- Post-composing `(freeEnrichedFunctor T).map X Y` with `equalizer.ι` recovers `T.map X Y`. -/
@[reassoc (attr := simp), grind =]
lemma freeEnrichedFunctor_map_ι (T : EnrichedMonad V C) (X Y : C) :
    (freeEnrichedFunctor T).map X Y ≫
      equalizer.ι (algHomLeft T (T.freeAlgebra X) (T.freeAlgebra Y))
        (algHomRight T (T.freeAlgebra X) (T.freeAlgebra Y)) = T.map X Y :=
  equalizer.lift_ι _ _

/-- Composing `freeEnrichedFunctor T` with `forgetEnrichedFunctor T` recovers `T.toEnrichedFunctor`
strictly. -/
@[simp] theorem freeEnrichedFunctor_comp_forget (T : EnrichedMonad V C) :
    (freeEnrichedFunctor T).comp V (forgetEnrichedFunctor T) = T.toEnrichedFunctor :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦
    (Category.comp_id _).trans (freeEnrichedFunctor_map_ι T X Y)

/-- The canonical free–forgetful `V`-enriched adjunction
`freeEnrichedFunctor T ⊣_V forgetEnrichedFunctor T`. -/
noncomputable def freeForgetEnrichedAdjunction (T : EnrichedMonad V C) :
    EnrichedAdjunction V (freeEnrichedFunctor T) (forgetEnrichedFunctor T) where
  unit :=
    { app X := T.η.app X
      naturality X Y :=
        (T.η.naturality X Y).trans (congrArg (· ≫ _) (freeEnrichedFunctor_map_ι T X Y).symm) }
  counit :=
    { app Y := equalizer.lift Y.a ((algHom_condition_iff T (T.freeAlgebra Y.A) Y Y.a).mpr Y.assoc)
      naturality Y₁ Y₂ := equalizer.hom_ext <| by
        let c₁ := equalizer.lift Y₁.a
          ((algHom_condition_iff T (T.freeAlgebra Y₁.A) Y₁ Y₁.a).mpr Y₁.assoc)
        let c₂ := equalizer.lift Y₂.a
          ((algHom_condition_iff T (T.freeAlgebra Y₂.A) Y₂ Y₂.a).mpr Y₂.assoc)
        have hc₁ : c₁ ≫ (forgetEnrichedFunctor T).map (T.freeAlgebra Y₁.A) Y₁ = Y₁.a :=
          equalizer.lift_ι _ _
        have hc₂ : c₂ ≫ (forgetEnrichedFunctor T).map (T.freeAlgebra Y₂.A) Y₂ = Y₂.a :=
          equalizer.lift_ι _ _
        have hL : (((forgetEnrichedFunctor T).map Y₁ Y₂ ≫ (freeEnrichedFunctor T).map Y₁.A Y₂.A) ≫
            eWhiskerLeft V (T.freeAlgebra Y₁.A) c₂) ≫
            (forgetEnrichedFunctor T).map (T.freeAlgebra Y₁.A) Y₂ =
            equalizer.ι (algHomLeft T Y₁ Y₂) (algHomRight T Y₁ Y₂) ≫ algHomLeft T Y₁ Y₂ :=
          (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·)
              ((EnrichedFunctor.eWhiskerLeft_map V (forgetEnrichedFunctor T)
                (T.freeAlgebra Y₁.A) c₂).trans
                (congrArg (_ ≫ ·) (congrArg (eWhiskerLeft V (T.obj Y₁.A)) hc₂)))).trans <|
              (Category.assoc _ _ _).symm.trans <|
                (congrArg (· ≫ _)
                  ((Category.assoc _ _ _).trans
                    (congrArg (_ ≫ ·) (freeEnrichedFunctor_map_ι T Y₁.A Y₂.A)))).trans
                  (Category.assoc _ _ _)
        have hR : (𝟙 (Y₁ ⟶[V] Y₂) ≫ eWhiskerRight V c₁ Y₂) ≫
            (forgetEnrichedFunctor T).map (T.freeAlgebra Y₁.A) Y₂ =
            equalizer.ι (algHomLeft T Y₁ Y₂) (algHomRight T Y₁ Y₂) ≫ algHomRight T Y₁ Y₂ :=
          (congrArg (· ≫ _) (Category.id_comp _)).trans <|
            (EnrichedFunctor.eWhiskerRight_map V (forgetEnrichedFunctor T) c₁ Y₂).trans <|
              congrArg (_ ≫ ·) (congrArg (fun g ↦ eWhiskerRight V g Y₂.A) hc₁)
        exact hL.trans <|
          (equalizer.condition (algHomLeft T Y₁ Y₂) (algHomRight T Y₁ Y₂)).trans hR.symm }
  left_triangle X := equalizer.hom_ext <|
    (EnrichedFunctor.map_eHomComp V (forgetEnrichedFunctor T) _ _).trans <|
      (congrArg₂ (eHomComp V)
        ((Category.assoc _ _ _).trans
          (congrArg (T.η.app X ≫ ·) (freeEnrichedFunctor_map_ι T X (T.obj X))))
        (equalizer.lift_ι _ _)).trans <|
        (T.right_unit X).trans ((forgetEnrichedFunctor T).map_id (T.freeAlgebra X)).symm
  right_triangle Y :=
    (congrArg (eHomComp V (T.η.app Y.A)) (equalizer.lift_ι _ _)).trans Y.unit

/-- The `V`-enriched monad induced by `freeForgetEnrichedAdjunction T` is strictly equal to `T`. -/
@[simp] theorem freeForgetEnrichedAdjunction_toEnrichedMonad (T : EnrichedMonad V C) :
    (freeForgetEnrichedAdjunction T).toEnrichedMonad = T :=
  EnrichedMonad.ext (freeEnrichedFunctor_comp_forget T)
    (fun X ↦ Category.comp_id (T.η.app X))
    (fun _ ↦ (Category.comp_id _).trans (equalizer.lift_ι _ _))

end EnrichedMonad

variable {D : Type u₂} [EnrichedCategory V D]

/-- Kelly's Eilenberg–Moore comparison `V`-functor `D → adj.toEnrichedMonad.Algebra` associated to
any `V`-enriched adjunction `adj : EnrichedAdjunction V F G`. -/
noncomputable def EnrichedAdjunction.comparisonEnrichedFunctor
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) :
    EnrichedFunctor V D adj.toEnrichedMonad.Algebra where
  obj Y :=
    { A := G.obj Y
      a := adj.counit.app Y ≫ G.map (F.obj (G.obj Y)) Y
      unit := adj.right_triangle Y
      assoc := by
        let cY : 𝟙_ V ⟶ (F.obj (G.obj Y) ⟶[V] Y) := adj.counit.app Y
        let cFGY : 𝟙_ V ⟶ (F.obj (G.obj (F.obj (G.obj Y))) ⟶[V] F.obj (G.obj Y)) :=
          adj.counit.app (F.obj (G.obj Y))
        have hassoc : (cY ≫ G.map (F.obj (G.obj Y)) Y) ≫
            (F.map (G.obj (F.obj (G.obj Y))) (G.obj Y) ≫
              G.map (F.obj (G.obj (F.obj (G.obj Y)))) (F.obj (G.obj Y))) =
            (cY ≫ G.map (F.obj (G.obj Y)) Y ≫ F.map (G.obj (F.obj (G.obj Y))) (G.obj Y)) ≫
              G.map (F.obj (G.obj (F.obj (G.obj Y)))) (F.obj (G.obj Y)) := by
          simp only [Category.assoc]
        have hnat := adj.counit.toForgetNatTrans.naturality (adj.counit.homApp Y)
        rw [EnrichedVNatTrans.toForgetNatTrans_app, EnrichedVNatTrans.toForgetNatTrans_app,
          EnrichedVNatTrans.homApp_def] at hnat
        have heq0 := (homTo_comp_eq_eHomComp V _ _).symm.trans
          ((congrArg (ForgetEnrichment.homTo V) hnat).trans (homTo_comp_eq_eHomComp V _ _))
        have heq : eHomComp V (cY ≫ G.map (F.obj (G.obj Y)) Y ≫
            F.map (G.obj (F.obj (G.obj Y))) (G.obj Y)) cY = eHomComp V cFGY cY :=
          heq0.trans (congrArg (eHomComp V cFGY) (Category.comp_id cY))
        exact (congrArg (eHomComp V · (cY ≫ G.map (F.obj (G.obj Y)) Y)) hassoc).trans
          ((EnrichedFunctor.map_eHomComp V G _ cY).symm.trans
            ((congrArg (· ≫ G.map (F.obj (G.obj (F.obj (G.obj Y)))) Y) heq).trans
              (EnrichedFunctor.map_eHomComp V G cFGY cY))) }
  map Y₁ Y₂ := equalizer.lift (G.map Y₁ Y₂) <| by
    let cY₁ : 𝟙_ V ⟶ (F.obj (G.obj Y₁) ⟶[V] Y₁) := adj.counit.app Y₁
    let cY₂ : 𝟙_ V ⟶ (F.obj (G.obj Y₂) ⟶[V] Y₂) := adj.counit.app Y₂
    change G.map Y₁ Y₂ ≫
        (F.map (G.obj Y₁) (G.obj Y₂) ≫ G.map (F.obj (G.obj Y₁)) (F.obj (G.obj Y₂))) ≫
          eWhiskerLeft V (G.obj (F.obj (G.obj Y₁))) (cY₂ ≫ G.map (F.obj (G.obj Y₂)) Y₂) =
      G.map Y₁ Y₂ ≫ eWhiskerRight V (cY₁ ≫ G.map (F.obj (G.obj Y₁)) Y₁) (G.obj Y₂)
    have h : (G.map Y₁ Y₂ ≫ F.map (G.obj Y₁) (G.obj Y₂)) ≫
        eWhiskerLeft V (F.obj (G.obj Y₁)) cY₂ =
        𝟙 (Y₁ ⟶[V] Y₂) ≫ eWhiskerRight V cY₁ Y₂ := adj.counit.naturality Y₁ Y₂
    rw [Category.id_comp] at h
    rw [Category.assoc (F.map (G.obj Y₁) (G.obj Y₂)),
      ← EnrichedFunctor.eWhiskerLeft_map V G (F.obj (G.obj Y₁)) cY₂,
      ← EnrichedFunctor.eWhiskerRight_map V G cY₁ Y₂]
    simp only [← Category.assoc]
    exact congrArg (· ≫ G.map (F.obj (G.obj Y₁)) Y₂) h
  map_id Y := equalizer.hom_ext <|
    (Category.assoc _ _ _).trans <|
      (congrArg (eId V Y ≫ ·) (equalizer.lift_ι _ _)).trans <|
        (G.map_id Y).trans (equalizer.lift_ι _ _).symm
  map_comp Y₁ Y₂ Y₃ := equalizer.hom_ext <|
    have hL : (eComp V Y₁ Y₂ Y₃ ≫ _) ≫ _ =
        (G.map Y₁ Y₂ ⊗ₘ G.map Y₂ Y₃) ≫ eComp V (G.obj Y₁) (G.obj Y₂) (G.obj Y₃) :=
      (Category.assoc _ _ _).trans <|
        (congrArg (eComp V Y₁ Y₂ Y₃ ≫ ·) (equalizer.lift_ι _ _)).trans (G.map_comp Y₁ Y₂ Y₃)
    have hR : ((_ ⊗ₘ _) ≫ _) ≫ _ =
        (G.map Y₁ Y₂ ⊗ₘ G.map Y₂ Y₃) ≫ eComp V (G.obj Y₁) (G.obj Y₂) (G.obj Y₃) :=
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (equalizer.lift_ι _ _)).trans <|
          (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans <|
            congrArg (· ≫ eComp V (G.obj Y₁) (G.obj Y₂) (G.obj Y₃))
              (congrArg₂ tensorHom (equalizer.lift_ι _ _) (equalizer.lift_ι _ _))
    hL.trans hR.symm

/-- Composing `adj.comparisonEnrichedFunctor` with `forgetEnrichedFunctor` recovers `G` strictly. -/
@[simp] theorem EnrichedAdjunction.comparisonEnrichedFunctor_comp_forget
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) :
    adj.comparisonEnrichedFunctor.comp V
      (EnrichedMonad.forgetEnrichedFunctor adj.toEnrichedMonad) = G :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦
    (Category.comp_id _).trans (equalizer.lift_ι _ _)

/-- Pre-composing `adj.comparisonEnrichedFunctor` with `F` recovers `freeEnrichedFunctor`
strictly. -/
@[simp] theorem EnrichedAdjunction.comp_comparisonEnrichedFunctor
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) :
    F.comp V adj.comparisonEnrichedFunctor =
      EnrichedMonad.freeEnrichedFunctor adj.toEnrichedMonad :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun X₁ X₂ ↦
    equalizer.hom_ext <|
      (congrArg (· ≫ _) (Category.comp_id _)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (F.map X₁ X₂ ≫ ·) (equalizer.lift_ι _ _)).trans
            (equalizer.lift_ι _ _).symm

end AdjunctionAndComparison

/-! ### Creation of Enriched Conical Limits, Weighted Limits, and Cotensors -/

section WeightedAndConicalLimits

namespace Enriched

variable (V : Type v) [Category.{w} V] [MonoidalCategory V]
variable {B : Type u} [Category.{u₁} B] [EnrichedOrdinaryCategory V B]
variable {J : Type u₂} [Category.{v₁} J]

/-- A weighted cone `c : WeightedCone W D` in a `V`-enriched ordinary category `B` is a
*`V`-enriched `W`-weighted limit* if `(eCoyoneda V A).mapCone c` is a limit cone in `V` for every
`A : B`. -/
def IsWeightedLimit {W : J ⥤ Type w₁} {D : J ⥤ B} (c : WeightedCone W D) : Prop :=
  IsConicalLimit V c

/-- Definitional characterization of `IsWeightedLimit V c`. -/
@[grind =] lemma isWeightedLimit_iff {W : J ⥤ Type w₁} {D : J ⥤ B} (c : WeightedCone W D) :
    IsWeightedLimit V c ↔ ∀ A : B, Nonempty (IsLimit ((eCoyoneda V A).mapCone c)) := Iff.rfl

variable {V} in
/-- Every `V`-enriched weighted limit cone in `B` is an ordinary limit weighted cone in `B`. -/
noncomputable def IsWeightedLimit.isLimit {W : J ⥤ Type w₁} {D : J ⥤ B} {c : WeightedCone W D}
    (hc : IsWeightedLimit V c) : c.IsLimit :=
  IsConicalLimit.isLimit hc

end Enriched

namespace EnrichedMonad

section ConicalAndWeightedCreation

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
variable {C : Type u} [Category.{u₁} C] [EnrichedOrdinaryCategory V C]
variable {J : Type u₂} [Category.{v₁} J]

/-- Underlying ordinary forgetful functor `T.Algebra ⥤ C` on an enriched ordinary category `C`. -/
noncomputable def forgetAlgebraFunctor (T : EnrichedMonad V C) : T.Algebra ⥤ C :=
  (forgetEnrichedFunctor T).toOrdinaryFunctor

/-- Object action of `forgetAlgebraFunctor T`. -/
@[simp, grind =] lemma forgetAlgebraFunctor_obj (T : EnrichedMonad V C) (X : T.Algebra) :
    (forgetAlgebraFunctor T).obj X = X.A := rfl

/-- Applying `eHomEquiv V` to `(forgetAlgebraFunctor T).map φ` recovers `AlgebraHom.f φ`. -/
@[grind =] lemma eHomEquiv_forgetAlgebraFunctor_map (T : EnrichedMonad V C)
    {X Y : T.Algebra} (φ : X ⟶ Y) :
    eHomEquiv V ((forgetAlgebraFunctor T).map φ) = AlgebraHom.f φ :=
  ((eHomEquiv V).apply_symm_apply _).trans (Algebra.eHomEquiv_comp_ι φ)

private lemma eHomWhiskerLeft_comp_ι (T : EnrichedMonad V C) (X : T.Algebra) {Y Z : T.Algebra}
    (φ : Y ⟶ Z) :
    eHomWhiskerLeft V X φ ≫ equalizer.ι (algHomLeft T X Z) (algHomRight T X Z) =
      equalizer.ι (algHomLeft T X Y) (algHomRight T X Y) ≫
        eHomWhiskerLeft V X.A ((forgetAlgebraFunctor T).map φ) := by
  have h := EnrichedFunctor.eWhiskerLeft_map V (forgetEnrichedFunctor T) X (eHomEquiv V φ)
  dsimp only [forgetEnrichedFunctor_obj, forgetEnrichedFunctor_map] at h
  rw [Algebra.eHomEquiv_comp_ι] at h
  exact h.trans (congrArg (equalizer.ι _ _ ≫ ·)
    (congrArg (eWhiskerLeft V X.A) (eHomEquiv_forgetAlgebraFunctor_map T φ).symm))

private lemma eHomWhiskerRight_comp_ι (T : EnrichedMonad V C) {X₁ X₂ : T.Algebra}
    (φ : X₁ ⟶ X₂) (Z : T.Algebra) :
    eHomWhiskerRight V φ Z ≫ equalizer.ι (algHomLeft T X₁ Z) (algHomRight T X₁ Z) =
      equalizer.ι (algHomLeft T X₂ Z) (algHomRight T X₂ Z) ≫
        eHomWhiskerRight V ((forgetAlgebraFunctor T).map φ) Z.A := by
  have h := EnrichedFunctor.eWhiskerRight_map V (forgetEnrichedFunctor T) (eHomEquiv V φ) Z
  dsimp only [forgetEnrichedFunctor_obj, forgetEnrichedFunctor_map] at h
  rw [Algebra.eHomEquiv_comp_ι] at h
  exact h.trans (congrArg (equalizer.ι _ _ ≫ ·)
    (congrArg (fun g ↦ eWhiskerRight V g Z.A) (eHomEquiv_forgetAlgebraFunctor_map T φ).symm))

/-- `forgetAlgebraFunctor T` reflects `V`-enriched conical limits. -/
theorem isConicalLimit_of_mapCone (T : EnrichedMonad V C) {D : J ⥤ T.Algebra} (s : Cone D)
    (hc : Enriched.IsConicalLimit V ((forgetAlgebraFunctor T).mapCone s)) :
    Enriched.IsConicalLimit V s := by
  intro X
  let c := (forgetAlgebraFunctor T).mapCone s
  let t₁ := hc.isLimitMapCone X.A
  let t₂ := hc.isLimitMapCone (T.obj X.A)
  let ιAlg (Y : T.Algebra) : (X ⟶[V] Y) ⟶ (X.A ⟶[V] Y.A) :=
    equalizer.ι (algHomLeft T X Y) (algHomRight T X Y)
  have hιCond (Y : T.Algebra) : ιAlg Y ≫ algHomLeft T X Y = ιAlg Y ≫ algHomRight T X Y :=
    equalizer.condition (algHomLeft T X Y) (algHomRight T X Y)
  have hιNat {Y Z : T.Algebra} (φ : Y ⟶ Z) :
      eHomWhiskerLeft V X φ ≫ ιAlg Z =
        ιAlg Y ≫ eHomWhiskerLeft V X.A ((forgetAlgebraFunctor T).map φ) :=
    eHomWhiskerLeft_comp_ι T X φ
  let cπ (j : J) : s.pt.A ⟶ (D.obj j).A := c.π.app j
  let k₁ (k : Cone (D ⋙ eCoyoneda V X)) : Cone ((D ⋙ forgetAlgebraFunctor T) ⋙ eCoyoneda V X.A) :=
    { pt := k.pt
      π :=
        { app j := (k.π.app j : k.pt ⟶ (X ⟶[V] D.obj j)) ≫ ιAlg (D.obj j)
          naturality j j' u := by
            let kπ (i : J) : k.pt ⟶ (X ⟶[V] D.obj i) := k.π.app i
            have hkw : kπ j ≫ eHomWhiskerLeft V X (D.map u) = kπ j' := k.w u
            change 𝟙 k.pt ≫ kπ j' ≫ ιAlg (D.obj j') =
              (kπ j ≫ ιAlg (D.obj j)) ≫
                eHomWhiskerLeft V X.A ((forgetAlgebraFunctor T).map (D.map u))
            rw [Category.id_comp, ← hkw, Category.assoc, hιNat (D.map u), Category.assoc]
            rfl } }
  let lift₁ (k : Cone (D ⋙ eCoyoneda V X)) : k.pt ⟶ (X.A ⟶[V] s.pt.A) := t₁.lift (k₁ k)
  let liftAlg (k : Cone (D ⋙ eCoyoneda V X)) : k.pt ⟶ (X ⟶[V] s.pt) :=
    equalizer.lift (lift₁ k) <| t₂.hom_ext fun j ↦ by
      let kπ (i : J) : k.pt ⟶ (X ⟶[V] D.obj i) := k.π.app i
      change (lift₁ k ≫ algHomLeft T X s.pt) ≫ eHomWhiskerLeft V (T.obj X.A) (cπ j) =
        (lift₁ k ≫ algHomRight T X s.pt) ≫ eHomWhiskerLeft V (T.obj X.A) (cπ j)
      have hfac : lift₁ k ≫ eHomWhiskerLeft V X.A (cπ j) = kπ j ≫ ιAlg (D.obj j) :=
        t₁.fac (k₁ k) j
      have hR : (lift₁ k ≫ algHomRight T X s.pt) ≫ eHomWhiskerLeft V (T.obj X.A) (cπ j) =
          kπ j ≫ ιAlg (D.obj j) ≫ algHomRight T X (D.obj j) := by
        dsimp [algHomRight]
        rw [Category.assoc]
        have hex : eWhiskerRight V X.a s.pt.A ≫ eHomWhiskerLeft V (T.obj X.A) (cπ j) =
            eHomWhiskerLeft V X.A (cπ j) ≫ eWhiskerRight V X.a (D.obj j).A :=
          (eWhisker_exchange V X.a (eHomEquiv V (cπ j))).symm
        rw [hex, ← Category.assoc (lift₁ k), hfac, Category.assoc]
      have hL : (lift₁ k ≫ algHomLeft T X s.pt) ≫ eHomWhiskerLeft V (T.obj X.A) (cπ j) =
          kπ j ≫ ιAlg (D.obj j) ≫ algHomLeft T X (D.obj j) := by
        let sπ : s.pt ⟶ D.obj j := s.π.app j
        have hπ : eHomComp V s.pt.a (eHomEquiv V (cπ j)) =
            eHomComp V (eHomEquiv V (cπ j) ≫ T.map s.pt.A (D.obj j).A) (D.obj j).a := by
          have hcπ : eHomEquiv V (cπ j) = AlgebraHom.f sπ :=
            eHomEquiv_forgetAlgebraFunctor_map T sπ
          rw [hcπ]
          exact (AlgebraHom.h sπ).symm
        have hw : eWhiskerLeft V (T.obj X.A) s.pt.a ≫ eHomWhiskerLeft V (T.obj X.A) (cπ j) =
            eWhiskerLeft V (T.obj X.A) (eHomEquiv V (cπ j) ≫ T.map s.pt.A (D.obj j).A) ≫
              eWhiskerLeft V (T.obj X.A) (D.obj j).a := by
          change eWhiskerLeft V (T.obj X.A) s.pt.a ≫
              eWhiskerLeft V (T.obj X.A) (eHomEquiv V (cπ j)) = _
          rw [← eWhiskerLeft_eHomComp, hπ, eWhiskerLeft_eHomComp]
        have hT : T.map X.A s.pt.A ≫
            eWhiskerLeft V (T.obj X.A) (eHomEquiv V (cπ j) ≫ T.map s.pt.A (D.obj j).A) =
            eHomWhiskerLeft V X.A (cπ j) ≫ T.map X.A (D.obj j).A :=
          (EnrichedFunctor.eWhiskerLeft_map V T.toEnrichedFunctor X.A
            (eHomEquiv V (cπ j))).symm
        dsimp [algHomLeft]
        simp only [Category.assoc]
        rw [hw, ← Category.assoc (T.map X.A s.pt.A), hT,
          Category.assoc (eHomWhiskerLeft V X.A (cπ j)), ← Category.assoc (lift₁ k), hfac,
          Category.assoc]
      rw [hL, hR, hιCond (D.obj j)]
  refine ⟨{
    lift := liftAlg
    fac := fun k j ↦ equalizer.hom_ext <| by
      let sπ : s.pt ⟶ D.obj j := s.π.app j
      have hml : liftAlg k ≫ ιAlg s.pt = lift₁ k := equalizer.lift_ι _ _
      exact (Category.assoc _ _ _).trans <|
        (congrArg (liftAlg k ≫ ·) (hιNat sπ)).trans <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) hml).trans (t₁.fac (k₁ k) j)
    uniq := fun k m hm ↦ equalizer.hom_ext <| by
      have hml : liftAlg k ≫ ιAlg s.pt = lift₁ k := equalizer.lift_ι _ _
      let m' : k.pt ⟶ (X ⟶[V] s.pt) := m
      refine (t₁.uniq (k₁ k) (m' ≫ ιAlg s.pt) fun j ↦ ?_).trans hml.symm
      let sπ : s.pt ⟶ D.obj j := s.π.app j
      have hm' : m' ≫ eHomWhiskerLeft V X sπ = k.π.app j := hm j
      exact (Category.assoc _ _ _).trans <|
        (congrArg (m' ≫ ·) (hιNat sπ).symm).trans <|
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ιAlg (D.obj j)) hm') }⟩

/-- `forgetAlgebraFunctor T` preserves `V`-enriched conical limits. -/
theorem isConicalLimit_mapCone (T : EnrichedMonad V C) {D : J ⥤ T.Algebra} (s : Cone D)
    (hs : Enriched.IsConicalLimit V s) :
    Enriched.IsConicalLimit V ((forgetAlgebraFunctor T).mapCone s) := by
  intro A
  let adj := freeForgetEnrichedAdjunction T
  have hnat : ∀ {Y₁ Y₂ : T.Algebra} (φ : Y₁ ⟶ Y₂),
      eHomWhiskerLeft V (T.freeAlgebra A) φ ≫ (adj.homIso A Y₂).hom =
        (adj.homIso A Y₁).hom ≫ eHomWhiskerLeft V A ((forgetAlgebraFunctor T).map φ) := fun φ ↦
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ eWhiskerRight V (T.η.app A) _)
        (eHomWhiskerLeft_comp_ι T (T.freeAlgebra A) φ)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (equalizer.ι _ _ ≫ ·)
            (eWhisker_exchange V (T.η.app A)
              (eHomEquiv V ((forgetAlgebraFunctor T).map φ)))).trans
            (Category.assoc _ _ _).symm
  let eDiag : D ⋙ eCoyoneda V (T.freeAlgebra A) ≅
      (D ⋙ forgetAlgebraFunctor T) ⋙ eCoyoneda V A :=
    NatIso.ofComponents (fun j ↦ adj.homIso A (D.obj j)) (fun u ↦ hnat (D.map u))
  refine ⟨(IsLimit.equivOfNatIsoOfIso eDiag ((eCoyoneda V (T.freeAlgebra A)).mapCone s)
    ((eCoyoneda V A).mapCone ((forgetAlgebraFunctor T).mapCone s))
    (Cone.ext (adj.homIso A s.pt) fun j ↦ by
      let sπ : s.pt ⟶ D.obj j := s.π.app j
      exact hnat sπ))
    (hs.isLimitMapCone (T.freeAlgebra A))⟩

/-- A cone `s` in `T.Algebra` is a `V`-enriched conical limit if and only if its image under
`forgetAlgebraFunctor T` is a `V`-enriched conical limit in `C`. -/
theorem isConicalLimit_mapCone_iff (T : EnrichedMonad V C) {D : J ⥤ T.Algebra} (s : Cone D) :
    Enriched.IsConicalLimit V ((forgetAlgebraFunctor T).mapCone s) ↔
      Enriched.IsConicalLimit V s :=
  ⟨isConicalLimit_of_mapCone T s, isConicalLimit_mapCone T s⟩

/-- Lift a `V`-enriched conical limit cone `c : Cone (D ⋙ forgetAlgebraFunctor T)` in `C` to a cone
over `D` in `T.Algebra`. -/
noncomputable def liftConicalCone (T : EnrichedMonad V C) (D : J ⥤ T.Algebra)
    (c : Cone (D ⋙ forgetAlgebraFunctor T)) (hc : Enriched.IsConicalLimit V c) : Cone D :=
  let t : IsLimit c := hc.isLimit
  let M : Monad C := T.toOrdinaryMonad
  let cAlg : Cone (D ⋙ forgetAlgebraFunctor T) :=
    { pt := M.obj c.pt
      π :=
        { app j := M.map (c.π.app j : c.pt ⟶ (D.obj j).A) ≫
            ((eHomEquiv V).symm (D.obj j).a : M.obj (D.obj j).A ⟶ (D.obj j).A)
          naturality j j' u := by
            let πj : c.pt ⟶ (D.obj j).A := c.π.app j
            let πj' : c.pt ⟶ (D.obj j').A := c.π.app j'
            let du : (D.obj j).A ⟶ (D.obj j').A := (forgetAlgebraFunctor T).map (D.map u)
            have hcw : πj' = πj ≫ du := (c.w u).symm
            dsimp
            change 𝟙 (M.obj c.pt) ≫ M.map πj' ≫ (eHomEquiv V).symm (D.obj j').a =
              (M.map πj ≫ (eHomEquiv V).symm (D.obj j).a) ≫ du
            rw [Category.id_comp, hcw, Functor.map_comp_assoc]
            have hdu : eHomEquiv V du = AlgebraHom.f (D.map u) :=
              eHomEquiv_forgetAlgebraFunctor_map T (D.map u)
            have hh : eHomComp V (eHomEquiv V du ≫ T.map (D.obj j).A (D.obj j').A) (D.obj j').a =
                eHomComp V (D.obj j).a (eHomEquiv V du) := by
              rw [hdu]
              exact AlgebraHom.h (D.map u)
            change (eHomEquiv V).symm (eHomEquiv V πj ≫ T.map c.pt (D.obj j).A) ≫
                (eHomEquiv V).symm (eHomEquiv V du ≫ T.map (D.obj j).A (D.obj j').A) ≫
                (eHomEquiv V).symm (D.obj j').a =
              ((eHomEquiv V).symm (eHomEquiv V πj ≫ T.map c.pt (D.obj j).A) ≫
                (eHomEquiv V).symm (D.obj j).a) ≫ du
            apply (eHomEquiv V).injective
            rw [eHomEquiv_comp, eHomEquiv_comp, eHomEquiv_comp, eHomEquiv_comp]
            simp only [Equiv.apply_symm_apply, ← eHomComp_def]
            rw [hh, eHomComp_assoc] } }
  let fPt : M.obj c.pt ⟶ c.pt := t.lift cAlg
  { pt :=
      { A := c.pt
        a := eHomEquiv V (fPt : T.obj c.pt ⟶ c.pt)
        unit := by
          have hu : M.η.app c.pt ≫ fPt = 𝟙 c.pt := t.hom_ext fun j ↦ by
            let πj : c.pt ⟶ (D.obj j).A := c.π.app j
            have hfac : fPt ≫ πj = M.map πj ≫ (eHomEquiv V).symm (D.obj j).a := t.fac cAlg j
            change (M.η.app c.pt ≫ fPt) ≫ πj = 𝟙 c.pt ≫ πj
            rw [Category.assoc, hfac, Category.id_comp, ← M.η.naturality_assoc]
            have hj : M.η.app (D.obj j).A ≫
                ((eHomEquiv V).symm (D.obj j).a : M.obj (D.obj j).A ⟶ (D.obj j).A) =
                𝟙 (D.obj j).A := by
              let ηj : 𝟙_ V ⟶ ((D.obj j).A ⟶[V] T.obj (D.obj j).A) := T.η.app (D.obj j).A
              change (eHomEquiv V).symm ηj ≫ (eHomEquiv V).symm (D.obj j).a = 𝟙 (D.obj j).A
              apply (eHomEquiv V).injective
              rw [eHomEquiv_comp, eHomEquiv_id, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              exact (D.obj j).unit
            rw [Functor.id_map, hj]
            exact Category.comp_id πj
          let ηPt : 𝟙_ V ⟶ (c.pt ⟶[V] T.obj c.pt) := T.η.app c.pt
          let fPt' : T.obj c.pt ⟶ c.pt := fPt
          have hu' : (eHomEquiv V).symm ηPt ≫ fPt' = 𝟙 c.pt := hu
          have h := congrArg (eHomEquiv V) hu'
          rw [eHomEquiv_comp, eHomEquiv_id, Equiv.apply_symm_apply] at h
          exact h
        assoc := by
          have ha : M.map fPt ≫ fPt = M.μ.app c.pt ≫ fPt := t.hom_ext fun j ↦ by
            let πj : c.pt ⟶ (D.obj j).A := c.π.app j
            have hfac : fPt ≫ πj = M.map πj ≫ (eHomEquiv V).symm (D.obj j).a := t.fac cAlg j
            change (M.map fPt ≫ fPt) ≫ πj = (M.μ.app c.pt ≫ fPt) ≫ πj
            rw [Category.assoc, hfac, Category.assoc, hfac, ← M.toFunctor.map_comp_assoc, hfac,
              M.toFunctor.map_comp_assoc, ← M.μ.naturality_assoc]
            have hj : M.map ((eHomEquiv V).symm (D.obj j).a : M.obj (D.obj j).A ⟶ (D.obj j).A) ≫
                ((eHomEquiv V).symm (D.obj j).a : M.obj (D.obj j).A ⟶ (D.obj j).A) =
                M.μ.app (D.obj j).A ≫
                  ((eHomEquiv V).symm (D.obj j).a : M.obj (D.obj j).A ⟶ (D.obj j).A) := by
              let μj : 𝟙_ V ⟶ (T.obj (T.obj (D.obj j).A) ⟶[V] T.obj (D.obj j).A) :=
                T.μ.app (D.obj j).A
              change (eHomEquiv V).symm (eHomEquiv V ((eHomEquiv V).symm (D.obj j).a) ≫
                  T.map (T.obj (D.obj j).A) (D.obj j).A) ≫ (eHomEquiv V).symm (D.obj j).a =
                (eHomEquiv V).symm μj ≫ (eHomEquiv V).symm (D.obj j).a
              apply (eHomEquiv V).injective
              rw [eHomEquiv_comp, eHomEquiv_comp]
              simp only [Equiv.apply_symm_apply]; exact (D.obj j).assoc
            rw [hj]; rfl
          let μPt : 𝟙_ V ⟶ (T.obj (T.obj c.pt) ⟶[V] T.obj c.pt) := T.μ.app c.pt
          let fPt' : T.obj c.pt ⟶ c.pt := fPt
          have ha' : (eHomEquiv V).symm (eHomEquiv V fPt' ≫ T.map (T.obj c.pt) c.pt) ≫ fPt' =
              (eHomEquiv V).symm μPt ≫ fPt' := ha
          have h := congrArg (eHomEquiv V) ha'
          rw [eHomEquiv_comp, eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
          exact h }
    π :=
      { app j :=
          { f := eHomEquiv V (c.π.app j : c.pt ⟶ (D.obj j).A)
            h := by
              let πj : c.pt ⟶ (D.obj j).A := c.π.app j
              let fPt' : T.obj c.pt ⟶ c.pt := fPt
              have hfac : (eHomEquiv V).symm (eHomEquiv V πj ≫ T.map c.pt (D.obj j).A) ≫
                  (eHomEquiv V).symm (D.obj j).a = fPt' ≫ πj := (t.fac cAlg j).symm
              have h := congrArg (eHomEquiv V) hfac
              rw [eHomEquiv_comp, eHomEquiv_comp, Equiv.apply_symm_apply,
                Equiv.apply_symm_apply] at h
              exact h }
        naturality j j' u := by
          dsimp
          refine AlgebraHom.ext ?_
          dsimp
          let πj : c.pt ⟶ (D.obj j).A := c.π.app j
          let πj' : c.pt ⟶ (D.obj j').A := c.π.app j'
          let du : (D.obj j).A ⟶ (D.obj j').A := (forgetAlgebraFunctor T).map (D.map u)
          have hw : πj ≫ du = πj' := c.w u
          have hdu : eHomEquiv V du = AlgebraHom.f (D.map u) :=
            eHomEquiv_forgetAlgebraFunctor_map T (D.map u)
          have h := congrArg (eHomEquiv V) hw.symm
          rw [eHomEquiv_comp, ← eHomComp_def, hdu] at h
          change eHomComp V (eId V c.pt) (eHomEquiv V πj') =
            eHomComp V (eHomEquiv V πj) (AlgebraHom.f (D.map u))
          rw [eHomComp_eId_left]; exact h } }

/-- Mapping `liftConicalCone T D c hc` along `forgetAlgebraFunctor T` recovers `c`, and
`liftConicalCone T D c hc` is a `V`-enriched conical limit cone in `T.Algebra`. -/
theorem isConicalLimit_liftConicalCone (T : EnrichedMonad V C) (D : J ⥤ T.Algebra)
    (c : Cone (D ⋙ forgetAlgebraFunctor T)) (hc : Enriched.IsConicalLimit V c) :
    Enriched.IsConicalLimit V (liftConicalCone T D c hc) := by
  apply isConicalLimit_of_mapCone T
  intro A
  let cπ (j : J) : c.pt ⟶ (D.obj j).A := c.π.app j
  let lπ (j : J) : (liftConicalCone T D c hc).pt ⟶ D.obj j := (liftConicalCone T D c hc).π.app j
  have hπ : ∀ j : J, (forgetAlgebraFunctor T).map (lπ j) = cπ j := fun j ↦ by
    apply (eHomEquiv V).injective
    rw [eHomEquiv_forgetAlgebraFunctor_map]
    rfl
  let eCone : (eCoyoneda V A).mapCone c ≅
      (eCoyoneda V A).mapCone ((forgetAlgebraFunctor T).mapCone (liftConicalCone T D c hc)) :=
    Cone.ext (Iso.refl (A ⟶[V] c.pt)) fun j ↦ by
      change eHomWhiskerLeft V A (cπ j) =
        𝟙 (A ⟶[V] c.pt) ≫ eHomWhiskerLeft V A ((forgetAlgebraFunctor T).map (lπ j))
      rw [Category.id_comp, hπ j]
      rfl
  exact ⟨IsLimit.ofIsoLimit (hc.isLimitMapCone A) eCone⟩

/-- If `C` admits `V`-conical limits of shape `J`, then `T.Algebra` admits `V`-conical limits of
shape `J`. -/
instance instHasConicalLimitsOfShapeAlgebra (T : EnrichedMonad V C)
    [Enriched.HasConicalLimitsOfShape J V C] :
    Enriched.HasConicalLimitsOfShape J V T.Algebra where
  hasConicalLimit D :=
    (Enriched.hasConicalLimit_iff_exists_isConicalLimit V D).mpr <| by
      obtain ⟨c, hc⟩ :=
        (Enriched.hasConicalLimit_iff_exists_isConicalLimit V (D ⋙ forgetAlgebraFunctor T)).mp
          inferInstance
      exact ⟨liftConicalCone T D c hc, isConicalLimit_liftConicalCone T D c hc⟩

/-- `forgetAlgebraFunctor T` preserves and reflects `V`-enriched weighted limits. -/
theorem isWeightedLimit_mapCone_iff (T : EnrichedMonad V C) {W : J ⥤ Type w₁}
    {D : J ⥤ T.Algebra} (s : WeightedCone W D) :
    Enriched.IsWeightedLimit V (W := W) (D := D ⋙ forgetAlgebraFunctor T)
      ((forgetAlgebraFunctor T).mapCone s) ↔
      Enriched.IsWeightedLimit V s :=
  isConicalLimit_mapCone_iff T (D := Functor.Elements.π W ⋙ D) s

/-- Lift a `V`-enriched weighted limit cone in `C` to `T.Algebra`. -/
noncomputable def liftWeightedCone (T : EnrichedMonad V C) {W : J ⥤ Type w₁}
    (D : J ⥤ T.Algebra) (c : WeightedCone W (D ⋙ forgetAlgebraFunctor T))
    (hc : Enriched.IsWeightedLimit V c) : WeightedCone W D :=
  liftConicalCone T (Functor.Elements.π W ⋙ D) c hc

/-- The lifted weighted cone `liftWeightedCone T D c hc` is a `V`-enriched weighted limit in
`T.Algebra`. -/
theorem isWeightedLimit_liftWeightedCone (T : EnrichedMonad V C) {W : J ⥤ Type w₁}
    (D : J ⥤ T.Algebra) (c : WeightedCone W (D ⋙ forgetAlgebraFunctor T))
    (hc : Enriched.IsWeightedLimit V c) :
    Enriched.IsWeightedLimit V (liftWeightedCone T D c hc) :=
  isConicalLimit_liftConicalCone T (Functor.Elements.π W ⋙ D) c hc

end ConicalAndWeightedCreation

section CotensorCreation

open scoped MonoidalClosed

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V] [HasEqualizers V]
variable {C : Type u} [Category.{u₁} C] [EnrichedOrdinaryCategory V C]

/-- `forgetAlgebraFunctor T` preserves enriched cotensors `W ⋔ Y`. -/
noncomputable def mapCotensor (T : EnrichedMonad V C) {W : V} {Y : T.Algebra}
    (P : Enriched.EnrichedCotensor V W Y) : Enriched.EnrichedCotensor V W Y.A where
  pt := P.pt.A
  homIso A := ((freeForgetEnrichedAdjunction T).homIso A P.pt).symm ≪≫
    P.homIso (T.freeAlgebra A) ≪≫
    (ihom W).mapIso ((freeForgetEnrichedAdjunction T).homIso A Y)

/-- `forgetAlgebraFunctor T` preserves naturality of enriched cotensors. -/
theorem isNaturalEnrichedCotensor_mapCotensor (T : EnrichedMonad V C) {W : V} {Y : T.Algebra}
    {P : Enriched.EnrichedCotensor V W Y} (hP : Enriched.IsNaturalEnrichedCotensor V P) :
    Enriched.IsNaturalEnrichedCotensor V (mapCotensor T P) := by
  intro A₁ A₂ f
  let eAdj (A : C) (Z : T.Algebra) : (T.freeAlgebra A ⟶[V] Z) ≅ (A ⟶[V] Z.A) :=
    (freeForgetEnrichedAdjunction T).homIso A Z
  let Tf : T.freeAlgebra A₁ ⟶ T.freeAlgebra A₂ :=
    (freeEnrichedFunctor T).toOrdinaryFunctor.map f
  have hTf : eHomEquiv V Tf ≫
      equalizer.ι (algHomLeft T (T.freeAlgebra A₁) (T.freeAlgebra A₂))
        (algHomRight T (T.freeAlgebra A₁) (T.freeAlgebra A₂)) =
      eHomEquiv V f ≫ T.map A₁ A₂ :=
    (congrArg (· ≫ _)
      ((eHomEquiv V).apply_symm_apply
        (eHomEquiv V f ≫ (freeEnrichedFunctor T).map A₁ A₂))).trans <|
      (Category.assoc _ _ _).trans
        (congrArg (eHomEquiv V f ≫ ·) (freeEnrichedFunctor_map_ι T A₁ A₂))
  have hη : eHomComp V (T.η.app A₁) (eHomEquiv V f ≫ T.map A₁ A₂) =
      eHomComp V (eHomEquiv V f) (T.η.app A₂) := by
    have hsq := congrArg (eHomEquiv V f ≫ ·) (T.η.naturality A₁ A₂)
    dsimp [EnrichedFunctor.id] at hsq
    rw [Category.id_comp, eWhiskerLeft_comp_from_unit, ← Category.assoc,
      eWhiskerRight_comp_from_unit] at hsq
    exact hsq.symm
  have hnatHom : ∀ Z : T.Algebra,
      eHomWhiskerRight V Tf Z ≫ (eAdj A₁ Z).hom =
        (eAdj A₂ Z).hom ≫ eHomWhiskerRight V f Z.A := fun Z ↦ by
    have hR : eHomWhiskerRight V Tf Z ≫ equalizer.ι (algHomLeft T (T.freeAlgebra A₁) Z)
        (algHomRight T (T.freeAlgebra A₁) Z) =
        equalizer.ι (algHomLeft T (T.freeAlgebra A₂) Z) (algHomRight T (T.freeAlgebra A₂) Z) ≫
          eWhiskerRight V (eHomEquiv V f ≫ T.map A₁ A₂) Z.A :=
      (EnrichedFunctor.eWhiskerRight_map V (forgetEnrichedFunctor T) (eHomEquiv V Tf) Z).trans
        (congrArg (_ ≫ ·) (congrArg (fun g ↦ eWhiskerRight V g Z.A) hTf))
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ eWhiskerRight V (T.η.app A₁) Z.A) hR).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (equalizer.ι _ _ ≫ ·)
            ((eWhiskerRight_eHomComp V _ _ Z.A).symm.trans
              ((congrArg (fun g ↦ eWhiskerRight V g Z.A) hη).trans
                (eWhiskerRight_eHomComp V _ _ Z.A)))).trans
            (Category.assoc _ _ _).symm
  have hnatInv : ∀ Z : T.Algebra,
      eHomWhiskerRight V f Z.A ≫ (eAdj A₁ Z).inv =
        (eAdj A₂ Z).inv ≫ eHomWhiskerRight V Tf Z := fun Z ↦ by
    rw [← cancel_mono (eAdj A₁ Z).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hnatHom Z, Iso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (hnatInv P.pt)).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg ((eAdj A₂ P.pt).inv ≫ ·)
          ((Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) (hP Tf)).trans <|
              (Category.assoc _ _ _).trans <|
                (congrArg (_ ≫ ·)
                  (((ihom W).map_comp _ _).symm.trans <|
                    (congrArg (ihom W).map (hnatHom Y)).trans
                      ((ihom W).map_comp _ _))).trans
                  (Category.assoc _ _ _).symm)).trans
          (Category.assoc _ _ _).symm

/-- Any `T`-algebra `PAlg` whose underlying object carries an enriched cotensor `PY` of `Y.A` by
`W` intertwining `algHomLeft` and `algHomRight` lifts `PY` to an enriched cotensor in
`T.Algebra`. -/
noncomputable def cotensorOfIntertwining (T : EnrichedMonad V C) {W : V} {Y : T.Algebra}
    (PAlg : T.Algebra) (PY : Enriched.EnrichedCotensor V W Y.A) (hpt : PAlg.A = PY.pt)
    (hLeft : ∀ X : T.Algebra,
      algHomLeft T X PAlg ≫ eqToHom (by rw [hpt]) ≫ (PY.homIso (T.obj X.A)).hom =
        eqToHom (by rw [hpt]) ≫ (PY.homIso X.A).hom ≫ (ihom W).map (algHomLeft T X Y))
    (hRight : ∀ X : T.Algebra,
      algHomRight T X PAlg ≫ eqToHom (by rw [hpt]) ≫ (PY.homIso (T.obj X.A)).hom =
        eqToHom (by rw [hpt]) ≫ (PY.homIso X.A).hom ≫ (ihom W).map (algHomRight T X Y)) :
    Enriched.EnrichedCotensor V W Y where
  pt := PAlg
  homIso X :=
    let hc' := isLimitOfHasEqualizerOfPreservesLimit (ihom W)
      (algHomLeft T X Y) (algHomRight T X Y)
    let ι' : (ihom W).obj (X ⟶[V] Y) ⟶ (ihom W).obj (X.A ⟶[V] Y.A) :=
      (ihom W).map (equalizer.ι (algHomLeft T X Y) (algHomRight T X Y))
    let e₀ : (X.A ⟶[V] PAlg.A) ≅ (ihom W).obj (X.A ⟶[V] Y.A) :=
      eqToIso (by rw [hpt]) ≪≫ PY.homIso X.A
    let e₁ : (T.obj X.A ⟶[V] PAlg.A) ≅ (ihom W).obj (T.obj X.A ⟶[V] Y.A) :=
      eqToIso (by rw [hpt]) ≪≫ PY.homIso (T.obj X.A)
    have comm₁ : e₀.hom ≫ (ihom W).map (algHomLeft T X Y) = algHomLeft T X PAlg ≫ e₁.hom := by
      dsimp [e₀, e₁]; simpa [Category.assoc] using (hLeft X).symm
    have comm₂ : e₀.hom ≫ (ihom W).map (algHomRight T X Y) = algHomRight T X PAlg ≫ e₁.hom := by
      dsimp [e₀, e₁]; simpa [Category.assoc] using (hRight X).symm
    { hom := Fork.IsLimit.lift hc'
        (equalizer.ι (algHomLeft T X PAlg) (algHomRight T X PAlg) ≫ e₀.hom)
        (by simp only [Category.assoc, comm₁, comm₂]; rw [equalizer.condition_assoc])
      inv := equalizer.lift (ι' ≫ e₀.inv) (by
        rw [← cancel_mono e₁.hom]
        simp only [Category.assoc, ← comm₁, ← comm₂, Iso.inv_hom_id_assoc]
        dsimp [ι']
        rw [← Functor.map_comp, equalizer.condition, Functor.map_comp])
      hom_inv_id := equalizer.hom_ext <| by
        simp only [Category.assoc, equalizer.lift_ι, Category.id_comp]
        rw [← cancel_mono e₀.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
        exact Fork.IsLimit.lift_ι' hc' _ _
      inv_hom_id := Fork.IsLimit.hom_ext hc' <| by
        rw [Category.assoc, Fork.IsLimit.lift_ι']
        change equalizer.lift (ι' ≫ e₀.inv) _ ≫
            equalizer.ι (algHomLeft T X PAlg) (algHomRight T X PAlg) ≫ e₀.hom =
          𝟙 _ ≫ ι'
        rw [← Category.assoc, equalizer.lift_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.id_comp] }

/-- When `V` is well-pointed, any natural enriched cotensor `PY` of `Y.A` by `W` in `C` lifts
canonically to an enriched cotensor of `Y` by `W` in `T.Algebra`. -/
noncomputable def liftCotensor (T : EnrichedMonad V C) (hV : IsWellPointed V) {W : V}
    {Y : T.Algebra} (PY : Enriched.EnrichedCotensor V W Y.A)
    (hPY : Enriched.IsNaturalEnrichedCotensor V PY) : Enriched.EnrichedCotensor V W Y :=
  let u₀ : 𝟙_ V ⟶ (ihom W).obj (PY.pt ⟶[V] Y.A) := eId V PY.pt ≫ (PY.homIso PY.pt).hom
  let aCot : 𝟙_ V ⟶ (T.obj PY.pt ⟶[V] PY.pt) :=
    u₀ ≫ (ihom W).map (T.map PY.pt Y.A ≫ eWhiskerLeft V (T.obj PY.pt) Y.a) ≫
      (PY.homIso (T.obj PY.pt)).inv
  let fCot : T.obj PY.pt ⟶ PY.pt := (eHomEquiv V).symm aCot
  have haCot : aCot ≫ (PY.homIso (T.obj PY.pt)).hom =
      u₀ ≫ (ihom W).map (T.map PY.pt Y.A ≫ eWhiskerLeft V (T.obj PY.pt) Y.a) := by
    dsimp only [aCot]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hu₀ : ∀ {A : C} (g : A ⟶ PY.pt),
      eHomEquiv V g ≫ (PY.homIso A).hom = u₀ ≫ (ihom W).map (eHomWhiskerRight V g Y.A) := by
    intro A g
    have h := congrArg (eId V PY.pt ≫ ·) (hPY g)
    have hid : eId V PY.pt ≫ eHomWhiskerRight V g PY.pt = eHomEquiv V g := by
      rw [← eHomEquiv_id, eHomEquiv_comp_eHomWhiskerRight, Category.comp_id]
    rwa [← Category.assoc, hid, ← Category.assoc] at h
  have hIntertwine : ∀ A : C,
      T.map A PY.pt ≫ eWhiskerLeft V (T.obj A) aCot ≫ (PY.homIso (T.obj A)).hom =
        (PY.homIso A).hom ≫ (ihom W).map (T.map A Y.A ≫ eWhiskerLeft V (T.obj A) Y.a) := by
    intro A
    refine hV.hom_ext fun x ↦ ?_
    let g : A ⟶ PY.pt := (eHomEquiv V).symm x
    let Tg : T.obj A ⟶ T.obj PY.pt := (eHomEquiv V).symm (eHomEquiv V g ≫ T.map A PY.pt)
    have hx : x = eHomEquiv V g := ((eHomEquiv V).apply_symm_apply x).symm
    have hmap : eHomEquiv V g ≫ T.map A PY.pt = eHomEquiv V Tg :=
      ((eHomEquiv V).apply_symm_apply _).symm
    have hL : eHomEquiv V Tg ≫ eWhiskerLeft V (T.obj A) aCot = eHomEquiv V (Tg ≫ fCot) := by
      rw [← eHomEquiv_comp_eHomWhiskerLeft]
      congr 1
      change eWhiskerLeft V (T.obj A) aCot = eWhiskerLeft V (T.obj A) (eHomEquiv V fCot)
      dsimp [fCot]; rw [Equiv.apply_symm_apply]
    rw [hx, ← Category.assoc, hmap, ← Category.assoc, hL, hu₀]
    have hR : eHomWhiskerRight V (Tg ≫ fCot) Y.A =
        eHomWhiskerRight V fCot Y.A ≫ eHomWhiskerRight V Tg Y.A :=
      eHomWhiskerRight_comp V Tg fCot Y.A
    rw [hR, Functor.map_comp, ← Category.assoc u₀, ← hu₀ fCot]
    have hfCot : eHomEquiv V fCot = aCot := (eHomEquiv V).apply_symm_apply aCot
    rw [hfCot, haCot, Category.assoc, ← Functor.map_comp]
    have hex : (T.map PY.pt Y.A ≫ eWhiskerLeft V (T.obj PY.pt) Y.a) ≫
        eHomWhiskerRight V Tg Y.A =
        eHomWhiskerRight V g Y.A ≫ T.map A Y.A ≫ eWhiskerLeft V (T.obj A) Y.a := by
      have hwTg : eHomWhiskerRight V Tg Y.A = eWhiskerRight V (eHomEquiv V Tg) Y.A := rfl
      have hwg : eHomWhiskerRight V g Y.A = eWhiskerRight V (eHomEquiv V g) Y.A := rfl
      rw [hwTg, hwg, Category.assoc, eWhisker_exchange V (eHomEquiv V Tg) Y.a,
        ← Category.assoc (T.map PY.pt Y.A), ← hmap,
        ← EnrichedFunctor.eWhiskerRight_map V T.toEnrichedFunctor (eHomEquiv V g) Y.A,
        Category.assoc]
    rw [hex, Functor.map_comp, ← Category.assoc u₀, ← hu₀ g, Category.assoc]
  let PAlg : T.Algebra :=
    { A := PY.pt
      a := aCot
      unit := by
        let ηPt : 𝟙_ V ⟶ (PY.pt ⟶[V] T.obj PY.pt) := T.η.app PY.pt
        change eHomComp V ηPt aCot = eId V PY.pt
        rw [← cancel_mono (PY.homIso PY.pt).hom, ← eWhiskerLeft_comp_from_unit, Category.assoc]
        have hc : ηPt ≫ eWhiskerLeft V PY.pt aCot ≫ (PY.homIso PY.pt).hom =
            aCot ≫ eHomWhiskerRight V ((eHomEquiv V).symm ηPt) PY.pt ≫
              (PY.homIso PY.pt).hom := by
          rw [eWhiskerLeft_comp_from_unit_assoc]
          have hcomp := eHomEquiv_comp_eHomWhiskerRight V ((eHomEquiv V).symm ηPt) fCot
          have hfCot : eHomEquiv V fCot = aCot := (eHomEquiv V).apply_symm_apply aCot
          rw [hfCot] at hcomp
          have hcomp' : eHomComp V ηPt aCot = eHomEquiv V (((eHomEquiv V).symm ηPt) ≫ fCot) := by
            rw [eHomEquiv_comp, Equiv.apply_symm_apply, hfCot]; rfl
          rw [hcomp', ← hcomp, Category.assoc]
        rw [hc, hPY, ← Category.assoc aCot, haCot, Category.assoc, ← Functor.map_comp]
        have hnat : (T.map PY.pt Y.A ≫ eWhiskerLeft V (T.obj PY.pt) Y.a) ≫
            eHomWhiskerRight V ((eHomEquiv V).symm ηPt) Y.A =
            eWhiskerLeft V PY.pt (eHomComp V (T.η.app Y.A) Y.a) := by
          have hwη : eHomWhiskerRight V ((eHomEquiv V).symm ηPt) Y.A =
              eWhiskerRight V (eHomEquiv V ((eHomEquiv V).symm ηPt)) Y.A := rfl
          rw [hwη, Equiv.apply_symm_apply, Category.assoc, eWhisker_exchange V ηPt Y.a,
            ← Category.assoc (T.map PY.pt Y.A)]
          have hηsq := (T.η.naturality PY.pt Y.A).symm
          dsimp [EnrichedFunctor.id] at hηsq
          rw [Category.id_comp] at hηsq
          rw [hηsq, ← eWhiskerLeft_eHomComp]
          rfl
        have hidMap : (ihom W).map (eWhiskerLeft V PY.pt (eId V Y.A)) = 𝟙 _ := by
          rw [eWhiskerLeft_eId, Functor.map_id]
        exact (congrArg (fun k ↦ u₀ ≫ (ihom W).map k)
          (hnat.trans (congrArg (eWhiskerLeft V PY.pt) Y.unit))).trans
          ((congrArg (u₀ ≫ ·) hidMap).trans (Category.comp_id u₀))
      assoc := by
        let μPt : 𝟙_ V ⟶ (T.obj (T.obj PY.pt) ⟶[V] T.obj PY.pt) := T.μ.app PY.pt
        change eHomComp V (aCot ≫ T.map (T.obj PY.pt) PY.pt) aCot = eHomComp V μPt aCot
        rw [← cancel_mono (PY.homIso (T.obj (T.obj PY.pt))).hom]
        have hLHS : eHomComp V (aCot ≫ T.map (T.obj PY.pt) PY.pt) aCot ≫
            (PY.homIso (T.obj (T.obj PY.pt))).hom =
            u₀ ≫ (ihom W).map (T.map PY.pt Y.A ≫ T.map (T.obj PY.pt) (T.obj Y.A) ≫
              eWhiskerLeft V (T.obj (T.obj PY.pt))
                (eHomComp V (Y.a ≫ T.map (T.obj Y.A) Y.A) Y.a)) := by
          rw [← eWhiskerLeft_comp_from_unit, Category.assoc, Category.assoc,
            hIntertwine (T.obj PY.pt), ← Category.assoc aCot, haCot, Category.assoc,
            ← Functor.map_comp]
          congr 2
          rw [Category.assoc, ← Category.assoc (eWhiskerLeft V (T.obj PY.pt) Y.a),
            EnrichedFunctor.eWhiskerLeft_map V T.toEnrichedFunctor (T.obj PY.pt) Y.a,
            Category.assoc, ← eWhiskerLeft_eHomComp]
        have hRHS : eHomComp V μPt aCot ≫ (PY.homIso (T.obj (T.obj PY.pt))).hom =
            u₀ ≫ (ihom W).map (T.map PY.pt Y.A ≫ T.map (T.obj PY.pt) (T.obj Y.A) ≫
              eWhiskerLeft V (T.obj (T.obj PY.pt)) (eHomComp V (T.μ.app Y.A) Y.a)) := by
          have hcomp := eHomEquiv_comp_eHomWhiskerRight V ((eHomEquiv V).symm μPt) fCot
          have hfCot : eHomEquiv V fCot = aCot := (eHomEquiv V).apply_symm_apply aCot
          rw [hfCot] at hcomp
          have hcomp' : eHomComp V μPt aCot = eHomEquiv V (((eHomEquiv V).symm μPt) ≫ fCot) := by
            rw [eHomEquiv_comp, Equiv.apply_symm_apply, hfCot]; rfl
          rw [hcomp', ← hcomp, Category.assoc, hPY, ← Category.assoc aCot, haCot,
            Category.assoc, ← Functor.map_comp]
          congr 2
          have hwμ : eHomWhiskerRight V ((eHomEquiv V).symm μPt) Y.A =
              eWhiskerRight V (eHomEquiv V ((eHomEquiv V).symm μPt)) Y.A := rfl
          rw [hwμ, Equiv.apply_symm_apply, Category.assoc, eWhisker_exchange V μPt Y.a,
            ← Category.assoc (T.map PY.pt Y.A)]
          have hμ := (T.μ.naturality PY.pt Y.A).symm
          dsimp [EnrichedFunctor.comp] at hμ
          rw [hμ, Category.assoc, Category.assoc, ← eWhiskerLeft_eHomComp]
        rw [hLHS, hRHS, Y.assoc]
        rfl }
  cotensorOfIntertwining T PAlg PY rfl
    (fun X ↦ by
      dsimp [algHomLeft, PAlg]
      rw [Category.id_comp, Category.id_comp, Category.assoc]
      exact hIntertwine X.A)
    (fun X ↦ by
      dsimp [algHomRight, PAlg]
      rw [Category.id_comp, Category.id_comp]
      have hX : eWhiskerRight V X.a PY.pt = eHomWhiskerRight V ((eHomEquiv V).symm X.a) PY.pt := by
        change eWhiskerRight V X.a PY.pt =
          eWhiskerRight V (eHomEquiv V ((eHomEquiv V).symm X.a)) PY.pt
        rw [Equiv.apply_symm_apply]
      have hY : eWhiskerRight V X.a Y.A = eHomWhiskerRight V ((eHomEquiv V).symm X.a) Y.A := by
        change eWhiskerRight V X.a Y.A =
          eWhiskerRight V (eHomEquiv V ((eHomEquiv V).symm X.a)) Y.A
        rw [Equiv.apply_symm_apply]
      rw [hX, hY]; exact hPY ((eHomEquiv V).symm X.a))

private theorem isNaturalEnrichedCotensor_of_mk (T : EnrichedMonad V C) {W : V} {Y : T.Algebra}
    (PY : Enriched.EnrichedCotensor V W Y.A)
    (aAlg : 𝟙_ V ⟶ (T.obj PY.pt ⟶[V] PY.pt))
    (hunit : eHomComp V (T.η.app PY.pt) aAlg = eId V PY.pt)
    (hassoc : eHomComp V (aAlg ≫ T.map (T.obj PY.pt) PY.pt) aAlg =
      eHomComp V (T.μ.app PY.pt) aAlg)
    (hLeft : ∀ X : T.Algebra,
      algHomLeft T X ⟨PY.pt, aAlg, hunit, hassoc⟩ ≫ 𝟙 _ ≫ (PY.homIso (T.obj X.A)).hom =
        𝟙 _ ≫ (PY.homIso X.A).hom ≫ (ihom W).map (algHomLeft T X Y))
    (hRight : ∀ X : T.Algebra,
      algHomRight T X ⟨PY.pt, aAlg, hunit, hassoc⟩ ≫ 𝟙 _ ≫ (PY.homIso (T.obj X.A)).hom =
        𝟙 _ ≫ (PY.homIso X.A).hom ≫ (ihom W).map (algHomRight T X Y))
    (hPY : ∀ {A₁ A₂ : C} (f : A₁ ⟶ A₂),
      eHomWhiskerRight V f PY.pt ≫ (PY.homIso A₁).hom =
        (PY.homIso A₂).hom ≫ (ihom W).map (eHomWhiskerRight V f Y.A)) :
    Enriched.IsNaturalEnrichedCotensor V
      (cotensorOfIntertwining T ⟨PY.pt, aAlg, hunit, hassoc⟩ PY rfl hLeft hRight) := by
  intro X₁ X₂ φ
  let PAlg : T.Algebra := ⟨PY.pt, aAlg, hunit, hassoc⟩
  let L := cotensorOfIntertwining T PAlg PY rfl hLeft hRight
  let hc' := isLimitOfHasEqualizerOfPreservesLimit (ihom W)
    (algHomLeft T X₁ Y) (algHomRight T X₁ Y)
  have hι : ∀ X : T.Algebra, (L.homIso X).hom ≫
      (ihom W).map (equalizer.ι (algHomLeft T X Y) (algHomRight T X Y)) =
      equalizer.ι (algHomLeft T X PAlg) (algHomRight T X PAlg) ≫ (PY.homIso X.A).hom := by
    intro X
    let hc'X := isLimitOfHasEqualizerOfPreservesLimit (ihom W)
      (algHomLeft T X Y) (algHomRight T X Y)
    have h0 : (L.homIso X).hom ≫
        (ihom W).map (equalizer.ι (algHomLeft T X Y) (algHomRight T X Y)) =
        equalizer.ι (algHomLeft T X PAlg) (algHomRight T X PAlg) ≫
          (𝟙 (X.A ⟶[V] PY.pt) ≫ (PY.homIso X.A).hom) :=
      Fork.IsLimit.lift_ι' hc'X _ _
    rwa [Category.id_comp] at h0
  refine Fork.IsLimit.hom_ext hc' ?_
  have hLHS : (eHomWhiskerRight V φ PAlg ≫ (L.homIso X₁).hom) ≫
      (ihom W).map (equalizer.ι (algHomLeft T X₁ Y) (algHomRight T X₁ Y)) =
      equalizer.ι (algHomLeft T X₂ PAlg) (algHomRight T X₂ PAlg) ≫
        (PY.homIso X₂.A).hom ≫
          (ihom W).map (eHomWhiskerRight V ((forgetAlgebraFunctor T).map φ) Y.A) :=
    (Category.assoc _ _ _).trans <|
      (congrArg (eHomWhiskerRight V φ PAlg ≫ ·) (hι X₁)).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ (PY.homIso X₁.A).hom) (eHomWhiskerRight_comp_ι T φ PAlg)).trans <|
            (Category.assoc _ _ _).trans <|
              congrArg (_ ≫ ·) (hPY ((forgetAlgebraFunctor T).map φ))
  have hRHS : ((L.homIso X₂).hom ≫ (ihom W).map (eHomWhiskerRight V φ Y)) ≫
      (ihom W).map (equalizer.ι (algHomLeft T X₁ Y) (algHomRight T X₁ Y)) =
      equalizer.ι (algHomLeft T X₂ PAlg) (algHomRight T X₂ PAlg) ≫
        (PY.homIso X₂.A).hom ≫
          (ihom W).map (eHomWhiskerRight V ((forgetAlgebraFunctor T).map φ) Y.A) :=
    (Category.assoc _ _ _).trans <|
      (congrArg ((L.homIso X₂).hom ≫ ·)
        (((ihom W).map_comp _ _).symm.trans <|
          (congrArg (ihom W).map (eHomWhiskerRight_comp_ι T φ Y)).trans
            ((ihom W).map_comp _ _))).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ _) (hι X₂)).trans (Category.assoc _ _ _)
  exact hLHS.trans hRHS.symm

/-- The lifted enriched cotensor `liftCotensor T hV PY hPY` is natural in `T.Algebra`. -/
theorem isNaturalEnrichedCotensor_liftCotensor (T : EnrichedMonad V C) (hV : IsWellPointed V)
    {W : V} {Y : T.Algebra} (PY : Enriched.EnrichedCotensor V W Y.A)
    (hPY : Enriched.IsNaturalEnrichedCotensor V PY) :
    Enriched.IsNaturalEnrichedCotensor V (liftCotensor T hV PY hPY) := by
  dsimp only [liftCotensor]
  exact isNaturalEnrichedCotensor_of_mk T PY _ _ _ _ _ (fun f ↦ hPY f)

end CotensorCreation

/-! ### Non-Vacuity Witnesses on `Type 0` -/

section NonVacuityWitnesses

open scoped MonoidalClosed

/-- Non-vacuity witness: the category of algebras over `EnrichedMonad.id (Type 0) (Type 0)` admits
distinct non-isomorphic algebras (`Empty` and `PUnit`). -/
theorem exists_nontrivial_algebra_type :
    ∃ X Y : (EnrichedMonad.id (Type 0) (Type 0)).Algebra, Nonempty (X ⟶ Y) ∧ IsEmpty (Y ⟶ X) := by
  let T := EnrichedMonad.id (Type 0) (Type 0)
  let X : T.Algebra := T.freeAlgebra PEmpty
  let Y : T.Algebra := T.freeAlgebra PUnit
  let φ : X ⟶ Y := (freeEnrichedFunctor T).toOrdinaryFunctor.map (↾fun _ : PEmpty ↦ PUnit.unit)
  refine ⟨X, Y, ⟨φ⟩, ⟨fun ψ ↦ ?_⟩⟩
  let g : PUnit ⟶ PEmpty := (eHomEquiv (Type 0)).symm (AlgebraHom.f ψ)
  exact PEmpty.elim (g PUnit.unit)

end NonVacuityWitnesses

end EnrichedMonad

end WeightedAndConicalLimits

end CategoryTheory
