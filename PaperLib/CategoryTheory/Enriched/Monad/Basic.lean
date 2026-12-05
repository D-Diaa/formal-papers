module

public import PaperLib.CategoryTheory.Enriched.BaseChange
public import PaperLib.CategoryTheory.Enriched.FunctorObj
public import PaperLib.CategoryTheory.Enriched.TensorCotensor
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Enriched Natural Transformations, Enriched Adjunctions, and Enriched Monads

Building on `Mathlib.CategoryTheory.Enriched.Basic` and
`PaperLib.CategoryTheory.Enriched.{BaseChange, FunctorObj, TensorCotensor, ConicalLimit}`, this
module develops universe-polymorphic `V`-enriched natural transformations, `V`-enriched adjunctions,
`V`-enriched monads, and `V`-enriched monad morphisms over an arbitrary monoidal category `V` under
standard Lean axioms:

1. **Enriched global-element composition and whiskering** (`CategoryTheory.eHomComp`,
   `CategoryTheory.eWhiskerLeft`, `CategoryTheory.eWhiskerRight`): direct `V`-level composition and
   whiskering on `EnrichedCategory V C` hom-objects, interchange, middle-whiskering compatibility,
   lax-monoidal preservation, and `EnrichedFunctor` naturality.
2. **Genuine `V`-natural transformations** (`CategoryTheory.EnrichedVNatTrans`): unbraided
   `V`-natural transformations, vertical composition, left/right whiskering, lax-monoidal base
   change, invertibility lifting, and bridges to `TauCeti.UnitGradedNatTrans`,
   `EnrichedFunctor.natTransObj`, and `EnrichedNatTrans` under well-pointedness.
3. **Enriched adjunctions, enriched monads, and ordinary monad functors**
   (`CategoryTheory.EnrichedAdjunction`, `CategoryTheory.EnrichedHomAdjunction`,
   `CategoryTheory.EnrichedAdjunction.equivHomAdjunction`, `CategoryTheory.EnrichedMonad`,
   `CategoryTheory.EnrichedMonadHom`, `CategoryTheory.EnrichedAdjunction.toEnrichedMonad`,
   `CategoryTheory.EnrichedMonad.forgetMonadFunctor`,
   `CategoryTheory.EnrichedMonad.ordinaryMonadFunctor`): Kelly's hom-object adjunction theorem,
   composition of enriched adjunctions, monads from enriched adjunctions, and witnesses on `Type 0`.
-/

@[expose] public section

namespace CategoryTheory

open Category MonoidalCategory BraidedCategory Limits Opposite
open scoped MonoidalClosed

universe w w' v v' u u₁ u₂ u₃

/-! ### Enriched Global-Element Composition and Whiskering -/

section EnrichedWhiskering

variable (V : Type v) [Category.{w} V] [MonoidalCategory V]
variable {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

/-- Composition of enriched global elements `f : 𝟙_ V ⟶ (X ⟶[V] Y)` and `g : 𝟙_ V ⟶ (Y ⟶[V] Z)`. -/
def eHomComp {X Y Z : C} (f : 𝟙_ V ⟶ (X ⟶[V] Y)) (g : 𝟙_ V ⟶ (Y ⟶[V] Z)) :
    𝟙_ V ⟶ (X ⟶[V] Z) := (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V X Y Z

/-- Unfolding formula for `eHomComp`. -/
lemma eHomComp_def {X Y Z : C} (f : 𝟙_ V ⟶ (X ⟶[V] Y)) (g : 𝟙_ V ⟶ (Y ⟶[V] Z)) :
    eHomComp V f g = (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V X Y Z := rfl

/-- Post-whiskering `(X ⟶[V] Y) ⟶ (X ⟶[V] Y')` along `g : 𝟙_ V ⟶ (Y ⟶[V] Y')`. -/
def eWhiskerLeft (X : C) {Y Y' : C} (g : 𝟙_ V ⟶ (Y ⟶[V] Y')) : (X ⟶[V] Y) ⟶ (X ⟶[V] Y') :=
  (ρ_ (X ⟶[V] Y)).inv ≫ (X ⟶[V] Y) ◁ g ≫ eComp V X Y Y'

/-- Unfolding formula for `eWhiskerLeft`. -/
lemma eWhiskerLeft_def (X : C) {Y Y' : C} (g : 𝟙_ V ⟶ (Y ⟶[V] Y')) :
    eWhiskerLeft V X g = (ρ_ (X ⟶[V] Y)).inv ≫ (X ⟶[V] Y) ◁ g ≫ eComp V X Y Y' := rfl

/-- Pre-whiskering `(X' ⟶[V] Y) ⟶ (X ⟶[V] Y)` along `f : 𝟙_ V ⟶ (X ⟶[V] X')`. -/
def eWhiskerRight {X X' : C} (f : 𝟙_ V ⟶ (X ⟶[V] X')) (Y : C) : (X' ⟶[V] Y) ⟶ (X ⟶[V] Y) :=
  (λ_ (X' ⟶[V] Y)).inv ≫ f ▷ (X' ⟶[V] Y) ≫ eComp V X X' Y

/-- Unfolding formula for `eWhiskerRight`. -/
lemma eWhiskerRight_def {X X' : C} (f : 𝟙_ V ⟶ (X ⟶[V] X')) (Y : C) :
    eWhiskerRight V f Y = (λ_ (X' ⟶[V] Y)).inv ≫ f ▷ (X' ⟶[V] Y) ≫ eComp V X X' Y := rfl

/-- Under `ForgetEnrichment.homOf V`, `eHomComp` agrees with composition in `ForgetEnrichment`. -/
@[simp, grind =] lemma homOf_eHomComp {X Y Z : C} (f : 𝟙_ V ⟶ (X ⟶[V] Y)) (g : 𝟙_ V ⟶ (Y ⟶[V] Z)) :
    ForgetEnrichment.homOf V (eHomComp V f g) =
      ForgetEnrichment.homOf V f ≫ ForgetEnrichment.homOf V g := ForgetEnrichment.homOf_comp V f g

/-- Under `ForgetEnrichment.homTo V`, composition in `ForgetEnrichment V C` is `eHomComp`. -/
lemma homTo_comp_eq_eHomComp {X Y Z : ForgetEnrichment V C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ForgetEnrichment.homTo V (f ≫ g) =
      eHomComp V (ForgetEnrichment.homTo V f) (ForgetEnrichment.homTo V g) := Category.assoc _ _ _

private lemma eHomComp_injective_homOf {X Y : C} {f g : 𝟙_ V ⟶ (X ⟶[V] Y)}
    (h : ForgetEnrichment.homOf V f = ForgetEnrichment.homOf V g) : f = g :=
  congrArg (ForgetEnrichment.homTo V) h

/-- Left unit law for `eHomComp`. -/
@[simp, grind =] lemma eHomComp_eId_left {X Y : C} (f : 𝟙_ V ⟶ (X ⟶[V] Y)) :
    eHomComp V (eId V X) f = f := by
  apply eHomComp_injective_homOf V; rw [homOf_eHomComp]
  have hid : ForgetEnrichment.homOf V (eId V X) = 𝟙 (ForgetEnrichment.of V X) :=
    (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V X)).symm
  rw [hid, Category.id_comp]

/-- Right unit law for `eHomComp`. -/
@[simp, grind =] lemma eHomComp_eId_right {X Y : C} (f : 𝟙_ V ⟶ (X ⟶[V] Y)) :
    eHomComp V f (eId V Y) = f := by
  apply eHomComp_injective_homOf V; rw [homOf_eHomComp]
  have hid : ForgetEnrichment.homOf V (eId V Y) = 𝟙 (ForgetEnrichment.of V Y) :=
    (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V Y)).symm
  rw [hid, Category.comp_id]

/-- Associativity of `eHomComp`. -/
lemma eHomComp_assoc {W X Y Z : C} (f : 𝟙_ V ⟶ (W ⟶[V] X)) (g : 𝟙_ V ⟶ (X ⟶[V] Y))
    (h : 𝟙_ V ⟶ (Y ⟶[V] Z)) :
    eHomComp V (eHomComp V f g) h = eHomComp V f (eHomComp V g h) := by
  apply eHomComp_injective_homOf V
  rw [homOf_eHomComp, homOf_eHomComp, homOf_eHomComp, homOf_eHomComp, Category.assoc]

/-- `eHomComp V f g` equals `f ≫ eWhiskerLeft V X g`. -/
@[reassoc] lemma eWhiskerLeft_comp_from_unit {X Y Z : C} (f : 𝟙_ V ⟶ (X ⟶[V] Y))
    (g : 𝟙_ V ⟶ (Y ⟶[V] Z)) : f ≫ eWhiskerLeft V X g = eHomComp V f g := by
  dsimp [eWhiskerLeft, eHomComp]
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, unitors_inv_equal]

/-- `eHomComp V f g` equals `g ≫ eWhiskerRight V f Z`. -/
@[reassoc] lemma eWhiskerRight_comp_from_unit {X Y Z : C} (f : 𝟙_ V ⟶ (X ⟶[V] Y))
    (g : 𝟙_ V ⟶ (Y ⟶[V] Z)) : g ≫ eWhiskerRight V f Z = eHomComp V f g := by
  dsimp [eWhiskerRight, eHomComp]; rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]

/-- Post-whiskering by `eId V Y` is the identity on `X ⟶[V] Y`. -/
@[simp, grind =] lemma eWhiskerLeft_eId (X Y : C) : eWhiskerLeft V X (eId V Y) = 𝟙 (X ⟶[V] Y) :=
  e_comp_id V X Y

/-- Pre-whiskering by `eId V X` is the identity on `X ⟶[V] Y`. -/
@[simp, grind =] lemma eWhiskerRight_eId (X Y : C) : eWhiskerRight V (eId V X) Y = 𝟙 (X ⟶[V] Y) :=
  e_id_comp V X Y

/-- Covariant functoriality of `eWhiskerLeft` with respect to `eHomComp`. -/
@[simp, reassoc] lemma eWhiskerLeft_eHomComp (X : C) {Y Y' Y'' : C} (g : 𝟙_ V ⟶ (Y ⟶[V] Y'))
    (g' : 𝟙_ V ⟶ (Y' ⟶[V] Y'')) :
    eWhiskerLeft V X (eHomComp V g g') = eWhiskerLeft V X g ≫ eWhiskerLeft V X g' := by
  have h := eHomWhiskerLeft_comp V (ForgetEnrichment.of V X)
    (ForgetEnrichment.homOf V g) (ForgetEnrichment.homOf V g')
  rwa [← homOf_eHomComp] at h

/-- Contravariant functoriality of `eWhiskerRight` with respect to `eHomComp`. -/
@[simp, reassoc] lemma eWhiskerRight_eHomComp {X X' X'' : C} (f : 𝟙_ V ⟶ (X ⟶[V] X'))
    (f' : 𝟙_ V ⟶ (X' ⟶[V] X'')) (Y : C) :
    eWhiskerRight V (eHomComp V f f') Y = eWhiskerRight V f' Y ≫ eWhiskerRight V f Y := by
  have h := eHomWhiskerRight_comp V (ForgetEnrichment.homOf V f) (ForgetEnrichment.homOf V f')
    (ForgetEnrichment.of V Y)
  rwa [← homOf_eHomComp] at h

/-- Interchange law between `eWhiskerLeft` and `eWhiskerRight`. -/
@[reassoc] lemma eWhisker_exchange {X X' Y Y' : C} (f : 𝟙_ V ⟶ (X ⟶[V] X'))
    (g : 𝟙_ V ⟶ (Y ⟶[V] Y')) :
    eWhiskerLeft V X' g ≫ eWhiskerRight V f Y' = eWhiskerRight V f Y ≫ eWhiskerLeft V X g :=
  eHom_whisker_exchange V (ForgetEnrichment.homOf V f) (ForgetEnrichment.homOf V g)

/-- Post-whiskering commutes with enriched composition on the right factor. -/
@[reassoc] lemma eComp_eWhiskerLeft (X Y : C) {Z Z' : C} (g : 𝟙_ V ⟶ (Z ⟶[V] Z')) :
    eComp V X Y Z ≫ eWhiskerLeft V X g = (X ⟶[V] Y) ◁ eWhiskerLeft V Y g ≫ eComp V X Y Z' :=
  eComp_eHomWhiskerLeft V (ForgetEnrichment.of V X) (ForgetEnrichment.of V Y)
    (ForgetEnrichment.homOf V g)

/-- Pre-whiskering commutes with enriched composition on the left factor. -/
@[reassoc] lemma eComp_eWhiskerRight {X X' : C} (f : 𝟙_ V ⟶ (X ⟶[V] X')) (Y Z : C) :
    eComp V X' Y Z ≫ eWhiskerRight V f Z = eWhiskerRight V f Y ▷ (Y ⟶[V] Z) ≫ eComp V X Y Z :=
  eComp_eHomWhiskerRight V (ForgetEnrichment.homOf V f)
    (ForgetEnrichment.of V Y) (ForgetEnrichment.of V Z)

/-- Middle-whiskering compatibility for `eWhiskerLeft` and `eWhiskerRight` across `eComp`. -/
@[reassoc] theorem eWhiskerLeft_whiskerRight_eComp (X : C) {Y₁ Y₂ : C}
    (u : 𝟙_ V ⟶ (Y₁ ⟶[V] Y₂)) (Z : C) :
    eWhiskerLeft V X u ▷ (Y₂ ⟶[V] Z) ≫ eComp V X Y₂ Z =
      (X ⟶[V] Y₁) ◁ eWhiskerRight V u Z ≫ eComp V X Y₁ Z := by
  dsimp [eWhiskerLeft, eWhiskerRight]
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← e_assoc',
    associator_naturality_middle_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc]
  have htri : (ρ_ (X ⟶[V] Y₁)).inv ▷ (Y₂ ⟶[V] Z) ≫
      (α_ (X ⟶[V] Y₁) (𝟙_ V) (Y₂ ⟶[V] Z)).hom = (X ⟶[V] Y₁) ◁ (λ_ (Y₂ ⟶[V] Z)).inv := by
    rw [← cancel_epi ((ρ_ (X ⟶[V] Y₁)).hom ▷ (Y₂ ⟶[V] Z)), ← comp_whiskerRight_assoc,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      ← cancel_mono ((X ⟶[V] Y₁) ◁ (λ_ (Y₂ ⟶[V] Z)).hom), Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
    exact triangle (X ⟶[V] Y₁) (Y₂ ⟶[V] Z)
  rw [reassoc_of% htri]

/-- Naturality of `F.map` with respect to `eWhiskerLeft`. -/
@[reassoc] lemma EnrichedFunctor.eWhiskerLeft_map (F : EnrichedFunctor V C D) (X : C) {Y Y' : C}
    (g : 𝟙_ V ⟶ (Y ⟶[V] Y')) :
    eWhiskerLeft V X g ≫ F.map X Y' = F.map X Y ≫ eWhiskerLeft V (F.obj X) (g ≫ F.map Y Y') :=
  F.eHomWhiskerLeft_map (ForgetEnrichment.of V X) (ForgetEnrichment.homOf V g)

/-- Naturality of `F.map` with respect to `eWhiskerRight`. -/
@[reassoc] lemma EnrichedFunctor.eWhiskerRight_map (F : EnrichedFunctor V C D) {X X' : C}
    (f : 𝟙_ V ⟶ (X ⟶[V] X')) (Y : C) :
    eWhiskerRight V f Y ≫ F.map X Y = F.map X' Y ≫ eWhiskerRight V (f ≫ F.map X X') (F.obj Y) :=
  F.eHomWhiskerRight_map (ForgetEnrichment.homOf V f) (ForgetEnrichment.of V Y)

/-- Compatibility of `F.map` with `eHomComp` on enriched global elements. -/
lemma EnrichedFunctor.map_eHomComp (F : EnrichedFunctor V C D) {X Y Z : C}
    (f : 𝟙_ V ⟶ (X ⟶[V] Y)) (g : 𝟙_ V ⟶ (Y ⟶[V] Z)) :
    eHomComp V f g ≫ F.map X Z = eHomComp V (f ≫ F.map X Y) (g ≫ F.map Y Z) := by
  rw [← eWhiskerLeft_comp_from_unit, Category.assoc, F.eWhiskerLeft_map,
    ← Category.assoc, eWhiskerLeft_comp_from_unit]

/-- Lax monoidal functors preserve `eHomComp` upon transporting enrichment along `L : V ⥤ W`. -/
lemma laxMonoidal_eHomComp {W : Type v'} [Category.{w'} W] [MonoidalCategory W]
    (L : V ⥤ W) [L.LaxMonoidal] {X Y Z : C}
    (f : 𝟙_ V ⟶ (X ⟶[V] Y)) (g : 𝟙_ V ⟶ (Y ⟶[V] Z)) :
    @eHomComp W _ _ (TransportEnrichment L C) _ X Y Z
        (Functor.LaxMonoidal.ε L ≫ L.map f) (Functor.LaxMonoidal.ε L ≫ L.map g) =
      Functor.LaxMonoidal.ε L ≫ L.map (eHomComp V f g) := by
  change (λ_ (𝟙_ W)).inv ≫
      ((Functor.LaxMonoidal.ε L ≫ L.map f) ⊗ₘ (Functor.LaxMonoidal.ε L ≫ L.map g)) ≫
      Functor.LaxMonoidal.μ L (X ⟶[V] Y) (Y ⟶[V] Z) ≫ L.map (eComp V X Y Z) =
    Functor.LaxMonoidal.ε L ≫ L.map ((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V X Y Z)
  have h1 : (Functor.LaxMonoidal.ε L ≫ L.map f) ⊗ₘ (Functor.LaxMonoidal.ε L ≫ L.map g) =
      (Functor.LaxMonoidal.ε L ⊗ₘ Functor.LaxMonoidal.ε L) ≫ (L.map f ⊗ₘ L.map g) :=
    (tensorHom_comp_tensorHom _ _ _ _).symm
  have h2 : (λ_ (𝟙_ W)).inv ≫ (Functor.LaxMonoidal.ε L ⊗ₘ Functor.LaxMonoidal.ε L) ≫
      Functor.LaxMonoidal.μ L (𝟙_ V) (𝟙_ V) =
      Functor.LaxMonoidal.ε L ≫ L.map (λ_ (𝟙_ V)).inv := by
    rw [tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc,
      Functor.LaxMonoidal.left_unitality_inv]
  rw [reassoc_of% h1, Functor.LaxMonoidal.μ_natural_assoc, reassoc_of% h2,
    ← L.map_comp, ← L.map_comp]

end EnrichedWhiskering

/-! ### Genuine `V`-Natural Transformations Over Any Monoidal Category -/

section EnrichedVNatTrans

variable (V : Type v) [Category.{w} V] [MonoidalCategory V]
variable {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
variable {E : Type u₃} [EnrichedCategory V E]

/-- A genuine `V`-enriched natural transformation between `F, G : EnrichedFunctor V C D` over an
arbitrary monoidal category `V`. -/
@[ext]
structure EnrichedVNatTrans (F G : EnrichedFunctor V C D) where
  /-- The `X`-component `𝟙_ V ⟶ (F.obj X ⟶[V] G.obj X)` in `V`. -/
  app (X : C) : 𝟙_ V ⟶ (F.obj X ⟶[V] G.obj X)
  /-- Enriched naturality square in `V` across every pair of objects `X, Y : C`. -/
  naturality (X Y : C) :
    F.map X Y ≫ eWhiskerLeft V (F.obj X) (app Y) =
      G.map X Y ≫ eWhiskerRight V (app X) (G.obj Y) := by cat_disch

attribute [reassoc] EnrichedVNatTrans.naturality

namespace EnrichedVNatTrans

variable {V}

/-- View `α.app X` as a morphism in `ForgetEnrichment V D`. -/
def homApp {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G) (X : C) :
    ForgetEnrichment.of V (F.obj X) ⟶ ForgetEnrichment.of V (G.obj X) :=
  ForgetEnrichment.homOf V (α.app X)

/-- Unfolding formula for `EnrichedVNatTrans.homApp`. -/
lemma homApp_def {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G) (X : C) :
    α.homApp X = ForgetEnrichment.homOf V (α.app X) := rfl

/-- Applying `ForgetEnrichment.homTo V` to `α.homApp X` recovers `α.app X`. -/
@[simp, grind =] lemma homTo_homApp {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    (X : C) : ForgetEnrichment.homTo V (α.homApp X) = α.app X := rfl

/-- Equivalence between whiskered `V`-naturality and Kelly's unitor tensor-composition octagon. -/
theorem naturality_tensor_iff (F G : EnrichedFunctor V C D) (X Y : C)
    (aX : 𝟙_ V ⟶ (F.obj X ⟶[V] G.obj X)) (aY : 𝟙_ V ⟶ (F.obj Y ⟶[V] G.obj Y)) :
    (F.map X Y ≫ eWhiskerLeft V (F.obj X) aY =
      G.map X Y ≫ eWhiskerRight V aX (G.obj Y)) ↔
      ((ρ_ (X ⟶[V] Y)).inv ≫ (F.map X Y ⊗ₘ aY) ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y) =
        (λ_ (X ⟶[V] Y)).inv ≫ (aX ⊗ₘ G.map X Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y)) := by
  dsimp [eWhiskerLeft, eWhiskerRight]
  have hL : F.map X Y ≫ (ρ_ (F.obj X ⟶[V] F.obj Y)).inv ≫ (F.obj X ⟶[V] F.obj Y) ◁ aY =
      (ρ_ (X ⟶[V] Y)).inv ≫ (F.map X Y ⊗ₘ aY) := by
    rw [rightUnitor_inv_naturality_assoc, tensorHom_def]
  have hR : G.map X Y ≫ (λ_ (G.obj X ⟶[V] G.obj Y)).inv ≫ aX ▷ (G.obj X ⟶[V] G.obj Y) =
      (λ_ (X ⟶[V] Y)).inv ≫ (aX ⊗ₘ G.map X Y) := by
    rw [leftUnitor_inv_naturality_assoc, tensorHom_def']
  rw [reassoc_of% hL, reassoc_of% hR]

/-- Kelly's unitor tensor-composition naturality equation for `α : EnrichedVNatTrans V F G`. -/
@[reassoc] theorem naturality_tensor {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    (X Y : C) :
    (ρ_ (X ⟶[V] Y)).inv ≫ (F.map X Y ⊗ₘ α.app Y) ≫ eComp V (F.obj X) (F.obj Y) (G.obj Y) =
      (λ_ (X ⟶[V] Y)).inv ≫ (α.app X ⊗ₘ G.map X Y) ≫ eComp V (F.obj X) (G.obj X) (G.obj Y) :=
  (naturality_tensor_iff F G X Y (α.app X) (α.app Y)).mp (α.naturality X Y)

/-- The identity `V`-natural transformation on `F : EnrichedFunctor V C D`. -/
def id (F : EnrichedFunctor V C D) : EnrichedVNatTrans V F F :=
  { app X := eId V (F.obj X), naturality _ _ := by rw [eWhiskerLeft_eId, eWhiskerRight_eId] }

/-- Component of `EnrichedVNatTrans.id F` at `X`. -/
@[simp, grind =] lemma id_app (F : EnrichedFunctor V C D) (X : C) :
    (id F).app X = eId V (F.obj X) := rfl

/-- `homApp` of `EnrichedVNatTrans.id F` at `X` is the identity in `ForgetEnrichment V D`. -/
@[simp, grind =] lemma id_homApp (F : EnrichedFunctor V C D) (X : C) :
    (id F).homApp X = 𝟙 (ForgetEnrichment.of V (F.obj X)) :=
  (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V (F.obj X))).symm

/-- Vertical composition of `V`-natural transformations `α : F ⇒ G` and `β : G ⇒ H`. -/
def vcomp {F G H : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    (β : EnrichedVNatTrans V G H) : EnrichedVNatTrans V F H where
  app X := eHomComp V (α.app X) (β.app X)
  naturality X Y := by
    rw [eWhiskerLeft_eHomComp, eWhiskerRight_eHomComp, ← Category.assoc, α.naturality,
      Category.assoc, ← eWhisker_exchange, ← Category.assoc, β.naturality, Category.assoc]

/-- Component of `vcomp α β` at `X`. -/
@[simp, grind =] lemma vcomp_app {F G H : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    (β : EnrichedVNatTrans V G H) (X : C) :
    (α.vcomp β).app X = eHomComp V (α.app X) (β.app X) := rfl

/-- `homApp` of `vcomp α β` at `X` is `α.homApp X ≫ β.homApp X`. -/
@[simp, grind =] lemma vcomp_homApp {F G H : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    (β : EnrichedVNatTrans V G H) (X : C) :
    (α.vcomp β).homApp X = α.homApp X ≫ β.homApp X := homOf_eHomComp V (α.app X) (β.app X)

/-- Left unit law for `EnrichedVNatTrans.vcomp`. -/
@[simp] lemma id_vcomp {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G) :
    (id F).vcomp α = α := by ext X; exact eHomComp_eId_left V (α.app X)

/-- Right unit law for `EnrichedVNatTrans.vcomp`. -/
@[simp] lemma vcomp_id {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G) :
    α.vcomp (id G) = α := by ext X; exact eHomComp_eId_right V (α.app X)

/-- Associativity of `EnrichedVNatTrans.vcomp`. -/
lemma vcomp_assoc {F G H K : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    (β : EnrichedVNatTrans V G H) (γ : EnrichedVNatTrans V H K) :
    (α.vcomp β).vcomp γ = α.vcomp (β.vcomp γ) := by
  ext X; exact eHomComp_assoc V (α.app X) (β.app X) (γ.app X)

/-- Left whiskering of `α : EnrichedVNatTrans V G H` along `F : EnrichedFunctor V C D`. -/
def whiskerLeft (F : EnrichedFunctor V C D) {G H : EnrichedFunctor V D E}
    (α : EnrichedVNatTrans V G H) : EnrichedVNatTrans V (F.comp V G) (F.comp V H) where
  app X := α.app (F.obj X)
  naturality X Y := by
    dsimp [EnrichedFunctor.comp]; rw [Category.assoc, α.naturality, Category.assoc]

/-- Component of `whiskerLeft F α` at `X`. -/
@[simp, grind =] lemma whiskerLeft_app (F : EnrichedFunctor V C D) {G H : EnrichedFunctor V D E}
    (α : EnrichedVNatTrans V G H) (X : C) : (whiskerLeft F α).app X = α.app (F.obj X) := rfl

/-- Right whiskering of `α : EnrichedVNatTrans V F G` along `H : EnrichedFunctor V D E`. -/
def whiskerRight {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    (H : EnrichedFunctor V D E) : EnrichedVNatTrans V (F.comp V H) (G.comp V H) where
  app X := α.app X ≫ H.map (F.obj X) (G.obj X)
  naturality X Y := by
    dsimp [EnrichedFunctor.comp]
    rw [Category.assoc, ← H.eWhiskerLeft_map, ← Category.assoc, α.naturality, Category.assoc,
      H.eWhiskerRight_map, Category.assoc]

/-- Component of `whiskerRight α H` at `X`. -/
@[simp, grind =] lemma whiskerRight_app {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    (H : EnrichedFunctor V D E) (X : C) :
    (whiskerRight α H).app X = α.app X ≫ H.map (F.obj X) (G.obj X) := rfl

/-- Transport a `V`-natural transformation along a lax monoidal functor `L : V ⥤ W`. -/
def transport {W : Type v'} [Category.{w'} W] [MonoidalCategory W] (L : V ⥤ W) [L.LaxMonoidal]
    {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G) :
    EnrichedVNatTrans W (F.transport L) (G.transport L) where
  app X := let x : C := X; Functor.LaxMonoidal.ε L ≫ L.map (α.app x)
  naturality X Y := by
    let x : C := X; let y : C := Y
    rw [naturality_tensor_iff]
    change (ρ_ (L.obj (x ⟶[V] y))).inv ≫
        (L.map (F.map x y) ⊗ₘ (Functor.LaxMonoidal.ε L ≫ L.map (α.app y))) ≫
          Functor.LaxMonoidal.μ L (F.obj x ⟶[V] F.obj y) (F.obj y ⟶[V] G.obj y) ≫
            L.map (eComp V (F.obj x) (F.obj y) (G.obj y)) =
      (λ_ (L.obj (x ⟶[V] y))).inv ≫
        ((Functor.LaxMonoidal.ε L ≫ L.map (α.app x)) ⊗ₘ L.map (G.map x y)) ≫
          Functor.LaxMonoidal.μ L (F.obj x ⟶[V] G.obj x) (G.obj x ⟶[V] G.obj y) ≫
            L.map (eComp V (F.obj x) (G.obj x) (G.obj y))
    have hnat := congrArg L.map (α.naturality_tensor x y)
    rw [L.map_comp, L.map_comp, L.map_comp, L.map_comp] at hnat
    have hL : (ρ_ (L.obj (x ⟶[V] y))).inv ≫
        (L.map (F.map x y) ⊗ₘ (Functor.LaxMonoidal.ε L ≫ L.map (α.app y))) ≫
          Functor.LaxMonoidal.μ L (F.obj x ⟶[V] F.obj y) (F.obj y ⟶[V] G.obj y) =
        L.map (ρ_ (x ⟶[V] y)).inv ≫ L.map (F.map x y ⊗ₘ α.app y) := by
      have h1 : L.map (F.map x y) ⊗ₘ (Functor.LaxMonoidal.ε L ≫ L.map (α.app y)) =
          (L.obj (x ⟶[V] y) ◁ Functor.LaxMonoidal.ε L) ≫
            (L.map (F.map x y) ⊗ₘ L.map (α.app y)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      rw [reassoc_of% h1, Functor.LaxMonoidal.μ_natural,
        Functor.LaxMonoidal.right_unitality_inv_assoc]
    have hR : (λ_ (L.obj (x ⟶[V] y))).inv ≫
        ((Functor.LaxMonoidal.ε L ≫ L.map (α.app x)) ⊗ₘ L.map (G.map x y)) ≫
          Functor.LaxMonoidal.μ L (F.obj x ⟶[V] G.obj x) (G.obj x ⟶[V] G.obj y) =
        L.map (λ_ (x ⟶[V] y)).inv ≫ L.map (α.app x ⊗ₘ G.map x y) := by
      have h1 : (Functor.LaxMonoidal.ε L ≫ L.map (α.app x)) ⊗ₘ L.map (G.map x y) =
          (Functor.LaxMonoidal.ε L ▷ L.obj (x ⟶[V] y)) ≫
            (L.map (α.app x) ⊗ₘ L.map (G.map x y)) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      rw [reassoc_of% h1, Functor.LaxMonoidal.μ_natural,
        Functor.LaxMonoidal.left_unitality_inv_assoc]
    rw [reassoc_of% hL, hnat, reassoc_of% hR]

/-- Component of `α.transport L` at `X`. -/
@[simp, grind =] lemma transport_app {W : Type v'} [Category.{w'} W] [MonoidalCategory W]
    (L : V ⥤ W) [L.LaxMonoidal] {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    (X : C) : (α.transport L).app X = Functor.LaxMonoidal.ε L ≫ L.map (α.app X) := rfl

/-- Underlying ordinary natural transformation `F.forget ⟶ G.forget`. -/
def toForgetNatTrans {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G) :
    F.forget ⟶ G.forget where
  app X := α.homApp (ForgetEnrichment.to V X)
  naturality {X Y} f := by
    let x := ForgetEnrichment.to V X; let y := ForgetEnrichment.to V Y
    have hsq := congrArg (ForgetEnrichment.homTo V f ≫ ·) (α.naturality x y)
    rw [← Category.assoc, eWhiskerLeft_comp_from_unit, ← Category.assoc,
      eWhiskerRight_comp_from_unit] at hsq
    have h := congrArg (ForgetEnrichment.homOf V) hsq
    rwa [homOf_eHomComp, homOf_eHomComp] at h

/-- Component of `α.toForgetNatTrans` at `ForgetEnrichment.of V X`. -/
@[simp, grind =] lemma toForgetNatTrans_app {F G : EnrichedFunctor V C D}
    (α : EnrichedVNatTrans V F G) (X : C) :
    α.toForgetNatTrans.app (ForgetEnrichment.of V X) = α.homApp X := rfl

/-- Underlying `EnrichedNatTrans` (`F ⟶ G`) associated to `α : EnrichedVNatTrans V F G`. -/
def toEnrichedNatTrans {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G) : F ⟶ G :=
  ⟨α.toForgetNatTrans⟩

/-- Component of `(α.toEnrichedNatTrans).out` at `ForgetEnrichment.of V X`. -/
@[simp, grind =] lemma toEnrichedNatTrans_out_app {F G : EnrichedFunctor V C D}
    (α : EnrichedVNatTrans V F G) (X : C) :
    (α.toEnrichedNatTrans).out.app (ForgetEnrichment.of V X) = α.homApp X := rfl

/-- `toForgetNatTrans` preserves identity transformations. -/
@[simp] lemma toForgetNatTrans_id (F : EnrichedFunctor V C D) :
    (id F).toForgetNatTrans = 𝟙 F.forget := by ext X; exact id_homApp F (ForgetEnrichment.to V X)

/-- `toForgetNatTrans` preserves vertical composition. -/
@[simp] lemma toForgetNatTrans_vcomp {F G H : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    (β : EnrichedVNatTrans V G H) :
    (α.vcomp β).toForgetNatTrans = α.toForgetNatTrans ≫ β.toForgetNatTrans := by
  ext X; exact vcomp_homApp α β (ForgetEnrichment.to V X)

/-- Equivalence `EnrichedVNatTrans V F G ≃ TauCeti.UnitGradedNatTrans F G` when `V` is braided. -/
def equivUnitGraded [BraidedCategory V] (F G : EnrichedFunctor V C D) :
    EnrichedVNatTrans V F G ≃ TauCeti.UnitGradedNatTrans F G where
  toFun α := { app := α.app, naturality X Y := (TauCeti.unitGradedNaturality_iff F G X Y
    (α.app X) (α.app Y)).mpr (α.naturality X Y) }
  invFun σ := { app := σ.app, naturality X Y := (TauCeti.unitGradedNaturality_iff F G X Y
    (σ.app X) (σ.app Y)).mp (σ.naturality X Y) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward component evaluation of `equivUnitGraded`. -/
@[simp, grind =] lemma equivUnitGraded_apply_app [BraidedCategory V] (F G : EnrichedFunctor V C D)
    (α : EnrichedVNatTrans V F G) (X : C) : (equivUnitGraded F G α).app X = α.app X := rfl

/-- Inverse component evaluation of `equivUnitGraded`. -/
@[simp, grind =] lemma equivUnitGraded_symm_apply_app [BraidedCategory V]
    (F G : EnrichedFunctor V C D) (σ : TauCeti.UnitGradedNatTrans F G) (X : C) :
    ((equivUnitGraded F G).symm σ).app X = σ.app X := rfl

/-- Bijection between `EnrichedVNatTrans V F G` and `𝟙_ V ⟶ EnrichedFunctor.natTransObj V F G`. -/
noncomputable def equivNatTransObjHom [BraidedCategory V] [MonoidalClosed V]
    (F G : EnrichedFunctor V C D) [EnrichedFunctor.HasNatTransObj V F G] :
    EnrichedVNatTrans V F G ≃ (𝟙_ V ⟶ EnrichedFunctor.natTransObj V F G) :=
  (equivUnitGraded F G).trans (EnrichedFunctor.unitGradedNatTransObjEquiv V F G).symm

/-- Post-composing `equivNatTransObjHom F G α` with `natTransπ V F G X` recovers `α.app X`. -/
@[reassoc (attr := simp), grind =] lemma equivNatTransObjHom_apply_π [BraidedCategory V]
    [MonoidalClosed V] (F G : EnrichedFunctor V C D) [EnrichedFunctor.HasNatTransObj V F G]
    (α : EnrichedVNatTrans V F G) (X : C) :
    equivNatTransObjHom F G α ≫ EnrichedFunctor.natTransπ V F G X = α.app X :=
  EnrichedFunctor.unitGradedNatTransObjEquiv_symm_apply_π V F G (equivUnitGraded F G α) X

/-- Equivalence `EnrichedVNatTrans V F G ≃ (F ⟶ G)` when `V` is well-pointed. -/
noncomputable def equivEnrichedNatTrans (hV : IsWellPointed V) (F G : EnrichedFunctor V C D) :
    EnrichedVNatTrans V F G ≃ (F ⟶ G) where
  toFun := toEnrichedNatTrans
  invFun τ :=
    { app X := ForgetEnrichment.homTo V (τ.out.app (ForgetEnrichment.of V X))
      naturality X Y := hV.hom_ext fun f ↦ by
        rw [← Category.assoc, ← Category.assoc, eWhiskerLeft_comp_from_unit,
          eWhiskerRight_comp_from_unit]
        have h := congrArg (ForgetEnrichment.homTo V)
          (τ.out.naturality (ForgetEnrichment.homOf (C := C) V f))
        rwa [homTo_comp_eq_eHomComp, homTo_comp_eq_eHomComp] at h }
  left_inv α := by ext X; rfl
  right_inv τ := EnrichedFunctor.hom_ext_of_out_eq (NatTrans.ext (funext fun _ ↦ rfl))

/-- Componentwise inverses in `ForgetEnrichment V D` assemble into an inverse `V`-natural
transformation `EnrichedVNatTrans V G F` over any monoidal category `V`. -/
noncomputable def invOfIsIso {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    [∀ X : C, IsIso (α.homApp X)] : EnrichedVNatTrans V G F where
  app X := ForgetEnrichment.homTo V (inv (α.homApp X))
  naturality X Y := by
    let bX : 𝟙_ V ⟶ (G.obj X ⟶[V] F.obj X) := ForgetEnrichment.homTo V (inv (α.homApp X))
    let bY : 𝟙_ V ⟶ (G.obj Y ⟶[V] F.obj Y) := ForgetEnrichment.homTo V (inv (α.homApp Y))
    have hbX : eHomComp V bX (α.app X) = eId V (G.obj X) :=
      (homTo_comp_eq_eHomComp V _ _).symm.trans
        ((congrArg (ForgetEnrichment.homTo V) (IsIso.inv_hom_id (α.homApp X))).trans
          (ForgetEnrichment.homTo_id V _))
    have hbY : eHomComp V (α.app Y) bY = eId V (F.obj Y) :=
      (homTo_comp_eq_eHomComp V _ _).symm.trans
        ((congrArg (ForgetEnrichment.homTo V) (IsIso.hom_inv_id (α.homApp Y))).trans
          (ForgetEnrichment.homTo_id V _))
    have h := congrArg
      (· ≫ eWhiskerRight V bX (G.obj Y) ≫ eWhiskerLeft V (G.obj X) bY) (α.naturality X Y)
    have hL : F.map X Y ≫ eWhiskerLeft V (F.obj X) (α.app Y) ≫
        eWhiskerRight V bX (G.obj Y) ≫ eWhiskerLeft V (G.obj X) bY =
        F.map X Y ≫ eWhiskerRight V bX (F.obj Y) := by
      rw [← eWhisker_exchange V bX bY, ← Category.assoc (eWhiskerLeft V (F.obj X) (α.app Y)),
        ← eWhiskerLeft_eHomComp, hbY, eWhiskerLeft_eId, Category.id_comp]
    have hR : G.map X Y ≫ eWhiskerRight V (α.app X) (G.obj Y) ≫
        eWhiskerRight V bX (G.obj Y) ≫ eWhiskerLeft V (G.obj X) bY =
        G.map X Y ≫ eWhiskerLeft V (G.obj X) bY := by
      rw [← Category.assoc (eWhiskerRight V (α.app X) (G.obj Y)),
        ← eWhiskerRight_eHomComp, hbX, eWhiskerRight_eId, Category.id_comp]
    simp only [Category.assoc] at h
    exact (hR.symm.trans h.symm).trans hL

/-- `homApp` of `invOfIsIso α` at `X` is `inv (α.homApp X)`. -/
@[simp, grind =] lemma invOfIsIso_homApp {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    [∀ X : C, IsIso (α.homApp X)] (X : C) : (invOfIsIso α).homApp X = inv (α.homApp X) := rfl

/-- Left inverse identity `α.vcomp (invOfIsIso α) = id F`. -/
@[simp] lemma vcomp_invOfIsIso {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    [∀ X : C, IsIso (α.homApp X)] : α.vcomp (invOfIsIso α) = id F := by
  ext X; apply eHomComp_injective_homOf V; dsimp only [vcomp_app, id_app]
  rw [homOf_eHomComp, ← homApp_def, ← homApp_def, invOfIsIso_homApp, IsIso.hom_inv_id]
  exact (id_homApp F X).symm

/-- Right inverse identity `(invOfIsIso α).vcomp α = id G`. -/
@[simp] lemma invOfIsIso_vcomp {F G : EnrichedFunctor V C D} (α : EnrichedVNatTrans V F G)
    [∀ X : C, IsIso (α.homApp X)] : (invOfIsIso α).vcomp α = id G := by
  ext X; apply eHomComp_injective_homOf V; dsimp only [vcomp_app, id_app]
  rw [homOf_eHomComp, ← homApp_def, ← homApp_def, invOfIsIso_homApp, IsIso.inv_hom_id]
  exact (id_homApp G X).symm

end EnrichedVNatTrans

end EnrichedVNatTrans

/-! ### Enriched Adjunctions and Kelly's Hom-Object Characterization -/

section EnrichedAdjunction

variable (V : Type v) [Category.{w} V] [MonoidalCategory V]
variable {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
variable {E : Type u₃} [EnrichedCategory V E]

/-- A `V`-enriched adjunction `F ⊣_V G` in algebraic unit–counit form. -/
@[ext]
structure EnrichedAdjunction (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C) where
  /-- The unit `V`-natural transformation `Id_C ⇒ F.comp V G`. -/
  unit : EnrichedVNatTrans V (EnrichedFunctor.id V C) (F.comp V G)
  /-- The counit `V`-natural transformation `G.comp V F ⇒ Id_D`. -/
  counit : EnrichedVNatTrans V (G.comp V F) (EnrichedFunctor.id V D)
  /-- Left triangle identity `eHomComp V (F(unit_X)) (counit_{F X}) = eId V (F.obj X)`. -/
  left_triangle (X : C) :
    eHomComp V (unit.app X ≫ F.map X (G.obj (F.obj X))) (counit.app (F.obj X)) =
      eId V (F.obj X) := by cat_disch
  /-- Right triangle identity `eHomComp V (unit_{G Y}) (G(counit_Y)) = eId V (G.obj Y)`. -/
  right_triangle (Y : D) :
    eHomComp V (unit.app (G.obj Y)) (counit.app Y ≫ G.map (F.obj (G.obj Y)) Y) =
      eId V (G.obj Y) := by cat_disch

attribute [simp] EnrichedAdjunction.left_triangle EnrichedAdjunction.right_triangle

/-- A hom-object `V`-adjunction between `F : EnrichedFunctor V C D` and `G : EnrichedFunctor V D C`
(Kelly 1982, §1.11). -/
@[ext]
structure EnrichedHomAdjunction (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C) where
  /-- The enriched hom-object isomorphism `(F.obj X ⟶[V] Y) ≅ (X ⟶[V] G.obj Y)` in `V`. -/
  homIso (X : C) (Y : D) : (F.obj X ⟶[V] Y) ≅ (X ⟶[V] G.obj Y)
  /-- Right `V`-naturality of `homIso` across `Y, Y' : D`. -/
  naturality_right (X : C) (Y Y' : D) :
    eComp V (F.obj X) Y Y' ≫ (homIso X Y').hom =
      ((homIso X Y).hom ⊗ₘ G.map Y Y') ≫ eComp V X (G.obj Y) (G.obj Y') := by cat_disch
  /-- Left `V`-naturality of `homIso` across `X', X : C`. -/
  naturality_left (X' X : C) (Y : D) :
    F.map X' X ▷ (F.obj X ⟶[V] Y) ≫ eComp V (F.obj X') (F.obj X) Y ≫ (homIso X' Y).hom =
      (X' ⟶[V] X) ◁ (homIso X Y).hom ≫ eComp V X' X (G.obj Y) := by cat_disch

attribute [reassoc] EnrichedHomAdjunction.naturality_right EnrichedHomAdjunction.naturality_left

namespace EnrichedAdjunction

variable {V}

/-- Left triangle law in `ForgetEnrichment V D`. -/
@[reassoc] lemma left_triangle_homApp {F : EnrichedFunctor V C D}
    {G : EnrichedFunctor V D C} (adj : EnrichedAdjunction V F G) (X : C) :
    F.forget.map (adj.unit.homApp X) ≫ adj.counit.homApp (F.obj X) =
      𝟙 (ForgetEnrichment.of V (F.obj X)) :=
  (homOf_eHomComp V _ _).symm.trans ((congrArg (ForgetEnrichment.homOf V)
    (adj.left_triangle X)).trans (ForgetEnrichment.homTo_id V _).symm)

/-- Right triangle law in `ForgetEnrichment V C`. -/
@[reassoc] lemma right_triangle_homApp {F : EnrichedFunctor V C D}
    {G : EnrichedFunctor V D C} (adj : EnrichedAdjunction V F G) (Y : D) :
    adj.unit.homApp (G.obj Y) ≫ G.forget.map (adj.counit.homApp Y) =
      𝟙 (ForgetEnrichment.of V (G.obj Y)) :=
  (homOf_eHomComp V _ _).symm.trans ((congrArg (ForgetEnrichment.homOf V)
    (adj.right_triangle Y)).trans (ForgetEnrichment.homTo_id V _).symm)

variable (C) in
/-- The identity `V`-enriched adjunction `EnrichedFunctor.id V C ⊣_V EnrichedFunctor.id V C`. -/
def id :
    EnrichedAdjunction V (EnrichedFunctor.id V C) (EnrichedFunctor.id V C) where
  unit :=
    { app X := eId V X
      naturality X Y := by
        dsimp [EnrichedFunctor.id, EnrichedFunctor.comp]
        rw [Category.id_comp, Category.id_comp, eWhiskerLeft_eId, eWhiskerRight_eId,
          Category.id_comp] }
  counit :=
    { app X := eId V X
      naturality X Y := by
        dsimp [EnrichedFunctor.id, EnrichedFunctor.comp]
        rw [Category.id_comp, Category.id_comp, eWhiskerLeft_eId, eWhiskerRight_eId,
          Category.id_comp] }
  left_triangle X := by
    change eHomComp V (eId V X ≫ 𝟙 (X ⟶[V] X)) (eId V X) = eId V X
    rw [Category.comp_id, eHomComp_eId_left]
  right_triangle Y := by
    change eHomComp V (eId V Y) (eId V Y ≫ 𝟙 (Y ⟶[V] Y)) = eId V Y
    rw [Category.comp_id, eHomComp_eId_left]

/-- Transport a `V`-enriched adjunction along a lax monoidal functor `L : V ⥤ W`. -/
def transport {W : Type v'} [Category.{w'} W] [MonoidalCategory W] (L : V ⥤ W) [L.LaxMonoidal]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) :
    EnrichedAdjunction W (F.transport L) (G.transport L) where
  unit :=
    { app X := let x : C := X; Functor.LaxMonoidal.ε L ≫ L.map (adj.unit.app x)
      naturality X Y := by
        let x : C := X; let y : C := Y
        have h := (adj.unit.transport L).naturality X Y
        have hid : ((EnrichedFunctor.id V C).transport L).map X Y =
          (EnrichedFunctor.id W (TransportEnrichment L C)).map X Y := L.map_id (x ⟶[V] y)
        have hcomp : ((F.comp V G).transport L).map X Y =
          ((F.transport L).comp W (G.transport L)).map X Y :=
          L.map_comp (F.map x y) (G.map (F.obj x) (F.obj y))
        exact (congrArg (· ≫ _) hid.symm).trans (h.trans (congrArg (· ≫ _) hcomp)) }
  counit :=
    { app Y := let y : D := Y; Functor.LaxMonoidal.ε L ≫ L.map (adj.counit.app y)
      naturality X Y := by
        let x : D := X; let y : D := Y
        have h := (adj.counit.transport L).naturality X Y
        have hid : ((EnrichedFunctor.id V D).transport L).map X Y =
          (EnrichedFunctor.id W (TransportEnrichment L D)).map X Y := L.map_id (x ⟶[V] y)
        have hcomp : ((G.comp V F).transport L).map X Y =
          ((G.transport L).comp W (F.transport L)).map X Y :=
          L.map_comp (G.map x y) (F.map (G.obj x) (G.obj y))
        exact (congrArg (· ≫ _) hcomp.symm).trans (h.trans (congrArg (· ≫ _) hid)) }
  left_triangle X := by
    let x : C := X
    have hmap : (Functor.LaxMonoidal.ε L ≫ L.map (adj.unit.app x)) ≫
        L.map (F.map x (G.obj (F.obj x))) =
        Functor.LaxMonoidal.ε L ≫ L.map (adj.unit.app x ≫ F.map x (G.obj (F.obj x))) :=
      (Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.ε L ≫ ·) (L.map_comp _ _).symm)
    exact (congrArg (fun u ↦ @eHomComp W _ _ (TransportEnrichment L D) _
        (F.obj x) (F.obj (G.obj (F.obj x))) (F.obj x) u
        (Functor.LaxMonoidal.ε L ≫ L.map (adj.counit.app (F.obj x)))) hmap).trans
      ((laxMonoidal_eHomComp V L (C := D) _ _).trans
        (congrArg (Functor.LaxMonoidal.ε L ≫ L.map ·) (adj.left_triangle x)))
  right_triangle Y := by
    let y : D := Y
    have hmap : (Functor.LaxMonoidal.ε L ≫ L.map (adj.counit.app y)) ≫
        L.map (G.map (F.obj (G.obj y)) y) =
        Functor.LaxMonoidal.ε L ≫ L.map (adj.counit.app y ≫ G.map (F.obj (G.obj y)) y) :=
      (Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.ε L ≫ ·) (L.map_comp _ _).symm)
    exact (congrArg (fun v ↦ @eHomComp W _ _ (TransportEnrichment L C) _
        (G.obj y) (G.obj (F.obj (G.obj y))) (G.obj y)
        (Functor.LaxMonoidal.ε L ≫ L.map (adj.unit.app (G.obj y))) v) hmap).trans
      ((laxMonoidal_eHomComp V L (C := C) _ _).trans
        (congrArg (Functor.LaxMonoidal.ε L ≫ L.map ·) (adj.right_triangle y)))

/-- Underlying ordinary adjunction `F.forget ⊣ G.forget` on `ForgetEnrichment`. -/
def toForgetAdjunction {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) : F.forget ⊣ G.forget :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app X := adj.unit.homApp (ForgetEnrichment.to V X)
          naturality {_ _} f := by
            have h := adj.unit.toForgetNatTrans.naturality f
            dsimp [EnrichedFunctor.forget, EnrichedFunctor.id, EnrichedFunctor.comp] at h ⊢
            rwa [Category.comp_id, ← Category.assoc] at h }
      counit :=
        { app Y := adj.counit.homApp (ForgetEnrichment.to V Y)
          naturality {_ _} g := by
            have h := adj.counit.toForgetNatTrans.naturality g
            dsimp [EnrichedFunctor.forget, EnrichedFunctor.id, EnrichedFunctor.comp] at h ⊢
            rwa [Category.comp_id, ← Category.assoc] at h }
      left_triangle := by
        ext X; dsimp
        exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
          (adj.left_triangle_homApp (ForgetEnrichment.to V X))
      right_triangle := by
        ext Y; dsimp
        exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
          (adj.right_triangle_homApp (ForgetEnrichment.to V Y)) }

/-- Unit component of `adj.toForgetAdjunction` at `ForgetEnrichment.of V X`. -/
@[simp, grind =] lemma toForgetAdjunction_unit_app {F : EnrichedFunctor V C D}
    {G : EnrichedFunctor V D C} (adj : EnrichedAdjunction V F G) (X : C) :
    adj.toForgetAdjunction.unit.app (ForgetEnrichment.of V X) = adj.unit.homApp X := rfl

/-- Counit component of `adj.toForgetAdjunction` at `ForgetEnrichment.of V Y`. -/
@[simp, grind =] lemma toForgetAdjunction_counit_app {F : EnrichedFunctor V C D}
    {G : EnrichedFunctor V D C} (adj : EnrichedAdjunction V F G) (Y : D) :
    adj.toForgetAdjunction.counit.app (ForgetEnrichment.of V Y) = adj.counit.homApp Y := rfl

/-- Enriched hom-object isomorphism `(F.obj X ⟶[V] Y) ≅ (X ⟶[V] G.obj Y)` of `adj`. -/
def homIso {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) (X : C) (Y : D) : (F.obj X ⟶[V] Y) ≅ (X ⟶[V] G.obj Y) where
  hom := G.map (F.obj X) Y ≫ eWhiskerRight V (adj.unit.app X) (G.obj Y)
  inv := F.map X (G.obj Y) ≫ eWhiskerLeft V (F.obj X) (adj.counit.app Y)
  hom_inv_id := by
    let uX : 𝟙_ V ⟶ (X ⟶[V] G.obj (F.obj X)) := adj.unit.app X
    let cY : 𝟙_ V ⟶ (F.obj (G.obj Y) ⟶[V] Y) := adj.counit.app Y
    let cFX : 𝟙_ V ⟶ (F.obj (G.obj (F.obj X)) ⟶[V] F.obj X) := adj.counit.app (F.obj X)
    change (G.map (F.obj X) Y ≫ eWhiskerRight V uX (G.obj Y)) ≫
      (F.map X (G.obj Y) ≫ eWhiskerLeft V (F.obj X) cY) = 𝟙 (F.obj X ⟶[V] Y)
    rw [Category.assoc, F.eWhiskerRight_map_assoc, ← eWhisker_exchange]
    have hnat : (G.map (F.obj X) Y ≫ F.map (G.obj (F.obj X)) (G.obj Y)) ≫
        eWhiskerLeft V (F.obj (G.obj (F.obj X))) cY = eWhiskerRight V cFX Y := by
      have h := adj.counit.naturality (F.obj X) Y
      dsimp [EnrichedFunctor.comp, EnrichedFunctor.id] at h; rwa [Category.id_comp] at h
    rw [← Category.assoc (F.map _ _), ← Category.assoc (G.map _ _), ← Category.assoc,
      hnat, ← eWhiskerRight_eHomComp]
    have htri : eHomComp V (uX ≫ F.map X (G.obj (F.obj X))) cFX = eId V (F.obj X) :=
      adj.left_triangle X
    rw [htri, eWhiskerRight_eId]
  inv_hom_id := by
    let uX : 𝟙_ V ⟶ (X ⟶[V] G.obj (F.obj X)) := adj.unit.app X
    let cY : 𝟙_ V ⟶ (F.obj (G.obj Y) ⟶[V] Y) := adj.counit.app Y
    let uGY : 𝟙_ V ⟶ (G.obj Y ⟶[V] G.obj (F.obj (G.obj Y))) := adj.unit.app (G.obj Y)
    change (F.map X (G.obj Y) ≫ eWhiskerLeft V (F.obj X) cY) ≫
      (G.map (F.obj X) Y ≫ eWhiskerRight V uX (G.obj Y)) = 𝟙 (X ⟶[V] G.obj Y)
    rw [Category.assoc, G.eWhiskerLeft_map_assoc, eWhisker_exchange]
    have hnat : (F.map X (G.obj Y) ≫ G.map (F.obj X) (F.obj (G.obj Y))) ≫
        eWhiskerRight V uX (G.obj (F.obj (G.obj Y))) = eWhiskerLeft V X uGY := by
      have h := (adj.unit.naturality X (G.obj Y)).symm
      dsimp [EnrichedFunctor.comp, EnrichedFunctor.id] at h; rwa [Category.id_comp] at h
    rw [← Category.assoc (G.map _ _), ← Category.assoc (F.map _ _), ← Category.assoc,
      hnat, ← eWhiskerLeft_eHomComp]
    have htri : eHomComp V uGY (cY ≫ G.map (F.obj (G.obj Y)) Y) = eId V (G.obj Y) :=
      adj.right_triangle Y
    rw [htri, eWhiskerLeft_eId]

/-- Forward morphism of `adj.homIso X Y`. -/
@[simp, grind =] lemma homIso_hom {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) (X : C) (Y : D) :
    (adj.homIso X Y).hom = G.map (F.obj X) Y ≫ eWhiskerRight V (adj.unit.app X) (G.obj Y) := rfl

/-- Inverse morphism of `adj.homIso X Y`. -/
@[simp, grind =] lemma homIso_inv {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) (X : C) (Y : D) :
    (adj.homIso X Y).inv = F.map X (G.obj Y) ≫ eWhiskerLeft V (F.obj X) (adj.counit.app Y) := rfl

/-- Promote `adj : EnrichedAdjunction V F G` to `EnrichedHomAdjunction V F G`. -/
def toHomAdjunction {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) : EnrichedHomAdjunction V F G where
  homIso := adj.homIso
  naturality_right X Y Y' := by
    let uX : 𝟙_ V ⟶ (X ⟶[V] G.obj (F.obj X)) := adj.unit.app X
    change eComp V (F.obj X) Y Y' ≫ G.map (F.obj X) Y' ≫ eWhiskerRight V uX (G.obj Y') =
      ((G.map (F.obj X) Y ≫ eWhiskerRight V uX (G.obj Y)) ⊗ₘ G.map Y Y') ≫
        eComp V X (G.obj Y) (G.obj Y')
    have h : (G.map (F.obj X) Y ≫ eWhiskerRight V uX (G.obj Y)) ⊗ₘ G.map Y Y' =
        (G.map (F.obj X) Y ⊗ₘ G.map Y Y') ≫
          eWhiskerRight V uX (G.obj Y) ▷ (G.obj Y ⟶[V] G.obj Y') := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rw [reassoc_of% h, ← eComp_eWhiskerRight, ← G.map_comp_assoc]
  naturality_left X' X Y := by
    let uX' : 𝟙_ V ⟶ (X' ⟶[V] G.obj (F.obj X')) := adj.unit.app X'
    let uX : 𝟙_ V ⟶ (X ⟶[V] G.obj (F.obj X)) := adj.unit.app X
    change F.map X' X ▷ (F.obj X ⟶[V] Y) ≫ eComp V (F.obj X') (F.obj X) Y ≫
        G.map (F.obj X') Y ≫ eWhiskerRight V uX' (G.obj Y) =
      (X' ⟶[V] X) ◁ (G.map (F.obj X) Y ≫ eWhiskerRight V uX (G.obj Y)) ≫
        eComp V X' X (G.obj Y)
    rw [G.map_comp_assoc]
    have h1 : F.map X' X ▷ (F.obj X ⟶[V] Y) ≫
        (G.map (F.obj X') (F.obj X) ⊗ₘ G.map (F.obj X) Y) =
        (F.map X' X ≫ G.map (F.obj X') (F.obj X)) ⊗ₘ G.map (F.obj X) Y := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [reassoc_of% h1, eComp_eWhiskerRight]
    have h2 : ((F.map X' X ≫ G.map (F.obj X') (F.obj X)) ⊗ₘ G.map (F.obj X) Y) ≫
        eWhiskerRight V uX' (G.obj (F.obj X)) ▷ (G.obj (F.obj X) ⟶[V] G.obj Y) =
        (F.map X' X ≫ G.map (F.obj X') (F.obj X) ≫ eWhiskerRight V uX' (G.obj (F.obj X))) ⊗ₘ
          G.map (F.obj X) Y := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
    rw [reassoc_of% h2]
    have hnat : eWhiskerLeft V X' uX =
        F.map X' X ≫ G.map (F.obj X') (F.obj X) ≫ eWhiskerRight V uX' (G.obj (F.obj X)) := by
      have h := adj.unit.naturality X' X
      dsimp [EnrichedFunctor.id, EnrichedFunctor.comp] at h
      rwa [Category.id_comp, Category.assoc] at h
    rw [← hnat]
    have h3 : (eWhiskerLeft V X' uX ⊗ₘ G.map (F.obj X) Y) =
        (X' ⟶[V] X) ◁ G.map (F.obj X) Y ≫
          eWhiskerLeft V X' uX ▷ (G.obj (F.obj X) ⟶[V] G.obj Y) := by
      rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id]
    rw [reassoc_of% h3, eWhiskerLeft_whiskerRight_eComp V X' uX (G.obj Y),
      ← MonoidalCategory.whiskerLeft_comp_assoc]

end EnrichedAdjunction

namespace EnrichedHomAdjunction

variable {V}

/-- Composition of hom-object `V`-adjunctions `F₁ ⊣_V G₁` and `F₂ ⊣_V G₂`. -/
def comp {F₁ : EnrichedFunctor V C D} {G₁ : EnrichedFunctor V D C}
    {F₂ : EnrichedFunctor V D E} {G₂ : EnrichedFunctor V E D}
    (hadj₁ : EnrichedHomAdjunction V F₁ G₁) (hadj₂ : EnrichedHomAdjunction V F₂ G₂) :
    EnrichedHomAdjunction V (F₁.comp V F₂) (G₂.comp V G₁) where
  homIso X Z := hadj₂.homIso (F₁.obj X) Z ≪≫ hadj₁.homIso X (G₂.obj Z)
  naturality_right X Z Z' := by
    dsimp [EnrichedFunctor.comp]
    rw [hadj₂.naturality_right_assoc, hadj₁.naturality_right, tensorHom_comp_tensorHom_assoc]
  naturality_left X' X Z := by
    dsimp [EnrichedFunctor.comp]
    rw [comp_whiskerRight_assoc, hadj₂.naturality_left_assoc,
      ← whisker_exchange_assoc, hadj₁.naturality_left, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- Inverse naturality of `hadj.homIso` in `X`. -/
@[reassoc]
lemma inv_naturality_left {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (hadj : EnrichedHomAdjunction V F G) (X' X : C) (Y : D) :
    eComp V X' X (G.obj Y) ≫ (hadj.homIso X' Y).inv =
      (F.map X' X ⊗ₘ (hadj.homIso X Y).inv) ≫ eComp V (F.obj X') (F.obj X) Y := by
  rw [← cancel_mono (hadj.homIso X' Y).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    tensorHom_def'_assoc, Category.assoc, Category.assoc, hadj.naturality_left,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- Inverse naturality of `hadj.homIso` in `Y`. -/
@[reassoc]
lemma inv_naturality_right {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (hadj : EnrichedHomAdjunction V F G) (X : C) (Y Y' : D) :
    (X ⟶[V] G.obj Y) ◁ G.map Y Y' ≫ eComp V X (G.obj Y) (G.obj Y') ≫ (hadj.homIso X Y').inv =
      (hadj.homIso X Y).inv ▷ (Y ⟶[V] Y') ≫ eComp V (F.obj X) Y Y' := by
  rw [← cancel_mono (hadj.homIso X Y').hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, hadj.naturality_right, tensorHom_def_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Express `(hadj.homIso X Y).hom` in terms of `G.map` and the unit component at `X`. -/
lemma homIso_hom_eq {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (hadj : EnrichedHomAdjunction V F G) (X : C) (Y : D) :
    (hadj.homIso X Y).hom =
      G.map (F.obj X) Y ≫ eWhiskerRight V (eId V (F.obj X) ≫ (hadj.homIso X (F.obj X)).hom)
        (G.obj Y) := by
  calc (hadj.homIso X Y).hom
    _ = (λ_ (F.obj X ⟶[V] Y)).inv ≫ eId V (F.obj X) ▷ (F.obj X ⟶[V] Y) ≫
          eComp V (F.obj X) (F.obj X) Y ≫ (hadj.homIso X Y).hom := by rw [e_id_comp_assoc]
    _ = (λ_ (F.obj X ⟶[V] Y)).inv ≫ eId V (F.obj X) ▷ (F.obj X ⟶[V] Y) ≫
          ((hadj.homIso X (F.obj X)).hom ⊗ₘ G.map (F.obj X) Y) ≫
          eComp V X (G.obj (F.obj X)) (G.obj Y) := by rw [hadj.naturality_right]
    _ = G.map (F.obj X) Y ≫ eWhiskerRight V (eId V (F.obj X) ≫ (hadj.homIso X (F.obj X)).hom)
          (G.obj Y) := by
        dsimp [eWhiskerRight]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          comp_whiskerRight_assoc, ← tensorHom_def_assoc]

/-- Express `(hadj.homIso X Y).inv` in terms of `F.map` and the counit component at `Y`. -/
lemma homIso_inv_eq {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (hadj : EnrichedHomAdjunction V F G) (X : C) (Y : D) :
    (hadj.homIso X Y).inv =
      F.map X (G.obj Y) ≫ eWhiskerLeft V (F.obj X)
        (eId V (G.obj Y) ≫ (hadj.homIso (G.obj Y) Y).inv) := by
  calc (hadj.homIso X Y).inv
    _ = (ρ_ (X ⟶[V] G.obj Y)).inv ≫ (X ⟶[V] G.obj Y) ◁ eId V (G.obj Y) ≫
          eComp V X (G.obj Y) (G.obj Y) ≫ (hadj.homIso X Y).inv := by rw [e_comp_id_assoc]
    _ = (ρ_ (X ⟶[V] G.obj Y)).inv ≫ (X ⟶[V] G.obj Y) ◁ eId V (G.obj Y) ≫
          (F.map X (G.obj Y) ⊗ₘ (hadj.homIso (G.obj Y) Y).inv) ≫
          eComp V (F.obj X) (F.obj (G.obj Y)) Y := by rw [hadj.inv_naturality_left]
    _ = F.map X (G.obj Y) ≫ eWhiskerLeft V (F.obj X)
          (eId V (G.obj Y) ≫ (hadj.homIso (G.obj Y) Y).inv) := by
        dsimp [eWhiskerLeft]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          MonoidalCategory.whiskerLeft_comp_assoc, ← tensorHom_def'_assoc]

/-- Reconstruct an algebraic `EnrichedAdjunction V F G` from `EnrichedHomAdjunction V F G`. -/
def toEnrichedAdjunction {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (hadj : EnrichedHomAdjunction V F G) : EnrichedAdjunction V F G where
  unit :=
    { app X := eId V (F.obj X) ≫ (hadj.homIso X (F.obj X)).hom
      naturality X Y := by
        dsimp [EnrichedFunctor.id, EnrichedFunctor.comp]
        rw [Category.id_comp, Category.assoc, ← hadj.homIso_hom_eq X (F.obj Y)]
        dsimp [eWhiskerLeft]
        rw [MonoidalCategory.whiskerLeft_comp_assoc, ← hadj.naturality_left,
          whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id_assoc] }
  counit :=
    { app Y := eId V (G.obj Y) ≫ (hadj.homIso (G.obj Y) Y).inv
      naturality X Y := by
        dsimp [EnrichedFunctor.id, EnrichedFunctor.comp]
        rw [Category.id_comp, Category.assoc, ← hadj.homIso_inv_eq (G.obj X) Y]
        dsimp [eWhiskerRight]
        rw [comp_whiskerRight_assoc, ← hadj.inv_naturality_right, ← whisker_exchange_assoc,
          ← leftUnitor_inv_naturality_assoc, e_id_comp_assoc] }
  left_triangle X := by
    change eHomComp V
      ((eId V (F.obj X) ≫ (hadj.homIso X (F.obj X)).hom) ≫ F.map X (G.obj (F.obj X)))
      (eId V (G.obj (F.obj X)) ≫ (hadj.homIso (G.obj (F.obj X)) (F.obj X)).inv) = eId V (F.obj X)
    rw [← eWhiskerLeft_comp_from_unit, Category.assoc, Category.assoc,
      ← hadj.homIso_inv_eq X (F.obj X), Iso.hom_inv_id, Category.comp_id]
  right_triangle Y := by
    change eHomComp V (eId V (F.obj (G.obj Y)) ≫ (hadj.homIso (G.obj Y) (F.obj (G.obj Y))).hom)
      ((eId V (G.obj Y) ≫ (hadj.homIso (G.obj Y) Y).inv) ≫ G.map (F.obj (G.obj Y)) Y) =
      eId V (G.obj Y)
    rw [← eWhiskerRight_comp_from_unit, Category.assoc, Category.assoc,
      ← hadj.homIso_hom_eq (G.obj Y) Y, Iso.inv_hom_id, Category.comp_id]

end EnrichedHomAdjunction

/-- Kelly's Theorem 1.11: algebraic unit–counit `V`-enriched adjunctions correspond bijectively
to `V`-natural hom-object isomorphisms `EnrichedHomAdjunction V F G`. -/
def EnrichedAdjunction.equivHomAdjunction (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C) :
    EnrichedAdjunction V F G ≃ EnrichedHomAdjunction V F G where
  toFun := EnrichedAdjunction.toHomAdjunction
  invFun := EnrichedHomAdjunction.toEnrichedAdjunction
  left_inv adj := by
    ext X
    · let uX : 𝟙_ V ⟶ (X ⟶[V] G.obj (F.obj X)) := adj.unit.app X
      change eId V (F.obj X) ≫ (G.map (F.obj X) (F.obj X) ≫
        eWhiskerRight V uX (G.obj (F.obj X))) = uX
      rw [← Category.assoc, G.map_id, eWhiskerRight_comp_from_unit, eHomComp_eId_right]
    · let cX : 𝟙_ V ⟶ (F.obj (G.obj X) ⟶[V] X) := adj.counit.app X
      change eId V (G.obj X) ≫ (F.map (G.obj X) (G.obj X) ≫
        eWhiskerLeft V (F.obj (G.obj X)) cX) = cX
      rw [← Category.assoc, F.map_id, eWhiskerLeft_comp_from_unit, eHomComp_eId_left]
  right_inv hadj := by
    ext X Y
    dsimp [EnrichedAdjunction.toHomAdjunction, EnrichedHomAdjunction.toEnrichedAdjunction,
      EnrichedAdjunction.homIso]
    exact (hadj.homIso_hom_eq X Y).symm

variable {V} in
/-- Composition of `V`-enriched adjunctions `F₁ ⊣_V G₁` and `F₂ ⊣_V G₂`. -/
def EnrichedAdjunction.comp
    {F₁ : EnrichedFunctor V C D} {G₁ : EnrichedFunctor V D C}
    {F₂ : EnrichedFunctor V D E} {G₂ : EnrichedFunctor V E D}
    (adj₁ : EnrichedAdjunction V F₁ G₁) (adj₂ : EnrichedAdjunction V F₂ G₂) :
    EnrichedAdjunction V (F₁.comp V F₂) (G₂.comp V G₁) :=
  (adj₁.toHomAdjunction.comp adj₂.toHomAdjunction).toEnrichedAdjunction
end EnrichedAdjunction

/-! ### Enriched Monads, Enriched Monad Morphisms, and Underlying Monad Functors -/
section EnrichedMonad
variable (V : Type v) [Category.{w} V] [MonoidalCategory V] (C : Type u) [EnrichedCategory V C]

/-- A `V`-enriched monad on a `V`-category `C` over a monoidal category `V`. -/
structure EnrichedMonad extends EnrichedFunctor V C C where
  /-- The unit `V`-natural transformation `Id_C ⇒ T`. -/
  η : EnrichedVNatTrans V (EnrichedFunctor.id V C) toEnrichedFunctor
  /-- The multiplication `V`-natural transformation `T ∘_V T ⇒ T`. -/
  μ : EnrichedVNatTrans V (toEnrichedFunctor.comp V toEnrichedFunctor) toEnrichedFunctor
  /-- Left unit law `eHomComp V (η_{T X}) (μ_X) = eId V (T X)`. -/
  left_unit (X : C) : eHomComp V (η.app (obj X)) (μ.app X) = eId V (obj X) := by cat_disch
  /-- Right unit law `eHomComp V (T(η_X)) (μ_X) = eId V (T X)`. -/
  right_unit (X : C) :
    eHomComp V (η.app X ≫ map X (obj X)) (μ.app X) = eId V (obj X) := by cat_disch
  /-- Associativity law `eHomComp V (T(μ_X)) (μ_X) = eHomComp V (μ_{T X}) (μ_X)`. -/
  assoc (X : C) :
    eHomComp V (μ.app X ≫ map (obj (obj X)) (obj X)) (μ.app X) =
      eHomComp V (μ.app (obj X)) (μ.app X) := by cat_disch
attribute [simp] EnrichedMonad.left_unit EnrichedMonad.right_unit
variable {V C}
namespace EnrichedMonad

/-- Extensionality for `EnrichedMonad V C`. -/
@[ext (iff := false)]
lemma ext {T₁ T₂ : EnrichedMonad V C} (hF : T₁.toEnrichedFunctor = T₂.toEnrichedFunctor)
    (hη : ∀ X : C, T₁.η.app X ≫ eqToHom (by rw [EnrichedFunctor.congr_obj hF X]) = T₂.η.app X)
    (hμ : ∀ X : C, T₁.μ.app X ≫ eqToHom (by rw [hF]) = T₂.μ.app X) : T₁ = T₂ := by
  rcases T₁ with ⟨F₁, η₁, μ₁, _, _, _⟩; rcases T₂ with ⟨F₂, η₂, μ₂, _, _, _⟩
  dsimp at hF; subst hF; congr
  · ext X; simpa using hη X
  · ext X; simpa using hμ X

/-- Left unit law in `ForgetEnrichment V C`. -/
@[reassoc] lemma left_unit_homApp (T : EnrichedMonad V C) (X : C) :
    T.η.homApp (T.obj X) ≫ T.μ.homApp X = 𝟙 (ForgetEnrichment.of V (T.obj X)) :=
  (homOf_eHomComp V _ _).symm.trans ((congrArg (ForgetEnrichment.homOf V) (T.left_unit X)).trans
    (ForgetEnrichment.homTo_id V _).symm)

/-- Right unit law in `ForgetEnrichment V C`. -/
@[reassoc] lemma right_unit_homApp (T : EnrichedMonad V C) (X : C) :
    T.toEnrichedFunctor.forget.map (T.η.homApp X) ≫ T.μ.homApp X =
      𝟙 (ForgetEnrichment.of V (T.obj X)) :=
  (homOf_eHomComp V _ _).symm.trans ((congrArg (ForgetEnrichment.homOf V) (T.right_unit X)).trans
    (ForgetEnrichment.homTo_id V _).symm)

/-- Associativity law in `ForgetEnrichment V C`. -/
@[reassoc] lemma assoc_homApp (T : EnrichedMonad V C) (X : C) :
    T.toEnrichedFunctor.forget.map (T.μ.homApp X) ≫ T.μ.homApp X =
      T.μ.homApp (T.obj X) ≫ T.μ.homApp X :=
  (homOf_eHomComp V _ _).symm.trans
    ((congrArg (ForgetEnrichment.homOf V) (T.assoc X)).trans (homOf_eHomComp V _ _))

variable (V C) in
/-- The identity `V`-enriched monad on `C`. -/
def id : EnrichedMonad V C where
  toEnrichedFunctor := EnrichedFunctor.id V C
  η := EnrichedVNatTrans.id (EnrichedFunctor.id V C)
  μ :=
    { app X := eId V X
      naturality X Y := by
        dsimp [EnrichedFunctor.id, EnrichedFunctor.comp]
        rw [Category.id_comp, Category.id_comp, eWhiskerLeft_eId, eWhiskerRight_eId,
          Category.id_comp] }
  left_unit X := eHomComp_eId_left V (eId V X)
  right_unit X := by
    change eHomComp V (eId V X ≫ 𝟙 (X ⟶[V] X)) (eId V X) = eId V X
    rw [Category.comp_id, eHomComp_eId_left]
  assoc X := by
    change eHomComp V (eId V X ≫ 𝟙 (X ⟶[V] X)) (eId V X) = eHomComp V (eId V X) (eId V X)
    rw [Category.comp_id]

variable (V C) in
/-- Object action of `EnrichedMonad.id V C`. -/
@[simp, grind =] lemma id_obj (X : C) : (EnrichedMonad.id V C).obj X = X := rfl

variable (V C) in
/-- Hom-object action of `EnrichedMonad.id V C`. -/
@[simp, grind =] lemma id_map (X Y : C) : (EnrichedMonad.id V C).map X Y = 𝟙 (X ⟶[V] Y) := rfl

/-- Transport a `V`-enriched monad along a lax monoidal functor `L : V ⥤ W`. -/
def transport {W : Type v'} [Category.{w'} W] [MonoidalCategory W] (L : V ⥤ W) [L.LaxMonoidal]
    (T : EnrichedMonad V C) : EnrichedMonad W (TransportEnrichment L C) where
  toEnrichedFunctor := T.toEnrichedFunctor.transport L
  η :=
    { app X := let x : C := X; Functor.LaxMonoidal.ε L ≫ L.map (T.η.app x)
      naturality X Y := by
        let x : C := X; let y : C := Y
        have h := (T.η.transport L).naturality X Y
        have hid : ((EnrichedFunctor.id V C).transport L).map X Y =
          (EnrichedFunctor.id W (TransportEnrichment L C)).map X Y := L.map_id (x ⟶[V] y)
        exact (congrArg (· ≫ _) hid.symm).trans h }
  μ :=
    { app X := let x : C := X; Functor.LaxMonoidal.ε L ≫ L.map (T.μ.app x)
      naturality X Y := by
        let x : C := X; let y : C := Y
        have h := (T.μ.transport L).naturality X Y
        have hcomp : ((T.toEnrichedFunctor.comp V T.toEnrichedFunctor).transport L).map X Y =
          ((T.toEnrichedFunctor.transport L).comp W (T.toEnrichedFunctor.transport L)).map X Y :=
          L.map_comp (T.map x y) (T.map (T.obj x) (T.obj y))
        exact (congrArg (· ≫ _) hcomp.symm).trans h }
  left_unit X := by
    let x : C := X
    exact (laxMonoidal_eHomComp V L (C := C) (T.η.app (T.obj x)) (T.μ.app x)).trans
      (congrArg (Functor.LaxMonoidal.ε L ≫ L.map ·) (T.left_unit x))
  right_unit X := by
    let x : C := X
    have hmap : (Functor.LaxMonoidal.ε L ≫ L.map (T.η.app x)) ≫ L.map (T.map x (T.obj x)) =
        Functor.LaxMonoidal.ε L ≫ L.map (T.η.app x ≫ T.map x (T.obj x)) :=
      (Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.ε L ≫ ·) (L.map_comp _ _).symm)
    exact (congrArg (fun u ↦ @eHomComp W _ _ (TransportEnrichment L C) _
        (T.obj x) (T.obj (T.obj x)) (T.obj x) u
        (Functor.LaxMonoidal.ε L ≫ L.map (T.μ.app x))) hmap).trans
      ((laxMonoidal_eHomComp V L (C := C) _ _).trans
        (congrArg (Functor.LaxMonoidal.ε L ≫ L.map ·) (T.right_unit x)))
  assoc X := by
    let x : C := X
    have hmap : (Functor.LaxMonoidal.ε L ≫ L.map (T.μ.app x)) ≫
        L.map (T.map (T.obj (T.obj x)) (T.obj x)) =
        Functor.LaxMonoidal.ε L ≫ L.map (T.μ.app x ≫ T.map (T.obj (T.obj x)) (T.obj x)) :=
      (Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.ε L ≫ ·) (L.map_comp _ _).symm)
    exact (congrArg (fun u ↦ @eHomComp W _ _ (TransportEnrichment L C) _
        (T.obj (T.obj (T.obj x))) (T.obj (T.obj x)) (T.obj x) u
        (Functor.LaxMonoidal.ε L ≫ L.map (T.μ.app x))) hmap).trans
      ((laxMonoidal_eHomComp V L (C := C) _ _).trans
        ((congrArg (Functor.LaxMonoidal.ε L ≫ L.map ·) (T.assoc x)).trans
          (laxMonoidal_eHomComp V L (C := C) _ _).symm))

end EnrichedMonad

/-- Every `V`-enriched adjunction `adj : EnrichedAdjunction V F G` induces a canonical `V`-enriched
monad on `C` with underlying `V`-endofunctor `F.comp V G`. -/
def EnrichedAdjunction.toEnrichedMonad {D : Type u₂} [EnrichedCategory V D]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) : EnrichedMonad V C where
  toEnrichedFunctor := F.comp V G
  η := adj.unit
  μ :=
    { app X := adj.counit.app (F.obj X) ≫ G.map (F.obj (G.obj (F.obj X))) (F.obj X)
      naturality X Y := by
        have h := (EnrichedVNatTrans.whiskerLeft F (adj.counit.whiskerRight G)).naturality X Y
        dsimp [EnrichedFunctor.comp, EnrichedFunctor.id, EnrichedVNatTrans.whiskerLeft,
          EnrichedVNatTrans.whiskerRight] at h ⊢
        simpa only [Category.id_comp, Category.assoc] using h }
  left_unit X := adj.right_triangle (F.obj X)
  right_unit X := by
    let uX : 𝟙_ V ⟶ (X ⟶[V] G.obj (F.obj X)) := adj.unit.app X
    let cFX : 𝟙_ V ⟶ (F.obj (G.obj (F.obj X)) ⟶[V] F.obj X) := adj.counit.app (F.obj X)
    change eHomComp V (uX ≫ F.map X (G.obj (F.obj X)) ≫ G.map (F.obj X) (F.obj (G.obj (F.obj X))))
      (cFX ≫ G.map (F.obj (G.obj (F.obj X))) (F.obj X)) = eId V (G.obj (F.obj X))
    have htri : eHomComp V (uX ≫ F.map X (G.obj (F.obj X))) cFX = eId V (F.obj X) :=
      adj.left_triangle X
    rw [← Category.assoc uX, ← G.map_eHomComp, htri, G.map_id]
  assoc X := by
    let cFX : 𝟙_ V ⟶ (F.obj (G.obj (F.obj X)) ⟶[V] F.obj X) := adj.counit.app (F.obj X)
    let cFGF : 𝟙_ V ⟶ (F.obj (G.obj (F.obj (G.obj (F.obj X)))) ⟶[V] F.obj (G.obj (F.obj X))) :=
      adj.counit.app (F.obj (G.obj (F.obj X)))
    change eHomComp V ((cFX ≫ G.map (F.obj (G.obj (F.obj X))) (F.obj X)) ≫
        (F.map (G.obj (F.obj (G.obj (F.obj X)))) (G.obj (F.obj X)) ≫
          G.map (F.obj (G.obj (F.obj (G.obj (F.obj X))))) (F.obj (G.obj (F.obj X)))))
      (cFX ≫ G.map (F.obj (G.obj (F.obj X))) (F.obj X)) =
      eHomComp V (cFGF ≫ G.map (F.obj (G.obj (F.obj (G.obj (F.obj X))))) (F.obj (G.obj (F.obj X))))
        (cFX ≫ G.map (F.obj (G.obj (F.obj X))) (F.obj X))
    have hassoc : (cFX ≫ G.map (F.obj (G.obj (F.obj X))) (F.obj X)) ≫
        (F.map (G.obj (F.obj (G.obj (F.obj X)))) (G.obj (F.obj X)) ≫
          G.map (F.obj (G.obj (F.obj (G.obj (F.obj X))))) (F.obj (G.obj (F.obj X)))) =
        (cFX ≫ G.map (F.obj (G.obj (F.obj X))) (F.obj X) ≫
          F.map (G.obj (F.obj (G.obj (F.obj X)))) (G.obj (F.obj X))) ≫
          G.map (F.obj (G.obj (F.obj (G.obj (F.obj X))))) (F.obj (G.obj (F.obj X))) := by
      simp only [Category.assoc]
    have hnat := adj.counit.toForgetNatTrans.naturality (adj.counit.homApp (F.obj X))
    have heq := congrArg (ForgetEnrichment.homTo V) hnat
    rw [homTo_comp_eq_eHomComp, homTo_comp_eq_eHomComp] at heq
    dsimp [EnrichedFunctor.forget, EnrichedFunctor.comp, EnrichedFunctor.id,
      EnrichedVNatTrans.toForgetNatTrans, EnrichedVNatTrans.homApp,
      ForgetEnrichment.homTo, ForgetEnrichment.homOf] at heq
    rw [Category.comp_id] at heq
    exact (congrArg (eHomComp V · (cFX ≫ G.map (F.obj (G.obj (F.obj X))) (F.obj X))) hassoc).trans
      ((G.map_eHomComp V _ cFX).symm.trans
        ((congrArg (· ≫ G.map (F.obj (G.obj (F.obj (G.obj (F.obj X))))) (F.obj X)) heq).trans
          (G.map_eHomComp V cFGF cFX)))

/-- Object action of `adj.toEnrichedMonad`. -/
@[simp, grind =] lemma EnrichedAdjunction.toEnrichedMonad_obj {D : Type u₂} [EnrichedCategory V D]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) (X : C) : adj.toEnrichedMonad.obj X = G.obj (F.obj X) := rfl

/-- Unit of `adj.toEnrichedMonad` equals `adj.unit`. -/
@[simp, grind =] lemma EnrichedAdjunction.toEnrichedMonad_η {D : Type u₂} [EnrichedCategory V D]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) : adj.toEnrichedMonad.η = adj.unit := rfl

/-- Multiplication component of `adj.toEnrichedMonad` at `X`. -/
@[simp, grind =] lemma EnrichedAdjunction.toEnrichedMonad_μ_app {D : Type u₂} [EnrichedCategory V D]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction V F G) (X : C) :
    adj.toEnrichedMonad.μ.app X =
      adj.counit.app (F.obj X) ≫ G.map (F.obj (G.obj (F.obj X))) (F.obj X) := rfl

/-- A morphism of `V`-enriched monads `T₁ → T₂` on `C`. -/
@[ext]
structure EnrichedMonadHom (T₁ T₂ : EnrichedMonad V C) where
  /-- The underlying `V`-natural transformation `T₁ ⇒ T₂`. -/
  toVNatTrans : EnrichedVNatTrans V T₁.toEnrichedFunctor T₂.toEnrichedFunctor
  /-- Unit compatibility `eHomComp V (T₁.η.app X) (toVNatTrans.app X) = T₂.η.app X`. -/
  app_η (X : C) : eHomComp V (T₁.η.app X) (toVNatTrans.app X) = T₂.η.app X := by cat_disch
  /-- Multiplication compatibility in `V`. -/
  app_μ (X : C) :
    eHomComp V (T₁.μ.app X) (toVNatTrans.app X) =
      eHomComp V (eHomComp V (toVNatTrans.app X ≫ T₁.map (T₁.obj X) (T₂.obj X))
        (toVNatTrans.app (T₂.obj X))) (T₂.μ.app X) := by cat_disch

attribute [simp] EnrichedMonadHom.app_η EnrichedMonadHom.app_μ

namespace EnrichedMonadHom

/-- Unit compatibility of `f : EnrichedMonadHom T₁ T₂` in `ForgetEnrichment V C`. -/
@[reassoc] lemma app_η_homApp {T₁ T₂ : EnrichedMonad V C} (f : EnrichedMonadHom T₁ T₂) (X : C) :
    T₁.η.homApp X ≫ f.toVNatTrans.homApp X = T₂.η.homApp X :=
  (homOf_eHomComp V _ _).symm.trans (congrArg (ForgetEnrichment.homOf V) (f.app_η X))

/-- Multiplication compatibility of `f : EnrichedMonadHom T₁ T₂` in `ForgetEnrichment V C`. -/
@[reassoc] lemma app_μ_homApp {T₁ T₂ : EnrichedMonad V C} (f : EnrichedMonadHom T₁ T₂) (X : C) :
    T₁.μ.homApp X ≫ f.toVNatTrans.homApp X =
      (T₁.toEnrichedFunctor.forget.map (f.toVNatTrans.homApp X) ≫
        f.toVNatTrans.homApp (T₂.obj X)) ≫ T₂.μ.homApp X := by
  let m₁ : 𝟙_ V ⟶ (T₁.obj (T₁.obj X) ⟶[V] T₁.obj X) := T₁.μ.app X
  let m₂ : 𝟙_ V ⟶ (T₂.obj (T₂.obj X) ⟶[V] T₂.obj X) := T₂.μ.app X
  have h : ForgetEnrichment.homOf V (eHomComp V m₁ (f.toVNatTrans.app X)) =
      ForgetEnrichment.homOf V (eHomComp V (eHomComp V
        (f.toVNatTrans.app X ≫ T₁.map (T₁.obj X) (T₂.obj X))
        (f.toVNatTrans.app (T₂.obj X))) m₂) := congrArg (ForgetEnrichment.homOf V) (f.app_μ X)
  rwa [homOf_eHomComp, homOf_eHomComp, homOf_eHomComp] at h

end EnrichedMonadHom

namespace EnrichedMonad

/-- Category structure on `EnrichedMonad V C` with morphisms `EnrichedMonadHom`. -/
instance instCategory : Category (EnrichedMonad V C) where
  Hom := EnrichedMonadHom
  id T :=
    { toVNatTrans := EnrichedVNatTrans.id T.toEnrichedFunctor
      app_η X := eHomComp_eId_right V (T.η.app X)
      app_μ X := by
        let m : 𝟙_ V ⟶ (T.obj (T.obj X) ⟶[V] T.obj X) := T.μ.app X
        change eHomComp V m (eId V (T.obj X)) =
          eHomComp V (eHomComp V (eId V (T.obj X) ≫ T.map (T.obj X) (T.obj X))
            (eId V (T.obj (T.obj X)))) m
        rw [T.map_id, eHomComp_eId_right, eHomComp_eId_left, eHomComp_eId_left] }
  comp {T₁ T₂ T₃} f g :=
    { toVNatTrans := f.toVNatTrans.vcomp g.toVNatTrans
      app_η X := by rw [EnrichedVNatTrans.vcomp_app, ← eHomComp_assoc, f.app_η, g.app_η]
      app_μ X := by
        let F₁ := T₁.toEnrichedFunctor.forget
        let F₂ := T₂.toEnrichedFunctor.forget
        let fx := f.toVNatTrans.homApp X
        let gx := g.toVNatTrans.homApp X
        let fT₂ := f.toVNatTrans.homApp (T₂.obj X)
        let fT₃ := f.toVNatTrans.homApp (T₃.obj X)
        let gT₃ := g.toVNatTrans.homApp (T₃.obj X)
        let m₁h : ForgetEnrichment.of V (T₁.obj (T₁.obj X)) ⟶
          ForgetEnrichment.of V (T₁.obj X) := T₁.μ.homApp X
        let m₂h : ForgetEnrichment.of V (T₂.obj (T₂.obj X)) ⟶
          ForgetEnrichment.of V (T₂.obj X) := T₂.μ.homApp X
        let m₃h : ForgetEnrichment.of V (T₃.obj (T₃.obj X)) ⟶
          ForgetEnrichment.of V (T₃.obj X) := T₃.μ.homApp X
        have hf : m₁h ≫ fx = (F₁.map fx ≫ fT₂) ≫ m₂h := f.app_μ_homApp X
        have hg : m₂h ≫ gx = (F₂.map gx ≫ gT₃) ≫ m₃h := g.app_μ_homApp X
        have hnat : F₁.map gx ≫ fT₃ = fT₂ ≫ F₂.map gx :=
          f.toVNatTrans.toForgetNatTrans.naturality gx
        have heq : m₁h ≫ (fx ≫ gx) = (F₁.map (fx ≫ gx) ≫ (fT₃ ≫ gT₃)) ≫ m₃h :=
          (Category.assoc m₁h fx gx).symm.trans <|
            (congrArg (· ≫ gx) hf).trans <|
            (Category.assoc (F₁.map fx ≫ fT₂) m₂h gx).trans <|
            (congrArg ((F₁.map fx ≫ fT₂) ≫ ·) hg).trans <|
            (Category.assoc (F₁.map fx ≫ fT₂) (F₂.map gx ≫ gT₃) m₃h).symm.trans <|
            (congrArg (· ≫ m₃h) (
              (Category.assoc (F₁.map fx) fT₂ (F₂.map gx ≫ gT₃)).trans <|
              (congrArg (F₁.map fx ≫ ·) (Category.assoc fT₂ (F₂.map gx) gT₃).symm).trans <|
              (congrArg (fun u ↦ F₁.map fx ≫ (u ≫ gT₃)) hnat.symm).trans <|
              (congrArg (F₁.map fx ≫ ·) (Category.assoc (F₁.map gx) fT₃ gT₃)).trans <|
              (Category.assoc (F₁.map fx) (F₁.map gx) (fT₃ ≫ gT₃)).symm.trans <|
              congrArg (· ≫ (fT₃ ≫ gT₃)) (F₁.map_comp fx gx).symm))
        exact (congrArg (eHomComp V (T₁.μ.app X) ·) (homTo_comp_eq_eHomComp V fx gx).symm).trans <|
          (homTo_comp_eq_eHomComp V m₁h (fx ≫ gx)).symm.trans <|
          (congrArg (ForgetEnrichment.homTo V) heq).trans <|
          (homTo_comp_eq_eHomComp V (F₁.map (fx ≫ gx) ≫ (fT₃ ≫ gT₃)) m₃h).trans <|
          congrArg (eHomComp V · (T₃.μ.app X)) (
            (homTo_comp_eq_eHomComp V (F₁.map (fx ≫ gx)) (fT₃ ≫ gT₃)).trans <|
            (congrArg (eHomComp V (ForgetEnrichment.homTo V (F₁.map (fx ≫ gx))) ·)
              (homTo_comp_eq_eHomComp V fT₃ gT₃)).trans <|
            congrArg (eHomComp V · _)
              (congrArg (· ≫ T₁.map (T₁.obj X) (T₃.obj X)) (homTo_comp_eq_eHomComp V fx gx))) }
  id_comp f := by ext X; exact eHomComp_eId_left V (f.toVNatTrans.app X)
  comp_id f := by ext X; exact eHomComp_eId_right V (f.toVNatTrans.app X)
  assoc f g h := by
    ext X; exact eHomComp_assoc V (f.toVNatTrans.app X) (g.toVNatTrans.app X) (h.toVNatTrans.app X)

/-- Extensionality for morphisms in `EnrichedMonad V C`. -/
@[ext] lemma hom_ext {T₁ T₂ : EnrichedMonad V C} {f g : T₁ ⟶ T₂}
    (h : ∀ X : C, (EnrichedMonadHom.toVNatTrans f).app X =
      (EnrichedMonadHom.toVNatTrans g).app X) : f = g :=
  EnrichedMonadHom.ext (EnrichedVNatTrans.ext (funext h))

/-- Component of the identity morphism in `EnrichedMonad V C`. -/
@[simp, grind =] lemma id_app (T : EnrichedMonad V C) (X : C) :
    (EnrichedMonadHom.toVNatTrans (𝟙 T)).app X = eId V (T.obj X) := rfl

/-- Component of a composite morphism in `EnrichedMonad V C`. -/
@[simp, grind =] lemma comp_app {T₁ T₂ T₃ : EnrichedMonad V C} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) (X : C) :
    (EnrichedMonadHom.toVNatTrans (f ≫ g)).app X =
      eHomComp V ((EnrichedMonadHom.toVNatTrans f).app X)
        ((EnrichedMonadHom.toVNatTrans g).app X) := rfl

/-- Underlying ordinary monad on `ForgetEnrichment V C` associated to `T : EnrichedMonad V C`. -/
def toForgetMonad (T : EnrichedMonad V C) : Monad (ForgetEnrichment V C) where
  toFunctor := T.toEnrichedFunctor.forget
  η :=
    { app X := T.η.homApp (ForgetEnrichment.to V X)
      naturality {_ _} f := by
        have h := T.η.toForgetNatTrans.naturality f
        dsimp [EnrichedFunctor.forget, EnrichedFunctor.id] at h ⊢
        rwa [Category.comp_id] at h }
  μ :=
    { app X := T.μ.homApp (ForgetEnrichment.to V X)
      naturality {_ _} f := by
        have h := T.μ.toForgetNatTrans.naturality f
        dsimp [EnrichedFunctor.forget, EnrichedFunctor.comp] at h ⊢
        rwa [← Category.assoc] at h }
  assoc X := T.assoc_homApp (ForgetEnrichment.to V X)
  left_unit X := T.left_unit_homApp (ForgetEnrichment.to V X)
  right_unit X := T.right_unit_homApp (ForgetEnrichment.to V X)

/-- Underlying endofunctor of `T.toForgetMonad` is `T.toEnrichedFunctor.forget`. -/
@[simp, grind =] lemma toForgetMonad_toFunctor (T : EnrichedMonad V C) :
    (T.toForgetMonad : ForgetEnrichment V C ⥤ ForgetEnrichment V C) =
      T.toEnrichedFunctor.forget := rfl

/-- Unit component of `T.toForgetMonad` at `ForgetEnrichment.of V X`. -/
@[simp, grind =] lemma toForgetMonad_η_app (T : EnrichedMonad V C) (X : C) :
    T.toForgetMonad.η.app (ForgetEnrichment.of V X) = T.η.homApp X := rfl

/-- Multiplication component of `T.toForgetMonad` at `ForgetEnrichment.of V X`. -/
@[simp, grind =] lemma toForgetMonad_μ_app (T : EnrichedMonad V C) (X : C) :
    T.toForgetMonad.μ.app (ForgetEnrichment.of V X) = T.μ.homApp X := rfl

variable (V C) in
/-- Functor sending every `V`-enriched monad on `C` to its underlying ordinary monad on
`ForgetEnrichment V C`. -/
@[simps] def forgetMonadFunctor : EnrichedMonad V C ⥤ Monad (ForgetEnrichment V C) where
  obj T := T.toForgetMonad
  map f :=
    { toNatTrans := (EnrichedMonadHom.toVNatTrans f).toForgetNatTrans
      app_η X := EnrichedMonadHom.app_η_homApp f (ForgetEnrichment.to V X)
      app_μ X := EnrichedMonadHom.app_μ_homApp f (ForgetEnrichment.to V X) }
  map_id T := by ext X; exact EnrichedVNatTrans.id_homApp T.toEnrichedFunctor _
  map_comp f g := by
    ext X
    exact EnrichedVNatTrans.vcomp_homApp (EnrichedMonadHom.toVNatTrans f)
      (EnrichedMonadHom.toVNatTrans g) _

end EnrichedMonad
end EnrichedMonad

section EnrichedOrdinaryMonad

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {C : Type u} [Category.{u₁} C] [EnrichedOrdinaryCategory V C]
variable {D : Type u₂} [Category.{u₃} D] [EnrichedOrdinaryCategory V D]

/-- Underlying ordinary functor `C ⥤ D` of `F : EnrichedFunctor V C D` between `V`-enriched
ordinary categories. -/
@[simps]
def EnrichedFunctor.toOrdinaryFunctor (F : EnrichedFunctor V C D) : C ⥤ D where
  obj X := F.obj X
  map {X Y} f := (eHomEquiv V).symm (eHomEquiv V f ≫ F.map X Y)
  map_id X := by
    apply (eHomEquiv V).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id, F.map_id, eHomEquiv_id]
  map_comp {X Y Z} f g := by
    apply (eHomEquiv V).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, eHomEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact F.map_eHomComp V (eHomEquiv V f) (eHomEquiv V g)

namespace EnrichedMonad

/-- Naturality of `(eHomEquiv V).symm ∘ α.app` across ordinary morphisms `f : X ⟶ Y` in `C`. -/
lemma eHomEquiv_symm_naturality {F G : EnrichedFunctor V C C}
    (α : EnrichedVNatTrans V F G) {X Y : C} (f : X ⟶ Y) :
    F.toOrdinaryFunctor.map f ≫ (eHomEquiv V).symm (α.app Y) =
      (eHomEquiv V).symm (α.app X) ≫ G.toOrdinaryFunctor.map f := by
  change (eHomEquiv V).symm (eHomEquiv V f ≫ F.map X Y) ≫ (eHomEquiv V).symm (α.app Y) =
    (eHomEquiv V).symm (α.app X) ≫ (eHomEquiv V).symm (eHomEquiv V f ≫ G.map X Y)
  apply (eHomEquiv V).injective
  rw [eHomEquiv_comp, eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hsq := congrArg (eHomEquiv V f ≫ ·) (α.naturality X Y)
  rw [← Category.assoc, eWhiskerLeft_comp_from_unit, ← Category.assoc,
    eWhiskerRight_comp_from_unit] at hsq
  exact hsq

/-- Underlying ordinary `Monad C` when `C` is a `V`-enriched ordinary category. -/
def toOrdinaryMonad (T : EnrichedMonad V C) : Monad C where
  toFunctor := T.toEnrichedFunctor.toOrdinaryFunctor
  η :=
    { app X := (eHomEquiv V).symm (T.η.app X : 𝟙_ V ⟶ (X ⟶[V] T.obj X))
      naturality {X Y} f := by
        let ηX : 𝟙_ V ⟶ (X ⟶[V] T.obj X) := T.η.app X
        let ηY : 𝟙_ V ⟶ (Y ⟶[V] T.obj Y) := T.η.app Y
        have h := eHomEquiv_symm_naturality T.η f
        change (eHomEquiv V).symm (eHomEquiv V f ≫ 𝟙 (X ⟶[V] Y)) ≫ (eHomEquiv V).symm ηY =
          (eHomEquiv V).symm ηX ≫ T.toEnrichedFunctor.toOrdinaryFunctor.map f at h
        rwa [Category.comp_id, Equiv.symm_apply_apply] at h }
  μ :=
    { app X := (eHomEquiv V).symm (T.μ.app X : 𝟙_ V ⟶ (T.obj (T.obj X) ⟶[V] T.obj X))
      naturality {X Y} f := by
        let μX : 𝟙_ V ⟶ (T.obj (T.obj X) ⟶[V] T.obj X) := T.μ.app X
        let μY : 𝟙_ V ⟶ (T.obj (T.obj Y) ⟶[V] T.obj Y) := T.μ.app Y
        have h := eHomEquiv_symm_naturality T.μ f
        change (eHomEquiv V).symm
            (eHomEquiv V f ≫ (T.map X Y ≫ T.map (T.obj X) (T.obj Y))) ≫ (eHomEquiv V).symm μY =
          (eHomEquiv V).symm μX ≫ T.toEnrichedFunctor.toOrdinaryFunctor.map f at h
        dsimp [EnrichedFunctor.toOrdinaryFunctor] at h ⊢
        simp only [Equiv.apply_symm_apply, Category.assoc] at h ⊢
        exact h }
  assoc X := by
    let μX : 𝟙_ V ⟶ (T.obj (T.obj X) ⟶[V] T.obj X) := T.μ.app X
    let μTX : 𝟙_ V ⟶ (T.obj (T.obj (T.obj X)) ⟶[V] T.obj (T.obj X)) := T.μ.app (T.obj X)
    change (eHomEquiv V).symm (eHomEquiv V ((eHomEquiv V).symm μX) ≫
      T.map (T.obj (T.obj X)) (T.obj X)) ≫ (eHomEquiv V).symm μX =
      (eHomEquiv V).symm μTX ≫ (eHomEquiv V).symm μX
    apply (eHomEquiv V).injective; rw [eHomEquiv_comp, eHomEquiv_comp]
    simp only [Equiv.apply_symm_apply]; exact T.assoc X
  left_unit X := by
    let ηTX : 𝟙_ V ⟶ (T.obj X ⟶[V] T.obj (T.obj X)) := T.η.app (T.obj X)
    let μX : 𝟙_ V ⟶ (T.obj (T.obj X) ⟶[V] T.obj X) := T.μ.app X
    change (eHomEquiv V).symm ηTX ≫ (eHomEquiv V).symm μX = 𝟙 (T.obj X)
    apply (eHomEquiv V).injective
    rw [eHomEquiv_comp, eHomEquiv_id, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact T.left_unit X
  right_unit X := by
    let ηX : 𝟙_ V ⟶ (X ⟶[V] T.obj X) := T.η.app X
    let μX : 𝟙_ V ⟶ (T.obj (T.obj X) ⟶[V] T.obj X) := T.μ.app X
    change (eHomEquiv V).symm (eHomEquiv V ((eHomEquiv V).symm ηX) ≫ T.map X (T.obj X)) ≫
      (eHomEquiv V).symm μX = 𝟙 (T.obj X)
    apply (eHomEquiv V).injective; rw [eHomEquiv_comp, eHomEquiv_id]
    simp only [Equiv.apply_symm_apply]; exact T.right_unit X

variable (V C) in
/-- Functor `EnrichedMonad V C ⥤ Monad C` on any `V`-enriched ordinary category `C`. -/
def ordinaryMonadFunctor : EnrichedMonad V C ⥤ Monad C where
  obj T := T.toOrdinaryMonad
  map {T₁ T₂} f :=
    { toNatTrans :=
        { app X := (eHomEquiv V).symm
            ((EnrichedMonadHom.toVNatTrans f).app X : 𝟙_ V ⟶ (T₁.obj X ⟶[V] T₂.obj X))
          naturality {_ _} u := eHomEquiv_symm_naturality (EnrichedMonadHom.toVNatTrans f) u }
      app_η X := by
        let η₁ : 𝟙_ V ⟶ (X ⟶[V] T₁.obj X) := T₁.η.app X
        let η₂ : 𝟙_ V ⟶ (X ⟶[V] T₂.obj X) := T₂.η.app X
        let fX : 𝟙_ V ⟶ (T₁.obj X ⟶[V] T₂.obj X) := (EnrichedMonadHom.toVNatTrans f).app X
        change (eHomEquiv V).symm η₁ ≫ (eHomEquiv V).symm fX = (eHomEquiv V).symm η₂
        apply (eHomEquiv V).injective
        rw [eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact EnrichedMonadHom.app_η f X
      app_μ X := by
        let μ₁ : 𝟙_ V ⟶ (T₁.obj (T₁.obj X) ⟶[V] T₁.obj X) := T₁.μ.app X
        let μ₂ : 𝟙_ V ⟶ (T₂.obj (T₂.obj X) ⟶[V] T₂.obj X) := T₂.μ.app X
        let fX : 𝟙_ V ⟶ (T₁.obj X ⟶[V] T₂.obj X) := (EnrichedMonadHom.toVNatTrans f).app X
        let fT₂ : 𝟙_ V ⟶ (T₁.obj (T₂.obj X) ⟶[V] T₂.obj (T₂.obj X)) :=
          (EnrichedMonadHom.toVNatTrans f).app (T₂.obj X)
        change (eHomEquiv V).symm μ₁ ≫ (eHomEquiv V).symm fX =
          ((eHomEquiv V).symm (eHomEquiv V ((eHomEquiv V).symm fX) ≫ T₁.map (T₁.obj X) (T₂.obj X)) ≫
            (eHomEquiv V).symm fT₂) ≫ (eHomEquiv V).symm μ₂
        apply (eHomEquiv V).injective; rw [eHomEquiv_comp, eHomEquiv_comp, eHomEquiv_comp]
        simp only [Equiv.apply_symm_apply]; exact EnrichedMonadHom.app_μ f X }
  map_id T := by
    ext X; change (eHomEquiv V).symm (eId V (T.obj X)) = 𝟙 (T.obj X)
    rw [← eHomEquiv_id, Equiv.symm_apply_apply]
  map_comp {T₁ T₂ T₃} f g := by
    ext X
    let fX : 𝟙_ V ⟶ (T₁.obj X ⟶[V] T₂.obj X) := (EnrichedMonadHom.toVNatTrans f).app X
    let gX : 𝟙_ V ⟶ (T₂.obj X ⟶[V] T₃.obj X) := (EnrichedMonadHom.toVNatTrans g).app X
    change (eHomEquiv V).symm (eHomComp V fX gX) = (eHomEquiv V).symm fX ≫ (eHomEquiv V).symm gX
    apply (eHomEquiv V).injective
    rw [eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl

end EnrichedMonad
end EnrichedOrdinaryMonad

/-! ### Promotion of `Type`-Monads and Concrete Separating Witnesses -/

section ModelsAndWitnesses

/-- Promote any ordinary `Monad (Type v)` to a `(Type v)`-enriched monad on `Type v`. -/
def EnrichedMonad.ofTypeMonad (M : Monad (Type v)) : EnrichedMonad (Type v) (Type v) where
  obj X := M.obj X
  map _ _ := ↾fun f ↦ M.map f
  map_id X := by ext ⟨⟩; exact M.map_id X
  map_comp _ _ _ := by ext ⟨f, g⟩; exact M.map_comp f g
  η := { app X := ↾fun _ ↦ M.η.app X, naturality _ _ := by ext f; exact M.η.naturality f }
  μ := { app X := ↾fun _ ↦ M.μ.app X, naturality _ _ := by ext f; exact M.μ.naturality f }
  left_unit X := by ext ⟨⟩; exact M.left_unit X
  right_unit X := by ext ⟨⟩; exact M.right_unit X
  assoc X := by ext ⟨⟩; exact M.assoc X

/-- The constant terminal `(Type 0)`-enriched monad sending every `X : Type 0` to `PUnit`. -/
def terminalTypeEnrichedMonad : EnrichedMonad (Type 0) (Type 0) where
  obj _ := PUnit
  map _ _ := ↾fun _ ↦ ↾fun _ ↦ PUnit.unit
  map_id _ := rfl; map_comp _ _ _ := rfl
  η := { app _ := ↾fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality _ _ := rfl }
  μ := { app _ := ↾fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality _ _ := rfl }
  left_unit _ := rfl; right_unit _ := rfl; assoc _ := rfl

/-- `terminalTypeEnrichedMonad` is distinct from `EnrichedMonad.id (Type 0) (Type 0)`. -/
theorem terminalTypeEnrichedMonad_ne_id :
    terminalTypeEnrichedMonad ≠ EnrichedMonad.id (Type 0) (Type 0) := by
  intro h
  have hobj : PUnit = Bool := congrArg (fun M : EnrichedMonad (Type 0) (Type 0) ↦ M.obj Bool) h
  have hsub : Subsingleton Bool := hobj ▸ (inferInstance : Subsingleton PUnit)
  exact Bool.false_ne_true (hsub.elim false true)

/-- Non-vacuity witness: there exist distinct `(Type 0)`-enriched monads on `Type 0`. -/
theorem exists_ne_enrichedMonad_type :
    ∃ T : EnrichedMonad (Type 0) (Type 0), T ≠ EnrichedMonad.id (Type 0) (Type 0) :=
  ⟨terminalTypeEnrichedMonad, terminalTypeEnrichedMonad_ne_id⟩

end ModelsAndWitnesses
end CategoryTheory
