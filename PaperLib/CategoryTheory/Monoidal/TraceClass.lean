module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Trace-Class Morphisms and Nuclear Objects in Closed Symmetric Monoidal Categories

In a closed symmetric monoidal category `C`, every object `X` has an internal dual
`internalDual X := (ihom X).obj (𝟙_ C)`, a dual-tensor comparison
`dualTensorComparison X Y : internalDual X ⊗ Y ⟶ (ihom X).obj Y`, and a double-dual evaluation
map `toDoubleDual X : X ⟶ internalDual (internalDual X)`. A morphism `f : X ⟶ Y` is
*trace-class* (`IsTraceClass f`) if it is classified by a global element
`η : 𝟙_ C ⟶ internalDual X ⊗ Y` via the composite
`X ⟶ X ⊗ 𝟙_ C ⟶ X ⊗ (internalDual X ⊗ Y) ⟶ (X ⊗ internalDual X) ⊗ Y ⟶ 𝟙_ C ⊗ Y ⟶ Y`,
equivalently `MonoidalClosed.curry' f = η ≫ dualTensorComparison X Y`.

Trace-class morphisms form a two-sided tensor ideal closed under dualization and strong monoidal
functors. Moreover, for any strong monoidal functor `F : C ⥤ D` and any trace-class morphism
`f : X ⟶ Y` with classifier `η`, the naturality square relating the dual comparison
`dualComparison F : F(Xᵛ) ⟶ F(X)ᵛ` with `F(fᵛ)` and `F(f)ᵛ` admits a canonical diagonal lift
`dualTraceClassLift F η : F(Y)ᵛ ⟶ F(Xᵛ)` making both triangles commute.

Using trace-class morphisms, we introduce *basic nuclear objects* (`IsBasicNuclear M`, objects
isomorphic to sequential colimits with trace-class transition maps) and *nuclear objects*
relative to a class of compact test objects (`IsNuclear P_compact M`). Whenever `f : X ⟶ Y` is
classified by `η`, postcomposition `(ihom P).map f` factors through `dualTensorComparison P Y`
via `ihomMapFactorOfClassifier`; consequently, for any sequential colimit `M` of trace-class
morphisms preserved by `ihom P` and `tensorLeft (internalDual P)`, the dual-tensor comparison
`dualTensorComparison P M : internalDual P ⊗ M ⟶ (ihom P).obj M` is an isomorphism.

## Main declarations

* `MonoidalClosed.internalDual`, `MonoidalClosed.dualTensorComparison`,
  `MonoidalClosed.toDoubleDual`: internal dual, dual-tensor comparison, and double-dual morphism.
* `MonoidalClosed.IsTraceClassClassifier`, `MonoidalClosed.IsTraceClass`,
  `MonoidalClosed.isTraceClass_iff_exists_curry'`,
  `MonoidalClosed.isTraceClass_iff_exists_uncurry`: trace-class morphisms and adjunction
  characterizations.
* `MonoidalClosed.IsTraceClass.comp_left`, `MonoidalClosed.IsTraceClass.comp_right`,
  `MonoidalClosed.IsTraceClass.tensorHom`, `MonoidalClosed.IsTraceClass.id_of_exactPairing`,
  `MonoidalClosed.IsTraceClass.id_unit`, `MonoidalClosed.IsTraceClass.zero`: two-sided tensor
  ideal, exact-pairing, unit, and zero-morphism closure.
* `MonoidalClosed.dualComparison`, `MonoidalClosed.dualComparison_naturality`,
  `MonoidalClosed.IsTraceClass.dual`, `MonoidalClosed.IsTraceClass.map`,
  `MonoidalClosed.dualTraceClassLift`, `MonoidalClosed.dualComparison_comp_dualTraceClassLift`,
  `MonoidalClosed.dualTraceClassLift_comp_dualComparison`: dualization, functorial preservation,
  and the canonical diagonal lift for strong monoidal functors.
* `MonoidalClosed.IsBasicNuclear`, `MonoidalClosed.IsNuclear`,
  `MonoidalClosed.ihomMapFactorOfClassifier`,
  `MonoidalClosed.ihomMapFactorOfClassifier_comp_dualTensorComparison`,
  `MonoidalClosed.dualTensorComparison_comp_ihomMapFactorOfClassifier`,
  `MonoidalClosed.isIso_dualTensorComparison_of_sequentialColimit`: nuclearity, classifier
  factorization of `(ihom P).map f`, and invertibility of `dualTensorComparison P M` on
  sequential trace-class colimits.
* `MonoidalClosed.isTraceClass_id_unit_type`, `MonoidalClosed.isTraceClass_id_int_moduleCat`,
  `MonoidalClosed.isTraceClass_type_const`, `MonoidalClosed.not_isTraceClass_id_bool`:
  positive and negative separation witnesses in `Type 0` and `ModuleCat ℤ`.
-/

@[expose] public section

namespace CategoryTheory.MonoidalClosed

open CategoryTheory MonoidalCategory BraidedCategory Limits

universe v v₁ v₂ u u₁ u₂

/-! ### 1. Internal dual, dual-tensor comparison, and double-dual morphism -/

section InternalDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The internal dual `(ihom X).obj (𝟙_ C)` of a closed object `X` in a monoidal category `C`. -/
abbrev internalDual (X : C) [Closed X] : C := (ihom X).obj (𝟙_ C)

/-- The canonical dual-tensor comparison `internalDual X ⊗ Y ⟶ (ihom X).obj Y`, given by the
component of `TauCeti.dualTensorIhom X` at `Y`. -/
def dualTensorComparison (X Y : C) [Closed X] :
    internalDual X ⊗ Y ⟶ (ihom X).obj Y :=
  (TauCeti.dualTensorIhom X).app Y

lemma dualTensorComparison_def (X Y : C) [Closed X] :
    dualTensorComparison X Y = (TauCeti.dualTensorIhom X).app Y := rfl

lemma dualTensorComparison_eq_curry (X Y : C) [Closed X] :
    dualTensorComparison X Y =
      curry ((α_ X (internalDual X) Y).inv ≫ (ihom.ev X).app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom) :=
  TauCeti.dualTensorIhom_app X Y

@[reassoc (attr := simp)]
lemma whiskerLeft_dualTensorComparison_comp_ev (X Y : C) [Closed X] :
    X ◁ dualTensorComparison X Y ≫ (ihom.ev X).app Y =
      (α_ X (internalDual X) Y).inv ≫ (ihom.ev X).app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom :=
  TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev X Y

@[simp]
lemma uncurry_dualTensorComparison (X Y : C) [Closed X] :
    uncurry (dualTensorComparison X Y) =
      (α_ X (internalDual X) Y).inv ≫ (ihom.ev X).app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom := by
  rw [uncurry_eq, whiskerLeft_dualTensorComparison_comp_ev]

@[reassoc (attr := simp)]
lemma dualTensorComparison_naturality_right (X : C) [Closed X] {Y Z : C} (g : Y ⟶ Z) :
    internalDual X ◁ g ≫ dualTensorComparison X Z =
      dualTensorComparison X Y ≫ (ihom X).map g :=
  (TauCeti.dualTensorIhom X).naturality g

@[reassoc (attr := simp)]
lemma dualTensorComparison_naturality_left {X Y : C} [Closed X] [Closed Y] (f : X ⟶ Y) (Z : C) :
    (pre f).app (𝟙_ C) ▷ Z ≫ dualTensorComparison X Z =
      dualTensorComparison Y Z ≫ (pre f).app Z := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app, uncurry_dualTensorComparison,
    uncurry_dualTensorComparison, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, id_tensor_pre_app_comp_ev, comp_whiskerRight_assoc,
    associator_inv_naturality_left_assoc]

@[simp]
lemma dualTensorComparison_unit (X : C) [Closed X] :
    dualTensorComparison X (𝟙_ C) = (ρ_ (internalDual X)).hom :=
  TauCeti.dualTensorIhom_app_unit X

/-- The canonical double-dual morphism `X ⟶ internalDual (internalDual X)` in a braided monoidal
category, given by `TauCeti.doubleDualMap X`. -/
def toDoubleDual [BraidedCategory C] (X : C) [Closed X] [Closed (internalDual X)] :
    X ⟶ internalDual (internalDual X) :=
  TauCeti.doubleDualMap X

lemma toDoubleDual_def [BraidedCategory C] (X : C) [Closed X] [Closed (internalDual X)] :
    toDoubleDual X = TauCeti.doubleDualMap X := rfl

@[reassoc (attr := simp)]
lemma whiskerLeft_toDoubleDual_comp_ev [BraidedCategory C] (X : C) [Closed X]
    [Closed (internalDual X)] :
    internalDual X ◁ toDoubleDual X ≫ (ihom.ev (internalDual X)).app (𝟙_ C) =
      (β_ (internalDual X) X).hom ≫ (ihom.ev X).app (𝟙_ C) :=
  TauCeti.whiskerLeft_doubleDualMap_comp_ev X

@[simp]
lemma uncurry_toDoubleDual [BraidedCategory C] (X : C) [Closed X] [Closed (internalDual X)] :
    uncurry (toDoubleDual X) = (β_ (internalDual X) X).hom ≫ (ihom.ev X).app (𝟙_ C) :=
  TauCeti.uncurry_doubleDualMap X

lemma toDoubleDual_naturality [BraidedCategory C] {X Y : C} [Closed X] [Closed (internalDual X)]
    [Closed Y] [Closed (internalDual Y)] (f : X ⟶ Y) :
    f ≫ toDoubleDual Y = toDoubleDual X ≫ (pre ((pre f).app (𝟙_ C))).app (𝟙_ C) :=
  TauCeti.doubleDualMap_naturality f

@[reassoc (attr := simp)]
lemma toDoubleDual_comp_pre_toDoubleDual [SymmetricCategory C] (X : C) [Closed X]
    [Closed (internalDual X)] [Closed (internalDual (internalDual X))] :
    toDoubleDual (internalDual X) ≫ (pre (toDoubleDual X)).app (𝟙_ C) = 𝟙 (internalDual X) :=
  TauCeti.doubleDualMap_comp_pre_doubleDualMap X

end InternalDual

/-! ### 2. Trace-class morphisms and their ideal properties -/

section TraceClass

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `η : 𝟙_ C ⟶ internalDual X ⊗ Y` is a *trace-class classifier* of `f : X ⟶ Y` if
`f` equals the evaluation composite
`X ⟶ X ⊗ 𝟙_ C ⟶ X ⊗ (internalDual X ⊗ Y) ⟶ (X ⊗ internalDual X) ⊗ Y ⟶ 𝟙_ C ⊗ Y ⟶ Y`. -/
def IsTraceClassClassifier {X Y : C} [Closed X] (f : X ⟶ Y)
    (η : 𝟙_ C ⟶ internalDual X ⊗ Y) : Prop :=
  f = (ρ_ X).inv ≫ X ◁ η ≫ (α_ X (internalDual X) Y).inv ≫
    (ihom.ev X).app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom

lemma isTraceClassClassifier_def {X Y : C} [Closed X] (f : X ⟶ Y)
    (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    IsTraceClassClassifier f η ↔
      f = (ρ_ X).inv ≫ X ◁ η ≫ (α_ X (internalDual X) Y).inv ≫
        (ihom.ev X).app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom :=
  Iff.rfl

/-- `η` classifies `f` if and only if `curry' f = η ≫ dualTensorComparison X Y`. -/
lemma isTraceClassClassifier_iff_curry' {X Y : C} [Closed X] (f : X ⟶ Y)
    (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    IsTraceClassClassifier f η ↔ curry' f = η ≫ dualTensorComparison X Y := by
  rw [isTraceClassClassifier_def]
  constructor
  · intro hf
    apply uncurry_injective
    rw [curry', uncurry_curry, uncurry_natural_left, uncurry_dualTensorComparison, hf,
      Iso.hom_inv_id_assoc]
  · intro hη
    have h := congrArg uncurry hη
    rw [curry', uncurry_curry, uncurry_natural_left, uncurry_dualTensorComparison] at h
    rw [← Iso.inv_hom_id_assoc (ρ_ X) f, h]

/-- `η` classifies `f` if and only if `(ρ_ X).hom ≫ f = uncurry (η ≫ dualTensorComparison X Y)`. -/
lemma isTraceClassClassifier_iff_uncurry {X Y : C} [Closed X] (f : X ⟶ Y)
    (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    IsTraceClassClassifier f η ↔ (ρ_ X).hom ≫ f = uncurry (η ≫ dualTensorComparison X Y) := by
  rw [isTraceClassClassifier_iff_curry', curry', curry_eq_iff]

/-- A morphism `f : X ⟶ Y` in a closed monoidal category is *trace-class* if it admits a
classifier `η : 𝟙_ C ⟶ internalDual X ⊗ Y`. -/
def IsTraceClass {X Y : C} [Closed X] (f : X ⟶ Y) : Prop :=
  ∃ η : 𝟙_ C ⟶ internalDual X ⊗ Y, IsTraceClassClassifier f η

lemma isTraceClass_def {X Y : C} [Closed X] (f : X ⟶ Y) :
    IsTraceClass f ↔ ∃ η : 𝟙_ C ⟶ internalDual X ⊗ Y, IsTraceClassClassifier f η :=
  Iff.rfl

/-- `f : X ⟶ Y` is trace-class if and only if `curry' f : 𝟙_ C ⟶ (ihom X).obj Y` factors through
`dualTensorComparison X Y`. -/
theorem isTraceClass_iff_exists_curry' {X Y : C} [Closed X] (f : X ⟶ Y) :
    IsTraceClass f ↔
      ∃ η : 𝟙_ C ⟶ internalDual X ⊗ Y, curry' f = η ≫ dualTensorComparison X Y := by
  simp only [isTraceClass_def, isTraceClassClassifier_iff_curry']

/-- `f : X ⟶ Y` is trace-class if and only if `(ρ_ X).hom ≫ f` is the uncurry of a composite
`η ≫ dualTensorComparison X Y`. -/
theorem isTraceClass_iff_exists_uncurry {X Y : C} [Closed X] (f : X ⟶ Y) :
    IsTraceClass f ↔
      ∃ η : 𝟙_ C ⟶ internalDual X ⊗ Y,
        (ρ_ X).hom ≫ f = uncurry (η ≫ dualTensorComparison X Y) := by
  simp only [isTraceClass_def, isTraceClassClassifier_iff_uncurry]

/-- Postcomposition preserves trace-class classifiers. -/
lemma IsTraceClassClassifier.comp_right {X Y Z : C} [Closed X] {f : X ⟶ Y}
    {η : 𝟙_ C ⟶ internalDual X ⊗ Y} (hη : IsTraceClassClassifier f η) (g : Y ⟶ Z) :
    IsTraceClassClassifier (f ≫ g) (η ≫ internalDual X ◁ g) := by
  rw [isTraceClassClassifier_iff_curry'] at hη ⊢
  rw [← curry'_ihom_map, hη, Category.assoc, ← dualTensorComparison_naturality_right,
    Category.assoc]

/-- Precomposition preserves trace-class classifiers. -/
lemma IsTraceClassClassifier.comp_left {W X Y : C} [Closed W] [Closed X] (g : W ⟶ X)
    {f : X ⟶ Y} {η : 𝟙_ C ⟶ internalDual X ⊗ Y} (hη : IsTraceClassClassifier f η) :
    IsTraceClassClassifier (g ≫ f) (η ≫ (pre g).app (𝟙_ C) ▷ Y) := by
  rw [isTraceClassClassifier_iff_curry'] at hη ⊢
  rw [Category.assoc, dualTensorComparison_naturality_left, ← Category.assoc, ← hη, curry', curry',
    curry_pre_app, rightUnitor_naturality_assoc]

/-- Trace-class morphisms are closed under postcomposition. -/
theorem IsTraceClass.comp_right {X Y Z : C} [Closed X] {f : X ⟶ Y} (hf : IsTraceClass f)
    (g : Y ⟶ Z) : IsTraceClass (f ≫ g) := by
  rcases hf with ⟨η, hη⟩
  exact ⟨η ≫ internalDual X ◁ g, hη.comp_right g⟩

/-- Trace-class morphisms are closed under precomposition. -/
theorem IsTraceClass.comp_left {W X Y : C} [Closed W] [Closed X] (g : W ⟶ X) {f : X ⟶ Y}
    (hf : IsTraceClass f) : IsTraceClass (g ≫ f) := by
  rcases hf with ⟨η, hη⟩
  exact ⟨η ≫ (pre g).app (𝟙_ C) ▷ Y, hη.comp_left g⟩

/-- The identity morphism of any object with a left dual `D` is trace-class. -/
theorem IsTraceClass.id_of_exactPairing (D X : C) [ExactPairing D X] [Closed X] :
    IsTraceClass (𝟙 X) := by
  have : IsIso (dualTensorComparison X X) := by
    rw [dualTensorComparison_def]
    have := TauCeti.isIso_dualTensorIhom_of_exactPairing (Y := X) D
    exact NatIso.isIso_app_of_isIso (TauCeti.dualTensorIhom X) X
  rw [isTraceClass_iff_exists_curry']
  exact ⟨curry' (𝟙 X) ≫ inv (dualTensorComparison X X), by simp⟩

/-- Any morphism out of an object admitting a left dual is trace-class. -/
theorem IsTraceClass.of_exactPairing (D : C) {X Y : C} [ExactPairing D X] [Closed X]
    (f : X ⟶ Y) : IsTraceClass f := by
  simpa using (IsTraceClass.id_of_exactPairing D X).comp_right f

/-- The identity morphism of the tensor unit `𝟙_ C` is trace-class. -/
theorem IsTraceClass.id_unit [Closed (𝟙_ C)] : IsTraceClass (𝟙 (𝟙_ C)) :=
  IsTraceClass.id_of_exactPairing (𝟙_ C) (𝟙_ C)

/-- Any zero morphism in a closed monoidal category with zero morphisms is trace-class. -/
theorem IsTraceClass.zero [HasZeroMorphisms C] {X Y : C} [Closed X] :
    IsTraceClass (0 : X ⟶ Y) := by
  refine ⟨0, ?_⟩
  rw [isTraceClassClassifier_def]
  have h0 : X ◁ (0 : 𝟙_ C ⟶ internalDual X ⊗ Y) = 0 := by
    simpa using (tensorLeft X).map_zero (𝟙_ C) (internalDual X ⊗ Y)
  rw [h0, zero_comp, comp_zero]

/-- Two-evaluation interchange helper used in dualization and the diagonal lift. -/
private lemma eval_interchange {X Y : C} [Closed X] [Closed Y] :
    (α_ X (internalDual X ⊗ Y) (internalDual Y)).hom ≫
      X ◁ (α_ (internalDual X) Y (internalDual Y)).hom ≫
      X ◁ internalDual X ◁ (ihom.ev Y).app (𝟙_ C) ≫
      X ◁ (ρ_ (internalDual X)).hom ≫ (ihom.ev X).app (𝟙_ C) =
    (α_ X (internalDual X) Y).inv ▷ internalDual Y ≫
      ((ihom.ev X).app (𝟙_ C) ▷ Y) ▷ internalDual Y ≫
      (λ_ Y).hom ▷ internalDual Y ≫ (ihom.ev Y).app (𝟙_ C) := by
  have h1 :
      (α_ X (internalDual X ⊗ Y) (internalDual Y)).hom ≫
        X ◁ (α_ (internalDual X) Y (internalDual Y)).hom ≫
        X ◁ internalDual X ◁ (ihom.ev Y).app (𝟙_ C) =
      (α_ X (internalDual X) Y).inv ▷ internalDual Y ≫
        (α_ (X ⊗ internalDual X) Y (internalDual Y)).hom ≫
        (X ⊗ internalDual X) ◁ (ihom.ev Y).app (𝟙_ C) ≫
        (α_ X (internalDual X) (𝟙_ C)).hom := by
    have hα : (X ⊗ internalDual X) ◁ (ihom.ev Y).app (𝟙_ C) ≫
        (α_ X (internalDual X) (𝟙_ C)).hom =
      (α_ X (internalDual X) (Y ⊗ internalDual Y)).hom ≫
        X ◁ internalDual X ◁ (ihom.ev Y).app (𝟙_ C) :=
      associator_naturality_right X (internalDual X) ((ihom.ev Y).app (𝟙_ C))
    rw [hα]
    monoidal
  have h2 :
      ((ihom.ev X).app (𝟙_ C) ▷ Y) ▷ internalDual Y ≫
        (λ_ Y).hom ▷ internalDual Y ≫ (ihom.ev Y).app (𝟙_ C) =
      (α_ (X ⊗ internalDual X) Y (internalDual Y)).hom ≫
        (ihom.ev X).app (𝟙_ C) ▷ (Y ⊗ internalDual Y) ≫
        (𝟙_ C) ◁ (ihom.ev Y).app (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
    have hlu : (𝟙_ C) ◁ (ihom.ev Y).app (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom =
        (λ_ (Y ⊗ internalDual Y)).hom ≫ (ihom.ev Y).app (𝟙_ C) :=
      leftUnitor_naturality ((ihom.ev Y).app (𝟙_ C))
    rw [hlu, ← associator_naturality_left_assoc]
    congr 1
    have hlt : (α_ (𝟙_ C) Y (internalDual Y)).hom ≫ (λ_ (Y ⊗ internalDual Y)).hom =
        (λ_ Y).hom ▷ internalDual Y := by
      monoidal
    dsimp only [Functor.id_obj]
    rw [reassoc_of% hlt]
  have hru : (ρ_ (X ⊗ internalDual X)).hom ≫ (ihom.ev X).app (𝟙_ C) =
      (ihom.ev X).app (𝟙_ C) ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom :=
    (rightUnitor_naturality ((ihom.ev X).app (𝟙_ C))).symm
  have hexch : (X ⊗ internalDual X) ◁ (ihom.ev Y).app (𝟙_ C) ≫ (ihom.ev X).app (𝟙_ C) ▷ (𝟙_ C) =
      (ihom.ev X).app (𝟙_ C) ▷ (Y ⊗ internalDual Y) ≫ (𝟙_ C) ◁ (ihom.ev Y).app (𝟙_ C) :=
    whisker_exchange ((ihom.ev X).app (𝟙_ C)) ((ihom.ev Y).app (𝟙_ C))
  rw [reassoc_of% h1, whiskerLeft_rightUnitor_assoc, Iso.hom_inv_id_assoc, hru,
    reassoc_of% hexch, ← unitors_equal, ← h2]

/-- Direct formula for `(pre f).app (𝟙_ C)` from a trace-class classifier `η` of `f : X ⟶ Y`. -/
lemma pre_app_unit_eq_of_classifier {X Y : C} [Closed X] [Closed Y] {f : X ⟶ Y}
    {η : 𝟙_ C ⟶ internalDual X ⊗ Y} (hη : IsTraceClassClassifier f η) :
    (pre f).app (𝟙_ C) =
      (λ_ (internalDual Y)).inv ≫ η ▷ internalDual Y ≫
        (α_ (internalDual X) Y (internalDual Y)).hom ≫
        internalDual X ◁ (ihom.ev Y).app (𝟙_ C) ≫ (ρ_ (internalDual X)).hom := by
  apply uncurry_injective
  rw [uncurry_pre, uncurry_eq]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [isTraceClassClassifier_def] at hη
  rw [hη]
  have hη_pull :
      X ◁ (λ_ (internalDual Y)).inv ≫ X ◁ (η ▷ internalDual Y) =
        ((ρ_ X).inv ≫ X ◁ η) ▷ internalDual Y ≫
          (α_ X (internalDual X ⊗ Y) (internalDual Y)).hom := by
    rw [comp_whiskerRight_assoc, associator_naturality_middle]
    have hunit : X ◁ (λ_ (internalDual Y)).inv =
        (ρ_ X).inv ▷ internalDual Y ≫ (α_ X (𝟙_ C) (internalDual Y)).hom := by
      monoidal
    rw [reassoc_of% hunit]
  rw [reassoc_of% hη_pull]
  simp only [comp_whiskerRight, Category.assoc]
  congr 2
  exact eval_interchange.symm

section BraidedIdeal

variable [BraidedCategory C]

/-- The canonical tensor product pairing on internal duals
`internalDual X₁ ⊗ internalDual X₂ ⟶ internalDual (X₁ ⊗ X₂)` in a braided monoidal category. -/
def dualTensorMul (X₁ X₂ : C) [Closed X₁] [Closed X₂] [Closed (X₁ ⊗ X₂)] :
    internalDual X₁ ⊗ internalDual X₂ ⟶ internalDual (X₁ ⊗ X₂) :=
  curry (tensorμ X₁ X₂ (internalDual X₁) (internalDual X₂) ≫
    ((ihom.ev X₁).app (𝟙_ C) ⊗ₘ (ihom.ev X₂).app (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom)

@[reassoc]
lemma whiskerLeft_dualTensorMul_comp_ev (X₁ X₂ : C) [Closed X₁] [Closed X₂] [Closed (X₁ ⊗ X₂)] :
    (X₁ ⊗ X₂) ◁ dualTensorMul X₁ X₂ ≫ (ihom.ev (X₁ ⊗ X₂)).app (𝟙_ C) =
      tensorμ X₁ X₂ (internalDual X₁) (internalDual X₂) ≫
        ((ihom.ev X₁).app (𝟙_ C) ⊗ₘ (ihom.ev X₂).app (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom :=
  whiskerLeft_curry_ihom_ev_app _ _ _

/-- The tensor product of two trace-class classifiers is a classifier for the tensor product
morphism. -/
lemma IsTraceClassClassifier.tensorHom {X₁ Y₁ X₂ Y₂ : C} [Closed X₁] [Closed X₂]
    [Closed (X₁ ⊗ X₂)] {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    {η₁ : 𝟙_ C ⟶ internalDual X₁ ⊗ Y₁} {η₂ : 𝟙_ C ⟶ internalDual X₂ ⊗ Y₂}
    (hη₁ : IsTraceClassClassifier f₁ η₁) (hη₂ : IsTraceClassClassifier f₂ η₂) :
    IsTraceClassClassifier (f₁ ⊗ₘ f₂)
      ((λ_ (𝟙_ C)).inv ≫ (η₁ ⊗ₘ η₂) ≫
        tensorδ (internalDual X₁) (internalDual X₂) Y₁ Y₂ ≫
        dualTensorMul X₁ X₂ ▷ (Y₁ ⊗ Y₂)) := by
  rw [isTraceClassClassifier_iff_uncurry] at hη₁ hη₂ ⊢
  rw [uncurry_natural_left, uncurry_dualTensorComparison]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_dualTensorMul_comp_ev]
  have hassoc :
      (X₁ ⊗ X₂) ◁ tensorδ (internalDual X₁) (internalDual X₂) Y₁ Y₂ ≫
        (α_ (X₁ ⊗ X₂) (internalDual X₁ ⊗ internalDual X₂) (Y₁ ⊗ Y₂)).inv ≫
        tensorμ X₁ X₂ (internalDual X₁) (internalDual X₂) ▷ (Y₁ ⊗ Y₂) =
      tensorμ X₁ X₂ (internalDual X₁ ⊗ Y₁) (internalDual X₂ ⊗ Y₂) ≫
        ((α_ X₁ (internalDual X₁) Y₁).inv ⊗ₘ (α_ X₂ (internalDual X₂) Y₂).inv) ≫
        tensorδ (X₁ ⊗ internalDual X₁) (X₂ ⊗ internalDual X₂) Y₁ Y₂ := by
    have h := tensor_associativity X₁ X₂ (internalDual X₁) (internalDual X₂) Y₁ Y₂
    have h1 := congrArg (fun k ↦
      (X₁ ⊗ X₂) ◁ tensorδ (internalDual X₁) (internalDual X₂) Y₁ Y₂ ≫
        (α_ (X₁ ⊗ X₂) (internalDual X₁ ⊗ internalDual X₂) (Y₁ ⊗ Y₂)).inv ≫ k ≫
        ((α_ X₁ (internalDual X₁) Y₁).inv ⊗ₘ (α_ X₂ (internalDual X₂) Y₂).inv) ≫
        tensorδ (X₁ ⊗ internalDual X₁) (X₂ ⊗ internalDual X₂) Y₁ Y₂) h
    have hL :
        (X₁ ⊗ X₂) ◁ tensorδ (internalDual X₁) (internalDual X₂) Y₁ Y₂ ≫
          (α_ (X₁ ⊗ X₂) (internalDual X₁ ⊗ internalDual X₂) (Y₁ ⊗ Y₂)).inv ≫
          (tensorμ X₁ X₂ (internalDual X₁) (internalDual X₂) ▷ (Y₁ ⊗ Y₂) ≫
            tensorμ (X₁ ⊗ internalDual X₁) (X₂ ⊗ internalDual X₂) Y₁ Y₂ ≫
            ((α_ X₁ (internalDual X₁) Y₁).hom ⊗ₘ (α_ X₂ (internalDual X₂) Y₂).hom)) ≫
          ((α_ X₁ (internalDual X₁) Y₁).inv ⊗ₘ (α_ X₂ (internalDual X₂) Y₂).inv) ≫
          tensorδ (X₁ ⊗ internalDual X₁) (X₂ ⊗ internalDual X₂) Y₁ Y₂ =
        (X₁ ⊗ X₂) ◁ tensorδ (internalDual X₁) (internalDual X₂) Y₁ Y₂ ≫
          (α_ (X₁ ⊗ X₂) (internalDual X₁ ⊗ internalDual X₂) (Y₁ ⊗ Y₂)).inv ≫
          tensorμ X₁ X₂ (internalDual X₁) (internalDual X₂) ▷ (Y₁ ⊗ Y₂) := by
      simp only [Category.assoc]
      have hαcancel :
          ((α_ X₁ (internalDual X₁) Y₁).hom ⊗ₘ (α_ X₂ (internalDual X₂) Y₂).hom) ≫
            ((α_ X₁ (internalDual X₁) Y₁).inv ⊗ₘ (α_ X₂ (internalDual X₂) Y₂).inv) = 𝟙 _ := by
        rw [tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id]
      rw [reassoc_of% hαcancel, tensorμ_tensorδ, Category.comp_id]
    have hR :
        (X₁ ⊗ X₂) ◁ tensorδ (internalDual X₁) (internalDual X₂) Y₁ Y₂ ≫
          (α_ (X₁ ⊗ X₂) (internalDual X₁ ⊗ internalDual X₂) (Y₁ ⊗ Y₂)).inv ≫
          ((α_ (X₁ ⊗ X₂) (internalDual X₁ ⊗ internalDual X₂) (Y₁ ⊗ Y₂)).hom ≫
            (X₁ ⊗ X₂) ◁ tensorμ (internalDual X₁) (internalDual X₂) Y₁ Y₂ ≫
            tensorμ X₁ X₂ (internalDual X₁ ⊗ Y₁) (internalDual X₂ ⊗ Y₂)) ≫
          ((α_ X₁ (internalDual X₁) Y₁).inv ⊗ₘ (α_ X₂ (internalDual X₂) Y₂).inv) ≫
          tensorδ (X₁ ⊗ internalDual X₁) (X₂ ⊗ internalDual X₂) Y₁ Y₂ =
        tensorμ X₁ X₂ (internalDual X₁ ⊗ Y₁) (internalDual X₂ ⊗ Y₂) ≫
          ((α_ X₁ (internalDual X₁) Y₁).inv ⊗ₘ (α_ X₂ (internalDual X₂) Y₂).inv) ≫
          tensorδ (X₁ ⊗ internalDual X₁) (X₂ ⊗ internalDual X₂) Y₁ Y₂ := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        tensorδ_tensorμ, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [← hL, h1, hR]
  have hLunit :
      tensorδ (𝟙_ C) (𝟙_ C) Y₁ Y₂ ≫ (λ_ (𝟙_ C)).hom ▷ (Y₁ ⊗ Y₂) ≫ (λ_ (Y₁ ⊗ Y₂)).hom =
        (λ_ Y₁).hom ⊗ₘ (λ_ Y₂).hom := by
    have h2 := congrArg (fun k ↦
      tensorδ (𝟙_ C) (𝟙_ C) Y₁ Y₂ ≫ (λ_ (𝟙_ C)).hom ▷ (Y₁ ⊗ Y₂) ≫ k)
      (tensor_left_unitality Y₁ Y₂)
    simpa only [Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, tensorδ_tensorμ_assoc] using h2
  have hnat_ev :
      tensorδ (X₁ ⊗ internalDual X₁) (X₂ ⊗ internalDual X₂) Y₁ Y₂ ≫
        ((ihom.ev X₁).app (𝟙_ C) ⊗ₘ (ihom.ev X₂).app (𝟙_ C)) ▷ (Y₁ ⊗ Y₂) =
      ((ihom.ev X₁).app (𝟙_ C) ▷ Y₁ ⊗ₘ (ihom.ev X₂).app (𝟙_ C) ▷ Y₂) ≫
        tensorδ (𝟙_ C) (𝟙_ C) Y₁ Y₂ := by
    have h := tensorμ_natural_left ((ihom.ev X₁).app (𝟙_ C)) ((ihom.ev X₂).app (𝟙_ C)) Y₁ Y₂
    have h1 := congrArg (fun k ↦
      tensorδ (X₁ ⊗ internalDual X₁) (X₂ ⊗ internalDual X₂) Y₁ Y₂ ≫ k ≫
        tensorδ (𝟙_ C) (𝟙_ C) Y₁ Y₂) h
    change tensorδ (X₁ ⊗ internalDual X₁) (X₂ ⊗ internalDual X₂) Y₁ Y₂ ≫
        (((ihom.ev X₁).app (𝟙_ C) ⊗ₘ (ihom.ev X₂).app (𝟙_ C)) ▷ (Y₁ ⊗ Y₂) ≫
          tensorμ (𝟙_ C) (𝟙_ C) Y₁ Y₂) ≫ tensorδ (𝟙_ C) (𝟙_ C) Y₁ Y₂ =
      tensorδ (X₁ ⊗ internalDual X₁) (X₂ ⊗ internalDual X₂) Y₁ Y₂ ≫
        (tensorμ (X₁ ⊗ internalDual X₁) (X₂ ⊗ internalDual X₂) Y₁ Y₂ ≫
          ((ihom.ev X₁).app (𝟙_ C) ▷ Y₁ ⊗ₘ (ihom.ev X₂).app (𝟙_ C) ▷ Y₂)) ≫
          tensorδ (𝟙_ C) (𝟙_ C) Y₁ Y₂ at h1
    simp only [Category.assoc, tensorμ_tensorδ, tensorδ_tensorμ_assoc] at h1
    dsimp only [Functor.id_obj] at h1
    rw [Category.comp_id] at h1
    exact h1
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, reassoc_of% hassoc,
    reassoc_of% hnat_ev, hLunit,
    tensorμ_natural_right_assoc X₁ X₂ η₁ η₂, tensor_right_unitality_assoc]
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom]
  have h1 : (ρ_ X₁).hom ≫ f₁ =
      X₁ ◁ η₁ ≫ (α_ X₁ (internalDual X₁) Y₁).inv ≫ (ihom.ev X₁).app (𝟙_ C) ▷ Y₁ ≫ (λ_ Y₁).hom := by
    simpa only [uncurry_natural_left, uncurry_dualTensorComparison, Category.assoc] using hη₁
  have h2 : (ρ_ X₂).hom ≫ f₂ =
      X₂ ◁ η₂ ≫ (α_ X₂ (internalDual X₂) Y₂).inv ≫ (ihom.ev X₂).app (𝟙_ C) ▷ Y₂ ≫ (λ_ Y₂).hom := by
    simpa only [uncurry_natural_left, uncurry_dualTensorComparison, Category.assoc] using hη₂
  rw [h1, h2]

/-- The tensor product of two trace-class morphisms in a closed braided monoidal category is
trace-class. -/
theorem IsTraceClass.tensorHom {X₁ Y₁ X₂ Y₂ : C} [Closed X₁] [Closed X₂] [Closed (X₁ ⊗ X₂)]
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (hf₁ : IsTraceClass f₁) (hf₂ : IsTraceClass f₂) :
    IsTraceClass (f₁ ⊗ₘ f₂) := by
  rcases hf₁ with ⟨η₁, hη₁⟩
  rcases hf₂ with ⟨η₂, hη₂⟩
  exact ⟨_, hη₁.tensorHom hη₂⟩

end BraidedIdeal

/-! ### 3. Dualization, strong monoidal functors, and the canonical diagonal lift -/

section Dualization

variable [SymmetricCategory C]

/-- Given a classifier `η : 𝟙_ C ⟶ internalDual X ⊗ Y` of `f : X ⟶ Y`, its braided
double-dual image classifies `(pre f).app (𝟙_ C) : internalDual Y ⟶ internalDual X`. -/
lemma IsTraceClassClassifier.dual {X Y : C} [Closed X] [Closed Y] [Closed (internalDual Y)]
    {f : X ⟶ Y} {η : 𝟙_ C ⟶ internalDual X ⊗ Y} (hη : IsTraceClassClassifier f η) :
    IsTraceClassClassifier ((pre f).app (𝟙_ C))
      (η ≫ (β_ (internalDual X) Y).hom ≫ toDoubleDual Y ▷ internalDual X) := by
  rw [isTraceClassClassifier_def, pre_app_unit_eq_of_classifier hη]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_toDoubleDual_comp_ev]
  have hη_swap :
      (ρ_ (internalDual Y)).inv ≫ internalDual Y ◁ η =
        (λ_ (internalDual Y)).inv ≫ η ▷ internalDual Y ≫
          (β_ (internalDual X ⊗ Y) (internalDual Y)).hom := by
    rw [braiding_naturality_left, ← leftUnitor_inv_braiding_assoc]
  rw [reassoc_of% hη_swap]
  congr 2
  have hbraid :
      (β_ (internalDual X ⊗ Y) (internalDual Y)).hom ≫
        internalDual Y ◁ (β_ (internalDual X) Y).hom ≫
        (α_ (internalDual Y) Y (internalDual X)).inv ≫
        (β_ (internalDual Y) Y).hom ▷ internalDual X =
      (α_ (internalDual X) Y (internalDual Y)).hom ≫
        (β_ (internalDual X) (Y ⊗ internalDual Y)).hom := by
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
    simp only [Category.assoc]
    have hyb := yang_baxter (internalDual X) Y (internalDual Y)
    have h1 := congrArg (fun k ↦ (α_ (internalDual X) Y (internalDual Y)).hom ≫ k ≫
      (α_ (internalDual Y) Y (internalDual X)).inv ≫
      (β_ (internalDual Y) Y).hom ▷ internalDual X) hyb
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      SymmetricCategory.symmetry, id_whiskerRight, Category.comp_id] at h1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h1.symm
  rw [comp_whiskerRight_assoc, reassoc_of% hbraid, ← braiding_naturality_right_assoc]
  have hβunit : (β_ (internalDual X) (𝟙_ C)).hom ≫ (λ_ (internalDual X)).hom =
      (ρ_ (internalDual X)).hom :=
    braiding_leftUnitor (internalDual X)
  change (α_ (internalDual X) Y (internalDual Y)).hom ≫
      internalDual X ◁ (ihom.ev Y).app (𝟙_ C) ≫ (ρ_ (internalDual X)).hom =
    (α_ (internalDual X) Y (internalDual Y)).hom ≫
      internalDual X ◁ (ihom.ev Y).app (𝟙_ C) ≫
        (β_ (internalDual X) (𝟙_ C)).hom ≫ (λ_ (internalDual X)).hom
  rw [hβunit]

/-- In a closed symmetric monoidal category, the internal dual `(pre f).app (𝟙_ C)` of a
trace-class morphism `f : X ⟶ Y` is trace-class. -/
theorem IsTraceClass.dual {X Y : C} [Closed X] [Closed Y] [Closed (internalDual Y)]
    {f : X ⟶ Y} (hf : IsTraceClass f) : IsTraceClass ((pre f).app (𝟙_ C)) := by
  rcases hf with ⟨η, hη⟩
  exact ⟨_, hη.dual⟩

end Dualization

section Functor

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- For a strong monoidal functor `F : C ⥤ D`, the canonical dual comparison morphism
`F(Xᵛ) ⟶ F(X)ᵛ`, defined as
`(F.ihomComparison X).app (𝟙_ C) ≫ (ihom (F.obj X)).map (OplaxMonoidal.η F)`. -/
def dualComparison (X : C) [Closed X] [Closed (F.obj X)] :
    F.obj (internalDual X) ⟶ internalDual (F.obj X) :=
  (F.ihomComparison X).app (𝟙_ C) ≫ (ihom (F.obj X)).map (Functor.OplaxMonoidal.η F)

lemma dualComparison_def (X : C) [Closed X] [Closed (F.obj X)] :
    dualComparison F X =
      (F.ihomComparison X).app (𝟙_ C) ≫ (ihom (F.obj X)).map (Functor.OplaxMonoidal.η F) :=
  rfl

@[reassoc (attr := simp)]
lemma whiskerLeft_dualComparison_comp_ev (X : C) [Closed X] [Closed (F.obj X)] :
    F.obj X ◁ dualComparison F X ≫ (ihom.ev (F.obj X)).app (𝟙_ D) =
      Functor.LaxMonoidal.μ F X (internalDual X) ≫
        F.map ((ihom.ev X).app (𝟙_ C)) ≫ Functor.OplaxMonoidal.η F :=
  Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev F X

@[simp]
lemma uncurry_dualComparison (X : C) [Closed X] [Closed (F.obj X)] :
    uncurry (dualComparison F X) =
      Functor.LaxMonoidal.μ F X (internalDual X) ≫
        F.map ((ihom.ev X).app (𝟙_ C)) ≫ Functor.OplaxMonoidal.η F := by
  rw [uncurry_eq, whiskerLeft_dualComparison_comp_ev]

/-- The dual comparison `dualComparison F` is contravariantly natural in `X`. -/
@[reassoc]
theorem dualComparison_naturality {X Y : C} [Closed X] [Closed Y] [Closed (F.obj X)]
    [Closed (F.obj Y)] (f : X ⟶ Y) :
    F.map ((pre f).app (𝟙_ C)) ≫ dualComparison F X =
      dualComparison F Y ≫ (pre (F.map f)).app (𝟙_ D) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app, uncurry_dualComparison, uncurry_dualComparison,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp_assoc, id_tensor_pre_app_comp_ev]

/-- A strong monoidal functor transports trace-class classifiers along `dualComparison F`. -/
lemma IsTraceClassClassifier.map {X Y : C} [Closed X] [Closed (F.obj X)] {f : X ⟶ Y}
    {η : 𝟙_ C ⟶ internalDual X ⊗ Y} (hη : IsTraceClassClassifier f η) :
    IsTraceClassClassifier (F.map f)
      (Functor.LaxMonoidal.ε F ≫ F.map η ≫ Functor.OplaxMonoidal.δ F (internalDual X) Y ≫
        dualComparison F X ▷ F.obj Y) := by
  rw [isTraceClassClassifier_def] at hη ⊢
  rw [hη]
  simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_dualComparison_comp_ev]
  simp only [comp_whiskerRight, Category.assoc]
  rw [Functor.Monoidal.map_rightUnitor_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_leftUnitor]
  simp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.id_obj, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]

/-- Any strong monoidal functor `F : C ⥤ D` preserves trace-class morphisms. -/
theorem IsTraceClass.map {X Y : C} [Closed X] [Closed (F.obj X)] {f : X ⟶ Y}
    (hf : IsTraceClass f) : IsTraceClass (F.map f) := by
  rcases hf with ⟨η, hη⟩
  exact ⟨_, hη.map F⟩

/-- Given a strong monoidal functor `F : C ⥤ D` and a classifier `η : 𝟙_ C ⟶ internalDual X ⊗ Y`
of `f : X ⟶ Y`, construct the canonical diagonal lift
`internalDual (F.obj Y) ⟶ F.obj (internalDual X)` making both triangles of the naturality square
for `dualComparison F` commute. -/
def dualTraceClassLift {X Y : C} [Closed X] [Closed (F.obj Y)]
    (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    internalDual (F.obj Y) ⟶ F.obj (internalDual X) :=
  (λ_ (internalDual (F.obj Y))).inv ≫
    (Functor.LaxMonoidal.ε F ≫ F.map η ≫ Functor.OplaxMonoidal.δ F (internalDual X) Y) ▷
      internalDual (F.obj Y) ≫
    (α_ (F.obj (internalDual X)) (F.obj Y) (internalDual (F.obj Y))).hom ≫
    F.obj (internalDual X) ◁ (ihom.ev (F.obj Y)).app (𝟙_ D) ≫
    (ρ_ (F.obj (internalDual X))).hom

lemma dualTraceClassLift_def {X Y : C} [Closed X] [Closed (F.obj Y)]
    (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    dualTraceClassLift F η =
      (λ_ (internalDual (F.obj Y))).inv ≫
        (Functor.LaxMonoidal.ε F ≫ F.map η ≫ Functor.OplaxMonoidal.δ F (internalDual X) Y) ▷
          internalDual (F.obj Y) ≫
        (α_ (F.obj (internalDual X)) (F.obj Y) (internalDual (F.obj Y))).hom ≫
        F.obj (internalDual X) ◁ (ihom.ev (F.obj Y)).app (𝟙_ D) ≫
        (ρ_ (F.obj (internalDual X))).hom :=
  rfl

/-- Lower triangle of the trace-class dualization square:
`dualTraceClassLift F η ≫ dualComparison F X = (pre (F.map f)).app (𝟙_ D)`. -/
@[reassoc]
theorem dualTraceClassLift_comp_dualComparison {X Y : C} [Closed X] [Closed (F.obj X)]
    [Closed (F.obj Y)] {f : X ⟶ Y} {η : 𝟙_ C ⟶ internalDual X ⊗ Y}
    (hη : IsTraceClassClassifier f η) :
    dualTraceClassLift F η ≫ dualComparison F X = (pre (F.map f)).app (𝟙_ D) := by
  rw [pre_app_unit_eq_of_classifier (hη.map F), dualTraceClassLift_def]
  simp only [Category.assoc]
  rw [← rightUnitor_naturality (dualComparison F X)]
  have hexch :
      F.obj (internalDual X) ◁ (ihom.ev (F.obj Y)).app (𝟙_ D) ≫ dualComparison F X ▷ (𝟙_ D) =
        dualComparison F X ▷ (F.obj Y ⊗ internalDual (F.obj Y)) ≫
          internalDual (F.obj X) ◁ (ihom.ev (F.obj Y)).app (𝟙_ D) :=
    whisker_exchange (dualComparison F X) ((ihom.ev (F.obj Y)).app (𝟙_ D))
  rw [reassoc_of% hexch, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc]
  simp only [Category.assoc]

/-- Upper triangle of the trace-class dualization square:
`dualComparison F Y ≫ dualTraceClassLift F η = F.map ((pre f).app (𝟙_ C))`. -/
@[reassoc]
theorem dualComparison_comp_dualTraceClassLift {X Y : C} [Closed X] [Closed Y]
    [Closed (F.obj Y)] {f : X ⟶ Y} {η : 𝟙_ C ⟶ internalDual X ⊗ Y}
    (hη : IsTraceClassClassifier f η) :
    dualComparison F Y ≫ dualTraceClassLift F η = F.map ((pre f).app (𝟙_ C)) := by
  rw [pre_app_unit_eq_of_classifier hη, dualTraceClassLift_def]
  simp only [Functor.map_comp]
  rw [Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_rightUnitor]
  simp only [Functor.id_obj, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_dualComparison_comp_ev]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]

end Functor

end TraceClass

/-! ### 4. Nuclear objects and the internal-Hom comparison on sequential colimits -/

section Nuclear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object `M : C` is *basic nuclear* if it is isomorphic to the colimit of a sequential
diagram `D : ℕ ⥤ C` whose step transition morphisms `D.map (homOfLE (Nat.le_succ n))` are all
trace-class. -/
def IsBasicNuclear [MonoidalClosed C] (M : C) : Prop :=
  ∃ (D : ℕ ⥤ C) (c : Cocone D),
    Nonempty (IsColimit c) ∧ Nonempty (M ≅ c.pt) ∧
      ∀ n : ℕ, IsTraceClass (D.map (homOfLE (Nat.le_succ n)))

lemma isBasicNuclear_def [MonoidalClosed C] (M : C) :
    IsBasicNuclear M ↔
      ∃ (D : ℕ ⥤ C) (c : Cocone D),
        Nonempty (IsColimit c) ∧ Nonempty (M ≅ c.pt) ∧
          ∀ n : ℕ, IsTraceClass (D.map (homOfLE (Nat.le_succ n))) :=
  Iff.rfl

/-- An object `M : C` is *nuclear* relative to a predicate `P_compact : C → Prop` of compact test
objects if every morphism `P ⟶ M` with `P_compact P` is trace-class. -/
def IsNuclear [MonoidalClosed C] (P_compact : C → Prop) (M : C) : Prop :=
  ∀ ⦃P : C⦄, P_compact P → ∀ (f : P ⟶ M), IsTraceClass f

lemma isNuclear_def [MonoidalClosed C] (P_compact : C → Prop) (M : C) :
    IsNuclear P_compact M ↔ ∀ ⦃P : C⦄, P_compact P → ∀ (f : P ⟶ M), IsTraceClass f :=
  Iff.rfl

/-- Nuclearity is preserved under isomorphism. -/
lemma IsNuclear.of_iso [MonoidalClosed C] {P_compact : C → Prop} {M N : C}
    (hM : IsNuclear P_compact M) (e : M ≅ N) : IsNuclear P_compact N := by
  intro P hP f
  simpa using (hM hP (f ≫ e.inv)).comp_right e.hom

/-- Basic nuclearity is preserved under isomorphism. -/
lemma IsBasicNuclear.of_iso [MonoidalClosed C] {M N : C} (hM : IsBasicNuclear M) (e : M ≅ N) :
    IsBasicNuclear N := by
  rcases hM with ⟨D, c, hc, ⟨eM⟩, htr⟩
  exact ⟨D, c, hc, ⟨e.symm.trans eM⟩, htr⟩

/-- Any object whose identity morphism is trace-class is nuclear relative to every class of test
objects. -/
lemma IsNuclear.of_isTraceClass_id [MonoidalClosed C] {P_compact : C → Prop} {M : C}
    (hM : IsTraceClass (𝟙 M)) : IsNuclear P_compact M :=
  fun _ _ f ↦ by simpa using hM.comp_left f

/-- Any object whose identity morphism is trace-class is basic nuclear (via the constant sequential
diagram). -/
lemma IsBasicNuclear.of_isTraceClass_id [MonoidalClosed C] {M : C} (hM : IsTraceClass (𝟙 M)) :
    IsBasicNuclear M :=
  ⟨(Functor.const ℕ).obj M, ⟨M, { app := fun _ ↦ 𝟙 M }⟩,
    ⟨{ desc := fun s ↦ s.ι.app 0
       fac := fun s n ↦ by simpa using (s.w (homOfLE (Nat.zero_le n))).symm
       uniq := fun s m hm ↦ by simpa using hm 0 }⟩,
    ⟨Iso.refl M⟩, fun _ ↦ hM⟩

/-- Given a closed object `P` and a classifier `η : 𝟙_ C ⟶ internalDual X ⊗ Y` of `f : X ⟶ Y`,
construct the canonical factorization morphism `(ihom P).obj X ⟶ internalDual P ⊗ Y`
using internal composition `MonoidalClosed.comp P X (𝟙_ C)`. -/
def ihomMapFactorOfClassifier (P : C) {X Y : C} [Closed P] [Closed X]
    (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    (ihom P).obj X ⟶ internalDual P ⊗ Y :=
  (ρ_ ((ihom P).obj X)).inv ≫ (ihom P).obj X ◁ η ≫
    (α_ ((ihom P).obj X) (internalDual X) Y).inv ≫
    MonoidalClosed.comp P X (𝟙_ C) ▷ Y

lemma ihomMapFactorOfClassifier_def (P : C) {X Y : C} [Closed P] [Closed X]
    (η : 𝟙_ C ⟶ internalDual X ⊗ Y) :
    ihomMapFactorOfClassifier P η =
      (ρ_ ((ihom P).obj X)).inv ≫ (ihom P).obj X ◁ η ≫
        (α_ ((ihom P).obj X) (internalDual X) Y).inv ≫
        MonoidalClosed.comp P X (𝟙_ C) ▷ Y :=
  rfl

/-- Upper triangle of the nuclear internal-Hom factorization:
`ihomMapFactorOfClassifier P η ≫ dualTensorComparison P Y = (ihom P).map f`. -/
@[reassoc]
theorem ihomMapFactorOfClassifier_comp_dualTensorComparison (P : C) {X Y : C} [Closed P]
    [Closed X] {f : X ⟶ Y} {η : 𝟙_ C ⟶ internalDual X ⊗ Y}
    (hη : IsTraceClassClassifier f η) :
    ihomMapFactorOfClassifier P η ≫ dualTensorComparison P Y = (ihom P).map f := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_dualTensorComparison, uncurry_ihom_map,
    ihomMapFactorOfClassifier_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← uncurry_eq, MonoidalClosed.comp_eq, uncurry_curry, MonoidalClosed.compTranspose_eq]
  rw [isTraceClassClassifier_def] at hη
  rw [hη]
  simp only [comp_whiskerRight, Category.assoc]
  have hstep1 :
      P ◁ (ρ_ ((ihom P).obj X)).inv ≫ P ◁ (ihom P).obj X ◁ η ≫
        P ◁ (α_ ((ihom P).obj X) (internalDual X) Y).inv ≫
        (α_ P ((ihom P).obj X ⊗ internalDual X) Y).inv ≫
        (α_ P ((ihom P).obj X) (internalDual X)).inv ▷ Y =
      (ρ_ (P ⊗ (ihom P).obj X)).inv ≫ (P ⊗ (ihom P).obj X) ◁ η ≫
        (α_ (P ⊗ (ihom P).obj X) (internalDual X) Y).inv := by
    have hpent :
        P ◁ (α_ ((ihom P).obj X) (internalDual X) Y).inv ≫
          (α_ P ((ihom P).obj X ⊗ internalDual X) Y).inv ≫
          (α_ P ((ihom P).obj X) (internalDual X)).inv ▷ Y =
        (α_ P ((ihom P).obj X) (internalDual X ⊗ Y)).inv ≫
          (α_ (P ⊗ (ihom P).obj X) (internalDual X) Y).inv := by
      monoidal
    have hrunit :
        P ◁ (ρ_ ((ihom P).obj X)).inv ≫ P ◁ (ihom P).obj X ◁ η ≫
          (α_ P ((ihom P).obj X) (internalDual X ⊗ Y)).inv =
        (ρ_ (P ⊗ (ihom P).obj X)).inv ≫ (P ⊗ (ihom P).obj X) ◁ η := by
      rw [associator_inv_naturality_right]
      have hru : P ◁ (ρ_ ((ihom P).obj X)).inv ≫ (α_ P ((ihom P).obj X) (𝟙_ C)).inv =
          (ρ_ (P ⊗ (ihom P).obj X)).inv := by
        monoidal
      rw [reassoc_of% hru]
    rw [hpent, reassoc_of% hrunit]
  rw [reassoc_of% hstep1]
  have hev_left :
      (α_ (P ⊗ (ihom P).obj X) (internalDual X) Y).inv ≫
        ((ihom.ev P).app X ▷ internalDual X) ▷ Y =
      (ihom.ev P).app X ▷ (internalDual X ⊗ Y) ≫ (α_ X (internalDual X) Y).inv :=
    (associator_inv_naturality_left ((ihom.ev P).app X) (internalDual X) Y).symm
  rw [reassoc_of% hev_left, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- Lower triangle of the nuclear internal-Hom factorization:
`dualTensorComparison P X ≫ ihomMapFactorOfClassifier P η = internalDual P ◁ f`. -/
@[reassoc]
theorem dualTensorComparison_comp_ihomMapFactorOfClassifier (P : C) {X Y : C} [Closed P]
    [Closed X] {f : X ⟶ Y} {η : 𝟙_ C ⟶ internalDual X ⊗ Y}
    (hη : IsTraceClassClassifier f η) :
    dualTensorComparison P X ≫ ihomMapFactorOfClassifier P η = internalDual P ◁ f := by
  rw [ihomMapFactorOfClassifier_def, (isTraceClassClassifier_def f η).mp hη]
  have hcomp_eval :
      dualTensorComparison P X ▷ internalDual X ≫ MonoidalClosed.comp P X (𝟙_ C) =
        (α_ (internalDual P) X (internalDual X)).hom ≫
          internalDual P ◁ (ihom.ev X).app (𝟙_ C) ≫ (ρ_ (internalDual P)).hom := by
    apply uncurry_injective
    rw [uncurry_natural_left, MonoidalClosed.comp_eq, uncurry_curry,
      MonoidalClosed.compTranspose_eq, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, whiskerLeft_dualTensorComparison_comp_ev]
    simp only [uncurry_eq, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [Iso.inv_comp_eq]
    exact (eval_interchange (X := P) (Y := X)).symm
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, hcomp_eval]
  simp only [comp_whiskerRight]
  have hcoh :
      (ρ_ (internalDual P ⊗ X)).inv ≫ (internalDual P ⊗ X) ◁ η ≫
        (α_ (internalDual P ⊗ X) (internalDual X) Y).inv ≫
        (α_ (internalDual P) X (internalDual X)).hom ▷ Y ≫
        (internalDual P ◁ (ihom.ev X).app (𝟙_ C)) ▷ Y ≫
        (ρ_ (internalDual P)).hom ▷ Y =
      internalDual P ◁ (ρ_ X).inv ≫ internalDual P ◁ X ◁ η ≫
        internalDual P ◁ (α_ X (internalDual X) Y).inv ≫
        internalDual P ◁ ((ihom.ev X).app (𝟙_ C) ▷ Y) ≫ internalDual P ◁ (λ_ Y).hom := by
    have hstep1 :
        (ρ_ (internalDual P ⊗ X)).inv ≫ (internalDual P ⊗ X) ◁ η ≫
          (α_ (internalDual P ⊗ X) (internalDual X) Y).inv ≫
          (α_ (internalDual P) X (internalDual X)).hom ▷ Y =
        internalDual P ◁ (ρ_ X).inv ≫ internalDual P ◁ X ◁ η ≫
          internalDual P ◁ (α_ X (internalDual X) Y).inv ≫
          (α_ (internalDual P) (X ⊗ internalDual X) Y).inv := by
      have h1 :
          (ρ_ (internalDual P ⊗ X)).inv ≫ (internalDual P ⊗ X) ◁ η =
            internalDual P ◁ (ρ_ X).inv ≫ internalDual P ◁ X ◁ η ≫
              (α_ (internalDual P) X (internalDual X ⊗ Y)).inv := by
        rw [associator_inv_naturality_right]
        have hru : (ρ_ (internalDual P ⊗ X)).inv =
            internalDual P ◁ (ρ_ X).inv ≫ (α_ (internalDual P) X (𝟙_ C)).inv := by
          monoidal
        rw [hru, Category.assoc]
      rw [reassoc_of% h1]
      congr 2
      monoidal
    have hstep2 :
        (α_ (internalDual P) (X ⊗ internalDual X) Y).inv ≫
          (internalDual P ◁ (ihom.ev X).app (𝟙_ C)) ▷ Y =
        internalDual P ◁ ((ihom.ev X).app (𝟙_ C) ▷ Y) ≫ (α_ (internalDual P) (𝟙_ C) Y).inv :=
      (associator_inv_naturality_middle (internalDual P) ((ihom.ev X).app (𝟙_ C)) Y).symm
    rw [reassoc_of% hstep1, reassoc_of% hstep2]
    congr 4
    monoidal
  simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using hcoh

/-- If `c : Cocone D` is a colimit of a sequential diagram `D : ℕ ⥤ C` with trace-class step maps,
and both `tensorLeft (internalDual P)` and `ihom P` preserve `c`, then the dual-tensor comparison
`dualTensorComparison P c.pt : internalDual P ⊗ c.pt ⟶ (ihom P).obj c.pt` is an isomorphism. -/
theorem isIso_dualTensorComparison_of_sequentialColimit [MonoidalClosed C] (P : C)
    (D : ℕ ⥤ C) (c : Cocone D) (hc : IsColimit c)
    (htr : ∀ n : ℕ, IsTraceClass (D.map (homOfLE (Nat.le_succ n))))
    [PreservesColimit D (tensorLeft (internalDual P))]
    [PreservesColimit D (ihom P)] :
    IsIso (dualTensorComparison P c.pt) := by
  classical
  let hL : IsColimit ((tensorLeft (internalDual P)).mapCocone c) :=
    isColimitOfPreserves (tensorLeft (internalDual P)) hc
  let hR : IsColimit ((ihom P).mapCocone c) :=
    isColimitOfPreserves (ihom P) hc
  let η : ∀ n : ℕ, 𝟙_ C ⟶ internalDual (D.obj n) ⊗ D.obj (n + 1) :=
    fun n ↦ (htr n).choose
  have hη : ∀ n : ℕ, IsTraceClassClassifier (D.map (homOfLE (Nat.le_succ n))) (η n) :=
    fun n ↦ (htr n).choose_spec
  let leg : ∀ n : ℕ, (ihom P).obj (D.obj n) ⟶ internalDual P ⊗ c.pt :=
    fun n ↦ ihomMapFactorOfClassifier P (η n) ≫ internalDual P ◁ c.ι.app (n + 1)
  have hleg_step : ∀ n : ℕ,
      (ihom P).map (D.map (homOfLE (Nat.le_succ n))) ≫ leg (n + 1) = leg n := by
    intro n
    dsimp only [leg]
    rw [← ihomMapFactorOfClassifier_comp_dualTensorComparison P (hη n), Category.assoc,
      dualTensorComparison_comp_ihomMapFactorOfClassifier_assoc P (hη (n + 1)),
      ← MonoidalCategory.whiskerLeft_comp, c.w (homOfLE (Nat.le_succ (n + 1)))]
  have hleg_w : ∀ {i j : ℕ} (hij : i ⟶ j),
      (ihom P).map (D.map hij) ≫ leg j = leg i := by
    intro i j hij
    have hle : i ≤ j := leOfHom hij
    have hgen : ∀ k : ℕ, (ihom P).map (D.map (homOfLE (Nat.le_add_right i k))) ≫ leg (i + k) =
        leg i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hcomp : homOfLE (Nat.le_add_right i (k + 1)) =
            homOfLE (Nat.le_add_right i k) ≫ homOfLE (Nat.le_succ (i + k)) := rfl
        rw [hcomp, D.map_comp, (ihom P).map_comp, Category.assoc]
        exact (congrArg _ (hleg_step (i + k))).trans ih
    rcases Nat.exists_eq_add_of_le hle with ⟨k, rfl⟩
    have heq : hij = homOfLE (Nat.le_add_right i k) := Subsingleton.elim _ _
    rw [heq]
    exact hgen k
  let s : Cocone (D ⋙ ihom P) :=
    { pt := internalDual P ⊗ c.pt
      ι := { app := leg, naturality := fun {i j} hij ↦ by simpa using hleg_w hij } }
  let invMap : (ihom P).obj c.pt ⟶ internalDual P ⊗ c.pt := hR.desc s
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply hL.hom_ext
    intro n
    simp only [Functor.mapCocone_ι_app, curriedTensor_obj_map]
    rw [dualTensorComparison_naturality_right_assoc]
    have hdesc : (ihom P).map (c.ι.app n) ≫ invMap = leg n := hR.fac s n
    rw [hdesc]
    dsimp only [leg]
    rw [dualTensorComparison_comp_ihomMapFactorOfClassifier_assoc P (hη n),
      ← MonoidalCategory.whiskerLeft_comp, c.w (homOfLE (Nat.le_succ n))]
    simp
  · apply hR.hom_ext
    intro n
    simp only [Functor.mapCocone_ι_app]
    have hdesc : (ihom P).map (c.ι.app n) ≫ invMap = leg n := hR.fac s n
    rw [reassoc_of% hdesc]
    dsimp only [leg]
    rw [Category.assoc, dualTensorComparison_naturality_right,
      ihomMapFactorOfClassifier_comp_dualTensorComparison_assoc P (hη n),
      ← (ihom P).map_comp, c.w (homOfLE (Nat.le_succ n))]
    simp

end Nuclear

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness in `Type 0`: the identity morphism on the tensor unit `𝟙_ (Type 0)` is
trace-class. -/
theorem isTraceClass_id_unit_type : IsTraceClass (𝟙 (𝟙_ (Type 0))) :=
  IsTraceClass.id_unit

/-- Positive witness in `ModuleCat ℤ`: the identity morphism on `ModuleCat.of ℤ ℤ` is
trace-class. -/
theorem isTraceClass_id_int_moduleCat :
    IsTraceClass (𝟙 (ModuleCat.of ℤ ℤ)) :=
  IsTraceClass.id_unit

/-- In `Type 0`, every trace-class morphism `f : X ⟶ Y` is constant (any two inputs have the
same image). -/
theorem isTraceClass_type_const {X Y : Type 0} {f : X ⟶ Y} (hf : IsTraceClass f) (x₁ x₂ : X) :
    f x₁ = f x₂ := by
  rcases hf with ⟨η, hη⟩
  rw [isTraceClassClassifier_def] at hη
  have h1 := congrArg (fun g : X ⟶ Y ↦ g x₁) hη
  have h2 := congrArg (fun g : X ⟶ Y ↦ g x₂) hη
  exact h1.trans h2.symm

/-- Negative witness in `Type 0`: `𝟙 Bool` is not trace-class. -/
theorem not_isTraceClass_id_bool : ¬ IsTraceClass (𝟙 Bool) := by
  intro h
  have htf := isTraceClass_type_const h true false
  exact Bool.noConfusion htf

end Witnesses

end CategoryTheory.MonoidalClosed
