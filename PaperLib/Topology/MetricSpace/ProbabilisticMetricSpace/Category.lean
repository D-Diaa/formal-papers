module

public import PaperLib.Topology.MetricSpace.ProbabilisticMetricSpace.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget

/-!
# Categories of Probabilistic Metric Spaces

This module defines the concrete category `PaperLib.CategoryTheory.ProbMetCat` of probabilistic
metric spaces over a fixed continuous triangular norm $T$ with non-expansive maps as morphisms,
together with the full subcategory `PaperLib.CategoryTheory.ProbMetLimCat` of probabilistic metric
spaces satisfying the limit-at-infinity condition `PaperLib.IsLimProbabilisticMetricSpace`:

1. **`PaperLib.CategoryTheory.ProbMetCat`**: bundled objects $(X, \alpha)$ equipped with
   `PaperLib.ProbabilisticMetricSpace T X`, morphisms
   `PaperLib.CategoryTheory.ProbMetCat.Hom` wrapping
   `PaperLib.ProbabilisticMetricSpace.NonExpansiveMap T X Y`, `Category`, `ConcreteCategory`, and
   extensionality/coercion/forgetful functor lemmas.
2. **`PaperLib.CategoryTheory.ProbMetLimCat`**: full subcategory of objects satisfying
   `PaperLib.IsLimProbabilisticMetricSpace T X`, equipped with `Category`, `ConcreteCategory`,
   `HasForget₂` to `PaperLib.CategoryTheory.ProbMetCat`, and the fully faithful inclusion functor
   `PaperLib.CategoryTheory.ProbMetLimCat.toProbMetCat`.
3. **Categorical witnesses**: `PaperLib.CategoryTheory.ProbMetCat.ofMetricSpace`,
   `PaperLib.CategoryTheory.ProbMetLimCat.ofMetricSpace`,
   `PaperLib.CategoryTheory.ProbMetLimCat.cauchyReal`, and
   `PaperLib.CategoryTheory.ProbMetLimCat.exists_not_iso_toProbMetCat` demonstrating that
   `PaperLib.CategoryTheory.ProbMetLimCat` is inhabited and strictly smaller than
   `PaperLib.CategoryTheory.ProbMetCat`.

## Main declarations

- `PaperLib.CategoryTheory.ProbMetCat`, `PaperLib.CategoryTheory.ProbMetCat.of`,
  `PaperLib.CategoryTheory.ProbMetCat.Hom`, `PaperLib.CategoryTheory.ProbMetCat.instCategory`,
  `PaperLib.CategoryTheory.ProbMetCat.instConcreteCategory`,
  `PaperLib.CategoryTheory.ProbMetCat.Hom.hom`, `PaperLib.CategoryTheory.ProbMetCat.ofHom`,
  `PaperLib.CategoryTheory.ProbMetCat.hom_ext`, `PaperLib.CategoryTheory.ProbMetCat.coe_id`,
  `PaperLib.CategoryTheory.ProbMetCat.coe_comp`, `PaperLib.CategoryTheory.ProbMetCat.forget_obj`,
  `PaperLib.CategoryTheory.ProbMetCat.forget_map`.
- `PaperLib.CategoryTheory.ProbMetLimCat`, `PaperLib.CategoryTheory.ProbMetLimCat.of`,
  `PaperLib.CategoryTheory.ProbMetLimCat.instCategory`,
  `PaperLib.CategoryTheory.ProbMetLimCat.instConcreteCategory`,
  `PaperLib.CategoryTheory.ProbMetLimCat.instHasForget₂`,
  `PaperLib.CategoryTheory.ProbMetLimCat.hom_ext`,
  `PaperLib.CategoryTheory.ProbMetLimCat.coe_id`,
  `PaperLib.CategoryTheory.ProbMetLimCat.coe_comp`,
  `PaperLib.CategoryTheory.ProbMetLimCat.forget_obj`,
  `PaperLib.CategoryTheory.ProbMetLimCat.forget_map`,
  `PaperLib.CategoryTheory.ProbMetLimCat.toProbMetCat`,
  `PaperLib.CategoryTheory.ProbMetLimCat.instFullToProbMetCat`,
  `PaperLib.CategoryTheory.ProbMetLimCat.instFaithfulToProbMetCat`.

## References

- B. Schweizer and A. Sklar, *Probabilistic Metric Spaces*, North-Holland, New York, 1983.
  ISBN: 978-0-486-44514-4.
- O. Hadžić and E. Pap, *Fixed Point Theory in Probabilistic Metric Spaces*, Springer
  Netherlands, 2001. DOI: 10.1007/978-94-017-1560-7.
- D. Hofmann and C. D. Reis, *Probabilistic metric spaces as enriched categories*, Fuzzy Sets and
  Systems, 2013. DOI: 10.1016/j.fss.2012.05.005.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open scoped ENNReal NNReal

universe u

/-- The bundled category of probabilistic metric spaces over a fixed continuous t-norm $T$ and
non-expansive maps. -/
structure ProbMetCat (T : ContinuousTNorm) where
  /-- Construct an object in `PaperLib.CategoryTheory.ProbMetCat T` from a type equipped with a
  `PaperLib.ProbabilisticMetricSpace T` instance. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The probabilistic metric space structure on the carrier. -/
  [str : ProbabilisticMetricSpace T carrier]

attribute [instance] ProbMetCat.str

namespace ProbMetCat

variable {T : ContinuousTNorm}

instance : CoeSort (ProbMetCat.{u} T) (Type u) :=
  ⟨ProbMetCat.carrier⟩

attribute [coe] ProbMetCat.carrier

/-- Coercing `ProbMetCat.of X` to `Type u` recovers `X`. -/
lemma coe_of (X : Type u) [ProbabilisticMetricSpace T X] : (of X : Type u) = X := rfl

/-- Rewrapping the carrier of `X : ProbMetCat T` returns `X`. -/
lemma of_carrier (X : ProbMetCat.{u} T) : of X = X := rfl

/-- The type of morphisms in `PaperLib.CategoryTheory.ProbMetCat T`. -/
@[ext]
structure Hom {T : ContinuousTNorm} (X Y : ProbMetCat.{u} T) where
  /-- The underlying non-expansive map. -/
  hom' : ProbabilisticMetricSpace.NonExpansiveMap T X Y

/-- Category structure on `PaperLib.CategoryTheory.ProbMetCat T`. -/
instance instCategory : Category.{u} (ProbMetCat.{u} T) where
  Hom X Y := Hom X Y
  id X := ⟨ProbabilisticMetricSpace.NonExpansiveMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `PaperLib.CategoryTheory.ProbMetCat T` over
`PaperLib.ProbabilisticMetricSpace.NonExpansiveMap T`. -/
instance instConcreteCategory :
    ConcreteCategory.{u} (ProbMetCat.{u} T)
      (fun X Y ↦ ProbabilisticMetricSpace.NonExpansiveMap T X Y) where
  hom f := f.hom'
  ofHom f := ⟨f⟩

/-- Turn a morphism in `PaperLib.CategoryTheory.ProbMetCat T` into a `NonExpansiveMap`. -/
abbrev Hom.hom {X Y : ProbMetCat.{u} T} (f : X ⟶ Y) :
    ProbabilisticMetricSpace.NonExpansiveMap T X Y :=
  ConcreteCategory.hom (C := ProbMetCat.{u} T) f

/-- Typecheck a `NonExpansiveMap` as a morphism in `PaperLib.CategoryTheory.ProbMetCat T`. -/
abbrev ofHom {X Y : Type u} [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y]
    (f : ProbabilisticMetricSpace.NonExpansiveMap T X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := ProbMetCat.{u} T) f

/-- Pointwise extensionality for morphisms in `PaperLib.CategoryTheory.ProbMetCat T`. -/
@[ext]
lemma hom_ext {X Y : ProbMetCat.{u} T} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- Coercing the identity morphism in `PaperLib.CategoryTheory.ProbMetCat T` yields `id`. -/
@[simp]
lemma coe_id (X : ProbMetCat.{u} T) : (𝟙 X : X → X) = id := rfl

/-- Coercing a composite morphism in `PaperLib.CategoryTheory.ProbMetCat T` yields `g ∘ f`. -/
@[simp]
lemma coe_comp {X Y Z : ProbMetCat.{u} T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X → Z) = g ∘ f := rfl

/-- Recovering the underlying `NonExpansiveMap` from `ofHom f` yields `f`. -/
@[simp]
lemma hom_ofHom {X Y : Type u} [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y]
    (f : ProbabilisticMetricSpace.NonExpansiveMap T X Y) : (ofHom f).hom = f := rfl

/-- Rewrapping `Hom.hom f` via `ofHom` recovers `f`. -/
@[simp]
lemma ofHom_hom {X Y : ProbMetCat.{u} T} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- `ofHom` preserves the identity non-expansive map. -/
@[simp]
lemma ofHom_id {X : Type u} [ProbabilisticMetricSpace T X] :
    ofHom (ProbabilisticMetricSpace.NonExpansiveMap.id X) = 𝟙 (of X) := rfl

/-- `ofHom` preserves composition of non-expansive maps. -/
@[simp]
lemma ofHom_comp {X Y Z : Type u} [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y]
    [ProbabilisticMetricSpace T Z] (f : ProbabilisticMetricSpace.NonExpansiveMap T X Y)
    (g : ProbabilisticMetricSpace.NonExpansiveMap T Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Evaluating `ofHom f` on an element `x` agrees with `f x`. -/
lemma ofHom_apply {X Y : Type u} [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y]
    (f : ProbabilisticMetricSpace.NonExpansiveMap T X Y) (x : X) :
    (ofHom f) x = f x := rfl

/-- Object action of `forget (ProbMetCat T)`. -/
@[simp]
lemma forget_obj (X : ProbMetCat.{u} T) : (forget (ProbMetCat.{u} T)).obj X = X := rfl

/-- Morphism action of `forget (ProbMetCat T)`. -/
@[simp]
lemma forget_map {X Y : ProbMetCat.{u} T} (f : X ⟶ Y) :
    (forget (ProbMetCat.{u} T)).map f = ↾f := rfl

/-- Construct an object of `PaperLib.CategoryTheory.ProbMetCat T` from a `MetricSpace`. -/
@[expose]
noncomputable def ofMetricSpace (T : ContinuousTNorm) (X : Type u) [MetricSpace X] :
    ProbMetCat.{u} T :=
  @ProbMetCat.of T X (ProbabilisticMetricSpace.ofMetricSpace T X)

noncomputable instance : Inhabited (ProbMetCat.{u} T) :=
  ⟨@ofMetricSpace T (ULift.{u} ℝ)
    (MetricSpace.induced ULift.down ULift.down_injective inferInstance)⟩

end ProbMetCat

/-- The full subcategory of `PaperLib.CategoryTheory.ProbMetCat T` consisting of probabilistic
metric spaces satisfying `PaperLib.IsLimProbabilisticMetricSpace`. -/
structure ProbMetLimCat (T : ContinuousTNorm) where
  /-- The underlying object in `PaperLib.CategoryTheory.ProbMetCat T`. -/
  toProbMet : ProbMetCat.{u} T
  /-- Proof that the space satisfies the limit-at-infinity condition. -/
  isLim' : IsLimProbabilisticMetricSpace T toProbMet

namespace ProbMetLimCat

variable {T : ContinuousTNorm}

instance : CoeSort (ProbMetLimCat.{u} T) (Type u) :=
  ⟨fun X ↦ X.toProbMet⟩

/-- Every object of `PaperLib.CategoryTheory.ProbMetLimCat T` carries a
`PaperLib.ProbabilisticMetricSpace T` instance on its carrier type. -/
instance instProbabilisticMetricSpace (X : ProbMetLimCat.{u} T) :
    ProbabilisticMetricSpace T X :=
  X.toProbMet.str

/-- Construct an object of `PaperLib.CategoryTheory.ProbMetLimCat T` from a type equipped with a
`PaperLib.ProbabilisticMetricSpace T` instance and a proof of
`PaperLib.IsLimProbabilisticMetricSpace`. -/
abbrev of (X : Type u) [ProbabilisticMetricSpace T X]
    (h : IsLimProbabilisticMetricSpace T X) : ProbMetLimCat.{u} T :=
  ⟨ProbMetCat.of X, h⟩

/-- Every object of `PaperLib.CategoryTheory.ProbMetLimCat T` satisfies
`PaperLib.IsLimProbabilisticMetricSpace`. -/
lemma isLim (X : ProbMetLimCat.{u} T) : IsLimProbabilisticMetricSpace T X :=
  X.isLim'

/-- Category structure on `PaperLib.CategoryTheory.ProbMetLimCat T` induced from
`ProbMetCat T`. -/
instance instCategory : Category.{u} (ProbMetLimCat.{u} T) :=
  inferInstanceAs <| Category (InducedCategory (ProbMetCat.{u} T) ProbMetLimCat.toProbMet)

/-- Concrete category structure on `PaperLib.CategoryTheory.ProbMetLimCat T` over
`PaperLib.ProbabilisticMetricSpace.NonExpansiveMap T`. -/
instance instConcreteCategory :
    ConcreteCategory.{u} (ProbMetLimCat.{u} T)
      (fun X Y ↦ ProbabilisticMetricSpace.NonExpansiveMap T X Y) :=
  inferInstanceAs <|
    ConcreteCategory (InducedCategory (ProbMetCat.{u} T) ProbMetLimCat.toProbMet) _

/-- `ProbMetLimCat T` admits a forgetful functor to `ProbMetCat T`. -/
instance instHasForget₂ : HasForget₂ (ProbMetLimCat.{u} T) (ProbMetCat.{u} T) :=
  inferInstanceAs <| HasForget₂ (InducedCategory (ProbMetCat.{u} T) ProbMetLimCat.toProbMet) _

/-- Pointwise extensionality for morphisms in `PaperLib.CategoryTheory.ProbMetLimCat T`. -/
@[ext]
lemma hom_ext {X Y : ProbMetLimCat.{u} T} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- Coercing the identity morphism in `PaperLib.CategoryTheory.ProbMetLimCat T` yields `id`. -/
@[simp]
lemma coe_id (X : ProbMetLimCat.{u} T) : (𝟙 X : X → X) = id := rfl

/-- Coercing a composite morphism in `PaperLib.CategoryTheory.ProbMetLimCat T` yields `g ∘ f`. -/
@[simp]
lemma coe_comp {X Y Z : ProbMetLimCat.{u} T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X → Z) = g ∘ f := rfl

/-- Object action of `forget (ProbMetLimCat T)`. -/
@[simp]
lemma forget_obj (X : ProbMetLimCat.{u} T) : (forget (ProbMetLimCat.{u} T)).obj X = X := rfl

/-- Morphism action of `forget (ProbMetLimCat T)`. -/
@[simp]
lemma forget_map {X Y : ProbMetLimCat.{u} T} (f : X ⟶ Y) :
    (forget (ProbMetLimCat.{u} T)).map f = ↾f := rfl

/-- Typecheck a `NonExpansiveMap` between objects of `ProbMetLimCat T` as a morphism. -/
abbrev ofHom {X Y : ProbMetLimCat.{u} T} (f : ProbabilisticMetricSpace.NonExpansiveMap T X Y) :
    X ⟶ Y :=
  ConcreteCategory.ofHom (C := ProbMetLimCat.{u} T) f

/-- Inclusion functor from `PaperLib.CategoryTheory.ProbMetLimCat T` into
`PaperLib.CategoryTheory.ProbMetCat T`. -/
@[expose]
def toProbMetCat (T : ContinuousTNorm) : ProbMetLimCat.{u} T ⥤ ProbMetCat.{u} T :=
  inducedFunctor ProbMetLimCat.toProbMet

/-- `ProbMetLimCat.toProbMetCat` is fully faithful. -/
@[expose]
def fullyFaithfulToProbMetCat (T : ContinuousTNorm) : (toProbMetCat.{u} T).FullyFaithful :=
  fullyFaithfulInducedFunctor ProbMetLimCat.toProbMet

/-- `ProbMetLimCat.toProbMetCat` is full. -/
instance instFullToProbMetCat (T : ContinuousTNorm) : (toProbMetCat.{u} T).Full :=
  (fullyFaithfulToProbMetCat.{u} T).full

/-- `ProbMetLimCat.toProbMetCat` is faithful. -/
instance instFaithfulToProbMetCat (T : ContinuousTNorm) : (toProbMetCat.{u} T).Faithful :=
  (fullyFaithfulToProbMetCat.{u} T).faithful

/-- Object action of `ProbMetLimCat.toProbMetCat`. -/
@[simp]
lemma toProbMetCat_obj (X : ProbMetLimCat.{u} T) :
    (toProbMetCat.{u} T).obj X = X.toProbMet := rfl

/-- Morphism action of `ProbMetLimCat.toProbMetCat`. -/
@[simp]
lemma toProbMetCat_map {X Y : ProbMetLimCat.{u} T} (f : X ⟶ Y) :
    (toProbMetCat.{u} T).map f = f.hom := rfl

/-- `ProbMetLimCat.toProbMetCat` commutes strictly with the forgetful functors to `Type u`. -/
lemma toProbMetCat_comp_forget (T : ContinuousTNorm) :
    toProbMetCat.{u} T ⋙ forget (ProbMetCat.{u} T) = forget (ProbMetLimCat.{u} T) := rfl

/-- Construct an object of `PaperLib.CategoryTheory.ProbMetLimCat T` from a `MetricSpace`. -/
@[expose]
noncomputable def ofMetricSpace (T : ContinuousTNorm) (X : Type u) [MetricSpace X] :
    ProbMetLimCat.{u} T :=
  @ProbMetLimCat.of T X (ProbabilisticMetricSpace.ofMetricSpace T X)
    (ProbabilisticMetricSpace.isLim_ofMetricSpace T X)

/-- The Cauchy real space `PaperLib.ProbabilisticMetricSpace.cauchyReal` as an object of
`PaperLib.CategoryTheory.ProbMetLimCat PaperLib.ContinuousTNorm.product`. -/
@[expose]
noncomputable def cauchyReal : ProbMetLimCat.{0} ContinuousTNorm.product :=
  @ProbMetLimCat.of ContinuousTNorm.product ℝ ProbabilisticMetricSpace.cauchyReal
    ProbabilisticMetricSpace.isLim_cauchyReal

noncomputable instance : Inhabited (ProbMetLimCat.{u} T) :=
  ⟨@ofMetricSpace T (ULift.{u} ℝ)
    (MetricSpace.induced ULift.down ULift.down_injective inferInstance)⟩

private lemma nonExpansive_hom {X Y : ProbMetCat.{u} T} (f : X ⟶ Y) (x₁ x₂ : X) (t : ℝ≥0∞) :
    @ProbabilisticMetricSpace.distProb T X X.str x₁ x₂ t ≤
    @ProbabilisticMetricSpace.distProb T Y Y.str (f x₁) (f x₂) t :=
  f.hom'.nonExpansive' x₁ x₂ t

/-- `ProbMetLimCat.toProbMetCat` is not essentially surjective:
`PaperLib.ProbabilisticMetricSpace.discreteInf T` gives an object in `ProbMetCat T` that is not
isomorphic to any object in the image of `toProbMetCat T`. -/
theorem exists_not_iso_toProbMetCat (T : ContinuousTNorm) :
    ∃ Y : ProbMetCat.{0} T, ∀ X : ProbMetLimCat.{0} T,
      IsEmpty ((toProbMetCat.{0} T).obj X ≅ Y) := by
  refine ⟨@ProbMetCat.of T Bool (ProbabilisticMetricSpace.discreteInf T), fun X ↦ ⟨fun e ↦ ?_⟩⟩
  have hlim_Y : @IsLimProbabilisticMetricSpace T Bool (ProbabilisticMetricSpace.discreteInf T) := by
    rw [@ProbabilisticMetricSpace.isLim_iff_forall_exists T Bool
      (ProbabilisticMetricSpace.discreteInf T)]
    intro y₁ y₂ l
    have hX := (@ProbabilisticMetricSpace.isLim_iff_forall_exists T X
      X.toProbMet.str).mp X.isLim (e.inv y₁) (e.inv y₂) l
    rcases hX with ⟨γ, hγ⟩
    refine ⟨γ, lt_of_lt_of_le hγ ?_⟩
    have hle := nonExpansive_hom e.hom (e.inv y₁) (e.inv y₂) (γ : ℝ≥0∞)
    have hid₁ : e.hom (e.inv y₁) = y₁ := ConcreteCategory.congr_hom e.inv_hom_id y₁
    have hid₂ : e.hom (e.inv y₂) = y₂ := ConcreteCategory.congr_hom e.inv_hom_id y₂
    rwa [hid₁, hid₂] at hle
  exact ProbabilisticMetricSpace.not_isLim_discreteInf T hlim_Y

end ProbMetLimCat

end PaperLib.CategoryTheory

end
