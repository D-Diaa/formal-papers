module

public import PaperLib.CategoryTheory.FiberedCategory.CartesianArrow
public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration

/-!
# Fibred Notions of Structure and Right Lifting Algebras

This module develops Swan–Shulman fibred notions of structure over arrow categories
(`CategoryTheory.FibredStructure.CreatesCartesianLifts`,
`CategoryTheory.FibredStructure.IsFibredNotionOfStructure`), characterizes creation of cartesian
lifts via discrete fibrations over `CategoryTheory.ArrowCart` (categories of stably structured
fibrations), and constructs the canonical fibred notion of structure arising from categories of
right lifting algebras (`CategoryTheory.Arrow.RightLiftingAlgebra`) against an indexed family of
arrows, together with `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `CategoryTheory.FibredStructure.CreatesCartesianLifts`,
  `CategoryTheory.FibredStructure.IsFibredNotionOfStructure`: creation of strongly cartesian lifts
  over pullback squares in `Arrow C` and Swan's fibred notions of structure over `Arrow C`.
- `CategoryTheory.FibredStructure.restrictToArrowCart`,
  `CategoryTheory.FibredStructure.isDiscreteFibration_restrictToArrowCart_iff`,
  `CategoryTheory.FibredStructure.isFibredNotionOfStructure_iff_restrictToArrowCart`,
  `FibredStructure.IsFibredNotionOfStructure.isDiscreteFibration_restrictToArrowCart`:
  restriction of a cartesian functor `u : ℱ ⥤ Arrow C` to `CartesianSubcat (u ⋙ Arrow.rightFunc)`
  landing in `ArrowCart C`, and equivalence between creation of cartesian lifts and being a
  discrete fibration over `ArrowCart C`.
- `CategoryTheory.Arrow.RightLiftingAlgebra`, `CategoryTheory.Arrow.RightLiftingAlgebra.forget`,
  `CategoryTheory.Arrow.RightLiftingAlgebra.isCartesian_forget_iff_isPullback`,
  `CategoryTheory.Arrow.RightLiftingAlgebra.isFibredNotionOfStructure_forget`: category of
  structured right lifting data (algebraic `I`-injectives) against `I : ι → Arrow C`, pullback
  characterization of cartesian morphisms, and proof that `forget I` is a fibred notion of
  structure when `C` has pullbacks.
-/

@[expose] public section

section FibredNotionOfStructure

namespace CategoryTheory.FibredStructure

variable {C ℱ : Type*} [Category* C] [Category* ℱ]

/-- A functor `u : ℱ ⥤ Arrow C` creates cartesian lifts if for every object `x : ℱ` and every
pullback square `φ : g ⟶ u.obj x` in `Arrow C`, there exists a unique lifted pair `(y, ψ)` in `ℱ`
whose morphism `ψ : y ⟶ x` lifts `φ` along `u` and is strongly
`(u ⋙ Arrow.rightFunc)`-cartesian. -/
def CreatesCartesianLifts (u : ℱ ⥤ Arrow C) : Prop :=
  ∀ ⦃x : ℱ⦄ ⦃g : Arrow C⦄ (φ : g ⟶ u.obj x),
    IsPullback φ.left g.hom (u.obj x).hom φ.right →
      ∃! l : Σ y : ℱ, (y ⟶ x),
        u.IsHomLift φ l.2 ∧
          (u ⋙ Arrow.rightFunc).IsStronglyCartesian ((u ⋙ Arrow.rightFunc).map l.2) l.2

/-- Unfolded characterization of `CreatesCartesianLifts u` in terms of unique strongly
`(u ⋙ Arrow.rightFunc)`-cartesian lifts over pullback squares in `Arrow C`. -/
@[grind =]
lemma createsCartesianLifts_iff (u : ℱ ⥤ Arrow C) :
    CreatesCartesianLifts u ↔
      ∀ ⦃x : ℱ⦄ ⦃g : Arrow C⦄ (φ : g ⟶ u.obj x),
        IsPullback φ.left g.hom (u.obj x).hom φ.right →
          ∃! l : Σ y : ℱ, (y ⟶ x),
            u.IsHomLift φ l.2 ∧
              (u ⋙ Arrow.rightFunc).IsStronglyCartesian ((u ⋙ Arrow.rightFunc).map l.2) l.2 :=
  Iff.rfl

/-- Swan's fibred notion of structure over `Arrow C`: a functor `u : ℱ ⥤ Arrow C` such that
`u ⋙ Arrow.rightFunc : ℱ ⥤ C` is a Grothendieck fibration, `u` is a cartesian functor over `C`,
and `u` creates cartesian lifts over pullback squares. -/
def IsFibredNotionOfStructure (u : ℱ ⥤ Arrow C) : Prop :=
  (u ⋙ Arrow.rightFunc).IsFibered ∧
    Functor.IsCartesianFunctor (u ⋙ Arrow.rightFunc) Arrow.rightFunc u ∧
    CreatesCartesianLifts u

/-- Unfolded characterization of `IsFibredNotionOfStructure u` as the conjunction of fiberedness of
`u ⋙ Arrow.rightFunc`, cartesianness of `u`, and creation of cartesian lifts. -/
@[grind =]
lemma isFibredNotionOfStructure_iff (u : ℱ ⥤ Arrow C) :
    IsFibredNotionOfStructure u ↔
      (u ⋙ Arrow.rightFunc).IsFibered ∧
        Functor.IsCartesianFunctor (u ⋙ Arrow.rightFunc) Arrow.rightFunc u ∧
        CreatesCartesianLifts u :=
  Iff.rfl

namespace IsFibredNotionOfStructure

variable {u : ℱ ⥤ Arrow C}

/-- For a fibred notion of structure `u`, `u ⋙ Arrow.rightFunc` is a Grothendieck fibration. -/
theorem isFibered (hu : IsFibredNotionOfStructure u) : (u ⋙ Arrow.rightFunc).IsFibered :=
  hu.1

/-- Every fibred notion of structure is a cartesian functor over `C`. -/
theorem isCartesianFunctor (hu : IsFibredNotionOfStructure u) :
    Functor.IsCartesianFunctor (u ⋙ Arrow.rightFunc) Arrow.rightFunc u :=
  hu.2.1

/-- Every fibred notion of structure creates cartesian lifts over pullback squares. -/
theorem createsCartesianLifts (hu : IsFibredNotionOfStructure u) : CreatesCartesianLifts u :=
  hu.2.2

end IsFibredNotionOfStructure

section WithPullbacks

variable [Limits.HasPullbacks C]

/-- Restriction of a cartesian functor `u : ℱ ⥤ Arrow C` to the wide subcategory of strongly
`(u ⋙ Arrow.rightFunc)`-cartesian morphisms in `ℱ`, landing in `ArrowCart C`. -/
@[simps!]
def restrictToArrowCart (u : ℱ ⥤ Arrow C)
    (hu : Functor.IsCartesianFunctor (u ⋙ Arrow.rightFunc) Arrow.rightFunc u) :
    Functor.CartesianSubcat (u ⋙ Arrow.rightFunc) ⥤ ArrowCart C where
  obj x := ⟨u.obj x.obj⟩
  map φ := ArrowCart.homMk (u.map φ.hom) (by
    have hc : (u ⋙ Arrow.rightFunc).IsCartesian
        ((u ⋙ Arrow.rightFunc).map φ.hom) φ.hom := inferInstance
    exact (Arrow.isCartesian_rightFunc_iff_isPullback (u.map φ.hom)).mp
      ((Functor.isCartesianFunctor_iff _ _ _).mp hu φ.hom hc))
  map_id x := ArrowCart.hom_ext (u.map_id x.obj)
  map_comp φ ψ := ArrowCart.hom_ext (u.map_comp φ.hom ψ.hom)

/-- Definitional expansion of `restrictToArrowCart`. -/
lemma restrictToArrowCart_def (u : ℱ ⥤ Arrow C)
    (hu : Functor.IsCartesianFunctor (u ⋙ Arrow.rightFunc) Arrow.rightFunc u) :
    restrictToArrowCart u hu =
      { obj := fun x ↦ ⟨u.obj x.obj⟩
        map := fun φ ↦ ArrowCart.homMk (u.map φ.hom) (by
          have hc : (u ⋙ Arrow.rightFunc).IsCartesian
              ((u ⋙ Arrow.rightFunc).map φ.hom) φ.hom := inferInstance
          exact (Arrow.isCartesian_rightFunc_iff_isPullback (u.map φ.hom)).mp
            ((Functor.isCartesianFunctor_iff _ _ _).mp hu φ.hom hc))
        map_id := fun x ↦ ArrowCart.hom_ext (u.map_id x.obj)
        map_comp := fun φ ψ ↦ ArrowCart.hom_ext (u.map_comp φ.hom ψ.hom) } :=
  rfl

/-- The restricted functor `restrictToArrowCart u hu` commutes strictly with the subcategory
inclusions into `Arrow C` and `ℱ`. -/
@[grind =]
lemma restrictToArrowCart_comp_inclusion (u : ℱ ⥤ Arrow C)
    (hu : Functor.IsCartesianFunctor (u ⋙ Arrow.rightFunc) Arrow.rightFunc u) :
    restrictToArrowCart u hu ⋙ ArrowCart.inclusion C =
      Functor.CartesianSubcat.inclusion (u ⋙ Arrow.rightFunc) ⋙ u :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ φ ↦ by
    change u.map φ.hom = eqToHom rfl ≫ u.map φ.hom ≫ eqToHom rfl
    simp)

private lemma isHomLift_restrictToArrowCart_iff {u : ℱ ⥤ Arrow C}
    (hu : Functor.IsCartesianFunctor (u ⋙ Arrow.rightFunc) Arrow.rightFunc u)
    {x y : Functor.CartesianSubcat (u ⋙ Arrow.rightFunc)}
    {g : ArrowCart C} (φ : g ⟶ (restrictToArrowCart u hu).obj x) (ψ : y ⟶ x) :
    (restrictToArrowCart u hu).IsHomLift φ ψ ↔ u.IsHomLift φ.hom ψ.hom where
  mp h := by
    have hdom_c : (restrictToArrowCart u hu).obj y = g :=
      IsHomLift.domain_eq (restrictToArrowCart u hu) φ ψ
    have hdom : u.obj y.obj = g.obj := congrArg WideSubcategory.obj hdom_c
    have hfac_hom := congrArg InducedWideCategory.Hom.hom
      (IsHomLift.fac' (restrictToArrowCart u hu) φ ψ)
    refine IsHomLift.of_fac' u φ.hom ψ.hom hdom rfl ?_
    rw [WideSubcategory.comp_def, WideSubcategory.comp_def, ArrowCart.eqToHom_hom,
      ArrowCart.eqToHom_hom] at hfac_hom
    exact hfac_hom
  mpr h := by
    have hdom : u.obj y.obj = g.obj := IsHomLift.domain_eq u φ.hom ψ.hom
    have hdom_c : (restrictToArrowCart u hu).obj y = g := WideSubcategory.ext hdom
    refine IsHomLift.of_fac' (restrictToArrowCart u hu) φ ψ hdom_c rfl ?_
    apply ArrowCart.hom_ext
    rw [WideSubcategory.comp_def, WideSubcategory.comp_def, ArrowCart.eqToHom_hom,
      ArrowCart.eqToHom_hom]
    exact IsHomLift.fac' u φ.hom ψ.hom

private lemma sigma_hom_eq_of_eq {𝒳 : Type*} [Category* 𝒳] {x y₁ y₂ : 𝒳}
    {φ₁ : y₁ ⟶ x} {φ₂ : y₂ ⟶ x}
    (h : (⟨y₁, φ₁⟩ : Σ z : 𝒳, (z ⟶ x)) = ⟨y₂, φ₂⟩) :
    ∃ hy : y₁ = y₂, φ₁ = eqToHom hy ≫ φ₂ := by
  injection h with hy hφ
  subst hy
  rw [heq_eq_eq] at hφ
  exact ⟨rfl, by simp [hφ]⟩

/-- For a cartesian functor `u : ℱ ⥤ Arrow C`, its restriction `restrictToArrowCart u hu` to
strongly `(u ⋙ Arrow.rightFunc)`-cartesian morphisms is a discrete fibration over `ArrowCart C`
if and only if `u` creates cartesian lifts. -/
theorem isDiscreteFibration_restrictToArrowCart_iff (u : ℱ ⥤ Arrow C)
    (hu : Functor.IsCartesianFunctor (u ⋙ Arrow.rightFunc) Arrow.rightFunc u) :
    (restrictToArrowCart u hu).IsDiscreteFibration ↔ CreatesCartesianLifts u where
  mp hdf x g φ hpb := by
    let xc : Functor.CartesianSubcat (u ⋙ Arrow.rightFunc) := ⟨x⟩
    let φc : (⟨g⟩ : ArrowCart C) ⟶ (restrictToArrowCart u hu).obj xc :=
      ArrowCart.homMk φ hpb
    obtain ⟨⟨yc, ψc⟩, hψc, huniq⟩ := hdf.existsUnique_lift φc
    have hulift : u.IsHomLift φ ψc.hom :=
      (isHomLift_restrictToArrowCart_iff hu φc ψc).mp hψc
    refine ⟨⟨yc.obj, ψc.hom⟩, ⟨hulift, ψc.property⟩, ?_⟩
    rintro ⟨y', ψ'⟩ ⟨hψ'_lift, hψ'_sc⟩
    let yc' : Functor.CartesianSubcat (u ⋙ Arrow.rightFunc) := ⟨y'⟩
    let ψc' : yc' ⟶ xc := ⟨ψ', hψ'_sc⟩
    have hψc'_lift : (restrictToArrowCart u hu).IsHomLift φc ψc' :=
      (isHomLift_restrictToArrowCart_iff hu φc ψc').mpr hψ'_lift
    obtain ⟨hyc, hψc_eq⟩ := sigma_hom_eq_of_eq (huniq ⟨yc', ψc'⟩ hψc'_lift)
    have hy_obj : y' = yc.obj := congrArg WideSubcategory.obj hyc
    have hψ_obj : ψ' = eqToHom hy_obj ≫ ψc.hom := by
      have hhom := congrArg InducedWideCategory.Hom.hom hψc_eq
      rw [WideSubcategory.comp_def, Functor.CartesianSubcat.eqToHom_hom] at hhom
      exact hhom
    subst hy_obj
    rw [eqToHom_refl, Category.id_comp] at hψ_obj
    subst hψ_obj
    rfl
  mpr hcr := by
    refine Functor.IsDiscreteFibration.of_exists_unique ?_ ?_
    · intro xc g φc
      obtain ⟨⟨y, ψ⟩, ⟨hψ_lift, hψ_sc⟩, -⟩ := hcr φc.hom φc.property
      let yc : Functor.CartesianSubcat (u ⋙ Arrow.rightFunc) := ⟨y⟩
      let ψc : yc ⟶ xc := ⟨ψ, hψ_sc⟩
      exact ⟨yc, ψc, (isHomLift_restrictToArrowCart_iff hu φc ψc).mpr hψ_lift⟩
    · intro xc yc₁ yc₂ g φc ψc₁ ψc₂ h₁ h₂
      obtain ⟨l₀, _, huniq⟩ := hcr φc.hom φc.property
      have hu₁ : u.IsHomLift φc.hom ψc₁.hom :=
        (isHomLift_restrictToArrowCart_iff hu φc ψc₁).mp h₁
      have hu₂ : u.IsHomLift φc.hom ψc₂.hom :=
        (isHomLift_restrictToArrowCart_iff hu φc ψc₂).mp h₂
      have heq₁ : (⟨yc₁.obj, ψc₁.hom⟩ : Σ y : ℱ, (y ⟶ xc.obj)) = l₀ :=
        huniq ⟨yc₁.obj, ψc₁.hom⟩ ⟨hu₁, ψc₁.property⟩
      have heq₂ : (⟨yc₂.obj, ψc₂.hom⟩ : Σ y : ℱ, (y ⟶ xc.obj)) = l₀ :=
        huniq ⟨yc₂.obj, ψc₂.hom⟩ ⟨hu₂, ψc₂.property⟩
      obtain ⟨hy, hψ⟩ := sigma_hom_eq_of_eq (heq₁.trans heq₂.symm)
      refine ⟨WideSubcategory.ext hy, Functor.CartesianSubcat.hom_ext ?_⟩
      rw [WideSubcategory.comp_def, Functor.CartesianSubcat.eqToHom_hom]
      exact hψ

/-- Equivalently, over a category `C` with pullbacks, a functor `u : ℱ ⥤ Arrow C` is a fibred
notion of structure if and only if `u ⋙ Arrow.rightFunc` is fibered, `u` is cartesian over `C`,
and `restrictToArrowCart u hu` is a discrete fibration over `ArrowCart C`. -/
theorem isFibredNotionOfStructure_iff_restrictToArrowCart (u : ℱ ⥤ Arrow C) :
    IsFibredNotionOfStructure u ↔
      (u ⋙ Arrow.rightFunc).IsFibered ∧
        ∃ hu : Functor.IsCartesianFunctor (u ⋙ Arrow.rightFunc) Arrow.rightFunc u,
          (restrictToArrowCart u hu).IsDiscreteFibration where
  mp h := ⟨h.1, h.2.1, (isDiscreteFibration_restrictToArrowCart_iff u h.2.1).mpr h.2.2⟩
  mpr := fun ⟨hf, hu, hdf⟩ ↦
    ⟨hf, hu, (isDiscreteFibration_restrictToArrowCart_iff u hu).mp hdf⟩

/-- Every fibred notion of structure restricts on cartesian morphisms to a discrete fibration
over `ArrowCart C` (a category of stably structured fibrations). -/
theorem IsFibredNotionOfStructure.isDiscreteFibration_restrictToArrowCart {u : ℱ ⥤ Arrow C}
    (hu : IsFibredNotionOfStructure u) :
    (restrictToArrowCart u hu.isCartesianFunctor).IsDiscreteFibration :=
  (isDiscreteFibration_restrictToArrowCart_iff u hu.isCartesianFunctor).mpr
    hu.createsCartesianLifts

end WithPullbacks

end CategoryTheory.FibredStructure

end FibredNotionOfStructure

section RightLiftingAlgebra

namespace CategoryTheory.Arrow

variable {C ι : Type*} [Category* C]

/-- A right lifting algebra (algebraic `I`-injective) in `Arrow C` against an indexed family
`I : ι → Arrow C`: an object `arrow : Arrow C` equipped with a chosen diagonal filler
`LiftStruct φ` for every commutative square `φ : I i ⟶ arrow`. Together with lift-intertwining
squares `RightLiftingAlgebra.Hom`, these objects form the category `RightLiftingAlgebra I` over
`Arrow C`. -/
structure RightLiftingAlgebra (I : ι → Arrow C) where
  /-- The underlying arrow in `Arrow C`. -/
  arrow : Arrow C
  /-- Chosen diagonal filler for every arrow morphism from `I i` to `arrow`. -/
  liftStruct : ∀ (i : ι) (φ : I i ⟶ arrow), LiftStruct φ

namespace RightLiftingAlgebra

/-- Every right lifting algebra `x : RightLiftingAlgebra I` satisfies `HasLiftingProperty` against
each generating arrow `I i`. -/
instance instHasLiftingProperty {I : ι → Arrow C} (x : RightLiftingAlgebra I) (i : ι) :
    HasLiftingProperty (I i).hom x.arrow.hom where
  sq_hasLift {f g} sq :=
    let φ : I i ⟶ x.arrow := { left := f, right := g, w := sq.w }
    ⟨⟨{ l := (x.liftStruct i φ).l
        fac_left := (x.liftStruct i φ).fac_left
        fac_right := (x.liftStruct i φ).fac_right }⟩⟩

/-- Extensionality of objects in `RightLiftingAlgebra I` along underlying arrow equality and
chosen diagonal fillers. -/
@[ext (iff := false)]
lemma ext {I : ι → Arrow C} {x y : RightLiftingAlgebra I} (ha : x.arrow = y.arrow)
    (hl : ∀ (i : ι) (φ : I i ⟶ x.arrow),
      (x.liftStruct i φ).l ≫ eqToHom (congrArg Comma.left ha) =
        (y.liftStruct i (φ ≫ eqToHom ha)).l) :
    x = y := by
  cases x with | mk ax lx =>
  cases y with | mk ay ly =>
  dsimp only at ha hl
  subst ha
  congr
  funext i φ
  ext
  have hφ := hl i φ
  have hid : φ ≫ eqToHom (rfl : ax = ax) = φ := by simp
  rw [hid] at hφ
  simpa using hφ

/-- Extensionality for two right lifting algebras over the same arrow `g` via their chosen
diagonal fillers. -/
lemma ext_of_arrow_eq {I : ι → Arrow C} {g : Arrow C}
    {lx ly : ∀ (i : ι) (φ : I i ⟶ g), LiftStruct φ}
    (hl : ∀ (i : ι) (φ : I i ⟶ g), (lx i φ).l = (ly i φ).l) :
    (⟨g, lx⟩ : RightLiftingAlgebra I) = ⟨g, ly⟩ := by
  congr
  funext i φ
  ext
  exact hl i φ

/-- Morphisms in `RightLiftingAlgebra I`: a square `hom : x.arrow ⟶ y.arrow` in `Arrow C` that
intertwines the chosen diagonal fillers, `(x.liftStruct i φ).l ≫ hom.left =
(y.liftStruct i (φ ≫ hom)).l`. -/
@[ext]
structure Hom {I : ι → Arrow C} (x y : RightLiftingAlgebra I) where
  /-- Underlying morphism in `Arrow C`. -/
  hom : x.arrow ⟶ y.arrow
  /-- Compatibility with the chosen `LiftStruct` fillers. -/
  compat : ∀ (i : ι) (φ : I i ⟶ x.arrow),
    (x.liftStruct i φ).l ≫ hom.left = (y.liftStruct i (φ ≫ hom)).l

/-- Category instance on `RightLiftingAlgebra I`. -/
instance instCategory (I : ι → Arrow C) : Category (RightLiftingAlgebra I) where
  Hom := Hom
  id x := ⟨𝟙 x.arrow, fun _ _ ↦ by rw [Arrow.id_left, Category.comp_id, Category.comp_id]⟩
  comp α β :=
    ⟨α.hom ≫ β.hom, fun i φ ↦ by
      rw [Arrow.comp_left, ← Category.assoc, α.compat i φ, β.compat i (φ ≫ α.hom),
        Category.assoc]⟩
  id_comp α := Hom.ext (Category.id_comp α.hom)
  comp_id α := Hom.ext (Category.comp_id α.hom)
  assoc α β γ := Hom.ext (Category.assoc α.hom β.hom γ.hom)

/-- Underlying arrow morphism of the identity morphism in `RightLiftingAlgebra I`. -/
@[simp, grind =]
lemma id_hom {I : ι → Arrow C} (x : RightLiftingAlgebra I) :
    (𝟙 x : x ⟶ x).hom = 𝟙 x.arrow := rfl

/-- Underlying arrow morphism of a composite morphism in `RightLiftingAlgebra I`. -/
@[simp, grind =]
lemma comp_hom {I : ι → Arrow C} {x y z : RightLiftingAlgebra I} (α : x ⟶ y) (β : y ⟶ z) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

/-- Extensionality for morphisms in `RightLiftingAlgebra I` via their underlying arrow morphisms. -/
@[ext]
lemma hom_ext {I : ι → Arrow C} {x y : RightLiftingAlgebra I} {α β : x ⟶ y}
    (h : α.hom = β.hom) : α = β :=
  Hom.ext h

/-- Underlying arrow morphism of `eqToHom` in `RightLiftingAlgebra I`. -/
lemma eqToHom_hom {I : ι → Arrow C} {x y : RightLiftingAlgebra I} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg arrow h) := by
  subst h
  rfl

/-- Forgetful functor `RightLiftingAlgebra I ⥤ Arrow C` remembering the underlying arrow. -/
@[simps]
def forget (I : ι → Arrow C) : RightLiftingAlgebra I ⥤ Arrow C where
  obj x := x.arrow
  map α := α.hom

/-- Definitional expansion of `RightLiftingAlgebra.forget`. -/
lemma forget_def (I : ι → Arrow C) :
    forget I = { obj := fun x ↦ x.arrow, map := fun α ↦ α.hom } :=
  rfl

/-- Faithfulness of `RightLiftingAlgebra.forget I`. -/
instance instFaithfulForget (I : ι → Arrow C) : (forget I).Faithful where
  map_injective h := hom_ext h

/-- Base codomain projection `RightLiftingAlgebra I ⥤ C`, equal to `forget I ⋙ Arrow.rightFunc`. -/
@[simps!]
def cod (I : ι → Arrow C) : RightLiftingAlgebra I ⥤ C :=
  forget I ⋙ Arrow.rightFunc

/-- Definitional expansion of `RightLiftingAlgebra.cod`. -/
lemma cod_def (I : ι → Arrow C) : cod I = forget I ⋙ Arrow.rightFunc :=
  rfl

section PullbackStructure

variable {I : ι → Arrow C}

/-- Pullback of a right lifting algebra along a pullback square `ψ : g ⟶ x.arrow` in
`Arrow C`: for each `φ : I i ⟶ g`, the lift `(x.liftStruct i (φ ≫ ψ)).l` pairs with `φ.right`
via `IsPullback.lift` to form a canonical `LiftStruct φ`. -/
@[simps!]
noncomputable def pullbackObj (x : RightLiftingAlgebra I) {g : Arrow C} (ψ : g ⟶ x.arrow)
    (hpb : IsPullback ψ.left g.hom x.arrow.hom ψ.right) : RightLiftingAlgebra I where
  arrow := g
  liftStruct i φ :=
    { l := hpb.lift (x.liftStruct i (φ ≫ ψ)).l φ.right (by
        rw [(x.liftStruct i (φ ≫ ψ)).fac_right, Arrow.comp_right])
      fac_left := by
        refine hpb.hom_ext ?_ ?_
        · rw [Category.assoc, IsPullback.lift_fst, (x.liftStruct i (φ ≫ ψ)).fac_left,
            Arrow.comp_left]
        · rw [Category.assoc, IsPullback.lift_snd, Arrow.w φ]
      fac_right := hpb.lift_snd _ _ _ }

/-- Definitional expansion of `RightLiftingAlgebra.pullbackObj`. -/
lemma pullbackObj_def (x : RightLiftingAlgebra I) {g : Arrow C} (ψ : g ⟶ x.arrow)
    (hpb : IsPullback ψ.left g.hom x.arrow.hom ψ.right) :
    pullbackObj x ψ hpb =
      { arrow := g
        liftStruct := fun i φ ↦
          { l := hpb.lift (x.liftStruct i (φ ≫ ψ)).l φ.right (by
              rw [(x.liftStruct i (φ ≫ ψ)).fac_right, Arrow.comp_right])
            fac_left := by
              refine hpb.hom_ext ?_ ?_
              · rw [Category.assoc, IsPullback.lift_fst, (x.liftStruct i (φ ≫ ψ)).fac_left,
                  Arrow.comp_left]
              · rw [Category.assoc, IsPullback.lift_snd, Arrow.w φ]
            fac_right := hpb.lift_snd _ _ _ } } :=
  rfl

/-- Canonical morphism `pullbackObj x ψ hpb ⟶ x` in `RightLiftingAlgebra I` lifting a pullback
square `ψ : g ⟶ x.arrow`. -/
noncomputable def pullbackHom (x : RightLiftingAlgebra I) {g : Arrow C} (ψ : g ⟶ x.arrow)
    (hpb : IsPullback ψ.left g.hom x.arrow.hom ψ.right) :
    pullbackObj x ψ hpb ⟶ x :=
  ⟨ψ, fun _ _ ↦ hpb.lift_fst _ _ _⟩

/-- Definitional expansion of `RightLiftingAlgebra.pullbackHom`. -/
lemma pullbackHom_def (x : RightLiftingAlgebra I) {g : Arrow C} (ψ : g ⟶ x.arrow)
    (hpb : IsPullback ψ.left g.hom x.arrow.hom ψ.right) :
    pullbackHom x ψ hpb = (⟨ψ, fun _ _ ↦ hpb.lift_fst _ _ _⟩ : pullbackObj x ψ hpb ⟶ x) :=
  rfl

/-- The underlying arrow morphism of `pullbackHom x ψ hpb` is `ψ`. -/
@[simp, grind =]
lemma pullbackHom_hom (x : RightLiftingAlgebra I) {g : Arrow C} (ψ : g ⟶ x.arrow)
    (hpb : IsPullback ψ.left g.hom x.arrow.hom ψ.right) :
    (pullbackHom x ψ hpb).hom = ψ := rfl

/-- Strong cartesianness of `pullbackHom x ψ hpb` over `(forget I ⋙ Arrow.rightFunc)`. -/
theorem isStronglyCartesian_pullbackHom (x : RightLiftingAlgebra I) {g : Arrow C} (ψ : g ⟶ x.arrow)
    (hpb : IsPullback ψ.left g.hom x.arrow.hom ψ.right) :
    (forget I ⋙ Arrow.rightFunc).IsStronglyCartesian ψ.right (pullbackHom x ψ hpb) where
  toIsHomLift := Functor.IsHomLift.map (p := forget I ⋙ Arrow.rightFunc) (pullbackHom x ψ hpb)
  universal_property' := by
    intro a' k τ' hτ'
    have hcod_eq : τ'.hom.right = k ≫ ψ.right :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (forget I ⋙ Arrow.rightFunc) a' x
        (k ≫ ψ.right) τ' hτ').symm
    let k' : a'.arrow.right ⟶ g.right := k
    have heq_r : k' ≫ ψ.right = τ'.hom.right := hcod_eq.symm
    let u_left : a'.arrow.left ⟶ g.left :=
      hpb.lift τ'.hom.left (a'.arrow.hom ≫ k') (by
        rw [Category.assoc, heq_r, Arrow.w τ'.hom])
    let χ_arrow : a'.arrow ⟶ g :=
      Arrow.homMk u_left k' (by dsimp [u_left]; rw [IsPullback.lift_snd])
    have hcompat : ∀ (i : ι) (φ : I i ⟶ a'.arrow),
        (a'.liftStruct i φ).l ≫ u_left =
          hpb.lift (x.liftStruct i ((φ ≫ χ_arrow) ≫ ψ)).l (φ ≫ χ_arrow).right
            (by rw [(x.liftStruct i ((φ ≫ χ_arrow) ≫ ψ)).fac_right, Arrow.comp_right]) :=
      fun i φ ↦ by
        have hcomp_eq : (φ ≫ χ_arrow) ≫ ψ = φ ≫ τ'.hom := by
          ext
          · change (φ.left ≫ u_left) ≫ ψ.left = φ.left ≫ τ'.hom.left
            rw [Category.assoc, IsPullback.lift_fst]
          · change (φ.right ≫ k') ≫ ψ.right = φ.right ≫ τ'.hom.right
            rw [Category.assoc, heq_r]
        refine hpb.hom_ext ?_ ?_
        · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst, hcomp_eq,
            τ'.compat i φ]
        · rw [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd, ← Category.assoc,
            (a'.liftStruct i φ).fac_right, Arrow.comp_right]
          rfl
    let χ : a' ⟶ pullbackObj x ψ hpb := ⟨χ_arrow, hcompat⟩
    have hχ_lift : (forget I ⋙ Arrow.rightFunc).IsHomLift k χ :=
      Functor.IsHomLift.map (p := forget I ⋙ Arrow.rightFunc) χ
    have hχ_fac : χ ≫ pullbackHom x ψ hpb = τ' := by
      apply hom_ext
      ext
      · exact hpb.lift_fst _ _ _
      · exact heq_r
    refine ⟨χ, ⟨hχ_lift, hχ_fac⟩, ?_⟩
    rintro χ' ⟨hχ'_lift, hχ'_fac⟩
    have hχ'_r : χ'.hom.right = k' :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (forget I ⋙ Arrow.rightFunc) a'
        (pullbackObj x ψ hpb) k χ' hχ'_lift).symm
    let χ'_g : a'.arrow ⟶ g := χ'.hom
    have hχ'_eq : χ'_g = χ_arrow := by
      ext
      · refine hpb.hom_ext ?_ ?_
        · have hl : χ'_g.left ≫ ψ.left = τ'.hom.left :=
            congrArg (fun m ↦ m.hom.left) hχ'_fac
          change χ'_g.left ≫ ψ.left = u_left ≫ ψ.left
          rw [hl, IsPullback.lift_fst]
        · change χ'_g.left ≫ g.hom = u_left ≫ g.hom
          rw [IsPullback.lift_snd, Arrow.w χ'_g, hχ'_r]
      · exact hχ'_r
    exact hom_ext hχ'_eq

/-- Uniqueness of pullback lifts in `RightLiftingAlgebra I`: any object `y` and `α : y ⟶ x`
lifting a pullback square `ψ : g ⟶ x.arrow` along `forget I` coincides with
`(pullbackObj x ψ hpb, pullbackHom x ψ hpb)`. -/
lemma eq_pullbackObj_of_isHomLift {x y : RightLiftingAlgebra I} {g : Arrow C} (ψ : g ⟶ x.arrow)
    (hpb : IsPullback ψ.left g.hom x.arrow.hom ψ.right)
    (α : y ⟶ x) (hα : (forget I).IsHomLift ψ α) :
    (⟨y, α⟩ : Σ z : RightLiftingAlgebra I, (z ⟶ x)) =
      ⟨pullbackObj x ψ hpb, pullbackHom x ψ hpb⟩ := by
  have hy_arrow : y.arrow = g := IsHomLift.domain_eq (forget I) ψ α
  cases y with | mk ya yl =>
  dsimp only at hy_arrow
  subst hy_arrow
  have hα_hom : α.hom = ψ :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (forget I) ⟨ya, yl⟩ x ψ α hα).symm
  have hyl : yl = (pullbackObj x ψ hpb).liftStruct := by
    funext i φ
    ext
    refine hpb.hom_ext ?_ ?_
    · dsimp [pullbackObj]
      rw [IsPullback.lift_fst, ← hα_hom]
      exact α.compat i φ
    · dsimp [pullbackObj]
      rw [IsPullback.lift_snd, (yl i φ).fac_right]
  subst hyl
  obtain rfl : α = pullbackHom x ψ hpb := hom_ext hα_hom
  rfl

end PullbackStructure

section WithPullbacks

variable [Limits.HasPullbacks C]

/-- Over a category `C` with pullbacks, a morphism `α : y ⟶ x` in `RightLiftingAlgebra I` is
`(forget I ⋙ Arrow.rightFunc)`-cartesian if and only if its underlying square `α.hom` in `Arrow C`
is a pullback square. -/
theorem isCartesian_forget_iff_isPullback {I : ι → Arrow C} {y x : RightLiftingAlgebra I}
    (α : y ⟶ x) :
    (forget I ⋙ Arrow.rightFunc).IsCartesian ((forget I ⋙ Arrow.rightFunc).map α) α ↔
      IsPullback α.hom.left y.arrow.hom x.arrow.hom α.hom.right where
  mp hcart := by
    let f : y.arrow.right ⟶ x.arrow.right := α.hom.right
    let g_pb : Arrow C := Arrow.mk (Limits.pullback.snd x.arrow.hom f)
    let ψ_pb : g_pb ⟶ x.arrow :=
      Arrow.homMk (Limits.pullback.fst x.arrow.hom f) f Limits.pullback.condition
    have hpb : IsPullback ψ_pb.left g_pb.hom x.arrow.hom ψ_pb.right :=
      IsPullback.of_hasPullback x.arrow.hom f
    let y₀ := pullbackObj x ψ_pb hpb
    let α₀ : y₀ ⟶ x := pullbackHom x ψ_pb hpb
    have hsc₀ : (forget I ⋙ Arrow.rightFunc).IsStronglyCartesian f α₀ :=
      isStronglyCartesian_pullbackHom x ψ_pb hpb
    have hc₀ : (forget I ⋙ Arrow.rightFunc).IsCartesian f α₀ := inferInstance
    have hc_α : (forget I ⋙ Arrow.rightFunc).IsCartesian f α := hcart
    let e : y ≅ y₀ :=
      Functor.IsCartesian.domainUniqueUpToIso (forget I ⋙ Arrow.rightFunc) f α₀ α
    have he_fac : e.hom ≫ α₀ = α :=
      Functor.IsCartesian.fac (forget I ⋙ Arrow.rightFunc) f α₀ α
    have hl_iso : IsIso e.hom.hom.left := by
      change IsIso (((forget I).mapIso e).hom.left)
      infer_instance
    have hr_iso : IsIso e.hom.hom.right := by
      change IsIso (((forget I).mapIso e).hom.right)
      infer_instance
    have he_pb : IsPullback e.hom.hom.left y.arrow.hom y₀.arrow.hom e.hom.hom.right :=
      IsPullback.of_horiz_isIso ⟨Arrow.w e.hom.hom⟩
    have hhom_eq : α.hom = e.hom.hom ≫ ψ_pb := congrArg Hom.hom he_fac.symm
    rw [hhom_eq]
    exact he_pb.paste_horiz hpb
  mpr hpb := by
    have hα_lift : (forget I).IsHomLift α.hom α :=
      Functor.IsHomLift.map (p := forget I) α
    have heq := eq_pullbackObj_of_isHomLift α.hom hpb α hα_lift
    have hsc_pb : (forget I ⋙ Arrow.rightFunc).IsStronglyCartesian
        ((forget I ⋙ Arrow.rightFunc).map (pullbackHom x α.hom hpb))
        (pullbackHom x α.hom hpb) :=
      isStronglyCartesian_pullbackHom x α.hom hpb
    have hc_pb : (forget I ⋙ Arrow.rightFunc).IsCartesian
        ((forget I ⋙ Arrow.rightFunc).map (pullbackHom x α.hom hpb))
        (pullbackHom x α.hom hpb) := inferInstance
    have hpair : ∀ (p₁ p₂ : Σ z : RightLiftingAlgebra I, (z ⟶ x)), p₁ = p₂ →
        ((cod I).IsCartesian ((cod I).map p₂.2) p₂.2 →
          (cod I).IsCartesian ((cod I).map p₁.2) p₁.2) := by
      rintro p₁ _ rfl h
      exact h
    exact hpair ⟨y, α⟩ ⟨pullbackObj x α.hom hpb, pullbackHom x α.hom hpb⟩ heq hc_pb

/-- Over a category `C` with pullbacks, the forgetful functor
`RightLiftingAlgebra.forget I : RightLiftingAlgebra I ⥤ Arrow C` is a Swan fibred notion of
structure. -/
theorem isFibredNotionOfStructure_forget (I : ι → Arrow C) :
    FibredStructure.IsFibredNotionOfStructure (forget I) := by
  refine ⟨?_, (Functor.isCartesianFunctor_iff _ _ _).mpr ?_, ?_⟩
  · refine Functor.IsFibered.of_exists_isStronglyCartesian fun x _ f ↦ ?_
    let g_pb : Arrow C := Arrow.mk (Limits.pullback.snd x.arrow.hom f)
    let ψ_pb : g_pb ⟶ x.arrow :=
      Arrow.homMk (Limits.pullback.fst x.arrow.hom f) f Limits.pullback.condition
    have hpb : IsPullback ψ_pb.left g_pb.hom x.arrow.hom ψ_pb.right :=
      IsPullback.of_hasPullback x.arrow.hom f
    exact ⟨pullbackObj x ψ_pb hpb, pullbackHom x ψ_pb hpb,
      isStronglyCartesian_pullbackHom x ψ_pb hpb⟩
  · intro y x α hα
    exact (Arrow.isCartesian_rightFunc_iff_isPullback α.hom).mpr
      ((isCartesian_forget_iff_isPullback α).mp hα)
  · intro x g ψ hpb
    have h_lift : (forget I).IsHomLift ψ (pullbackHom x ψ hpb) :=
      Functor.IsHomLift.map (p := forget I) (pullbackHom x ψ hpb)
    refine ⟨⟨pullbackObj x ψ hpb, pullbackHom x ψ hpb⟩,
      ⟨h_lift, isStronglyCartesian_pullbackHom x ψ hpb⟩, ?_⟩
    rintro ⟨y, α⟩ ⟨hα_lift, -⟩
    exact eq_pullbackObj_of_isHomLift ψ hpb α hα_lift

end WithPullbacks

end RightLiftingAlgebra

end CategoryTheory.Arrow

namespace CategoryTheory.FibredStructure

private def boolIdFamily : Bool → Arrow (Type 0) :=
  fun _ ↦ Arrow.mk (𝟙 Bool)

private def idRightLiftingAlgebra (X : Type 0) : Arrow.RightLiftingAlgebra boolIdFamily where
  arrow := Arrow.mk (𝟙 X)
  liftStruct _ φ :=
    { l := φ.left
      fac_left := Category.id_comp φ.left
      fac_right := by
        have hw := Arrow.w φ
        dsimp [boolIdFamily] at hw ⊢
        rw [Category.id_comp] at hw
        exact hw }

private lemma nontrivial_rightLifting_boolId :
    Nontrivial (Arrow.RightLiftingAlgebra boolIdFamily) :=
  ⟨idRightLiftingAlgebra Bool, idRightLiftingAlgebra Empty, fun h ↦ by
    have hb : Nonempty Bool := ⟨true⟩
    have hl : Bool = Empty := congrArg (fun z ↦ z.arrow.left) h
    rw [hl] at hb
    exact hb.elim Empty.elim⟩

/-- Positive witness for `IsFibredNotionOfStructure` on nontrivial categories with pullbacks:
the forgetful functor `Arrow.RightLiftingAlgebra.forget boolIdFamily` over `Arrow (Type 0)`. -/
theorem exists_nontrivial_isFibredNotionOfStructure :
    ∃ (C ℱ : Type 1) (_ : Nontrivial C) (_ : Nontrivial ℱ) (_ : LargeCategory C)
      (_ : LargeCategory ℱ) (_ : Limits.HasPullbacks C) (u : ℱ ⥤ Arrow C),
      IsFibredNotionOfStructure u :=
  ⟨Type 0, Arrow.RightLiftingAlgebra boolIdFamily, ⟨Bool, Empty, fun h ↦ Empty.elim (h ▸ true)⟩,
    nontrivial_rightLifting_boolId, inferInstance, inferInstance, inferInstance,
    Arrow.RightLiftingAlgebra.forget boolIdFamily,
    Arrow.RightLiftingAlgebra.isFibredNotionOfStructure_forget boolIdFamily⟩

/-- Positive witness for `CreatesCartesianLifts` on nontrivial categories with pullbacks. -/
theorem exists_nontrivial_createsCartesianLifts :
    ∃ (C ℱ : Type 1) (_ : Nontrivial C) (_ : Nontrivial ℱ) (_ : LargeCategory C)
      (_ : LargeCategory ℱ) (_ : Limits.HasPullbacks C) (u : ℱ ⥤ Arrow C),
      CreatesCartesianLifts u :=
  ⟨Type 0, Arrow.RightLiftingAlgebra boolIdFamily, ⟨Bool, Empty, fun h ↦ Empty.elim (h ▸ true)⟩,
    nontrivial_rightLifting_boolId, inferInstance, inferInstance, inferInstance,
    Arrow.RightLiftingAlgebra.forget boolIdFamily,
    (Arrow.RightLiftingAlgebra.isFibredNotionOfStructure_forget
      boolIdFamily).createsCartesianLifts⟩

/-- Negative non-tautology witness for `CreatesCartesianLifts`: the constant functor
`Type 0 ⥤ Arrow (Type 0)` at `Arrow.mk (𝟙 Bool)` has no object over `Arrow.mk (𝟙 Empty)`, hence
cannot lift the pullback square `Arrow.mk (𝟙 Empty) ⟶ Arrow.mk (𝟙 Bool)`. -/
theorem exists_nontrivial_not_createsCartesianLifts :
    ∃ (C ℱ : Type 1) (_ : Nontrivial C) (_ : Nontrivial ℱ) (_ : LargeCategory C)
      (_ : LargeCategory ℱ) (_ : Limits.HasPullbacks C) (u : ℱ ⥤ Arrow C),
      ¬ CreatesCartesianLifts u := by
  let u : Type 0 ⥤ Arrow (Type 0) := (Functor.const (Type 0)).obj (Arrow.mk (𝟙 Bool))
  refine ⟨Type 0, Type 0, ⟨Bool, Empty, fun h ↦ Empty.elim (h ▸ true)⟩,
    ⟨Bool, Empty, fun h ↦ Empty.elim (h ▸ true)⟩, inferInstance, inferInstance,
    inferInstance, u, fun hu ↦ ?_⟩
  let g : Arrow (Type 0) := Arrow.mk (𝟙 Empty)
  let e : Empty ⟶ Bool := TypeCat.ofHom Empty.elim
  let φ : g ⟶ u.obj Bool := Arrow.homMk e e (by ext x; exact x.elim)
  have hpb : IsPullback φ.left g.hom (u.obj Bool).hom φ.right := by
    have : IsIso g.hom := by change IsIso (𝟙 Empty); infer_instance
    have : IsIso (u.obj Bool).hom := by change IsIso (𝟙 Bool); infer_instance
    exact IsPullback.of_vert_isIso ⟨Arrow.w φ⟩
  obtain ⟨⟨y, ψ⟩, ⟨hψ_lift, -⟩, -⟩ := hu φ hpb
  have hdom : u.obj y = g := IsHomLift.domain_eq u φ ψ
  have hl : Bool = Empty := congrArg Comma.left hdom
  have hb : Nonempty Bool := ⟨true⟩
  rw [hl] at hb
  exact hb.elim Empty.elim

/-- Negative non-tautology witness for `IsFibredNotionOfStructure` on nontrivial categories with
pullbacks. -/
theorem exists_nontrivial_not_isFibredNotionOfStructure :
    ∃ (C ℱ : Type 1) (_ : Nontrivial C) (_ : Nontrivial ℱ) (_ : LargeCategory C)
      (_ : LargeCategory ℱ) (_ : Limits.HasPullbacks C) (u : ℱ ⥤ Arrow C),
      ¬ IsFibredNotionOfStructure u := by
  obtain ⟨C, ℱ, hC, hℱ, iC, iℱ, hpb, u, hnot⟩ := exists_nontrivial_not_createsCartesianLifts
  exact ⟨C, ℱ, hC, hℱ, iC, iℱ, hpb, u, fun hu ↦ hnot hu.createsCartesianLifts⟩

end CategoryTheory.FibredStructure

end RightLiftingAlgebra
