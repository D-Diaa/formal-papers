module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import TauCeti.CategoryTheory.Preadditive.Mat

/-!
# Linearization, Matrix Envelopes, and the Additive Hull of a Category

This module constructs the `ℤ`-linearization `FreePreadditive C` of an arbitrary category `C`,
establishes the universe-polymorphic universal property of the matrix envelope `Mat_ C` of a
preadditive category, and defines the additive hull `AdditiveHull C := Mat_ (FreePreadditive C)`
together with its universal equivalence and local `w`-smallness preservation.

## Main declarations

* `CategoryTheory.FreePreadditive`: the `ℤ`-linearization of a category `C`, with morphism groups
  `FreeAbelianGroup (X.as ⟶ Y.as)`, preadditive structure, and canonical faithful embedding
  `CategoryTheory.FreePreadditive.of`.
* `CategoryTheory.FreePreadditive.liftFunctor`, `CategoryTheory.FreePreadditive.liftNatTrans`,
  `CategoryTheory.FreePreadditive.additiveFunctorEquivalence`: universal extension of functors
  `C ⥤ D` into an arbitrary preadditive category `D` (in independent universes) to additive
  functors `FreePreadditive C ⥤+ D`, yielding `(FreePreadditive C ⥤+ D) ≌ (C ⥤ D)`.
* `CategoryTheory.FreePreadditive.locallySmall_iff`: `FreePreadditive C` is `w`-locally small if
  and only if `C` is `w`-locally small.
* `CategoryTheory.Mat_.liftAdditive`, `CategoryTheory.Mat_.additiveFunctorEquivalence`,
  `CategoryTheory.Mat_.locallySmall_iff`: universe-polymorphic lifting of additive functors to
  categories with finite biproducts `(Mat_ C ⥤+ D) ≌ (C ⥤+ D)` and local `w`-smallness invariance
  of `Mat_ C`.
* `CategoryTheory.AdditiveHull`, `CategoryTheory.AdditiveHull.of`,
  `CategoryTheory.AdditiveHull.precomp`, `CategoryTheory.AdditiveHull.functorEquivalence`,
  `CategoryTheory.AdditiveHull.locallySmall_iff`: the additive hull `add(C)` of an arbitrary
  category `C`, its canonical faithful embedding, universal equivalence
  `(AdditiveHull C ⥤+ A) ≌ (C ⥤ A)` for preadditive categories `A` with finite biproducts, and
  local `w`-smallness invariance.
-/

@[expose] public section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

/-! ### Section 1: `ℤ`-Linearization of an Arbitrary Category -/

/-- The `ℤ`-linearization `FreePreadditive C` of a category `C` has the same objects as `C`
(wrapped via `ofObj`) and morphism groups `FreeAbelianGroup (X.as ⟶ Y.as)`. -/
@[ext]
structure FreePreadditive (C : Type u₁) : Type u₁ where
  /-- Wrap an object of `C` as an object of `FreePreadditive C`. -/
  ofObj ::
  /-- Extract the underlying object of `C` from an object of `FreePreadditive C`. -/
  as : C

namespace FreePreadditive

section Wrapper

variable {C : Type u₁}

@[simp] theorem ofObj_as (X : FreePreadditive C) : ofObj X.as = X := rfl

@[simp] theorem as_ofObj (X : C) : (ofObj X).as = X := rfl

/-- `FreePreadditive C` is inhabited whenever `C` is inhabited. -/
instance instInhabited [Inhabited C] : Inhabited (FreePreadditive C) := ⟨ofObj default⟩

/-- `FreePreadditive C` is nonempty whenever `C` is nonempty. -/
instance instNonempty [Nonempty C] : Nonempty (FreePreadditive C) :=
  Nonempty.map ofObj inferInstance

/-- `FreePreadditive C` is subsingleton whenever `C` is subsingleton. -/
instance instSubsingleton [Subsingleton C] : Subsingleton (FreePreadditive C) where
  allEq X Y := FreePreadditive.ext (Subsingleton.elim X.as Y.as)

/-- `FreePreadditive C` has a unique object whenever `C` has a unique object. -/
instance instUnique [Unique C] : Unique (FreePreadditive C) where
  default := ofObj default
  uniq X := FreePreadditive.ext (Unique.uniq _ X.as)

end Wrapper

section CategoryAndPreadditive

variable {C : Type u₁} [Category.{v₁} C]

/-- Bilinear composition of formal `ℤ`-linear combinations of morphisms in `C`. -/
def compHom (X Y Z : FreePreadditive C) :
    FreeAbelianGroup (X.as ⟶ Y.as) →+
      (FreeAbelianGroup (Y.as ⟶ Z.as) →+ FreeAbelianGroup (X.as ⟶ Z.as)) :=
  FreeAbelianGroup.lift fun f ↦ FreeAbelianGroup.map (fun g ↦ f ≫ g)

/-- Definitional unfolding of `FreePreadditive.compHom`. -/
theorem compHom_def (X Y Z : FreePreadditive C) :
    compHom X Y Z = FreeAbelianGroup.lift fun f ↦ FreeAbelianGroup.map (fun g ↦ f ≫ g) := rfl

@[simp, grind =]
theorem compHom_of_apply (X Y Z : FreePreadditive C) (f : X.as ⟶ Y.as)
    (y : FreeAbelianGroup (Y.as ⟶ Z.as)) :
    compHom X Y Z (FreeAbelianGroup.of f) y = FreeAbelianGroup.map (fun g ↦ f ≫ g) y := by
  simp [compHom]

/-- Category instance on `FreePreadditive C` with morphism types `FreeAbelianGroup (X.as ⟶ Y.as)`,
identities `FreeAbelianGroup.of (𝟙 X.as)`, and bilinear composition. -/
instance instCategory : Category.{v₁} (FreePreadditive C) where
  Hom X Y := FreeAbelianGroup (X.as ⟶ Y.as)
  id X := FreeAbelianGroup.of (𝟙 X.as)
  comp {X Y Z} x y := compHom X Y Z x y
  id_comp {X Y} y := by
    rw [compHom_of_apply, show (fun g : X.as ⟶ Y.as ↦ 𝟙 X.as ≫ g) = id from funext Category.id_comp,
      FreeAbelianGroup.map_id_apply]
  comp_id {X Y} x := by
    induction x using FreeAbelianGroup.induction_on with
    | zero => simp
    | of _ => simp
    | neg _ ih => rw [map_neg, AddMonoidHom.neg_apply, ih]
    | add _ _ ih₁ ih₂ => rw [map_add, AddMonoidHom.add_apply, ih₁, ih₂]
  assoc {W X Y Z} x y z := by
    induction x using FreeAbelianGroup.induction_on with
    | zero => simp
    | of f =>
      induction y using FreeAbelianGroup.induction_on with
      | zero => simp
      | of g =>
        induction z using FreeAbelianGroup.induction_on with
        | zero => simp
        | of h => simp [Category.assoc]
        | neg _ ih =>
          rw [map_neg (compHom W Y Z _), map_neg (compHom X Y Z _), map_neg (compHom W X Z _), ih]
        | add _ _ ih₁ ih₂ =>
          rw [map_add (compHom W Y Z _), map_add (compHom X Y Z _), map_add (compHom W X Z _),
            ih₁, ih₂]
      | neg _ ih =>
        rw [map_neg (compHom W X Y _), map_neg (compHom W Y Z), AddMonoidHom.neg_apply,
          map_neg (compHom X Y Z), AddMonoidHom.neg_apply, map_neg (compHom W X Z _), ih]
      | add _ _ ih₁ ih₂ =>
        rw [map_add (compHom W X Y _), map_add (compHom W Y Z), AddMonoidHom.add_apply,
          map_add (compHom X Y Z), AddMonoidHom.add_apply, map_add (compHom W X Z _), ih₁, ih₂]
    | neg _ ih =>
      rw [map_neg (compHom W X Y), AddMonoidHom.neg_apply, map_neg (compHom W Y Z),
        AddMonoidHom.neg_apply, map_neg (compHom W X Z), AddMonoidHom.neg_apply, ih]
    | add _ _ ih₁ ih₂ =>
      rw [map_add (compHom W X Y), AddMonoidHom.add_apply, map_add (compHom W Y Z),
        AddMonoidHom.add_apply, map_add (compHom W X Z), AddMonoidHom.add_apply, ih₁, ih₂]

/-- Abelian group structure on morphisms in `FreePreadditive C`. -/
instance instAddCommGroupHom (X Y : FreePreadditive C) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup (X.as ⟶ Y.as)))

/-- Definitional unfolding of the identity morphism in `FreePreadditive C`. -/
theorem id_def (X : FreePreadditive C) : (𝟙 X : X ⟶ X) = FreeAbelianGroup.of (𝟙 X.as) := rfl

/-- Definitional unfolding of composition in `FreePreadditive C`. -/
theorem comp_def {X Y Z : FreePreadditive C} (x : X ⟶ Y) (y : Y ⟶ Z) :
    x ≫ y = compHom X Y Z x y := rfl

@[simp, grind =]
theorem of_comp_of {X Y Z : FreePreadditive C} (f : X.as ⟶ Y.as) (g : Y.as ⟶ Z.as) :
    @CategoryStruct.comp (FreePreadditive C) _ X Y Z
      (FreeAbelianGroup.of f) (FreeAbelianGroup.of g) =
      (FreeAbelianGroup.of (f ≫ g) : X ⟶ Z) := by
  simp [comp_def]

/-- `FreePreadditive C` is a preadditive category. -/
instance instPreadditive : Preadditive (FreePreadditive C) where
  add_comp X Y Z x₁ x₂ y := by
    change compHom X Y Z (x₁ + x₂) y = compHom X Y Z x₁ y + compHom X Y Z x₂ y
    rw [map_add, AddMonoidHom.add_apply]
  comp_add X Y Z x y₁ y₂ := map_add (compHom X Y Z x) y₁ y₂

/-- Morphism groups in `FreePreadditive C` are nontrivial whenever the underlying morphism type in
`C` is nonempty. -/
instance instNontrivialHom (X Y : FreePreadditive C) [Nonempty (X.as ⟶ Y.as)] :
    Nontrivial (X ⟶ Y) :=
  inferInstanceAs (Nontrivial (FreeAbelianGroup (X.as ⟶ Y.as)))

/-- Induction principle for morphisms in `FreePreadditive C`. -/
theorem hom_induction {X Y : FreePreadditive C} {motive : (X ⟶ Y) → Prop} (z : X ⟶ Y)
    (zero : motive 0)
    (of : ∀ f : X.as ⟶ Y.as, motive (FreeAbelianGroup.of f))
    (neg : ∀ f : X.as ⟶ Y.as, motive (FreeAbelianGroup.of f) → motive (-FreeAbelianGroup.of f))
    (add : ∀ x y : X ⟶ Y, motive x → motive y → motive (x + y)) :
    motive z :=
  FreeAbelianGroup.induction_on z zero of neg add

variable (C) in
/-- The canonical faithful functor `C ⥤ FreePreadditive C` sending `X` to `ofObj X` and each
morphism `f` to its generator `FreeAbelianGroup.of f`. -/
def of : C ⥤ FreePreadditive C where
  obj X := ofObj X
  map f := FreeAbelianGroup.of f
  map_id _ := rfl
  map_comp {X Y Z} f g := (of_comp_of (X := ofObj X) (Y := ofObj Y) (Z := ofObj Z) f g).symm

variable (C) in
/-- Definitional unfolding of `FreePreadditive.of`. -/
theorem of_def :
    FreePreadditive.of C =
      { obj := ofObj, map := fun f ↦ FreeAbelianGroup.of f,
        map_id := fun _ ↦ rfl,
        map_comp := fun {X Y Z} f g ↦
          (of_comp_of (X := ofObj X) (Y := ofObj Y) (Z := ofObj Z) f g).symm } := rfl

@[simp, grind =] theorem of_obj (X : C) : (FreePreadditive.of C).obj X = ofObj X := rfl

@[simp, grind =] theorem of_obj_as (X : C) : ((FreePreadditive.of C).obj X).as = X := rfl

@[simp, grind =]
theorem of_map {X Y : C} (f : X ⟶ Y) :
    (FreePreadditive.of C).map f = (FreeAbelianGroup.of f : ofObj X ⟶ ofObj Y) := rfl

/-- The canonical functor `FreePreadditive.of C` is faithful. -/
instance instFaithfulOf : (FreePreadditive.of C).Faithful where
  map_injective h := FreeAbelianGroup.of_injective h

/-- Two additive group homomorphisms out of `X ⟶ Y` in `FreePreadditive C` agree if they agree on
all generators `FreeAbelianGroup.of u`. -/
theorem additive_map_ext {A : Type*} [AddCommGroup A]
    {X Y : FreePreadditive C} {f g : (X ⟶ Y) →+ A}
    (h : ∀ u : X.as ⟶ Y.as, f (FreeAbelianGroup.of u) = g (FreeAbelianGroup.of u))
    (z : X ⟶ Y) : f z = g z :=
  DFunLike.congr_fun (FreeAbelianGroup.lift_ext f g h) z

/-- Two natural transformations between functors `FreePreadditive C ⥤ D` are equal if their
components agree on `FreePreadditive.of C`. -/
theorem natTrans_ext_of_of {D : Type u₂} [Category.{v₂} D]
    {G₁ G₂ : FreePreadditive C ⥤ D} {α β : G₁ ⟶ G₂}
    (h : ∀ X : C, α.app ((FreePreadditive.of C).obj X) = β.app ((FreePreadditive.of C).obj X)) :
    α = β :=
  NatTrans.ext (funext fun X ↦ h X.as)

end CategoryAndPreadditive

section UniversalProperty

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- Extend any functor `F : C ⥤ D` into a preadditive category `D` (in arbitrary universes) to an
additive functor `FreePreadditive C ⥤ D` by `FreeAbelianGroup.lift` on morphism spaces. -/
def liftFunctor (F : C ⥤ D) : FreePreadditive C ⥤ D where
  obj X := F.obj X.as
  map {X Y} z := FreeAbelianGroup.lift (fun f : X.as ⟶ Y.as ↦ F.map f) z
  map_id X := by
    change FreeAbelianGroup.lift (fun f : X.as ⟶ X.as ↦ F.map f) (FreeAbelianGroup.of (𝟙 X.as)) =
      𝟙 (F.obj X.as)
    rw [FreeAbelianGroup.lift_apply_of, F.map_id]
  map_comp {X Y Z} x y := by
    induction x using hom_induction with
    | zero => rw [Limits.zero_comp, map_zero, map_zero, Limits.zero_comp]
    | of f =>
      induction y using hom_induction with
      | zero => rw [Limits.comp_zero, map_zero, map_zero, Limits.comp_zero]
      | of g =>
        rw [of_comp_of]
        change FreeAbelianGroup.lift _ (FreeAbelianGroup.of (f ≫ g)) =
          FreeAbelianGroup.lift _ (FreeAbelianGroup.of f) ≫
            FreeAbelianGroup.lift _ (FreeAbelianGroup.of g)
        rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of, F.map_comp]
      | neg _ ih => rw [Preadditive.comp_neg, map_neg, map_neg, Preadditive.comp_neg, ih]
      | add _ _ ih₁ ih₂ =>
        rw [Preadditive.comp_add, map_add, map_add, Preadditive.comp_add, ih₁, ih₂]
    | neg _ ih => rw [Preadditive.neg_comp, map_neg, map_neg, Preadditive.neg_comp, ih]
    | add _ _ ih₁ ih₂ =>
      rw [Preadditive.add_comp, map_add, map_add, Preadditive.add_comp, ih₁, ih₂]

@[simp, grind =]
theorem liftFunctor_obj (F : C ⥤ D) (X : FreePreadditive C) :
    (liftFunctor F).obj X = F.obj X.as := rfl

/-- Definitional unfolding of `FreePreadditive.liftFunctor` on morphisms. -/
theorem liftFunctor_map (F : C ⥤ D) {X Y : FreePreadditive C} (z : X ⟶ Y) :
    (liftFunctor F).map z = FreeAbelianGroup.lift (fun f : X.as ⟶ Y.as ↦ F.map f) z := rfl

@[simp, grind =]
theorem liftFunctor_map_freeAbelianGroup_of (F : C ⥤ D) {X Y : FreePreadditive C}
    (f : X.as ⟶ Y.as) :
    (liftFunctor F).map (FreeAbelianGroup.of f : X ⟶ Y) = F.map f :=
  FreeAbelianGroup.lift_apply_of _ f

/-- Evaluating `FreePreadditive.liftFunctor F` on `(FreePreadditive.of C).map f` recovers
`F.map f`. -/
@[grind =]
theorem liftFunctor_map_of (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    (liftFunctor F).map ((FreePreadditive.of C).map f) = F.map f :=
  FreeAbelianGroup.lift_apply_of _ f

/-- The lifted functor `FreePreadditive.liftFunctor F` is additive. -/
instance instAdditiveLiftFunctor (F : C ⥤ D) : (liftFunctor F).Additive where
  map_add {_ _ x y} := map_add (FreeAbelianGroup.lift _) x y

/-- Precomposing `liftFunctor F` with `FreePreadditive.of C` strictly recovers `F`. -/
theorem of_comp_liftFunctor (F : C ⥤ D) : FreePreadditive.of C ⋙ liftFunctor F = F :=
  Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact liftFunctor_map_of F f

/-- Canonical natural isomorphism `FreePreadditive.of C ⋙ liftFunctor F ≅ F`. -/
def ofLiftFunctorIso (F : C ⥤ D) : FreePreadditive.of C ⋙ liftFunctor F ≅ F :=
  eqToIso (of_comp_liftFunctor F)

@[simp, grind =]
theorem ofLiftFunctorIso_hom_app (F : C ⥤ D) (X : C) :
    (ofLiftFunctorIso F).hom.app X = 𝟙 (F.obj X) := by
  rw [ofLiftFunctorIso, eqToIso.hom, eqToHom_app]; exact eqToHom_refl (F.obj X) rfl

@[simp, grind =]
theorem ofLiftFunctorIso_inv_app (F : C ⥤ D) (X : C) :
    (ofLiftFunctorIso F).inv.app X = 𝟙 (F.obj X) := by
  rw [ofLiftFunctorIso, eqToIso.inv, eqToHom_app]; exact eqToHom_refl (F.obj X) rfl

/-- Extend a natural transformation `α : F₁ ⟶ F₂` between functors `C ⥤ D` to a natural
transformation `liftFunctor F₁ ⟶ liftFunctor F₂`. -/
def liftNatTrans {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) : liftFunctor F₁ ⟶ liftFunctor F₂ where
  app X := α.app X.as
  naturality {X Y} z := by
    change (FreeAbelianGroup.lift fun f : X.as ⟶ Y.as ↦ F₁.map f) z ≫ α.app Y.as =
      α.app X.as ≫ (FreeAbelianGroup.lift fun f : X.as ⟶ Y.as ↦ F₂.map f) z
    induction z using hom_induction with
    | zero => rw [map_zero, map_zero, Limits.zero_comp, Limits.comp_zero]
    | of f => rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, α.naturality]
    | neg _ ih => rw [map_neg, map_neg, Preadditive.neg_comp, Preadditive.comp_neg, ih]
    | add _ _ ih₁ ih₂ =>
      rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, ih₁, ih₂]

@[simp, grind =]
theorem liftNatTrans_app {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) (X : FreePreadditive C) :
    (liftNatTrans α).app X = α.app X.as := rfl

@[simp, grind =]
theorem liftNatTrans_id (F : C ⥤ D) : liftNatTrans (𝟙 F) = 𝟙 (liftFunctor F) := by ext; rfl

@[simp, grind =]
theorem liftNatTrans_comp {F₁ F₂ F₃ : C ⥤ D} (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) :
    liftNatTrans (α ≫ β) = liftNatTrans α ≫ liftNatTrans β := by ext; rfl

variable (C D) in
/-- Precomposition functor `(FreePreadditive C ⥤+ D) ⥤ (C ⥤ D)` sending a bundled additive functor
`G` to `FreePreadditive.of C ⋙ G.obj`. -/
def precomp : (FreePreadditive C ⥤+ D) ⥤ (C ⥤ D) where
  obj G := FreePreadditive.of C ⋙ G.obj
  map η := Functor.whiskerLeft (FreePreadditive.of C) η.hom

variable (C D) in
/-- Definitional unfolding of `FreePreadditive.precomp`. -/
theorem precomp_def :
    precomp C D =
      { obj := fun G ↦ FreePreadditive.of C ⋙ G.obj,
        map := fun η ↦ Functor.whiskerLeft (FreePreadditive.of C) η.hom } := rfl

@[simp, grind =]
theorem precomp_obj (G : FreePreadditive C ⥤+ D) :
    (precomp C D).obj G = FreePreadditive.of C ⋙ G.obj := rfl

@[simp, grind =]
theorem precomp_map {G₁ G₂ : FreePreadditive C ⥤+ D} (η : G₁ ⟶ G₂) :
    (precomp C D).map η = Functor.whiskerLeft (FreePreadditive.of C) η.hom := rfl

variable (C D) in
/-- Functor `(C ⥤ D) ⥤ (FreePreadditive C ⥤+ D)` lifting each functor `F : C ⥤ D` to the bundled
additive functor `AdditiveFunctor.of (liftFunctor F)`. -/
def liftAdditiveFunctor : (C ⥤ D) ⥤ (FreePreadditive C ⥤+ D) where
  obj F := AdditiveFunctor.of (liftFunctor F)
  map α := ObjectProperty.homMk (liftNatTrans α)
  map_id F := ObjectProperty.hom_ext _ (liftNatTrans_id F)
  map_comp α β := ObjectProperty.hom_ext _ (liftNatTrans_comp α β)

@[simp, grind =]
theorem liftAdditiveFunctor_obj_obj (F : C ⥤ D) :
    ((liftAdditiveFunctor C D).obj F).obj = liftFunctor F := rfl

@[simp, grind =]
theorem liftAdditiveFunctor_map_hom {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) :
    ((liftAdditiveFunctor C D).map α).hom = liftNatTrans α := rfl

/-- Restricting a bundled additive functor `G : FreePreadditive C ⥤+ D` to `C` and lifting back
strictly recovers `G.obj`. -/
theorem liftFunctor_precomp_eq (G : FreePreadditive C ⥤+ D) :
    liftFunctor ((precomp C D).obj G) = G.obj :=
  Functor.ext (fun _ ↦ rfl) fun _ _ z ↦ by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact additive_map_ext
      (f := (liftFunctor ((precomp C D).obj G)).mapAddHom) (g := G.obj.mapAddHom)
      (fun u ↦ FreeAbelianGroup.lift_apply_of _ u) z

variable (C D) in
/-- Composing `precomp C D` with `liftAdditiveFunctor C D` strictly equals the identity functor on
`FreePreadditive C ⥤+ D`. -/
theorem precomp_comp_liftAdditiveFunctor_eq :
    precomp C D ⋙ liftAdditiveFunctor C D = 𝟭 (FreePreadditive C ⥤+ D) :=
  Functor.ext
    (fun G ↦ ObjectProperty.FullSubcategory.ext (x := (precomp C D ⋙ liftAdditiveFunctor C D).obj G)
      (y := (𝟭 (FreePreadditive C ⥤+ D)).obj G) (liftFunctor_precomp_eq G))
    (fun G₁ G₂ η ↦ by
      apply ObjectProperty.hom_ext; ext ⟨X⟩
      let hG (G : FreePreadditive C ⥤+ D) :
          (precomp C D ⋙ liftAdditiveFunctor C D).obj G = (𝟭 (FreePreadditive C ⥤+ D)).obj G :=
        ObjectProperty.FullSubcategory.ext (x := (precomp C D ⋙ liftAdditiveFunctor C D).obj G)
          (y := (𝟭 (FreePreadditive C ⥤+ D)).obj G) (liftFunctor_precomp_eq G)
      have h1 : (eqToHom (hG G₁)).hom.app (ofObj X) = 𝟙 (G₁.obj.obj (ofObj X)) := by
        have hi : (eqToHom (hG G₁)).hom = eqToHom (liftFunctor_precomp_eq G₁) := by
          rw [← ObjectProperty.ι_map, eqToHom_map]; rfl
        rw [hi, eqToHom_app]; exact eqToHom_refl _ rfl
      have h2 : (eqToHom (hG G₂).symm).hom.app (ofObj X) = 𝟙 (G₂.obj.obj (ofObj X)) := by
        have hi : (eqToHom (hG G₂).symm).hom = eqToHom (liftFunctor_precomp_eq G₂).symm := by
          rw [← ObjectProperty.ι_map, eqToHom_map]; rfl
        rw [hi, eqToHom_app]; exact eqToHom_refl _ rfl
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
        NatTrans.comp_app, NatTrans.comp_app, h1, h2]
      erw [Category.id_comp, Category.comp_id]; rfl)

variable (C D) in
/-- Composing `liftAdditiveFunctor C D` with `precomp C D` strictly equals the identity functor on
`C ⥤ D`. -/
theorem liftAdditiveFunctor_comp_precomp_eq :
    liftAdditiveFunctor C D ⋙ precomp C D = 𝟭 (C ⥤ D) :=
  Functor.ext (fun F ↦ of_comp_liftFunctor F) fun F₁ F₂ _ ↦ by
    ext X
    let hF (F : C ⥤ D) : (liftAdditiveFunctor C D ⋙ precomp C D).obj F = (𝟭 (C ⥤ D)).obj F :=
      of_comp_liftFunctor F
    have h1 : (eqToHom (hF F₁)).app X = 𝟙 (F₁.obj X) := by
      rw [eqToHom_app]; exact eqToHom_refl _ rfl
    have h2 : (eqToHom (hF F₂).symm).app X = 𝟙 (F₂.obj X) := by
      rw [eqToHom_app]; exact eqToHom_refl _ rfl
    rw [NatTrans.comp_app, NatTrans.comp_app, h1, h2]
    erw [Category.id_comp, Category.comp_id]; rfl

variable (C D) in
/-- Universal equivalence `(FreePreadditive C ⥤+ D) ≌ (C ⥤ D)` for any category `C` and any
preadditive category `D` (in completely independent universes): precomposition with
`FreePreadditive.of C` identifies bundled additive functors out of `FreePreadditive C` with
arbitrary functors out of `C`. -/
def additiveFunctorEquivalence : (FreePreadditive C ⥤+ D) ≌ (C ⥤ D) :=
  Equivalence.mk (precomp C D) (liftAdditiveFunctor C D)
    (eqToIso (precomp_comp_liftAdditiveFunctor_eq C D).symm)
    (eqToIso (liftAdditiveFunctor_comp_precomp_eq C D))

variable (C D) in
/-- Definitional unfolding of the forward functor of `additiveFunctorEquivalence`. -/
theorem additiveFunctorEquivalence_functor :
    (additiveFunctorEquivalence C D).functor = precomp C D := rfl

@[simp, grind =] theorem additiveFunctorEquivalence_functor_obj (G : FreePreadditive C ⥤+ D) :
    (additiveFunctorEquivalence C D).functor.obj G = FreePreadditive.of C ⋙ G.obj := rfl

@[simp, grind =]
theorem additiveFunctorEquivalence_functor_map {G₁ G₂ : FreePreadditive C ⥤+ D} (η : G₁ ⟶ G₂) :
    (additiveFunctorEquivalence C D).functor.map η =
      Functor.whiskerLeft (FreePreadditive.of C) η.hom := rfl

@[simp, grind =] theorem additiveFunctorEquivalence_inverse_obj_obj (F : C ⥤ D) :
    ((additiveFunctorEquivalence C D).inverse.obj F).obj = liftFunctor F := rfl

@[simp, grind =] theorem additiveFunctorEquivalence_inverse_map_hom {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) :
    ((additiveFunctorEquivalence C D).inverse.map α).hom = liftNatTrans α := rfl

/-- Precomposition with `FreePreadditive.of C` is an equivalence of categories. -/
instance instIsEquivalencePrecomp : (precomp C D).IsEquivalence :=
  (additiveFunctorEquivalence C D).isEquivalence_functor

end UniversalProperty

section LocallySmall

/-- If `C` is `w`-locally small, then `FreePreadditive C` is `w`-locally small. -/
instance instLocallySmall (C : Type u₁) [Category.{v₁} C] [LocallySmall.{w} C] :
    LocallySmall.{w} (FreePreadditive C) where
  hom_small X Y :=
    Small.mk' (FreeAbelianGroup.equivOfEquiv (equivShrink.{w} (X.as ⟶ Y.as))).toEquiv

/-- For any category `C` and any universe `w`, the `ℤ`-linearization `FreePreadditive C` is
`w`-locally small if and only if `C` is `w`-locally small. -/
theorem locallySmall_iff (C : Type u₁) [Category.{v₁} C] :
    LocallySmall.{w} (FreePreadditive C) ↔ LocallySmall.{w} C :=
  ⟨fun _ ↦ locallySmall_of_faithful (FreePreadditive.of C), fun _ ↦ inferInstance⟩

end LocallySmall

end FreePreadditive

/-! ### Section 2: Universe-Polymorphic Universal Property of `Mat_ C` -/

namespace Mat_

open CategoryTheory.Limits

section UniversePolymorphicLift

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

private lemma embedding_entry_isoBiproduct {M N : Mat_ C} (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    (biproduct.ι (fun a : M.ι ↦ (embedding C).obj (M.X a)) i ≫ M.isoBiproductEmbedding.inv) ≫
      f ≫ (N.isoBiproductEmbedding.hom ≫
        biproduct.π (fun b : N.ι ↦ (embedding C).obj (N.X b)) j) =
      (embedding C).map (f i j) := by
  classical
  have h1 : biproduct.ι (fun a : M.ι ↦ (embedding C).obj (M.X a)) i ≫ M.isoBiproductEmbedding.inv =
      (fun (_ : ((embedding C).obj (M.X i)).ι) (k : M.ι) ↦
        if h : i = k then eqToHom (congrArg M.X h) else 0) := biproduct.ι_desc _ i
  have h2 : N.isoBiproductEmbedding.hom ≫ biproduct.π (fun b : N.ι ↦ (embedding C).obj (N.X b)) j =
      (fun (k : N.ι) (_ : ((embedding C).obj (N.X j)).ι) ↦
        if h : k = j then eqToHom (congrArg N.X h) else 0) := biproduct.lift_π _ j
  rw [h1, h2]; ext _ _
  change ∑ k : M.ι,
      (if h : i = k then eqToHom (congrArg M.X h) else 0) ≫
        (∑ l : N.ι, f k l ≫ (if h' : l = j then eqToHom (congrArg N.X h') else 0)) = f i j
  rw [Finset.sum_eq_single i]; rotate_left
  · intro k _ hk; rw [dite_eq_right hk.symm, Limits.zero_comp]
  · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [dite_eq_left rfl, eqToHom_refl, Category.id_comp, Finset.sum_eq_single j]; rotate_left
  · intro l _ hl; rw [dite_eq_right hl, Limits.comp_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]

/-- On objects `X : C`, the single-element family `((embedding C).obj X).X i` evaluates to `X`. -/
theorem embedding_obj_X_apply (X : C) (i : ((embedding C).obj X).ι) :
    ((embedding C).obj X).X i = X := rfl

private lemma biproductUniqueIso_ι_hom {J : Type} [Unique J] (g : J → D) :
    biproduct.ι g default ≫ (biproductUniqueIso g).hom = 𝟙 (g default) := by
  erw [biproduct.ι_desc (limitBiconeOfUnique g).bicone.ι default]
  rw [limitBiconeOfUnique_bicone_ι, eqToHom_refl]

private instance instHasBiproductAdditiveObj (F : Mat_ C ⥤ D) [F.Additive] (M : Mat_ C) :
    HasBiproduct (fun i : M.ι ↦ F.obj ((embedding C).obj (M.X i))) :=
  F.hasBiproduct_of_preserves (fun i : M.ι ↦ (embedding C).obj (M.X i))

/-- Every additive functor `F : Mat_ C ⥤ D` into a preadditive category `D` (in arbitrary
universes) preserves the finite biproduct decomposition of `M : Mat_ C`. -/
noncomputable def additiveObjIsoBiproductUniv (F : Mat_ C ⥤ D) [F.Additive] (M : Mat_ C) :
    F.obj M ≅ ⨁ fun i : M.ι ↦ F.obj ((embedding C).obj (M.X i)) :=
  F.mapIso (isoBiproductEmbedding M) ≪≫
    { hom := biproduct.lift fun i : M.ι ↦
        F.map (biproduct.π (fun j : M.ι ↦ (embedding C).obj (M.X j)) i)
      inv := biproduct.desc fun i : M.ι ↦
        F.map (biproduct.ι (fun j : M.ι ↦ (embedding C).obj (M.X j)) i)
      hom_inv_id := by
        rw [biproduct.lift_desc]; simp_rw [← F.map_comp]; rw [← F.map_sum]
        have htotal : (∑ i : M.ι, biproduct.π (fun j : M.ι ↦ (embedding C).obj (M.X j)) i ≫
            biproduct.ι (fun j : M.ι ↦ (embedding C).obj (M.X j)) i) = 𝟙 _ := biproduct.total
        rw [htotal, F.map_id]
      inv_hom_id := by
        apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i
        rw [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, ← F.map_comp,
          Category.id_comp]
        by_cases h : i = j
        · subst h; simp
        · rw [biproduct.ι_π_ne _ h, biproduct.ι_π_ne _ h, F.map_zero] }

@[reassoc (attr := simp)]
theorem additiveObjIsoBiproductUniv_hom_π (F : Mat_ C ⥤ D) [F.Additive] (M : Mat_ C) (i : M.ι) :
    (additiveObjIsoBiproductUniv F M).hom ≫
        biproduct.π (fun j : M.ι ↦ F.obj ((embedding C).obj (M.X j))) i =
      F.map (M.isoBiproductEmbedding.hom ≫
        biproduct.π (fun j : M.ι ↦ (embedding C).obj (M.X j)) i) := by
  dsimp [additiveObjIsoBiproductUniv]; rw [Category.assoc, biproduct.lift_π, ← F.map_comp]

@[reassoc (attr := simp)]
theorem ι_additiveObjIsoBiproductUniv_inv (F : Mat_ C ⥤ D) [F.Additive] (M : Mat_ C) (i : M.ι) :
    biproduct.ι (fun j : M.ι ↦ F.obj ((embedding C).obj (M.X j))) i ≫
        (additiveObjIsoBiproductUniv F M).inv =
      F.map (biproduct.ι (fun j : M.ι ↦ (embedding C).obj (M.X j)) i ≫
        M.isoBiproductEmbedding.inv) := by
  dsimp [additiveObjIsoBiproductUniv]; rw [biproduct.ι_desc_assoc, ← F.map_comp]

/-- Component isomorphism `(⨁ fun i : ((embedding C).obj X).ι ↦ F.obj (((embedding C).obj X).X i))
≅ F.obj X` for `X : C`. -/
noncomputable def embeddingLiftFunctorIsoApp (F : C ⥤ D) [F.Additive] (X : C) :
    (⨁ fun i : ((embedding C).obj X).ι ↦ F.obj (((embedding C).obj X).X i)) ≅ F.obj X :=
  biproductUniqueIso (fun i : ((embedding C).obj X).ι ↦ F.obj (((embedding C).obj X).X i)) ≪≫
    eqToIso (congrArg F.obj (embedding_obj_X_apply X default))

private lemma ι_embeddingLiftFunctorIsoApp_hom (F : C ⥤ D) [F.Additive] (X : C)
    (i : ((embedding C).obj X).ι) :
    biproduct.ι (fun j : ((embedding C).obj X).ι ↦ F.obj (((embedding C).obj X).X j)) i ≫
      (embeddingLiftFunctorIsoApp F X).hom =
      eqToHom (congrArg F.obj (embedding_obj_X_apply X i)) := by
  have hi : i = (default : ((embedding C).obj X).ι) := Unique.uniq _ i
  subst hi
  rw [embeddingLiftFunctorIsoApp, Iso.trans_hom, ← Category.assoc, biproductUniqueIso_ι_hom,
    Category.id_comp, eqToIso.hom]

section AdditiveObjIso

variable [HasFiniteBiproducts D]

@[reassoc]
theorem additiveObjIsoBiproductUniv_naturality (F : Mat_ C ⥤ D) [F.Additive] {M N : Mat_ C}
    (f : M ⟶ N) :
    F.map f ≫ (additiveObjIsoBiproductUniv F N).hom =
      (additiveObjIsoBiproductUniv F M).hom ≫
        biproduct.matrix fun i j ↦ F.map ((embedding C).map (f i j)) := by
  apply biproduct.hom_ext; intro j
  rw [Category.assoc, additiveObjIsoBiproductUniv_hom_π, Category.assoc, biproduct.matrix_π,
    ← cancel_epi (additiveObjIsoBiproductUniv F M).inv, Iso.inv_hom_id_assoc]
  apply biproduct.hom_ext'; intro i
  rw [ι_additiveObjIsoBiproductUniv_inv_assoc, biproduct.ι_desc,
    ← F.map_comp, ← F.map_comp, embedding_entry_isoBiproduct]

/-- Universe-polymorphic extension of an additive functor `F : C ⥤ D` into any preadditive
category `D` with finite biproducts (in independent universes `u₂, v₂`) to `Mat_ C ⥤ D`. -/
noncomputable def liftFunctor (F : C ⥤ D) [F.Additive] : Mat_ C ⥤ D where
  obj M := ⨁ fun i : M.ι ↦ F.obj (M.X i)
  map f := biproduct.matrix fun i j ↦ F.map (f i j)
  map_id M := by
    apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  map_comp f g := by
    apply biproduct.hom_ext; intro k; apply biproduct.hom_ext'; intro i
    simp [biproduct.matrix_desc]

@[simp, grind =]
theorem liftFunctor_obj (F : C ⥤ D) [F.Additive] (M : Mat_ C) :
    (liftFunctor F).obj M = ⨁ fun i : M.ι ↦ F.obj (M.X i) := rfl

@[simp, grind =]
theorem liftFunctor_map (F : C ⥤ D) [F.Additive] {M N : Mat_ C} (f : M ⟶ N) :
    (liftFunctor F).map f = biproduct.matrix fun i j ↦ F.map (f i j) := rfl

/-- `Mat_.liftFunctor F` is an additive functor. -/
instance instAdditiveLiftFunctor (F : C ⥤ D) [F.Additive] : (liftFunctor F).Additive where
  map_add {_ _ f g} := by
    change biproduct.matrix (fun i j ↦ F.map ((f + g) i j)) =
      biproduct.matrix (fun i j ↦ F.map (f i j)) + biproduct.matrix (fun i j ↦ F.map (g i j))
    apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i; simp

/-- Extend a natural transformation `α : F₁ ⟶ F₂` between additive functors `C ⥤ D` to a natural
transformation `liftFunctor F₁ ⟶ liftFunctor F₂`. -/
noncomputable def liftNatTrans {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive] (α : F₁ ⟶ F₂) :
    liftFunctor F₁ ⟶ liftFunctor F₂ where
  app M := biproduct.map fun i : M.ι ↦ α.app (M.X i)
  naturality {M N} f := by
    change (biproduct.matrix fun i j ↦ F₁.map (f i j)) ≫
        (biproduct.map fun j : N.ι ↦ α.app (N.X j)) =
      (biproduct.map fun i : M.ι ↦ α.app (M.X i)) ≫
        (biproduct.matrix fun i j ↦ F₂.map (f i j))
    apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i; simp

@[simp, grind =]
theorem liftNatTrans_app {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive] (α : F₁ ⟶ F₂) (M : Mat_ C) :
    (liftNatTrans α).app M = biproduct.map fun i : M.ι ↦ α.app (M.X i) := rfl

@[simp, grind =]
theorem liftNatTrans_id (F : C ⥤ D) [F.Additive] : liftNatTrans (𝟙 F) = 𝟙 (liftFunctor F) := by
  ext M
  change (biproduct.map fun i : M.ι ↦ 𝟙 (F.obj (M.X i))) = 𝟙 (⨁ fun i : M.ι ↦ F.obj (M.X i))
  apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

@[simp, grind =]
theorem liftNatTrans_comp {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) :
    liftNatTrans (α ≫ β) = liftNatTrans α ≫ liftNatTrans β := by
  ext M
  change (biproduct.map fun i : M.ι ↦ α.app (M.X i) ≫ β.app (M.X i)) =
    (biproduct.map fun i : M.ι ↦ α.app (M.X i)) ≫ (biproduct.map fun i : M.ι ↦ β.app (M.X i))
  apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i; simp

/-- Universe-polymorphic lifting of a bundled additive functor `F : C ⥤+ D` to `Mat_ C ⥤+ D`,
sending `M` to `⨁ i : M.ι, F.obj.obj (M.X i)`. -/
noncomputable def liftAdditive (F : C ⥤+ D) : Mat_ C ⥤+ D := AdditiveFunctor.of (liftFunctor F.obj)

/-- Definitional unfolding of `Mat_.liftAdditive`. -/
theorem liftAdditive_def (F : C ⥤+ D) : liftAdditive F = AdditiveFunctor.of (liftFunctor F.obj) :=
  rfl

@[simp, grind =]
theorem liftAdditive_obj_obj (F : C ⥤+ D) (M : Mat_ C) :
    (liftAdditive F).obj.obj M = ⨁ fun i : M.ι ↦ F.obj.obj (M.X i) := rfl

@[simp, grind =]
theorem liftAdditive_obj_map (F : C ⥤+ D) {M N : Mat_ C} (f : M ⟶ N) :
    (liftAdditive F).obj.map f = biproduct.matrix fun i j ↦ F.obj.map (f i j) := rfl

variable (C D) in
/-- Functor `(C ⥤+ D) ⥤ (Mat_ C ⥤+ D)` packaging `Mat_.liftAdditive` on objects and
`Mat_.liftNatTrans` on morphisms. -/
noncomputable def liftAdditiveFunctor : (C ⥤+ D) ⥤ (Mat_ C ⥤+ D) where
  obj F := liftAdditive F
  map α := ObjectProperty.homMk (liftNatTrans α.hom)
  map_id F := ObjectProperty.hom_ext _ (liftNatTrans_id F.obj)
  map_comp α β := ObjectProperty.hom_ext _ (liftNatTrans_comp α.hom β.hom)

@[simp, grind =]
theorem liftAdditiveFunctor_obj (F : C ⥤+ D) : (liftAdditiveFunctor C D).obj F = liftAdditive F :=
  rfl

@[simp, grind =]
theorem liftAdditiveFunctor_map_hom {F₁ F₂ : C ⥤+ D} (α : F₁ ⟶ F₂) :
    ((liftAdditiveFunctor C D).map α).hom = liftNatTrans α.hom := rfl

/-- Natural isomorphism `embedding C ⋙ liftFunctor F ≅ F` for any additive functor `F : C ⥤ D`
into a category `D` with finite biproducts (in arbitrary universes). -/
noncomputable def embeddingLiftFunctorIso (F : C ⥤ D) [F.Additive] :
    embedding C ⋙ liftFunctor F ≅ F :=
  NatIso.ofComponents (fun X ↦ embeddingLiftFunctorIsoApp F X) fun {X Y} f ↦ by
    have hgoal : (biproduct.matrix fun (i : ((embedding C).obj X).ι) (j : ((embedding C).obj Y).ι) ↦
          eqToHom (congrArg F.obj (embedding_obj_X_apply X i)) ≫ F.map f ≫
            eqToHom (congrArg F.obj (embedding_obj_X_apply Y j)).symm) ≫
        (embeddingLiftFunctorIsoApp F Y).hom = (embeddingLiftFunctorIsoApp F X).hom ≫ F.map f := by
      apply biproduct.hom_ext'; intro i; rw [biproduct.ι_matrix_assoc]
      have hhom : (embeddingLiftFunctorIsoApp F Y).hom =
          biproduct.π (fun k : ((embedding C).obj Y).ι ↦ F.obj (((embedding C).obj Y).X k))
            default ≫ eqToHom (congrArg F.obj (embedding_obj_X_apply Y default)) := by
        apply biproduct.hom_ext'; intro k
        obtain rfl : k = (default : ((embedding C).obj Y).ι) := Unique.uniq _ k
        rw [ι_embeddingLiftFunctorIsoApp_hom, biproduct.ι_π_self_assoc]
      rw [hhom, biproduct.lift_π_assoc, Category.assoc, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id, ← Category.assoc, ι_embeddingLiftFunctorIsoApp_hom F X i]
    have heq : (embedding C ⋙ liftFunctor F).map f =
        biproduct.matrix fun (i : ((embedding C).obj X).ι) (j : ((embedding C).obj Y).ι) ↦
          eqToHom (congrArg F.obj (embedding_obj_X_apply X i)) ≫ F.map f ≫
            eqToHom (congrArg F.obj (embedding_obj_X_apply Y j)).symm := by
      change (biproduct.matrix fun i j ↦ F.map ((embedding C).map f i j)) = _
      congr 1; funext i j
      erw [embedding_map_apply, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    erw [heq]; exact hgoal

/-- Every additive functor `H : Mat_ C ⥤ D` is naturally isomorphic to
`liftFunctor (embedding C ⋙ H)`. -/
noncomputable def isoLiftFunctorPrecomp (H : Mat_ C ⥤ D) [H.Additive] :
    H ≅ liftFunctor (embedding C ⋙ H) :=
  NatIso.ofComponents (fun M ↦ additiveObjIsoBiproductUniv H M)
    (fun f ↦ additiveObjIsoBiproductUniv_naturality H f)

end AdditiveObjIso

end UniversePolymorphicLift

section PrecompAndEquivalence

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D]

/-- Precomposition with `Mat_.embedding C` as a functor `(Mat_ C ⥤+ D) ⥤ (C ⥤+ D)`. -/
noncomputable def precompAdditive : (Mat_ C ⥤+ D) ⥤ (C ⥤+ D) where
  obj H := AdditiveFunctor.of (embedding C ⋙ H.obj)
  map η := ObjectProperty.homMk (Functor.whiskerLeft (embedding C) η.hom)

@[simp, grind =] theorem precompAdditive_obj_obj (H : Mat_ C ⥤+ D) :
    ((precompAdditive C D).obj H).obj = embedding C ⋙ H.obj := rfl

@[simp, grind =] theorem precompAdditive_map_hom {H₁ H₂ : Mat_ C ⥤+ D} (η : H₁ ⟶ H₂) :
    ((precompAdditive C D).map η).hom = Functor.whiskerLeft (embedding C) η.hom := rfl

variable [HasFiniteBiproducts D]

/-- Universe-polymorphic universal equivalence `(Mat_ C ⥤+ D) ≌ (C ⥤+ D)` for any preadditive
category `C` and any preadditive category `D` with finite biproducts (in completely independent
universes): precomposition with `Mat_.embedding C` is an equivalence of categories. -/
noncomputable def additiveFunctorEquivalence : (Mat_ C ⥤+ D) ≌ (C ⥤+ D) :=
  Equivalence.mk (precompAdditive C D) (liftAdditiveFunctor C D)
    (NatIso.ofComponents (fun H ↦ (additiveFunctor (Mat_ C) D).isoMk (isoLiftFunctorPrecomp H.obj))
      fun {H₁ H₂} η ↦ by
        apply ObjectProperty.hom_ext; ext M
        change η.hom.app M ≫ (additiveObjIsoBiproductUniv H₂.obj M).hom =
          (additiveObjIsoBiproductUniv H₁.obj M).hom ≫
            biproduct.map (fun i : M.ι ↦ η.hom.app ((embedding C).obj (M.X i)))
        apply biproduct.hom_ext; intro i
        rw [Category.assoc, additiveObjIsoBiproductUniv_hom_π, Category.assoc, biproduct.map_π,
          additiveObjIsoBiproductUniv_hom_π_assoc, ← η.hom.naturality])
    (NatIso.ofComponents
      (fun F ↦ (additiveFunctor C D).isoMk (embeddingLiftFunctorIso F.obj))
      fun {F₁ F₂} α ↦ by
        apply ObjectProperty.hom_ext; ext X
        have hgoal : (biproduct.map fun i : ((embedding C).obj X).ι ↦
              α.hom.app (((embedding C).obj X).X i)) ≫ (embeddingLiftFunctorIsoApp F₂.obj X).hom =
            (embeddingLiftFunctorIsoApp F₁.obj X).hom ≫ α.hom.app X := by
          apply biproduct.hom_ext'; intro i
          rw [biproduct.ι_map_assoc, ι_embeddingLiftFunctorIsoApp_hom,
            ← Category.assoc, ι_embeddingLiftFunctorIsoApp_hom]
          erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
        exact hgoal)

/-- Definitional unfolding of the forward functor of `Mat_.additiveFunctorEquivalence`. -/
theorem additiveFunctorEquivalence_functor :
    (additiveFunctorEquivalence C D).functor = precompAdditive C D := rfl

@[simp, grind =] theorem additiveFunctorEquivalence_functor_obj_obj (H : Mat_ C ⥤+ D) :
    ((additiveFunctorEquivalence C D).functor.obj H).obj = embedding C ⋙ H.obj := rfl

@[simp, grind =]
theorem additiveFunctorEquivalence_functor_map_hom {H₁ H₂ : Mat_ C ⥤+ D} (η : H₁ ⟶ H₂) :
    ((additiveFunctorEquivalence C D).functor.map η).hom =
      Functor.whiskerLeft (embedding C) η.hom := rfl

@[simp, grind =] theorem additiveFunctorEquivalence_inverse_obj (F : C ⥤+ D) :
    (additiveFunctorEquivalence C D).inverse.obj F = liftAdditive F := rfl

@[simp, grind =]
theorem additiveFunctorEquivalence_inverse_map_hom {F₁ F₂ : C ⥤+ D} (α : F₁ ⟶ F₂) :
    ((additiveFunctorEquivalence C D).inverse.map α).hom = liftNatTrans α.hom := rfl

/-- Precomposition with `Mat_.embedding C` is an equivalence `(Mat_ C ⥤+ D) ⥤ (C ⥤+ D)`. -/
instance instIsEquivalencePrecompAdditive : (precompAdditive C D).IsEquivalence :=
  (additiveFunctorEquivalence C D).isEquivalence_functor

end PrecompAndEquivalence

section LocallySmall

/-- For any preadditive category `C` and any universe `w`, the matrix envelope `Mat_ C` is
`w`-locally small if and only if `C` is `w`-locally small. -/
theorem locallySmall_iff (C : Type u₁) [Category.{v₁} C] [Preadditive C] :
    LocallySmall.{w} (Mat_ C) ↔ LocallySmall.{w} C := by
  refine ⟨fun _ ↦ locallySmall_of_faithful (embedding C), fun _ ↦ ⟨fun M N ↦ ?_⟩⟩
  change Small.{w} (∀ i : M.ι, ∀ j : N.ι, M.X i ⟶ N.X j); infer_instance

end LocallySmall

end Mat_

/-! ### Section 3: The Additive Hull `AdditiveHull C` (`add(C)`) -/

/-- The additive hull `add(C)` of an arbitrary category `C`, defined as the matrix envelope
`Mat_ (FreePreadditive C)` of formal finite direct sums over the `ℤ`-linearization of `C`. -/
def AdditiveHull (C : Type u₁) : Type (max 1 u₁) :=
  Mat_ (FreePreadditive C)

namespace AdditiveHull

open CategoryTheory.Limits

section StructureAndEmbedding

variable (C : Type u₁) [Category.{v₁} C]

/-- Category structure on `AdditiveHull C`. -/
noncomputable instance instCategory : Category (AdditiveHull C) :=
  inferInstanceAs (Category (Mat_ (FreePreadditive C)))

/-- Preadditive structure on `AdditiveHull C`. -/
noncomputable instance instPreadditive : Preadditive (AdditiveHull C) :=
  inferInstanceAs (Preadditive (Mat_ (FreePreadditive C)))

/-- `AdditiveHull C` has finite biproducts. -/
noncomputable instance instHasFiniteBiproducts : HasFiniteBiproducts (AdditiveHull C) :=
  inferInstanceAs (HasFiniteBiproducts (Mat_ (FreePreadditive C)))

/-- `AdditiveHull C` has binary biproducts (inherited from `HasFiniteBiproducts`). -/
instance instHasBinaryBiproducts : HasBinaryBiproducts (AdditiveHull C) :=
  hasBinaryBiproducts_of_finite_biproducts (AdditiveHull C)

/-- `AdditiveHull C` is always nonempty (containing, in particular, the empty formal direct sum). -/
instance instNonempty : Nonempty (AdditiveHull C) := ⟨⟨PEmpty, PEmpty.elim⟩⟩

/-- The canonical functor `C ⥤ AdditiveHull C` embedding objects of `C` as `1 × 1` formal matrices
over `FreePreadditive C`. -/
noncomputable def of : C ⥤ AdditiveHull C :=
  FreePreadditive.of C ⋙ Mat_.embedding (FreePreadditive C)

/-- Definitional unfolding of `AdditiveHull.of`. -/
theorem of_def : AdditiveHull.of C = FreePreadditive.of C ⋙ Mat_.embedding (FreePreadditive C) :=
  rfl

@[simp, grind =]
theorem of_obj (X : C) :
    (AdditiveHull.of C).obj X =
      (Mat_.embedding (FreePreadditive C)).obj ((FreePreadditive.of C).obj X) := rfl

@[simp, grind =]
theorem of_map {X Y : C} (f : X ⟶ Y) :
    (AdditiveHull.of C).map f =
      (Mat_.embedding (FreePreadditive C)).map ((FreePreadditive.of C).map f) := rfl

/-- The canonical functor `AdditiveHull.of C : C ⥤ AdditiveHull C` is faithful. -/
instance instFaithfulOf : (AdditiveHull.of C).Faithful :=
  show (FreePreadditive.of C ⋙ Mat_.embedding (FreePreadditive C)).Faithful from inferInstance

/-- Concrete non-vacuity witness: the endomorphism group of the image of the unique object of
`Discrete PUnit` in `AdditiveHull (Discrete PUnit)` is nontrivial (isomorphic to `ℤ`). -/
instance instNontrivialHomOfDiscretePUnit :
    Nontrivial
      ((AdditiveHull.of (Discrete PUnit)).obj ⟨⟨⟩⟩ ⟶
        (AdditiveHull.of (Discrete PUnit)).obj ⟨⟨⟩⟩) := by
  let pt : Discrete PUnit := ⟨PUnit.unit⟩
  refine ⟨0, (AdditiveHull.of (Discrete PUnit)).map (𝟙 pt), fun h ↦ ?_⟩
  have h0 : (0 : FreeAbelianGroup (pt ⟶ pt)) = FreeAbelianGroup.of (𝟙 pt) :=
    congr($h PUnit.unit PUnit.unit)
  exact FreeAbelianGroup.zero_ne_of (𝟙 pt) h0

end StructureAndEmbedding

section UniversalProperty

variable (C : Type u₁) [Category.{v₁} C] (A : Type u₂) [Category.{v₂} A] [Preadditive A]

/-- Precomposition functor `(AdditiveHull C ⥤+ A) ⥤ (C ⥤ A)` sending a bundled additive functor
`H : AdditiveHull C ⥤+ A` to `AdditiveHull.of C ⋙ H.obj`. -/
noncomputable def precomp : (AdditiveHull C ⥤+ A) ⥤ (C ⥤ A) where
  obj H := AdditiveHull.of C ⋙ H.obj
  map η := Functor.whiskerLeft (AdditiveHull.of C) η.hom

/-- Definitional unfolding of `AdditiveHull.precomp`. -/
theorem precomp_def :
    precomp C A =
      { obj := fun H ↦ AdditiveHull.of C ⋙ H.obj,
        map := fun η ↦ Functor.whiskerLeft (AdditiveHull.of C) η.hom } := rfl

@[simp, grind =]
theorem precomp_obj (H : AdditiveHull C ⥤+ A) :
    (precomp C A).obj H = AdditiveHull.of C ⋙ H.obj := rfl

@[simp, grind =]
theorem precomp_map {H₁ H₂ : AdditiveHull C ⥤+ A} (η : H₁ ⟶ H₂) :
    (precomp C A).map η = Functor.whiskerLeft (AdditiveHull.of C) η.hom := rfl

/-- `AdditiveHull.precomp C A` strictly equals the composite of
`Mat_.precompAdditive (FreePreadditive C) A` and `FreePreadditive.precomp C A`. -/
theorem precomp_eq_comp :
    precomp C A = Mat_.precompAdditive (FreePreadditive C) A ⋙ FreePreadditive.precomp C A :=
  Functor.ext (fun _ ↦ rfl) fun H₁ H₂ _ ↦ by
    ext X
    let hH (H : AdditiveHull C ⥤+ A) : (precomp C A).obj H =
        (Mat_.precompAdditive (FreePreadditive C) A ⋙ FreePreadditive.precomp C A).obj H := rfl
    have h1 : (eqToHom (hH H₁)).app X = 𝟙 ((precomp C A).obj H₁ |>.obj X) := by
      rw [eqToHom_app]; exact eqToHom_refl _ rfl
    have h2 : (eqToHom (hH H₂).symm).app X = 𝟙 ((precomp C A).obj H₂ |>.obj X) := by
      rw [eqToHom_app]; exact eqToHom_refl _ rfl
    rw [NatTrans.comp_app, NatTrans.comp_app, h1, h2]
    erw [Category.id_comp, Category.comp_id]; rfl

variable [HasFiniteBiproducts A]

variable {C A} in
/-- Extend any functor `F : C ⥤ A` into a preadditive category `A` with finite biproducts to a
bundled additive functor `AdditiveHull C ⥤+ A`. -/
noncomputable def liftAdditive (F : C ⥤ A) : AdditiveHull C ⥤+ A :=
  Mat_.liftAdditive (AdditiveFunctor.of (FreePreadditive.liftFunctor F))

variable {C A} in
/-- Definitional unfolding of `AdditiveHull.liftAdditive`. -/
theorem liftAdditive_def (F : C ⥤ A) :
    liftAdditive F = Mat_.liftAdditive (AdditiveFunctor.of (FreePreadditive.liftFunctor F)) := rfl

/-- Functor `(C ⥤ A) ⥤ (AdditiveHull C ⥤+ A)` lifting functors `C ⥤ A` across `AdditiveHull.of C`.
-/
noncomputable def liftAdditiveFunctor : (C ⥤ A) ⥤ (AdditiveHull C ⥤+ A) :=
  FreePreadditive.liftAdditiveFunctor C A ⋙ Mat_.liftAdditiveFunctor (FreePreadditive C) A

@[simp, grind =]
theorem liftAdditiveFunctor_obj (F : C ⥤ A) :
    (liftAdditiveFunctor C A).obj F = liftAdditive F := rfl

/-- Universal property of the additive hull: for any category `C` and any preadditive category `A`
with finite biproducts (in arbitrary universes), precomposition with `AdditiveHull.of C` induces
an equivalence of categories `(AdditiveHull C ⥤+ A) ≌ (C ⥤ A)`. -/
noncomputable def functorEquivalence : (AdditiveHull C ⥤+ A) ≌ (C ⥤ A) :=
  let e :=
    (Mat_.additiveFunctorEquivalence (FreePreadditive C) A).trans
      (FreePreadditive.additiveFunctorEquivalence C A)
  have hfun : e.functor = precomp C A := (precomp_eq_comp C A).symm
  have hinv : e.inverse = liftAdditiveFunctor C A := rfl
  Equivalence.mk (precomp C A) (liftAdditiveFunctor C A)
    (e.unitIso ≪≫
      Functor.isoWhiskerRight (eqToIso hfun) e.inverse ≪≫
      Functor.isoWhiskerLeft (precomp C A) (eqToIso hinv))
    (Functor.isoWhiskerRight (eqToIso hinv.symm) (precomp C A) ≪≫
      Functor.isoWhiskerLeft e.inverse (eqToIso hfun.symm) ≪≫ e.counitIso)

/-- The forward functor of `AdditiveHull.functorEquivalence C A` is `AdditiveHull.precomp C A`. -/
theorem functorEquivalence_functor : (functorEquivalence C A).functor = precomp C A := rfl

@[simp, grind =] theorem functorEquivalence_functor_obj (H : AdditiveHull C ⥤+ A) :
    (functorEquivalence C A).functor.obj H = AdditiveHull.of C ⋙ H.obj := rfl

@[simp, grind =]
theorem functorEquivalence_functor_map {H₁ H₂ : AdditiveHull C ⥤+ A} (η : H₁ ⟶ H₂) :
    (functorEquivalence C A).functor.map η = Functor.whiskerLeft (AdditiveHull.of C) η.hom := rfl

@[simp, grind =] theorem functorEquivalence_inverse_obj (F : C ⥤ A) :
    (functorEquivalence C A).inverse.obj F = liftAdditive F := rfl

/-- Precomposition with `AdditiveHull.of C` is an equivalence `(AdditiveHull C ⥤+ A) ⥤ (C ⥤ A)`. -/
instance instIsEquivalencePrecomp : (precomp C A).IsEquivalence :=
  (functorEquivalence C A).isEquivalence_functor

end UniversalProperty

section LocallySmall

/-- If `C` is `w`-locally small, then its additive hull `AdditiveHull C` is `w`-locally small. -/
instance instLocallySmall (C : Type u₁) [Category.{v₁} C] [LocallySmall.{w} C] :
    LocallySmall.{w} (AdditiveHull C) :=
  (Mat_.locallySmall_iff (FreePreadditive C)).mpr (FreePreadditive.instLocallySmall C)

/-- For any category `C` and any universe `w`, the additive hull `AdditiveHull C` is `w`-locally
small if and only if `C` is `w`-locally small. -/
theorem locallySmall_iff (C : Type u₁) [Category.{v₁} C] :
    LocallySmall.{w} (AdditiveHull C) ↔ LocallySmall.{w} C :=
  ⟨fun _ ↦ locallySmall_of_faithful (AdditiveHull.of C), fun _ ↦ inferInstance⟩

end LocallySmall

end AdditiveHull

end CategoryTheory
