module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Displayed Categories, Total Categories, and Displayed Functors

This module formalizes displayed categories, total categories, full displayed subcategories, and
displayed functors in the sense of Ahrens and Lumsdaine (*Displayed Categories*, LMCS 2019).

A displayed category `D` over a base category `C` specifies a family of fiber types `D.Obj x` over
objects `x : C` and dependent morphism types `D.Hom f xx yy` over base morphisms `f : x ⟶ y`,
equipped with displayed identities and composition satisfying the unit and associativity laws
heterogeneously over the corresponding base laws.

## Main declarations

- `CategoryTheory.DisplayedCategory`: displayed categories over a base category `C`.
- `CategoryTheory.DisplayedCategory.TotalCategory`, `CategoryTheory.DisplayedCategory.TotalHom`,
  `CategoryTheory.DisplayedCategory.instCategoryTotalCategory`,
  `CategoryTheory.DisplayedCategory.totalForget`: total category `∫ D`, its category structure,
  and its forgetful projection functor `∫ D ⥤ C`.
- `CategoryTheory.DisplayedCategory.FullSub`, `CategoryTheory.DisplayedCategory.fullSubOverBase`:
  full displayed subcategories cut out by predicates on displayed objects or base objects.
- `CategoryTheory.DisplayedFunctor`, `CategoryTheory.DisplayedFunctor.id`,
  `CategoryTheory.DisplayedFunctor.comp`, `CategoryTheory.DisplayedFunctor.totalFunctor`:
  displayed functors over a base functor `F : C₁ ⥤ C₂` and their induced total functors.
- `CategoryTheory.DisplayedCategory.displayedPointed`,
  `CategoryTheory.DisplayedCategory.instNontrivialTotalCategoryDisplayedPointed`,
  `CategoryTheory.DisplayedCategory.instNontrivialTotalCategoryFullSubOverBaseNonempty`:
  non-degenerate witnesses over `Type u`.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

/-- A displayed category `D` over a base category `C` assigns to each object `x : C` a type
`D.Obj x` of displayed objects over `x`, and to each base morphism `f : x ⟶ y` and objects
`xx : D.Obj x`, `yy : D.Obj y` a type `D.Hom f xx yy` of displayed morphisms over `f`, together
with displayed identities and composition satisfying unit and associativity laws heterogeneously
over the base category laws. -/
structure DisplayedCategory (C : Type u₁) [Category.{v₁} C] :
    Type (max u₁ v₁ (u₂ + 1) (v₂ + 1)) where
  /-- The type of displayed objects lying over a base object `x : C`. -/
  Obj : C → Type u₂
  /-- The type of displayed morphisms over `f : x ⟶ y` from `xx : Obj x` to `yy : Obj y`. -/
  Hom : ∀ {x y : C}, (x ⟶ y) → Obj x → Obj y → Type v₂
  /-- The displayed identity morphism over `𝟙 x`. -/
  id : ∀ {x : C} (xx : Obj x), Hom (𝟙 x) xx xx
  /-- Composition of displayed morphisms over `f ≫ g`. -/
  comp : ∀ {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {xx : Obj x} {yy : Obj y} {zz : Obj z},
    Hom f xx yy → Hom g yy zz → Hom (f ≫ g) xx zz
  /-- Left identity law for displayed composition over `Category.id_comp`. -/
  id_comp : ∀ {x y : C} {f : x ⟶ y} {xx : Obj x} {yy : Obj y} (ff : Hom f xx yy),
    comp (id xx) ff ≍ ff := by intros; simp
  /-- Right identity law for displayed composition over `Category.comp_id`. -/
  comp_id : ∀ {x y : C} {f : x ⟶ y} {xx : Obj x} {yy : Obj y} (ff : Hom f xx yy),
    comp ff (id yy) ≍ ff := by intros; simp
  /-- Associativity of displayed composition over `Category.assoc`. -/
  assoc : ∀ {w x y z : C} {f : w ⟶ x} {g : x ⟶ y} {h : y ⟶ z}
    {ww : Obj w} {xx : Obj x} {yy : Obj y} {zz : Obj z}
    (ff : Hom f ww xx) (gg : Hom g xx yy) (hh : Hom h yy zz),
    comp (comp ff gg) hh ≍ comp ff (comp gg hh) := by intros; simp

namespace DisplayedCategory

section TotalCategory

variable {C : Type u₁} [Category.{v₁} C] (D : DisplayedCategory C)

/-- An object of the total category `∫ D` of a displayed category `D` over `C`, consisting of a
base object `base : C` and a displayed object `disp : D.Obj base`. -/
@[ext]
structure TotalCategory where
  /-- The underlying object in the base category `C`. -/
  base : C
  /-- The displayed object lying over `base`. -/
  disp : D.Obj base

/-- A morphism in the total category `∫ D` from `X` to `Y`, consisting of a base morphism
`base : X.base ⟶ Y.base` and a displayed morphism `disp : D.Hom base X.disp Y.disp`. -/
@[ext]
structure TotalHom (X Y : D.TotalCategory) where
  /-- The underlying morphism in the base category `C`. -/
  base : X.base ⟶ Y.base
  /-- The displayed morphism lying over `base`. -/
  disp : D.Hom base X.disp Y.disp

/-- Category structure on the total category `D.TotalCategory` of a displayed category `D`. -/
instance instCategoryTotalCategory : Category D.TotalCategory where
  Hom X Y := D.TotalHom X Y
  id X := ⟨𝟙 X.base, D.id X.disp⟩
  comp f g := ⟨f.base ≫ g.base, D.comp f.disp g.disp⟩
  id_comp f := TotalHom.ext (Category.id_comp f.base) (D.id_comp f.disp)
  comp_id f := TotalHom.ext (Category.comp_id f.base) (D.comp_id f.disp)
  assoc f g h := TotalHom.ext (Category.assoc f.base g.base h.base) (D.assoc f.disp g.disp h.disp)

variable {D}

/-- Extensionality for morphisms in `D.TotalCategory`. -/
lemma TotalCategory.hom_ext {X Y : D.TotalCategory} {f g : X ⟶ Y}
    (hb : TotalHom.base f = TotalHom.base g) (hd : TotalHom.disp f ≍ TotalHom.disp g) : f = g :=
  TotalHom.ext hb hd

/-- The base component of the identity morphism in `D.TotalCategory` is `𝟙 X.base`. -/
@[simp]
lemma TotalCategory.id_base (X : D.TotalCategory) : TotalHom.base (𝟙 X) = 𝟙 X.base :=
  rfl

/-- The displayed component of the identity morphism in `D.TotalCategory` is `D.id X.disp`. -/
@[simp]
lemma TotalCategory.id_disp (X : D.TotalCategory) : TotalHom.disp (𝟙 X) = D.id X.disp :=
  rfl

/-- The base component of a composite morphism in `D.TotalCategory` is
`TotalHom.base f ≫ TotalHom.base g`. -/
@[simp]
lemma TotalCategory.comp_base {X Y Z : D.TotalCategory} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TotalHom.base (f ≫ g) = TotalHom.base f ≫ TotalHom.base g :=
  rfl

/-- The displayed component of a composite morphism in `D.TotalCategory` is
`D.comp (TotalHom.disp f) (TotalHom.disp g)`. -/
@[simp]
lemma TotalCategory.comp_disp {X Y Z : D.TotalCategory} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TotalHom.disp (f ≫ g) = D.comp (TotalHom.disp f) (TotalHom.disp g) :=
  rfl

/-- The base component of `eqToHom h` in `D.TotalCategory` is
`eqToHom (congrArg TotalCategory.base h)`. -/
@[simp]
lemma TotalCategory.eqToHom_base {X Y : D.TotalCategory} (h : X = Y) :
    TotalHom.base (eqToHom h) = eqToHom (congrArg TotalCategory.base h) := by
  subst h
  rfl

/-- The displayed component of `eqToHom h` in `D.TotalCategory` is heterogeneously equal to
`D.id X.disp`. -/
lemma TotalCategory.eqToHom_disp {X Y : D.TotalCategory} (h : X = Y) :
    TotalHom.disp (eqToHom h) ≍ D.id X.disp := by
  subst h
  exact HEq.rfl

variable (D)

/-- The canonical forgetful projection functor `D.TotalCategory ⥤ C` from the total category to
the base category. -/
def totalForget : D.TotalCategory ⥤ C where
  obj X := X.base
  map f := TotalHom.base f

/-- `D.totalForget` sends a total object `X` to `X.base`. -/
@[simp]
lemma totalForget_obj (X : D.TotalCategory) : D.totalForget.obj X = X.base :=
  rfl

/-- `D.totalForget` sends a total morphism `f` to `TotalHom.base f`. -/
@[simp]
lemma totalForget_map {X Y : D.TotalCategory} (f : X ⟶ Y) :
    D.totalForget.map f = TotalHom.base f :=
  rfl

end TotalCategory

section FullSubcategory

variable {C : Type u₁} [Category.{v₁} C] (D : DisplayedCategory C)

/-- The full displayed subcategory of `D` determined by a predicate `P` on displayed objects. -/
def FullSub (P : ∀ {x : C}, D.Obj x → Prop) : DisplayedCategory C where
  Obj x := { xx : D.Obj x // P xx }
  Hom f xx yy := D.Hom f xx.1 yy.1
  id xx := D.id xx.1
  comp ff gg := D.comp ff gg
  id_comp ff := D.id_comp ff
  comp_id ff := D.comp_id ff
  assoc ff gg hh := D.assoc ff gg hh

/-- Definitional expansion of displayed morphisms in `D.FullSub P`. -/
lemma FullSub.hom_def (P : ∀ {x : C}, D.Obj x → Prop) {x y : C} (f : x ⟶ y)
    (xx : (D.FullSub P).Obj x) (yy : (D.FullSub P).Obj y) :
    (D.FullSub P).Hom f xx yy = D.Hom f xx.1 yy.1 :=
  rfl

/-- The displayed identity morphism in `D.FullSub P` is `D.id xx.1`. -/
@[simp]
lemma FullSub.id_def (P : ∀ {x : C}, D.Obj x → Prop) {x : C} (xx : (D.FullSub P).Obj x) :
    (D.FullSub P).id xx = D.id xx.1 :=
  rfl

/-- Displayed composition in `D.FullSub P` is `D.comp ff gg`. -/
@[simp]
lemma FullSub.comp_def (P : ∀ {x : C}, D.Obj x → Prop) {x y z : C} {f : x ⟶ y} {g : y ⟶ z}
    {xx : (D.FullSub P).Obj x} {yy : (D.FullSub P).Obj y} {zz : (D.FullSub P).Obj z}
    (ff : (D.FullSub P).Hom f xx yy) (gg : (D.FullSub P).Hom g yy zz) :
    (D.FullSub P).comp ff gg = D.comp ff gg :=
  rfl

variable (C)

/-- The displayed category over `C` whose fiber over `x : C` is `PLift (P x)` and whose displayed
morphisms are trivial (`PUnit`), modeling the full subcategory of `C` on `{x : C // P x}`. -/
def fullSubOverBase (P : C → Prop) : DisplayedCategory C where
  Obj x := PLift (P x)
  Hom _ _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := HEq.rfl
  comp_id _ := HEq.rfl
  assoc _ _ _ := HEq.rfl

/-- Definitional expansion of displayed objects in `fullSubOverBase C P`. -/
lemma fullSubOverBase_obj_def (P : C → Prop) (x : C) :
    (fullSubOverBase C P).Obj x = PLift (P x) :=
  rfl

/-- Definitional expansion of displayed morphisms in `fullSubOverBase C P`. -/
lemma fullSubOverBase_hom_def (P : C → Prop) {x y : C} (f : x ⟶ y)
    (xx : (fullSubOverBase C P).Obj x) (yy : (fullSubOverBase C P).Obj y) :
    (fullSubOverBase C P).Hom f xx yy = PUnit :=
  rfl

/-- The displayed identity morphism in `fullSubOverBase C P` is `PUnit.unit`. -/
@[simp]
lemma fullSubOverBase_id_def (P : C → Prop) {x : C} (xx : (fullSubOverBase C P).Obj x) :
    (fullSubOverBase C P).id xx = PUnit.unit :=
  rfl

/-- Displayed composition in `fullSubOverBase C P` is `PUnit.unit`. -/
@[simp]
lemma fullSubOverBase_comp_def (P : C → Prop) {x y z : C} {f : x ⟶ y} {g : y ⟶ z}
    {xx : (fullSubOverBase C P).Obj x} {yy : (fullSubOverBase C P).Obj y}
    {zz : (fullSubOverBase C P).Obj z}
    (ff : (fullSubOverBase C P).Hom f xx yy) (gg : (fullSubOverBase C P).Hom g yy zz) :
    (fullSubOverBase C P).comp ff gg = PUnit.unit :=
  rfl

end FullSubcategory

end DisplayedCategory

/-- A displayed functor `Φ` from `D₁` (over `C₁`) to `D₂` (over `C₂`) lying over a base functor
`F : C₁ ⥤ C₂` sends displayed objects `xx : D₁.Obj x` to `Φ.obj xx : D₂.Obj (F.obj x)` and
displayed morphisms `ff : D₁.Hom f xx yy` to `Φ.map ff : D₂.Hom (F.map f) (Φ.obj xx) (Φ.obj yy)`,
preserving displayed identities and composition heterogeneously over `F.map_id` and `F.map_comp`.
-/
structure DisplayedFunctor
    {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
    (D₁ : DisplayedCategory C₁) (D₂ : DisplayedCategory C₂)
    (F : C₁ ⥤ C₂) where
  /-- Action of the displayed functor on displayed objects. -/
  obj : ∀ {x : C₁}, D₁.Obj x → D₂.Obj (F.obj x)
  /-- Action of the displayed functor on displayed morphisms. -/
  map : ∀ {x y : C₁} {f : x ⟶ y} {xx : D₁.Obj x} {yy : D₁.Obj y},
    D₁.Hom f xx yy → D₂.Hom (F.map f) (obj xx) (obj yy)
  /-- Preservation of displayed identity morphisms over `F.map_id`. -/
  map_id : ∀ {x : C₁} (xx : D₁.Obj x), map (D₁.id xx) ≍ D₂.id (obj xx) := by intros; simp
  /-- Preservation of displayed composition over `F.map_comp`. -/
  map_comp : ∀ {x y z : C₁} {f : x ⟶ y} {g : y ⟶ z}
    {xx : D₁.Obj x} {yy : D₁.Obj y} {zz : D₁.Obj z}
    (ff : D₁.Hom f xx yy) (gg : D₁.Hom g yy zz),
    map (D₁.comp ff gg) ≍ D₂.comp (map ff) (map gg) := by intros; simp

namespace DisplayedFunctor

section Operations

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃]

/-- The identity displayed functor on a displayed category `D` over `𝟭 C₁`. -/
def id (D : DisplayedCategory C₁) : DisplayedFunctor D D (𝟭 C₁) where
  obj xx := xx
  map ff := ff
  map_id _ := HEq.rfl
  map_comp _ _ := HEq.rfl

/-- Displayed functors preserve heterogeneous equalities of displayed morphisms lying over
propositionally equal base morphisms. -/
lemma map_heq_of_heq {D₁ : DisplayedCategory C₁} {D₂ : DisplayedCategory C₂}
    {F : C₁ ⥤ C₂} (Ψ : DisplayedFunctor D₁ D₂ F)
    {x y : C₁} {f g : x ⟶ y} (hfg : f = g)
    {xx : D₁.Obj x} {yy : D₁.Obj y}
    {ff : D₁.Hom f xx yy} {gg : D₁.Hom g xx yy} (h : ff ≍ gg) :
    Ψ.map ff ≍ Ψ.map gg := by
  subst hfg
  rw [heq_eq_eq] at h
  subst h
  exact HEq.rfl

/-- Composition of displayed functors over the composition `F ⋙ G` of base functors. -/
def comp {D₁ : DisplayedCategory C₁} {D₂ : DisplayedCategory C₂} {D₃ : DisplayedCategory C₃}
    {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₃}
    (Φ : DisplayedFunctor D₁ D₂ F) (Ψ : DisplayedFunctor D₂ D₃ G) :
    DisplayedFunctor D₁ D₃ (F ⋙ G) where
  obj xx := Ψ.obj (Φ.obj xx)
  map ff := Ψ.map (Φ.map ff)
  map_id xx := (map_heq_of_heq Ψ (F.map_id _) (Φ.map_id xx)).trans (Ψ.map_id (Φ.obj xx))
  map_comp ff gg :=
    (map_heq_of_heq Ψ (F.map_comp _ _) (Φ.map_comp ff gg)).trans
      (Ψ.map_comp (Φ.map ff) (Φ.map gg))

/-- The functor `D₁.TotalCategory ⥤ D₂.TotalCategory` between total categories induced by a
displayed functor `Φ : DisplayedFunctor D₁ D₂ F`. -/
def totalFunctor {D₁ : DisplayedCategory C₁} {D₂ : DisplayedCategory C₂} {F : C₁ ⥤ C₂}
    (Φ : DisplayedFunctor D₁ D₂ F) : D₁.TotalCategory ⥤ D₂.TotalCategory where
  obj X := ⟨F.obj X.base, Φ.obj X.disp⟩
  map ff := ⟨F.map (DisplayedCategory.TotalHom.base ff),
    Φ.map (DisplayedCategory.TotalHom.disp ff)⟩
  map_id X := DisplayedCategory.TotalHom.ext (F.map_id X.base) (Φ.map_id X.disp)
  map_comp ff gg :=
    DisplayedCategory.TotalHom.ext
      (F.map_comp (DisplayedCategory.TotalHom.base ff) (DisplayedCategory.TotalHom.base gg))
      (Φ.map_comp (DisplayedCategory.TotalHom.disp ff) (DisplayedCategory.TotalHom.disp gg))

/-- The base component of `Φ.totalFunctor.obj X` is `F.obj X.base`. -/
@[simp]
lemma totalFunctor_obj_base {D₁ : DisplayedCategory C₁} {D₂ : DisplayedCategory C₂} {F : C₁ ⥤ C₂}
    (Φ : DisplayedFunctor D₁ D₂ F) (X : D₁.TotalCategory) :
    (Φ.totalFunctor.obj X).base = F.obj X.base :=
  rfl

/-- The displayed component of `Φ.totalFunctor.obj X` is `Φ.obj X.disp`. -/
@[simp]
lemma totalFunctor_obj_disp {D₁ : DisplayedCategory C₁} {D₂ : DisplayedCategory C₂} {F : C₁ ⥤ C₂}
    (Φ : DisplayedFunctor D₁ D₂ F) (X : D₁.TotalCategory) :
    (Φ.totalFunctor.obj X).disp = Φ.obj X.disp :=
  rfl

/-- The base component of `Φ.totalFunctor.map ff` is `F.map (TotalHom.base ff)`. -/
@[simp]
lemma totalFunctor_map_base {D₁ : DisplayedCategory C₁} {D₂ : DisplayedCategory C₂} {F : C₁ ⥤ C₂}
    (Φ : DisplayedFunctor D₁ D₂ F) {X Y : D₁.TotalCategory} (ff : X ⟶ Y) :
    DisplayedCategory.TotalHom.base (Φ.totalFunctor.map ff) =
      F.map (DisplayedCategory.TotalHom.base ff) :=
  rfl

/-- The displayed component of `Φ.totalFunctor.map ff` is `Φ.map (TotalHom.disp ff)`. -/
@[simp]
lemma totalFunctor_map_disp {D₁ : DisplayedCategory C₁} {D₂ : DisplayedCategory C₂} {F : C₁ ⥤ C₂}
    (Φ : DisplayedFunctor D₁ D₂ F) {X Y : D₁.TotalCategory} (ff : X ⟶ Y) :
    DisplayedCategory.TotalHom.disp (Φ.totalFunctor.map ff) =
      Φ.map (DisplayedCategory.TotalHom.disp ff) :=
  rfl

/-- The total functor `Φ.totalFunctor` commutes strictly with the forgetful projections to the
base categories. -/
theorem totalFunctor_comp_totalForget {D₁ : DisplayedCategory C₁} {D₂ : DisplayedCategory C₂}
    {F : C₁ ⥤ C₂} (Φ : DisplayedFunctor D₁ D₂ F) :
    Φ.totalFunctor ⋙ D₂.totalForget = D₁.totalForget ⋙ F :=
  rfl

end Operations

end DisplayedFunctor

namespace DisplayedCategory

/-- The canonical inclusion displayed functor `D.FullSub P → D` over `𝟭 C`. -/
def FullSub.inclusion {C : Type u₁} [Category.{v₁} C] (D : DisplayedCategory C)
    (P : ∀ {x : C}, D.Obj x → Prop) :
    DisplayedFunctor (D.FullSub P) D (𝟭 C) where
  obj xx := xx.1
  map ff := ff
  map_id _ := HEq.rfl
  map_comp _ _ := HEq.rfl

section Examples

/-- The displayed category of pointed types over `Type u`, whose fiber over a type `X : Type u`
is `X` itself (choices of basepoint) and whose displayed morphisms over `f : X ⟶ Y` from `x : X`
to `y : Y` are proofs `PLift (f x = y)` that `f` preserves the chosen basepoint. -/
def displayedPointed : DisplayedCategory.{u₁, 0, u₁ + 1, u₁} (Type u₁) where
  Obj X := X
  Hom f x y := PLift (f x = y)
  id _ := ⟨rfl⟩
  comp hf hg := ⟨by
    calc
      _ = _ := congrArg _ hf.down
      _ = _ := hg.down⟩
  id_comp _ := HEq.rfl
  comp_id _ := HEq.rfl
  assoc _ _ _ := HEq.rfl

/-- The total category of pointed types `displayedPointed.{u}.TotalCategory` is nontrivial: over
`ULift.{u} Bool`, the two distinct basepoints `ULift.up true` and `ULift.up false` yield distinct
objects. -/
instance instNontrivialTotalCategoryDisplayedPointed :
    Nontrivial displayedPointed.{u₁}.TotalCategory where
  exists_pair_ne := by
    refine ⟨⟨ULift.{u₁} Bool, ULift.up true⟩, ⟨ULift.{u₁} Bool, ULift.up false⟩, ?_⟩
    intro h
    have hd : (ULift.up true : ULift.{u₁} Bool) ≍ (ULift.up false : ULift.{u₁} Bool) :=
      (TotalCategory.ext_iff.mp h).2
    rw [heq_eq_eq] at hd
    exact Bool.noConfusion (ULift.up.inj hd)

/-- The total category of nonempty types `fullSubOverBase (Type u) Nonempty` is nontrivial,
witnessed by `ULift.{u} Unit` and `ULift.{u} Bool`. -/
instance instNontrivialTotalCategoryFullSubOverBaseNonempty :
    Nontrivial (@fullSubOverBase (Type u₁) CategoryTheory.types Nonempty).TotalCategory where
  exists_pair_ne := by
    refine ⟨⟨ULift.{u₁} Unit, ⟨⟨ULift.up ()⟩⟩⟩, ⟨ULift.{u₁} Bool, ⟨⟨ULift.up true⟩⟩⟩, ?_⟩
    intro h
    have hb : ULift.{u₁} Unit = ULift.{u₁} Bool := congrArg TotalCategory.base h
    have hsub : Subsingleton (ULift.{u₁} Bool) := by
      rw [← hb]
      infer_instance
    exact Bool.noConfusion (ULift.up.inj (hsub.elim (ULift.up true) (ULift.up false)))

end Examples

end DisplayedCategory

end CategoryTheory
