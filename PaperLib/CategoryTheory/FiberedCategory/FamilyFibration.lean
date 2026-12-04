module

public import PaperLib.CategoryTheory.FiberedCategory.CartesianArrow
public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.PUnit
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Yoneda

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# The Family Fibration and Products via Reindexing Adjoints

This module constructs the category of indexed families `CategoryTheory.Fam C`
($\mathbf{Fam}(\mathscr{C})$) over a category `C` together with its base projection
`CategoryTheory.Fam.famProj : Fam.{w} C ⥤ Type w`, identifies its fiber categories both with
functor categories `I → C` (`CategoryTheory.Fam.famFiberEquiv`) and with strict functor pullbacks
along `Functor.fromPUnit` (`CategoryTheory.Fam.fiberEquivPullbackCat`), develops fiber reindexing
(`CategoryTheory.Fam.famReindex`, `CategoryTheory.Fam.famFiberReindex`), characterizes strongly
cartesian
and cartesian morphisms in `Fam C` as families whose fiber components are isomorphisms
(`CategoryTheory.Fam.isStronglyCartesian_iff`, `CategoryTheory.Fam.isCartesian_iff`) to establish
`CategoryTheory.Fam.instIsFiberedFamProj`, characterizes the existence of `w`-indexed products in
`C` via right adjoints to `Fam.famReindex C Prod.fst` satisfying the Beck–Chevalley condition
(`CategoryTheory.Fam.hasProducts_iff_isLeftAdjoint_and_beckChevalley`,
`CategoryTheory.Fam.hasProducts_iff_exists_rightAdjoint_and_beckChevalley`), proves the converse to
the codomain fibration theorem for `Arrow.rightFunc`
(`CategoryTheory.Arrow.isPreFibered_rightFunc_iff_hasPullbacks`,
`CategoryTheory.Arrow.isFibered_rightFunc_iff_hasPullbacks`), and provides `[Nontrivial]` positive
and negative witnesses.

## Main declarations

- `CategoryTheory.Fam`, `CategoryTheory.Fam.FamHom`, `CategoryTheory.Fam.instCategoryFam`,
  `CategoryTheory.Fam.famProj`: the category of `Type w`-indexed families of objects of `C` and its
  base projection to `Type w`.
- `CategoryTheory.Fam.famFiberEquiv`, `CategoryTheory.Fam.fiberEquivPullbackCat`,
  `CategoryTheory.Fam.famReindex`, `CategoryTheory.Fam.famFiberReindex`: fiber equivalences with
  `I → C` and `Functor.PullbackCat (Fam.famProj C) (Functor.fromPUnit I)`, and reindexing functors.
- `CategoryTheory.Fam.isStronglyCartesian_iff`, `CategoryTheory.Fam.instIsFiberedFamProj`,
  `CategoryTheory.Fam.isCartesian_iff`: characterization of (strongly) cartesian morphisms in
  `Fam C` by pointwise invertibility of fiber components, and Grothendieck fibration structure on
  `Fam.famProj C`.
- `CategoryTheory.Fam.famBeckChevalleyMate`,
  `CategoryTheory.Fam.hasProducts_iff_isLeftAdjoint_and_beckChevalley`,
  `CategoryTheory.Fam.hasProducts_iff_exists_rightAdjoint_and_beckChevalley`: canonical
  Beck–Chevalley mate and equivalence between `Limits.HasProducts.{w} C` and right adjoints to
  projection reindexing satisfying Beck–Chevalley.
- `CategoryTheory.Arrow.isPreFibered_rightFunc_iff_hasPullbacks`,
  `CategoryTheory.Arrow.isFibered_rightFunc_iff_hasPullbacks`,
  `CategoryTheory.IsPullback.yoneda_iff`, `CategoryTheory.IsPullback.iff_forall_coyoneda`,
  `CategoryTheory.IsPullback.presheaf_iff_app`: equivalence between
  `(Arrow.rightFunc : Arrow C ⥤ C)` being (pre)fibered and `C` having all pullbacks, together
  with Yoneda and pointwise presheaf pullback characterizations.
-/

@[expose] public section

namespace CategoryTheory

universe w v u

section FamCategory

/-- An object of the category of `Type w`-indexed families $\mathbf{Fam}(\mathscr{C})$ over `C`:
a pair `(index, fiber)` consisting of an indexing type `I : Type w` and a family `I → C`. -/
@[ext]
structure Fam (C : Type u) [Category.{v} C] : Type (max u (w + 1)) where
  /-- The indexing type of the family. -/
  index : Type w
  /-- The indexed family of objects of `C`. -/
  fiber : index → C

namespace Fam

variable {C : Type u} [Category.{v} C]

/-- A morphism in `Fam.{w} C` from `X` to `Y` consists of a base reindexing function
`base : X.index → Y.index` together with fiber morphisms `X.fiber i ⟶ Y.fiber (base i)`. -/
@[ext]
structure FamHom (X Y : Fam.{w} C) : Type (max w v) where
  /-- The reindexing map between indexing types. -/
  base : X.index → Y.index
  /-- The family of morphisms in `C` over `base`. -/
  fiber : ∀ i : X.index, X.fiber i ⟶ Y.fiber (base i)

/-- Category structure on `Fam.{w} C`. -/
instance instCategoryFam : Category.{max w v} (Fam.{w} C) where
  Hom := FamHom
  id X := { base := _root_.id, fiber := fun i ↦ 𝟙 (X.fiber i) }
  comp f g :=
    { base := g.base ∘ f.base
      fiber := fun i ↦ f.fiber i ≫ g.fiber (f.base i) }

/-- Definitional expansion of the identity morphism in `Fam.{w} C`. -/
lemma id_def (X : Fam.{w} C) :
    (𝟙 X : X ⟶ X) = ⟨_root_.id, fun i ↦ 𝟙 (X.fiber i)⟩ := rfl

/-- Definitional expansion of morphism composition in `Fam.{w} C`. -/
lemma comp_def {X Y Z : Fam.{w} C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = ⟨g.base ∘ f.base, fun i ↦ f.fiber i ≫ g.fiber (f.base i)⟩ := rfl

/-- Base map of the identity morphism in `Fam.{w} C`. -/
@[simp, grind =]
lemma id_base (X : Fam.{w} C) : (𝟙 X : X ⟶ X).base = _root_.id := rfl

/-- Fiber family of the identity morphism in `Fam.{w} C`. -/
@[simp, grind =]
lemma id_fiber (X : Fam.{w} C) : (𝟙 X : X ⟶ X).fiber = fun i ↦ 𝟙 (X.fiber i) := rfl

/-- Base map of a composite morphism in `Fam.{w} C`. -/
@[simp, grind =]
lemma comp_base {X Y Z : Fam.{w} C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).base = g.base ∘ f.base := rfl

/-- Fiber family of a composite morphism in `Fam.{w} C`. -/
@[simp, grind =]
lemma comp_fiber {X Y Z : Fam.{w} C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fiber = fun i ↦ f.fiber i ≫ g.fiber (f.base i) := rfl

/-- Extensionality for morphisms in `Fam.{w} C` via their base maps and fiber morphisms. -/
@[ext (iff := false)]
lemma hom_ext {X Y : Fam.{w} C} {f g : X ⟶ Y} (hb : f.base = g.base)
    (hf : ∀ i : X.index,
      f.fiber i = g.fiber i ≫ eqToHom (congrArg Y.fiber (congrFun hb i).symm)) :
    f = g := by
  cases f; cases g
  dsimp at hb
  subst hb
  congr
  funext i
  simpa using hf i

/-- Construct an isomorphism in `Fam.{w} C` from an equivalence of indexing types and a family
of fiber isomorphisms. -/
@[simps]
def famIsoMk {X Y : Fam.{w} C} (e : X.index ≃ Y.index)
    (φ : ∀ i : X.index, X.fiber i ≅ Y.fiber (e i)) : X ≅ Y where
  hom := ⟨e, fun i ↦ (φ i).hom⟩
  inv := ⟨e.symm, fun j ↦
    eqToHom (congrArg Y.fiber (e.apply_symm_apply j).symm) ≫ (φ (e.symm j)).inv⟩
  hom_inv_id := by
    refine hom_ext (funext e.symm_apply_apply) fun i ↦ ?_
    simp only [comp_fiber, id_fiber, Category.id_comp]
    have haux : ∀ {j : X.index} (h : j = i) (h' : e j = e i),
        (φ i).hom ≫ eqToHom (congrArg Y.fiber h'.symm) ≫ (φ j).inv =
          eqToHom (congrArg X.fiber h.symm) := by
      intro j h h'
      subst h
      simp
    exact haux (e.symm_apply_apply i) (e.apply_symm_apply (e i))
  inv_hom_id := by
    refine hom_ext (funext e.apply_symm_apply) fun j ↦ ?_
    simp

variable (C) in
/-- Base projection functor `Fam.{w} C ⥤ Type w` sending a family `(I, X)` to its indexing
type `I`. -/
abbrev famProj : Fam.{w} C ⥤ Type w where
  obj X := X.index
  map f := TypeCat.ofHom f.base

variable (C) in
/-- Definitional expansion of `Fam.famProj`. -/
lemma famProj_def : (famProj.{w} C : Fam.{w} C ⥤ Type w) =
    { obj := fun X ↦ X.index, map := fun f ↦ TypeCat.ofHom f.base } := rfl

variable (C) in
/-- Object action of `Fam.famProj`. -/
lemma famProj_obj (X : Fam.{w} C) : (famProj.{w} C).obj X = X.index := rfl

variable (C) in
/-- Morphism action of `Fam.famProj`. -/
lemma famProj_map {X Y : Fam.{w} C} (f : X ⟶ Y) :
    (famProj.{w} C).map f = TypeCat.ofHom f.base := rfl

/-- Every morphism `φ : X ⟶ Y` in `Fam.{w} C` lifts `TypeCat.ofHom φ.base` along
`Fam.famProj.{w} C`. -/
instance instIsHomLiftFamProjMap {X Y : Fam.{w} C} (φ : X ⟶ Y) :
    (famProj.{w} C).IsHomLift (TypeCat.ofHom φ.base) φ :=
  IsHomLift.map (famProj.{w} C) φ

end Fam

end FamCategory

section FiberAndReindexing

namespace Fam

variable {C : Type u} [Category.{v} C]

private lemma type_eqToHom_apply {X Y : Type w} (h : X = Y) (x : X) :
    (eqToHom h : X ⟶ Y) x = cast h x := by
  subst h
  rfl

/-- Pointwise base equality for a morphism in a fiber `(Fam.famProj.{w} C).Fiber I`. -/
lemma fiber_homLift_base_apply {I : Type w} {a b : (famProj.{w} C).Fiber I} (φ : a ⟶ b) (i : I) :
    φ.1.base (cast a.2.symm i) = cast b.2.symm i := by
  revert φ
  rcases a with ⟨⟨Ia, Xa⟩, ha⟩
  rcases b with ⟨⟨Ib, Xb⟩, hb⟩
  dsimp at ha hb
  subst Ia Ib
  intro φ
  have : (famProj.{w} C).IsHomLift (𝟙 I) φ.1 := φ.2
  have hfac := IsHomLift.fac' (famProj.{w} C) (𝟙 I) φ.1
  simpa using congrArg (fun g : I ⟶ I ↦ g i) hfac

/-- Lift compatibility over `𝟙 I` for a morphism between objects in `(Fam.famProj.{w} C).Fiber I`
whose base map agrees with the canonical casts. -/
lemma isHomLift_id_of_base_eq {I : Type w} {a b : (famProj.{w} C).Fiber I}
    (φ : a.1 ⟶ b.1) (h : ∀ x : a.1.index, φ.base x = cast b.2.symm (cast a.2 x)) :
    (famProj.{w} C).IsHomLift (𝟙 I) φ := by
  revert φ h
  rcases a with ⟨⟨Ia, Xa⟩, ha⟩
  rcases b with ⟨⟨Ib, Xb⟩, hb⟩
  dsimp at ha hb
  subst Ia Ib
  intro φ h
  exact IsHomLift.of_fac' (famProj.{w} C) (𝟙 I) φ rfl rfl (by
    ext x
    simpa using h x)

variable (C) in
/-- Forward functor `(Fam.famProj.{w} C).Fiber I ⥤ (I → C)` of the fiber equivalence. -/
@[simps]
def fiberEquivFunctor (I : Type w) : (famProj.{w} C).Fiber I ⥤ (I → C) where
  obj a i := a.1.fiber (cast a.2.symm i)
  map {a b} φ i :=
    φ.1.fiber (cast a.2.symm i) ≫ eqToHom (congrArg b.1.fiber (fiber_homLift_base_apply φ i))
  map_id a := by
    ext i
    dsimp
    change FamHom.fiber (𝟙 a.1) (cast a.2.symm i) ≫
        eqToHom (congrArg a.1.fiber (fiber_homLift_base_apply (𝟙 a) i)) =
      𝟙 (a.1.fiber (cast a.2.symm i))
    rw [id_fiber]
    simp
  map_comp {a b c} φ ψ := by
    ext i
    dsimp
    change FamHom.fiber (φ.1 ≫ ψ.1) (cast a.2.symm i) ≫ eqToHom _ = _
    simp only [comp_fiber, Category.assoc]
    have hcomp : ∀ {y : b.1.index} (hy : y = cast b.2.symm i)
        (hyb : ψ.1.base y = cast c.2.symm i) (hib : ψ.1.base (cast b.2.symm i) = cast c.2.symm i),
        ψ.1.fiber y ≫ eqToHom (congrArg c.1.fiber hyb) =
          eqToHom (congrArg b.1.fiber hy) ≫ ψ.1.fiber (cast b.2.symm i) ≫
            eqToHom (congrArg c.1.fiber hib) := by
      intro y hy hyb hib
      subst hy
      simp
    rw [hcomp (fiber_homLift_base_apply φ i)
      (by rw [fiber_homLift_base_apply φ i, fiber_homLift_base_apply ψ i])
      (fiber_homLift_base_apply ψ i)]

variable (C) in
/-- Inverse functor `(I → C) ⥤ (Fam.famProj.{w} C).Fiber I` of the fiber equivalence. -/
@[simps]
def fiberEquivInverse (I : Type w) : (I → C) ⥤ (famProj.{w} C).Fiber I where
  obj X := ⟨⟨I, X⟩, rfl⟩
  map f := ⟨⟨_root_.id, f⟩, isHomLift_id_of_base_eq _ (fun _ ↦ rfl)⟩
  map_id X := by
    refine Functor.Fiber.hom_ext (hom_ext rfl fun i ↦ ?_)
    dsimp
    simp
    rfl
  map_comp {X Y Z} f g := by
    refine Functor.Fiber.hom_ext (hom_ext rfl fun i ↦ ?_)
    dsimp
    simp
    rfl

private lemma cast_symm_cast {α β : Type w} (h : α = β) (x : α) :
    cast h.symm (cast h x) = x := by
  subst h
  rfl

private lemma cast_cast_symm {α β : Type w} (h : α = β) (y : β) :
    cast h (cast h.symm y) = y := by
  subst h
  rfl

/-- Unit component of `Fam.famFiberEquiv` at `a : (Fam.famProj.{w} C).Fiber I`. -/
def fiberEquivUnitHomApp {I : Type w} (a : (famProj.{w} C).Fiber I) :
    a ⟶ (fiberEquivInverse C I).obj ((fiberEquivFunctor C I).obj a) :=
  ⟨⟨fun x ↦ cast a.2 x,
    fun x ↦ eqToHom (congrArg a.1.fiber (by
      have h : ∀ {α β : Type w} (e : α = β) (z : α), cast e.symm (cast e z) = z := by
        intro _ _ e _
        subst e
        rfl
      exact (h a.2 x).symm))⟩,
   isHomLift_id_of_base_eq _ (fun _ ↦ rfl)⟩

/-- Inverse unit component of `Fam.famFiberEquiv` at `a : (Fam.famProj.{w} C).Fiber I`. -/
def fiberEquivUnitInvApp {I : Type w} (a : (famProj.{w} C).Fiber I) :
    (fiberEquivInverse C I).obj ((fiberEquivFunctor C I).obj a) ⟶ a :=
  ⟨⟨fun i ↦ cast a.2.symm i,
    fun i ↦ 𝟙 (a.1.fiber (cast a.2.symm i))⟩,
   isHomLift_id_of_base_eq _ (fun _ ↦ rfl)⟩

variable (C) in
/-- Equivalence between the fiber category `(Fam.famProj.{w} C).Fiber I` over `I : Type w` and the
functor category `I → C` (with Mathlib's `CategoryTheory.pi`). -/
def famFiberEquiv (I : Type w) : (famProj.{w} C).Fiber I ≌ (I → C) where
  functor := fiberEquivFunctor C I
  inverse := fiberEquivInverse C I
  unitIso :=
    { hom :=
        { app := fun a ↦ fiberEquivUnitHomApp a
          naturality := fun {a b} φ ↦ by
            refine Functor.Fiber.hom_ext (hom_ext (funext fun x ↦ ?_) fun x ↦ ?_)
            · change cast b.2 (φ.1.base x) = cast a.2 x
              have h := fiber_homLift_base_apply φ (cast a.2 x)
              rw [cast_symm_cast a.2 x] at h
              rw [h, cast_cast_symm b.2 (cast a.2 x)]
            · change (φ.1 ≫ (fiberEquivUnitHomApp b).1).fiber x =
                  ((fiberEquivUnitHomApp a).1 ≫
                    ((fiberEquivInverse C I).map ((fiberEquivFunctor C I).map φ)).1).fiber x ≫
                  eqToHom _
              dsimp [fiberEquivUnitHomApp, fiberEquivFunctor, fiberEquivInverse]
              have hgen : ∀ {y : a.1.index} (hy : y = x)
                  (h1 : b.1.fiber (φ.1.base x) = b.1.fiber (cast b.2.symm (cast b.2 (φ.1.base x))))
                  (h2 : a.1.fiber x = a.1.fiber y)
                  (h3 : b.1.fiber (φ.1.base y) = b.1.fiber (cast b.2.symm (cast a.2 x)))
                  (h4 : b.1.fiber (cast b.2.symm (cast a.2 x)) =
                    b.1.fiber (cast b.2.symm (cast b.2 (φ.1.base x)))),
                  φ.1.fiber x ≫ eqToHom h1 =
                    (eqToHom h2 ≫ (φ.1.fiber y ≫ eqToHom h3)) ≫ eqToHom h4 := by
                intro y hy h1 h2 h3 h4
                subst hy
                simp
              exact hgen (cast_symm_cast a.2 x) _ _ _ _ }
      inv :=
        { app := fun a ↦ fiberEquivUnitInvApp a
          naturality := fun {a b} φ ↦ by
            refine Functor.Fiber.hom_ext (hom_ext (funext fun i ↦ ?_) fun i ↦ ?_)
            · dsimp [fiberEquivUnitInvApp, fiberEquivFunctor, fiberEquivInverse]
              exact (fiber_homLift_base_apply φ i).symm
            · dsimp [fiberEquivUnitInvApp, fiberEquivFunctor, fiberEquivInverse]
              have hgen : ∀ {u v w : C} (f : u ⟶ v) (h1 : v = w) (h2 : v = w),
                  (f ≫ eqToHom h1) ≫ 𝟙 w = (𝟙 u ≫ f) ≫ eqToHom h2 := by
                intro _ _ _ f h1 _
                subst h1
                simp
              exact hgen (φ.1.fiber (cast a.2.symm i)) _ _ }
      hom_inv_id := by
        apply NatTrans.ext
        funext a
        refine Functor.Fiber.hom_ext (hom_ext (funext fun x ↦ ?_) fun x ↦ ?_)
        · change cast a.2.symm (cast a.2 x) = x
          exact cast_symm_cast a.2 x
        · dsimp [fiberEquivUnitHomApp, fiberEquivUnitInvApp, fiberEquivFunctor, fiberEquivInverse]
          have hgen : ∀ {u v : C} (h1 h2 : u = v),
              eqToHom h1 ≫ 𝟙 v = 𝟙 u ≫ eqToHom h2 := by
            intro _ _ h1 _
            subst h1
            simp
          exact hgen (congrArg a.1.fiber (cast_symm_cast a.2 x).symm)
            (congrArg a.1.fiber (cast_symm_cast a.2 x).symm)
      inv_hom_id := by
        apply NatTrans.ext
        funext a
        refine Functor.Fiber.hom_ext (hom_ext (funext fun i ↦ ?_) fun i ↦ ?_)
        · change cast a.2 (cast a.2.symm i) = i
          exact cast_cast_symm a.2 i
        · dsimp [fiberEquivUnitHomApp, fiberEquivUnitInvApp, fiberEquivFunctor, fiberEquivInverse]
          have hgen : ∀ {u v : C} (h1 h2 : u = v),
              𝟙 u ≫ eqToHom h1 = 𝟙 u ≫ eqToHom h2 := by
            intro _ _ h1 _
            subst h1
            rfl
          exact hgen (congrArg a.1.fiber (cast_symm_cast a.2 (cast a.2.symm i)).symm)
            (congrArg (fun j ↦ a.1.fiber (cast a.2.symm j)) (cast_cast_symm a.2 i).symm) }
  counitIso :=
    { hom :=
        { app := fun X ↦ 𝟙 X
          naturality := fun _ _ _ ↦ by
            dsimp [fiberEquivFunctor, fiberEquivInverse]
            simp }
      inv :=
        { app := fun X ↦ 𝟙 X
          naturality := fun _ _ _ ↦ by
            dsimp [fiberEquivFunctor, fiberEquivInverse]
            simp }
      hom_inv_id := by
        apply NatTrans.ext
        funext X
        dsimp [fiberEquivFunctor, fiberEquivInverse]
        simp
      inv_hom_id := by
        apply NatTrans.ext
        funext X
        dsimp [fiberEquivFunctor, fiberEquivInverse]
        simp }
  functor_unitIso_comp a := by
    ext i
    dsimp [fiberEquivUnitHomApp, fiberEquivFunctor, fiberEquivInverse]
    have hgen : ∀ {u v : C} (h1 : u = v) (h2 : v = u),
        (eqToHom h1 ≫ eqToHom h2) ≫ 𝟙 u = 𝟙 u := by
      intro _ _ h1 _
      subst h1
      simp
    exact hgen _ _

variable (C) in
/-- Forward functor component of `Fam.famFiberEquiv`. -/
@[simp]
lemma famFiberEquiv_functor (I : Type w) :
    (famFiberEquiv.{w} C I).functor = fiberEquivFunctor.{w} C I := rfl

variable (C) in
/-- Inverse functor component of `Fam.famFiberEquiv`. -/
@[simp]
lemma famFiberEquiv_inverse (I : Type w) :
    (famFiberEquiv.{w} C I).inverse = fiberEquivInverse.{w} C I := rfl

variable (C) in
/-- Definitional expansion of `Fam.famFiberEquiv`. -/
lemma famFiberEquiv_def (I : Type w) :
    (famFiberEquiv.{w} C I).functor = fiberEquivFunctor.{w} C I := rfl

/-- Morphisms in `PullbackCat (Fam.famProj.{w} C) (Functor.fromPUnit.{w, w} I)` lift `𝟙 I` along
`Fam.famProj.{w} C`. -/
lemma pullbackCat_fromPUnit_homLift {I : Type w}
    {a b : Functor.PullbackCat (famProj.{w} C) (Functor.fromPUnit.{w, w} I)} (φ : a ⟶ b) :
    (famProj.{w} C).IsHomLift (𝟙 I) φ.fst := by
  have h : φ.snd = eqToHom (Subsingleton.elim a.snd b.snd) := Subsingleton.elim _ _
  have hlift := φ.lift
  rw [h] at hlift
  have hmap : (Functor.fromPUnit.{w, w} I).map (eqToHom (Subsingleton.elim a.snd b.snd)) = 𝟙 I := by
    simp
  rw [hmap] at hlift
  exact hlift

variable (C) in
/-- Forward functor from `(Fam.famProj.{w} C).Fiber I` to
`Functor.PullbackCat (Fam.famProj.{w} C) (Functor.fromPUnit.{w, w} I)`. -/
@[simps]
def fiberEquivPullbackCatFunctor (I : Type w) :
    (famProj.{w} C).Fiber I ⥤ Functor.PullbackCat (famProj.{w} C) (Functor.fromPUnit.{w, w} I) where
  obj a := ⟨a.1, ⟨PUnit.unit⟩, a.2⟩
  map φ := ⟨φ.1, 𝟙 _, by simpa using φ.2⟩
  map_id _ := Functor.PullbackCat.hom_ext rfl rfl
  map_comp _ _ := Functor.PullbackCat.hom_ext rfl rfl

variable (C) in
/-- Inverse functor from `Functor.PullbackCat (Fam.famProj.{w} C) (Functor.fromPUnit.{w, w} I)` to
`(Fam.famProj.{w} C).Fiber I`. -/
@[simps]
def fiberEquivPullbackCatInverse (I : Type w) :
    Functor.PullbackCat (famProj.{w} C) (Functor.fromPUnit.{w, w} I) ⥤ (famProj.{w} C).Fiber I where
  obj a := ⟨a.fst, a.eq⟩
  map φ := ⟨φ.fst, pullbackCat_fromPUnit_homLift φ⟩
  map_id _ := Functor.Fiber.hom_ext rfl
  map_comp _ _ := Functor.Fiber.hom_ext rfl

variable (C) in
/-- Equivalence between the fiber category `(Fam.famProj.{w} C).Fiber I` and the strict categorical
pullback `Functor.PullbackCat (Fam.famProj.{w} C) (Functor.fromPUnit.{w, w} I)`. -/
def fiberEquivPullbackCat (I : Type w) :
    (famProj.{w} C).Fiber I ≌ Functor.PullbackCat (famProj.{w} C) (Functor.fromPUnit.{w, w} I) where
  functor := fiberEquivPullbackCatFunctor C I
  inverse := fiberEquivPullbackCatInverse C I
  unitIso :=
    { hom :=
        { app := fun a ↦ ⟨𝟙 a.1, IsHomLift.id a.2⟩
          naturality := fun _ _ φ ↦ by
            apply Functor.Fiber.hom_ext
            change φ.1 ≫ 𝟙 _ = 𝟙 _ ≫ φ.1
            simp }
      inv :=
        { app := fun a ↦ ⟨𝟙 a.1, IsHomLift.id a.2⟩
          naturality := fun _ _ φ ↦ by
            apply Functor.Fiber.hom_ext
            change φ.1 ≫ 𝟙 _ = 𝟙 _ ≫ φ.1
            simp }
      hom_inv_id := by
        apply NatTrans.ext
        funext a
        apply Functor.Fiber.hom_ext
        change 𝟙 a.1 ≫ 𝟙 a.1 = 𝟙 a.1
        simp
      inv_hom_id := by
        apply NatTrans.ext
        funext a
        apply Functor.Fiber.hom_ext
        change 𝟙 a.1 ≫ 𝟙 a.1 = 𝟙 a.1
        simp }
  counitIso :=
    { hom :=
        { app := fun a ↦ ⟨𝟙 a.fst, eqToHom (Subsingleton.elim ⟨PUnit.unit⟩ a.snd), by
            change (famProj.{w} C).IsHomLift
              ((Functor.fromPUnit.{w, w} I).map (eqToHom (Subsingleton.elim _ a.snd))) (𝟙 a.fst)
            simp only [Functor.const_obj_map]
            exact IsHomLift.id a.eq⟩
          naturality := fun _ _ _ ↦ by
            apply Functor.PullbackCat.hom_ext
            · dsimp [fiberEquivPullbackCatFunctor, fiberEquivPullbackCatInverse]
              simp
            · exact Subsingleton.elim _ _ }
      inv :=
        { app := fun a ↦ ⟨𝟙 a.fst, eqToHom (Subsingleton.elim a.snd ⟨PUnit.unit⟩), by
            change (famProj.{w} C).IsHomLift
              ((Functor.fromPUnit.{w, w} I).map (eqToHom (Subsingleton.elim a.snd _))) (𝟙 a.fst)
            simp only [Functor.const_obj_map]
            exact IsHomLift.id a.eq⟩
          naturality := fun _ _ _ ↦ by
            apply Functor.PullbackCat.hom_ext
            · dsimp [fiberEquivPullbackCatFunctor, fiberEquivPullbackCatInverse]
              simp
            · exact Subsingleton.elim _ _ }
      hom_inv_id := by
        apply NatTrans.ext
        funext a
        apply Functor.PullbackCat.hom_ext
        · dsimp [fiberEquivPullbackCatFunctor, fiberEquivPullbackCatInverse]
          simp
        · exact Subsingleton.elim _ _
      inv_hom_id := by
        apply NatTrans.ext
        funext a
        apply Functor.PullbackCat.hom_ext
        · dsimp [fiberEquivPullbackCatFunctor, fiberEquivPullbackCatInverse]
          simp
        · exact Subsingleton.elim _ _ }
  functor_unitIso_comp _ := by
    apply Functor.PullbackCat.hom_ext
    · dsimp [fiberEquivPullbackCatFunctor, fiberEquivPullbackCatInverse]
      simp
    · exact Subsingleton.elim _ _

variable (C) in
/-- Forward functor component of `Fam.fiberEquivPullbackCat`. -/
@[simp]
lemma fiberEquivPullbackCat_functor (I : Type w) :
    (fiberEquivPullbackCat.{w} C I).functor = fiberEquivPullbackCatFunctor.{w} C I := rfl

variable (C) in
/-- Inverse functor component of `Fam.fiberEquivPullbackCat`. -/
@[simp]
lemma fiberEquivPullbackCat_inverse (I : Type w) :
    (fiberEquivPullbackCat.{w} C I).inverse = fiberEquivPullbackCatInverse.{w} C I := rfl

variable (C) in
/-- Reindexing functor `(I → C) ⥤ (J → C)` along a map `u : J → I`, sending a family `X` to
`X ∘ u`. -/
abbrev famReindex {I J : Type w} (u : J → I) : (I → C) ⥤ (J → C) where
  obj X j := X (u j)
  map f j := f (u j)

variable (C) in
/-- Definitional expansion of `Fam.famReindex`. -/
lemma famReindex_def {I J : Type w} (u : J → I) :
    famReindex.{w} C u = { obj := fun X j ↦ X (u j), map := fun f j ↦ f (u j) } := rfl

variable (C) in
/-- `Fam.famReindex C u` coincides definitionally with Mathlib's `Pi.comap (fun _ ↦ C) u`. -/
lemma famReindex_eq_piComap {I J : Type w} (u : J → I) :
    famReindex.{w} C u = Pi.comap (fun _ ↦ C) u := rfl

variable (C) in
/-- Reindexing along the identity map is the identity functor on `I → C`. -/
lemma famReindex_id (I : Type w) : famReindex.{w} C (_root_.id : I → I) = 𝟭 (I → C) := rfl

variable (C) in
/-- Reindexing along a composite `v ∘ u` equals the composition of reindexing functors. -/
lemma famReindex_comp {I J K : Type w} (v : J → I) (u : K → J) :
    famReindex.{w} C v ⋙ famReindex.{w} C u = famReindex.{w} C (v ∘ u) := rfl

variable (C) in
/-- Reindexing functor between fiber categories
`(Fam.famProj.{w} C).Fiber I ⥤ (Fam.famProj.{w} C).Fiber J` along a map `u : J → I`. -/
def famFiberReindex {I J : Type w} (u : J → I) :
    (famProj.{w} C).Fiber I ⥤ (famProj.{w} C).Fiber J :=
  (famFiberEquiv C I).functor ⋙ famReindex C u ⋙ (famFiberEquiv C J).inverse

variable (C) in
/-- Definitional expansion of `Fam.famFiberReindex`. -/
lemma famFiberReindex_def {I J : Type w} (u : J → I) :
    famFiberReindex.{w} C u =
      (famFiberEquiv C I).functor ⋙ famReindex C u ⋙ (famFiberEquiv C J).inverse :=
  rfl

variable (C) in
/-- Indexing type of `(Fam.famFiberReindex C u).obj a`. -/
@[simp, grind =]
lemma famFiberReindex_obj_coe_index {I J : Type w} (u : J → I) (a : (famProj.{w} C).Fiber I) :
    ((famFiberReindex.{w} C u).obj a).1.index = J := rfl

variable (C) in
/-- Fiber family of `(Fam.famFiberReindex C u).obj a`. -/
@[simp, grind =]
lemma famFiberReindex_obj_coe_fiber {I J : Type w} (u : J → I) (a : (famProj.{w} C).Fiber I) :
    ((famFiberReindex.{w} C u).obj a).1.fiber = fun j ↦ a.1.fiber (cast a.2.symm (u j)) := rfl

variable (C) in
/-- `Fam.famFiberReindex C u` intertwines `Fam.famFiberEquiv` naturally with
`Fam.famReindex C u`. -/
def fiberReindexCompFiberEquiv {I J : Type w} (u : J → I) :
    famFiberReindex.{w} C u ⋙ (famFiberEquiv C J).functor ≅
      (famFiberEquiv C I).functor ⋙ famReindex C u where
  hom :=
    { app := fun a j ↦ 𝟙 (a.1.fiber (cast a.2.symm (u j)))
      naturality := fun {a b} φ ↦ by
        ext j
        dsimp [famFiberReindex, famFiberEquiv, fiberEquivFunctor, fiberEquivInverse]
        have hgen : ∀ {x y z : C} (f : x ⟶ y) (h1 : y = z) (h2 : y = z),
            ((f ≫ eqToHom h1) ≫ 𝟙 z) ≫ 𝟙 z = 𝟙 x ≫ f ≫ eqToHom h2 := by
          intro _ _ _ f h1 _
          subst h1
          simp
        exact hgen (φ.1.fiber (cast a.2.symm (u j))) _ _ }
  inv :=
    { app := fun a j ↦ 𝟙 (a.1.fiber (cast a.2.symm (u j)))
      naturality := fun {a b} φ ↦ by
        ext j
        dsimp [famFiberReindex, famFiberEquiv, fiberEquivFunctor, fiberEquivInverse]
        have hgen : ∀ {x y z : C} (f : x ⟶ y) (h1 : y = z) (h2 : y = z),
            (f ≫ eqToHom h1) ≫ 𝟙 z = 𝟙 x ≫ (f ≫ eqToHom h2) ≫ 𝟙 z := by
          intro _ _ _ f h1 _
          subst h1
          simp
        exact hgen (φ.1.fiber (cast a.2.symm (u j))) _ _ }
  hom_inv_id := by
    ext a j
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    rw [Category.id_comp]
  inv_hom_id := by
    ext a j
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    rw [Category.id_comp]

variable (C) in
/-- Canonical morphism in `Fam.{w} C` from `(Fam.famFiberReindex C u).obj a` to `a` lying over
`TypeCat.ofHom u : J ⟶ I`. -/
def fiberReindexLift {I J : Type w} (u : J → I) (a : (famProj.{w} C).Fiber I) :
    ((famFiberReindex.{w} C u).obj a).1 ⟶ a.1 where
  base j := cast a.2.symm (u (cast ((famFiberReindex.{w} C u).obj a).2 j))
  fiber j := 𝟙 (a.1.fiber (cast a.2.symm (u (cast ((famFiberReindex.{w} C u).obj a).2 j))))

variable (C) in
/-- Base map of `Fam.fiberReindexLift`. -/
@[simp, grind =]
lemma fiberReindexLift_base {I J : Type w} (u : J → I) (a : (famProj.{w} C).Fiber I) :
    (fiberReindexLift.{w} C u a).base =
      fun j ↦ cast a.2.symm (u (cast ((famFiberReindex.{w} C u).obj a).2 j)) := rfl

variable (C) in
/-- Fiber family of `Fam.fiberReindexLift`. -/
@[simp, grind =]
lemma fiberReindexLift_fiber {I J : Type w} (u : J → I) (a : (famProj.{w} C).Fiber I) :
    (fiberReindexLift.{w} C u a).fiber =
      fun j ↦ 𝟙 (a.1.fiber (cast a.2.symm (u (cast ((famFiberReindex.{w} C u).obj a).2 j)))) := rfl

end Fam

end FiberAndReindexing

section CartesianAndFibration

namespace Fam

variable {C : Type u} [Category.{v} C]

private lemma fiber_eq_of_eq {X Y : Fam.{w} C} {f g : X ⟶ Y} (h : f = g) (i : X.index) :
    f.fiber i = g.fiber i ≫ eqToHom (by rw [h]) := by
  subst h
  simp

private lemma isStronglyCartesian_base_of_isIso {X Y : Fam.{w} C} (φ : X ⟶ Y)
    (hiso : ∀ i : X.index, IsIso (φ.fiber i)) :
    (famProj.{w} C).IsStronglyCartesian (TypeCat.ofHom φ.base) φ where
  universal_property' {Z} g ψ hψ := by
    have : (famProj.{w} C).IsHomLift (g ≫ TypeCat.ofHom φ.base) ψ := hψ
    have hfac := IsHomLift.fac' (famProj.{w} C) (g ≫ TypeCat.ofHom φ.base) ψ
    simp only [eqToHom_refl, Category.id_comp] at hfac
    have hbase : ∀ k : Z.index, φ.base (g k) = ψ.base k := fun k ↦
      (congrArg (fun f : Z.index ⟶ Y.index ↦ f k) hfac).symm
    let χ : Z ⟶ X :=
      { base := g
        fiber := fun k ↦
          ψ.fiber k ≫ eqToHom (congrArg Y.fiber (hbase k).symm) ≫ inv (φ.fiber (g k)) }
    have hχ_lift : (famProj.{w} C).IsHomLift g χ :=
      IsHomLift.of_fac' (famProj.{w} C) g χ rfl rfl (by
        simp only [eqToHom_refl, Category.id_comp]
        ext k
        rfl)
    have hχ_comp : χ ≫ φ = ψ := hom_ext (funext hbase) fun k ↦ by
      dsimp [χ]
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine ⟨χ, ⟨hχ_lift, hχ_comp⟩, fun χ' ⟨hχ'_lift, hχ'_comp⟩ ↦ ?_⟩
    have : (famProj.{w} C).IsHomLift g χ' := hχ'_lift
    have hχ'_base_eq : χ'.base = g := by
      have hfac' := IsHomLift.fac' (famProj.{w} C) g χ'
      simp only [eqToHom_refl, Category.id_comp] at hfac'
      ext k
      exact congrArg (fun f : Z.index ⟶ X.index ↦ f k) hfac'
    rcases χ' with ⟨b', f'⟩
    dsimp at hχ'_base_eq
    subst hχ'_base_eq
    refine hom_ext rfl fun k ↦ ?_
    dsimp [χ]
    have hk : f' k ≫ φ.fiber (g k) = ψ.fiber k ≫ eqToHom (congrArg Y.fiber (hbase k).symm) := by
      simpa using fiber_eq_of_eq hχ'_comp k
    rw [← cancel_mono (φ.fiber (g k)), hk]
    change ψ.fiber k ≫ eqToHom (congrArg Y.fiber (hbase k).symm) =
      ((ψ.fiber k ≫ eqToHom (congrArg Y.fiber (hbase k).symm) ≫ inv (φ.fiber (g k))) ≫
        𝟙 (X.fiber (g k))) ≫ φ.fiber (g k)
    rw [Category.comp_id, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private lemma isIso_of_isStronglyCartesian_base {X Y : Fam.{w} C} (φ : X ⟶ Y)
    (hcart : (famProj.{w} C).IsStronglyCartesian (TypeCat.ofHom φ.base) φ) (i : X.index) :
    IsIso (φ.fiber i) := by
  let Z : Fam.{w} C := ⟨X.index, fun k ↦ Y.fiber (φ.base k)⟩
  let φ' : X ⟶ Z := ⟨_root_.id, φ.fiber⟩
  let ψ : Z ⟶ Y := ⟨φ.base, fun k ↦ 𝟙 (Y.fiber (φ.base k))⟩
  have hψ : (famProj.{w} C).IsHomLift (TypeCat.ofHom φ.base) ψ :=
    IsHomLift.map (famProj.{w} C) ψ
  let χ : Z ⟶ X :=
    Functor.IsStronglyCartesian.map (famProj.{w} C) (TypeCat.ofHom φ.base) φ
      (Category.id_comp (TypeCat.ofHom φ.base)).symm ψ
  have hχ_lift : (famProj.{w} C).IsHomLift (𝟙 X.index) χ :=
    Functor.IsStronglyCartesian.map_isHomLift (famProj.{w} C) (TypeCat.ofHom φ.base) φ
      (Category.id_comp (TypeCat.ofHom φ.base)).symm ψ
  have hχ_comp : χ ≫ φ = ψ :=
    Functor.IsStronglyCartesian.fac (famProj.{w} C) (TypeCat.ofHom φ.base) φ
      (Category.id_comp (TypeCat.ofHom φ.base)).symm ψ
  have hφ'ψ : φ' ≫ ψ = φ := hom_ext rfl fun k ↦ by simp [Z, φ', ψ]
  have hφ'χ_comp : (φ' ≫ χ) ≫ φ = 𝟙 X ≫ φ := by
    rw [Category.assoc, hχ_comp, hφ'ψ, Category.id_comp]
  have hφ'lift : (famProj.{w} C).IsHomLift (𝟙 X.index) φ' :=
    IsHomLift.map (famProj.{w} C) φ'
  have hφ'χ_lift : (famProj.{w} C).IsHomLift (𝟙 X.index) (φ' ≫ χ) := by
    simpa using IsHomLift.comp (famProj.{w} C) (𝟙 X.index) (𝟙 X.index) φ' χ
  have hid_lift : (famProj.{w} C).IsHomLift (𝟙 X.index) (𝟙 X) := IsHomLift.id rfl
  have hφ'χ : φ' ≫ χ = 𝟙 X :=
    Functor.IsStronglyCartesian.ext (famProj.{w} C) (TypeCat.ofHom φ.base) φ (𝟙 X.index) hφ'χ_comp
  have hχ_base : χ.base = _root_.id := by
    have hfac := IsHomLift.fac' (famProj.{w} C) (𝟙 X.index) χ
    simp only [Category.id_comp] at hfac
    ext k
    exact congrArg (fun f : X.index ⟶ X.index ↦ f k) hfac
  rcases χ with ⟨b, f⟩
  dsimp at hχ_base
  subst hχ_base
  have h1 : φ.fiber i ≫ f i = 𝟙 (X.fiber i) := by
    simpa [φ'] using fiber_eq_of_eq hφ'χ i
  have h2 : f i ≫ φ.fiber i = 𝟙 (Y.fiber (φ.base i)) := by
    simpa [ψ] using fiber_eq_of_eq hχ_comp i
  exact ⟨⟨f i, h1, h2⟩⟩

/-- Along `Fam.famProj.{w} C`, a morphism `φ : X ⟶ Y` is strongly cartesian over
`TypeCat.ofHom φ.base` if and only if every fiber component `φ.fiber i` is an isomorphism in `C`. -/
theorem isStronglyCartesian_base_iff {X Y : Fam.{w} C} (φ : X ⟶ Y) :
    (famProj.{w} C).IsStronglyCartesian (TypeCat.ofHom φ.base) φ ↔
      ∀ i : X.index, IsIso (φ.fiber i) where
  mp h := isIso_of_isStronglyCartesian_base φ h
  mpr h := isStronglyCartesian_base_of_isIso φ h

/-- General characterization of strongly cartesian morphisms along `Fam.famProj.{w} C` over any base
morphism `u : I ⟶ J` in `Type w`. -/
theorem isStronglyCartesian_iff {I J : Type w} (u : I ⟶ J) {X Y : Fam.{w} C} (φ : X ⟶ Y) :
    (famProj.{w} C).IsStronglyCartesian u φ ↔
      (famProj.{w} C).IsHomLift u φ ∧ ∀ i : X.index, IsIso (φ.fiber i) where
  mp h := ⟨h.toIsHomLift, (isStronglyCartesian_base_iff φ).mp (by
    subst_hom_lift (famProj.{w} C) u φ
    exact h)⟩
  mpr
    | ⟨hlift, hiso⟩ => by
      subst_hom_lift (famProj.{w} C) u φ
      exact (isStronglyCartesian_base_iff φ).mpr hiso

/-- The base projection `Fam.famProj.{w} C : Fam.{w} C ⥤ Type w` is a Grothendieck fibration. -/
instance instIsFiberedFamProj : (famProj.{w} C).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun Y I u ↦ by
    let X : Fam.{w} C := ⟨I, fun i ↦ Y.fiber (u i)⟩
    let φ : X ⟶ Y := ⟨u, fun i ↦ 𝟙 (Y.fiber (u i))⟩
    refine ⟨X, φ, ?_⟩
    rw [isStronglyCartesian_iff]
    refine ⟨?_, fun _ ↦ inferInstance⟩
    exact IsHomLift.map (famProj.{w} C) φ

/-- Along `Fam.famProj.{w} C`, a morphism `φ : X ⟶ Y` is cartesian over `TypeCat.ofHom φ.base` if
and only if every fiber component `φ.fiber i` is an isomorphism in `C`. -/
theorem isCartesian_base_iff {X Y : Fam.{w} C} (φ : X ⟶ Y) :
    (famProj.{w} C).IsCartesian (TypeCat.ofHom φ.base) φ ↔
      ∀ i : X.index, IsIso (φ.fiber i) := by
  rw [← isStronglyCartesian_base_iff φ]
  exact ⟨fun h ↦ @Functor.IsFibered.isStronglyCartesian_of_isCartesian _ _ _ _ (famProj.{w} C)
      _ _ _ _ _ _ φ h,
    fun h ↦ @Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _ _ (famProj.{w} C)
      _ _ _ _ _ φ h⟩

/-- General characterization of cartesian morphisms along `Fam.famProj.{w} C` over any base morphism
`u : I ⟶ J` in `Type w`. -/
theorem isCartesian_iff {I J : Type w} (u : I ⟶ J) {X Y : Fam.{w} C} (φ : X ⟶ Y) :
    (famProj.{w} C).IsCartesian u φ ↔
      (famProj.{w} C).IsHomLift u φ ∧ ∀ i : X.index, IsIso (φ.fiber i) := by
  rw [← isStronglyCartesian_iff u φ]
  exact ⟨fun h ↦ @Functor.IsFibered.isStronglyCartesian_of_isCartesian _ _ _ _ (famProj.{w} C)
      _ _ _ _ _ _ φ h,
    fun h ↦ @Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _ _ (famProj.{w} C)
      _ _ _ _ _ φ h⟩

/-- The canonical lift `Fam.fiberReindexLift C u a` is strongly `Fam.famProj`-cartesian over
`TypeCat.ofHom u`. -/
theorem isStronglyCartesian_fiberReindexLift {I J : Type w} (u : J → I)
    (a : (famProj.{w} C).Fiber I) :
    (famProj.{w} C).IsStronglyCartesian (TypeCat.ofHom u) (fiberReindexLift.{w} C u a) := by
  rw [isStronglyCartesian_iff]
  refine ⟨IsHomLift.of_fac' _ _ _ ((famFiberReindex.{w} C u).obj a).2 a.2 (by
    ext j
    change cast a.2.symm (u (cast ((famFiberReindex.{w} C u).obj a).2 j)) =
      (eqToHom a.2.symm : I ⟶ a.1.index)
        (u ((eqToHom ((famFiberReindex.{w} C u).obj a).2 : _ ⟶ J) j))
    rw [type_eqToHom_apply, type_eqToHom_apply]), fun j ↦ ?_⟩
  rw [fiberReindexLift_fiber]
  exact IsIso.id _

end Fam

end CartesianAndFibration

section ProductsBeckChevalley

namespace Fam

open Limits

variable {C : Type u} [Category.{v} C]

/-- First projection `I × J → I` for `Type w` indexing types. -/
abbrev famProjFst (I J : Type w) : I × J → I := _root_.Prod.fst

/-- Definitional expansion of `Fam.famProjFst`. -/
lemma famProjFst_def (I J : Type w) : (famProjFst I J : I × J → I) = _root_.Prod.fst := rfl

/-- Evaluation of `Fam.famProjFst`. -/
lemma famProjFst_apply (I J : Type w) (p : I × J) : famProjFst I J p = p.1 := rfl

/-- Product map `u × id : K × J → I × J` along `u : K → I`. -/
abbrev prodMapId {K I : Type w} (u : K → I) (J : Type w) : K × J → I × J :=
  _root_.Prod.map u _root_.id

/-- Definitional expansion of `Fam.prodMapId`. -/
lemma prodMapId_def {K I : Type w} (u : K → I) (J : Type w) :
    prodMapId u J = _root_.Prod.map u _root_.id := rfl

/-- Evaluation of `Fam.prodMapId`. -/
lemma prodMapId_apply {K I : Type w} (u : K → I) (J : Type w) (p : K × J) :
    prodMapId u J p = (u p.1, p.2) := rfl

variable (C) in
/-- The canonical Beck–Chevalley mate natural transformation
`R_IJ ⋙ Fam.famReindex C u ⟶ Fam.famReindex C (prodMapId u J) ⋙ R_KJ` associated to adjunctions
`Fam.famReindex C (famProjFst I J) ⊣ R_IJ` and `Fam.famReindex C (famProjFst K J) ⊣ R_KJ` along
`u : K → I`. -/
def famBeckChevalleyMate {I J K : Type w} (u : K → I)
    {R_IJ : (I × J → C) ⥤ (I → C)} {R_KJ : (K × J → C) ⥤ (K → C)}
    (adjIJ : famReindex.{w} C (famProjFst I J) ⊣ R_IJ)
    (adjKJ : famReindex.{w} C (famProjFst K J) ⊣ R_KJ) :
    R_IJ ⋙ famReindex.{w} C u ⟶ famReindex.{w} C (prodMapId u J) ⋙ R_KJ :=
  mateEquiv adjIJ adjKJ
    ({ app := fun Y p ↦ 𝟙 (Y (u p.1))
       naturality := fun _ _ _ ↦ by ext p; simp } :
      TwoSquare (famReindex.{w} C u) (famReindex.{w} C (famProjFst I J))
        (famReindex.{w} C (famProjFst K J)) (famReindex.{w} C (prodMapId u J)))

variable (C) in
/-- Definitional expansion of `Fam.famBeckChevalleyMate`. -/
lemma famBeckChevalleyMate_def {I J K : Type w} (u : K → I)
    {R_IJ : (I × J → C) ⥤ (I → C)} {R_KJ : (K × J → C) ⥤ (K → C)}
    (adjIJ : famReindex.{w} C (famProjFst I J) ⊣ R_IJ)
    (adjKJ : famReindex.{w} C (famProjFst K J) ⊣ R_KJ) :
    famBeckChevalleyMate C u adjIJ adjKJ =
      mateEquiv adjIJ adjKJ
        ({ app := fun Y p ↦ 𝟙 (Y (u p.1))
           naturality := fun _ _ _ ↦ by ext p; simp } :
          TwoSquare (famReindex.{w} C u) (famReindex.{w} C (famProjFst I J))
            (famReindex.{w} C (famProjFst K J)) (famReindex.{w} C (prodMapId u J))) := rfl

variable (C) in
/-- Component formula for `Fam.famBeckChevalleyMate` in terms of the unit of `adjKJ` and the counit
of `adjIJ`. -/
@[simp]
lemma famBeckChevalleyMate_app {I J K : Type w} (u : K → I)
    {R_IJ : (I × J → C) ⥤ (I → C)} {R_KJ : (K × J → C) ⥤ (K → C)}
    (adjIJ : famReindex.{w} C (famProjFst I J) ⊣ R_IJ)
    (adjKJ : famReindex.{w} C (famProjFst K J) ⊣ R_KJ) (X : I × J → C) :
    (famBeckChevalleyMate C u adjIJ adjKJ).app X =
      adjKJ.unit.app ((famReindex.{w} C u).obj (R_IJ.obj X)) ≫
        R_KJ.map ((famReindex.{w} C (prodMapId u J)).map (adjIJ.counit.app X)) := by
  dsimp [famBeckChevalleyMate, mateEquiv]
  simp only [Category.id_comp, Category.comp_id]
  have hid : R_KJ.map (fun p : K × J ↦ 𝟙 ((R_IJ.obj X) (u p.1))) =
      𝟙 (R_KJ.obj fun p : K × J ↦ (R_IJ.obj X) (u p.1)) :=
    R_KJ.map_id _
  rw [hid, Category.id_comp]

variable (C) in
/-- When `C` has `Type w`-indexed products, the right adjoint to `Fam.famReindex C (famProjFst I J)`
given pointwise by `(X : I × J → C) ↦ fun i ↦ ∏ᶜ (fun j ↦ X (i, j))`. -/
@[simps]
noncomputable def prodRightAdjoint [HasProducts.{w} C] (I J : Type w) :
    (I × J → C) ⥤ (I → C) where
  obj X i := ∏ᶜ fun j : J ↦ X (i, j)
  map f i := Limits.Pi.map fun j : J ↦ f (i, j)

variable (C) in
/-- Definitional expansion of `Fam.prodRightAdjoint`. -/
lemma prodRightAdjoint_def [HasProducts.{w} C] (I J : Type w) :
    prodRightAdjoint.{w} C I J =
      { obj := fun X i ↦ ∏ᶜ fun j : J ↦ X (i, j)
        map := fun f i ↦ Limits.Pi.map fun j : J ↦ f (i, j) } := rfl

variable (C) in
/-- Canonical adjunction `Fam.famReindex C (famProjFst I J) ⊣ Fam.prodRightAdjoint C I J` when
`C` has
`Type w`-indexed products. -/
noncomputable def prodAdjunction [HasProducts.{w} C] (I J : Type w) :
    famReindex.{w} C (famProjFst I J) ⊣ prodRightAdjoint.{w} C I J where
  unit :=
    { app := fun Y i ↦
        Limits.Pi.lift (f := fun j : J ↦ (famReindex.{w} C (famProjFst I J)).obj Y (i, j))
          fun _ : J ↦ 𝟙 (Y i)
      naturality := fun _ _ _ ↦ by
        ext i
        apply Limits.Pi.hom_ext
        intro j
        dsimp [prodRightAdjoint]
        rw [Category.assoc, Category.assoc, Limits.Pi.lift_comp_π, Category.comp_id,
          Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc, Category.id_comp] }
  counit :=
    { app := fun X p ↦ Limits.Pi.π (fun j : J ↦ X (p.1, j)) p.2
      naturality := fun _ _ _ ↦ by
        ext ⟨i, j⟩
        dsimp [prodRightAdjoint]
        simp }
  left_triangle_components _ := by
    ext ⟨i, j⟩
    dsimp [prodRightAdjoint]
    simp
  right_triangle_components _ := by
    ext i
    apply Limits.Pi.hom_ext
    intro j
    dsimp [prodRightAdjoint]
    simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc, Category.id_comp]

/-- For the canonical product right adjoints `Fam.prodAdjunction`, the Beck–Chevalley mate is
strictly the identity natural transformation. -/
lemma famBeckChevalleyMate_prodAdjunction_app [HasProducts.{w} C] {I J K : Type w} (u : K → I)
    (X : I × J → C) :
    (famBeckChevalleyMate C u (prodAdjunction C I J) (prodAdjunction C K J)).app X =
      𝟙 ((prodRightAdjoint C I J ⋙ famReindex C u).obj X) := by
  ext k
  apply Limits.Pi.hom_ext
  intro j
  rw [famBeckChevalleyMate_app]
  dsimp [prodAdjunction, prodRightAdjoint]
  rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc, Category.id_comp]

/-- For any `Type w`-indexed product category `C` and any choice of right adjoints to projection
reindexing, the Beck–Chevalley mate is an isomorphism. -/
theorem isIso_famBeckChevalleyMate_of_hasProducts [HasProducts.{w} C] {I J K : Type w} (u : K → I)
    {R_IJ : (I × J → C) ⥤ (I → C)} {R_KJ : (K × J → C) ⥤ (K → C)}
    (adjIJ : famReindex.{w} C (famProjFst I J) ⊣ R_IJ)
    (adjKJ : famReindex.{w} C (famProjFst K J) ⊣ R_KJ) :
    IsIso (famBeckChevalleyMate C u adjIJ adjKJ) := by
  let adj₁₀ := prodAdjunction.{w} C I J
  let adj₂₀ := prodAdjunction.{w} C K J
  have hbc0 : IsIso (famBeckChevalleyMate C u adj₁₀ adj₂₀) := by
    have : ∀ X : I × J → C, IsIso ((famBeckChevalleyMate C u adj₁₀ adj₂₀).app X) := fun X ↦ by
      rw [famBeckChevalleyMate_prodAdjunction_app]
      exact IsIso.id _
    exact NatIso.isIso_of_isIso_app _
  let α : TwoSquare (famReindex.{w} C u) (famReindex.{w} C (famProjFst I J))
      (famReindex.{w} C (famProjFst K J)) (famReindex.{w} C (prodMapId u J)) :=
    { app := fun Y p ↦ 𝟙 (Y (u p.1)), naturality := fun _ _ _ ↦ by ext p; simp }
  have hw₁ : TwoSquare.whiskerLeft α (𝟙 (famReindex.{w} C (famProjFst I J))) = α := by
    ext Y p
    simp [TwoSquare.whiskerLeft, α]
  have hw₂ : TwoSquare.whiskerRight α (𝟙 (famReindex.{w} C (famProjFst K J))) = α := by
    ext Y p
    simp [TwoSquare.whiskerRight, α]
  have hstep1 :
      mateEquiv adjIJ adjKJ α =
        TwoSquare.whiskerTop (mateEquiv adj₁₀ adjKJ α)
          (conjugateEquiv adjIJ adj₁₀ (𝟙 (famReindex.{w} C (famProjFst I J)))) := by
    rw [← conjugateEquiv_mateEquiv_vcomp adjIJ adj₁₀ adjKJ
      (𝟙 (famReindex.{w} C (famProjFst I J))) α, hw₁]
  have hstep2 :
      mateEquiv adj₁₀ adjKJ α =
        TwoSquare.whiskerBottom (mateEquiv adj₁₀ adj₂₀ α)
          (conjugateEquiv adj₂₀ adjKJ (𝟙 (famReindex.{w} C (famProjFst K J)))) := by
    rw [← mateEquiv_conjugateEquiv_vcomp adj₁₀ adj₂₀ adjKJ α
      (𝟙 (famReindex.{w} C (famProjFst K J))), hw₂]
  have heq :
      famBeckChevalleyMate C u adjIJ adjKJ =
        Functor.whiskerRight (conjugateEquiv adjIJ adj₁₀ (𝟙 (famReindex.{w} C (famProjFst I J))))
          (famReindex.{w} C u) ≫
        famBeckChevalleyMate C u adj₁₀ adj₂₀ ≫
        Functor.whiskerLeft (famReindex.{w} C (prodMapId u J))
          (conjugateEquiv adj₂₀ adjKJ (𝟙 (famReindex.{w} C (famProjFst K J)))) := by
    rw [famBeckChevalleyMate_def, hstep1, hstep2]
    rfl
  rw [heq]
  infer_instance

private lemma hasProducts_of_projFst_adjunctions
    (h : ∀ J : Type w, ∃ R : (PUnit.{w + 1} × J → C) ⥤ (PUnit.{w + 1} → C),
      Nonempty (famReindex.{w} C (famProjFst PUnit.{w + 1} J) ⊣ R)) :
    HasProducts.{w} C := by
  refine hasProducts_of_limit_fans
    (fun {J} f ↦
      let R := (h J).choose
      let adj := (h J).choose_spec.some
      let f' : PUnit.{w + 1} × J → C := fun p ↦ f p.2
      Fan.mk ((R.obj f') PUnit.unit) fun j ↦ (adj.counit.app f') (PUnit.unit, j))
    (fun {J} f ↦ ?_)
  let R := (h J).choose
  let adj := (h J).choose_spec.some
  let f' : PUnit.{w + 1} × J → C := fun p ↦ f p.2
  refine Fan.IsLimit.mk _
    (fun s ↦ (adj.homEquiv (fun _ ↦ s.pt) f' (fun p ↦ s.proj p.2)) PUnit.unit)
    (fun s j ↦ ?_) (fun s m hm ↦ ?_)
  · have hpt := congrFun (Equiv.symm_apply_apply (adj.homEquiv (fun _ ↦ s.pt) f')
      (fun p : PUnit.{w + 1} × J ↦ s.proj p.2)) (PUnit.unit, j)
    dsimp [Adjunction.homEquiv_counit] at hpt
    exact hpt
  · let m' : (fun _ : PUnit.{w + 1} ↦ s.pt) ⟶ R.obj f' := fun _ ↦ m
    have hinv : (adj.homEquiv (fun _ ↦ s.pt) f').symm m' =
        (fun p : PUnit.{w + 1} × J ↦ s.proj p.2) := by
      ext ⟨u, j⟩
      obtain rfl : u = PUnit.unit := Subsingleton.elim _ _
      dsimp [m', Adjunction.homEquiv_counit]
      exact hm j
    have heq := (Equiv.eq_symm_apply (adj.homEquiv (fun _ ↦ s.pt) f')).mp hinv.symm
    exact congrFun heq.symm PUnit.unit

variable (C) in
/-- A category `C` has `Type w`-indexed products if and only if every projection reindexing
functor `Fam.famReindex C (Fam.famProjFst I J)` admits a right adjoint and every choice of
right adjoints
satisfies the Beck–Chevalley isomorphism condition along all base maps `u : K → I`. -/
theorem hasProducts_iff_isLeftAdjoint_and_beckChevalley :
    HasProducts.{w} C ↔
      (∀ I J : Type w, (famReindex.{w} C (famProjFst I J)).IsLeftAdjoint) ∧
        ∀ {I J K : Type w} (u : K → I)
          {R_IJ : (I × J → C) ⥤ (I → C)} {R_KJ : (K × J → C) ⥤ (K → C)}
          (adjIJ : famReindex.{w} C (famProjFst I J) ⊣ R_IJ)
          (adjKJ : famReindex.{w} C (famProjFst K J) ⊣ R_KJ),
          IsIso (famBeckChevalleyMate C u adjIJ adjKJ) where
  mp _ := by
    refine ⟨fun I J ↦ (prodAdjunction C I J).isLeftAdjoint, ?_⟩
    intro I J K u R_IJ R_KJ adjIJ adjKJ
    exact isIso_famBeckChevalleyMate_of_hasProducts u adjIJ adjKJ
  mpr
    | ⟨hadj, _⟩ => hasProducts_of_projFst_adjunctions fun J ↦
        ⟨(famReindex.{w} C (famProjFst PUnit.{w + 1} J)).rightAdjoint,
          ⟨Adjunction.ofIsLeftAdjoint _⟩⟩

variable (C) in
/-- Existential form of `Fam.hasProducts_iff_isLeftAdjoint_and_beckChevalley`: `C` has
`Type w`-indexed products if and only if there exists a family of right adjoints `R I J` to
`Fam.famReindex C (Fam.famProjFst I J)` satisfying the Beck–Chevalley isomorphism condition. -/
theorem hasProducts_iff_exists_rightAdjoint_and_beckChevalley :
    HasProducts.{w} C ↔
      ∃ (R : ∀ I J : Type w, (I × J → C) ⥤ (I → C))
        (adj : ∀ I J : Type w, famReindex.{w} C (famProjFst I J) ⊣ R I J),
        ∀ {I J K : Type w} (u : K → I),
          IsIso (famBeckChevalleyMate C u (adj I J) (adj K J)) where
  mp _ :=
    ⟨prodRightAdjoint C, prodAdjunction C,
      fun u ↦ isIso_famBeckChevalleyMate_of_hasProducts u (prodAdjunction C _ _)
        (prodAdjunction C _ _)⟩
  mpr
    | ⟨R, adj, _⟩ => hasProducts_of_projFst_adjunctions fun J ↦
        ⟨R PUnit.{w + 1} J, ⟨adj PUnit.{w + 1} J⟩⟩

end Fam

end ProductsBeckChevalley

section ArrowConverse

variable {C : Type u} [Category.{v} C]

/-- Any `Arrow.rightFunc`-cartesian morphism `φ : f ⟶ g` in `Arrow C` is a pullback square in
`C`, without requiring `Limits.HasPullbacks C`. -/
theorem Arrow.isPullback_of_isCartesian_rightFunc {f g : Arrow C} (φ : f ⟶ g)
    [(Arrow.rightFunc : Arrow C ⥤ C).IsCartesian φ.right φ] :
    IsPullback φ.left f.hom g.hom φ.right := by
  let τ (s : Limits.PullbackCone g.hom φ.right) : Arrow.mk s.snd ⟶ g :=
    Arrow.homMk s.fst φ.right s.condition
  have hτ (s : Limits.PullbackCone g.hom φ.right) :
      (Arrow.rightFunc : Arrow C ⥤ C).IsHomLift φ.right (τ s) :=
    IsHomLift.of_fac' _ _ _ rfl rfl (by simp [τ])
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk (Arrow.w φ)
    (fun s ↦
      have := hτ s
      (Functor.IsCartesian.map (Arrow.rightFunc : Arrow C ⥤ C) φ.right φ (τ s)).left)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · have := hτ s
    exact congrArg CommaMorphism.left
      (Functor.IsCartesian.fac (Arrow.rightFunc : Arrow C ⥤ C) φ.right φ (τ s))
  · have := hτ s
    let χ := Functor.IsCartesian.map (Arrow.rightFunc : Arrow C ⥤ C) φ.right φ (τ s)
    have hχ_right : χ.right = 𝟙 f.right := by
      have hfac := IsHomLift.fac' (Arrow.rightFunc : Arrow C ⥤ C) (𝟙 f.right) χ
      simpa using hfac
    have hw : χ.left ≫ f.hom = s.snd ≫ χ.right := Arrow.w χ
    rw [hχ_right, Category.comp_id] at hw
    exact hw
  · have := hτ s
    let χ' : Arrow.mk s.snd ⟶ f := Arrow.homMk m (𝟙 f.right) (by simpa using hm₂)
    have hχ'_lift : (Arrow.rightFunc : Arrow C ⥤ C).IsHomLift (𝟙 f.right) χ' :=
      IsHomLift.of_fac' _ _ _ rfl rfl (by simp [χ'])
    have hχ'_comp : χ' ≫ φ = τ s := by
      ext
      · simpa [χ', τ] using hm₁
      · simp [χ', τ]
    exact congrArg CommaMorphism.left
      (Functor.IsCartesian.map_uniq (Arrow.rightFunc : Arrow C ⥤ C) φ.right φ (τ s) χ' hχ'_comp)

/-- Over `Arrow.rightFunc : Arrow C ⥤ C`, cartesian morphisms coincide with strongly cartesian
morphisms unconditionally for every category `C`. -/
theorem Arrow.isCartesian_rightFunc_iff_isStronglyCartesian_rightFunc
    {f g : Arrow C} (φ : f ⟶ g) :
    (Arrow.rightFunc : Arrow C ⥤ C).IsCartesian φ.right φ ↔
      (Arrow.rightFunc : Arrow C ⥤ C).IsStronglyCartesian φ.right φ where
  mp h := (Arrow.isStronglyCartesian_rightFunc_iff_isPullback φ).mpr
    (@Arrow.isPullback_of_isCartesian_rightFunc C _ f g φ h)
  mpr h := @Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _ _
    (Arrow.rightFunc : Arrow C ⥤ C) _ _ _ _ _ φ h

/-- The codomain functor `Arrow.rightFunc : Arrow C ⥤ C` is prefibered if and only if `C` has
all pullbacks. -/
theorem Arrow.isPreFibered_rightFunc_iff_hasPullbacks :
    (Arrow.rightFunc : Arrow C ⥤ C).IsPreFibered ↔ Limits.HasPullbacks C where
  mp hpre := by
    have hlim : ∀ {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}, Limits.HasLimit (Limits.cospan f g) := by
      intro X Y Z f g
      obtain ⟨p, φ, hφ⟩ :=
        IsPreFibered.exists_isCartesian (Arrow.rightFunc : Arrow C ⥤ C)
          (a := Arrow.mk f) rfl g
      have hdom : p.right = Y :=
        IsHomLift.domain_eq (Arrow.rightFunc : Arrow C ⥤ C) g φ
      subst hdom
      have hφ_right : φ.right = g := by
        simpa using IsHomLift.fac' (Arrow.rightFunc : Arrow C ⥤ C) g φ
      rw [← hφ_right] at hφ
      have hpb : IsPullback φ.left p.hom (Arrow.mk f).hom φ.right :=
        @Arrow.isPullback_of_isCartesian_rightFunc C _ p (Arrow.mk f) φ hφ
      rw [hφ_right] at hpb
      exact ⟨⟨⟨Limits.PullbackCone.mk φ.left p.hom hpb.w, hpb.isLimit⟩⟩⟩
    exact @Limits.hasPullbacks_of_hasLimit_cospan C _ hlim
  mpr _ := inferInstance

/-- The codomain functor `Arrow.rightFunc : Arrow C ⥤ C` is a Grothendieck fibration if and only
if `C` has all pullbacks. -/
theorem Arrow.isFibered_rightFunc_iff_hasPullbacks :
    (Arrow.rightFunc : Arrow C ⥤ C).IsFibered ↔ Limits.HasPullbacks C where
  mp _ := (Arrow.isPreFibered_rightFunc_iff_hasPullbacks (C := C)).mp inferInstance
  mpr _ := Arrow.instIsFiberedRightFunc

/-- A square in `C` is a pullback square if and only if its image under `yoneda` is a pullback
square in the presheaf category `Cᵒᵖ ⥤ Type v`, without requiring `Limits.HasPullbacks C`. -/
theorem IsPullback.yoneda_iff {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} :
    IsPullback (yoneda.map fst) (yoneda.map snd) (yoneda.map f) (yoneda.map g) ↔
      IsPullback fst snd f g where
  mp h := h.of_map_of_faithful yoneda
  mpr h := h.map yoneda

/-- A square in `C` is a pullback square if and only if every representable presheaf
`coyoneda.obj W` sends it to a pullback square in `Type v`. -/
theorem IsPullback.iff_forall_coyoneda {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} :
    IsPullback fst snd f g ↔
      ∀ W : Cᵒᵖ,
        IsPullback ((coyoneda.obj W).map fst) ((coyoneda.obj W).map snd)
          ((coyoneda.obj W).map f) ((coyoneda.obj W).map g) := by
  rw [← IsPullback.yoneda_iff, IsPullback.iff_app]
  rfl

/-- A commutative square of natural transformations in the presheaf category `Cᵒᵖ ⥤ Type w` is a
pullback square if and only if it is a pullback square pointwise in `Type w`. -/
theorem IsPullback.presheaf_iff_app {F₁ F₂ F₃ F₄ : Cᵒᵖ ⥤ Type w}
    {f₁ : F₁ ⟶ F₂} {f₂ : F₁ ⟶ F₃} {f₃ : F₂ ⟶ F₄} {f₄ : F₃ ⟶ F₄} :
    IsPullback f₁ f₂ f₃ f₄ ↔
      ∀ X : Cᵒᵖ, IsPullback (f₁.app X) (f₂.app X) (f₃.app X) (f₄.app X) :=
  IsPullback.iff_app

end ArrowConverse

section Witnesses

private lemma nontrivial_type0 : Nontrivial (Type 0) :=
  ⟨Bool, Empty, fun h ↦ by
    have hb : Nonempty Bool := ⟨true⟩
    rw [h] at hb
    exact hb.elim Empty.elim⟩

private lemma nontrivial_fam_type0 : Nontrivial (Fam.{0} (Type 0)) :=
  ⟨⟨Bool, fun _ ↦ Bool⟩, ⟨Empty, Empty.elim⟩, fun h ↦ by
    have hb : Nonempty Bool := ⟨true⟩
    have hidx : Bool = Empty := congrArg Fam.index h
    rw [hidx] at hb
    exact hb.elim Empty.elim⟩

private lemma nontrivial_fam_fin2 : Nontrivial (Fam.{0} (Fin 2)) :=
  ⟨⟨PUnit, fun _ ↦ (0 : Fin 2)⟩, ⟨PUnit, fun _ ↦ (1 : Fin 2)⟩, fun h ↦ by
    have hfib : ∀ {X Y : Fam.{0} (Fin 2)} (heq : X = Y)
        (hX : X.index = PUnit) (hY : Y.index = PUnit),
        X.fiber (cast hX.symm PUnit.unit) = Y.fiber (cast hY.symm PUnit.unit) := by
      intro X Y heq hX hY
      subst heq
      rfl
    exact Fin.zero_ne_one (hfib h rfl rfl)⟩

/-- Positive witness for strongly cartesian morphisms in `Fam`: over a non-injective base map
`Bool → PUnit`, a family whose fiber components are nontrivial isomorphisms (`Bool.not` and
`𝟙 Bool`) is strongly `Fam.famProj`-cartesian. -/
theorem Fam.exists_nontrivial_isStronglyCartesian :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Nontrivial C) (_ : Nontrivial (Fam.{0} C))
      (X Y : Fam.{0} C) (φ : X ⟶ Y),
      ¬ Function.Injective φ.base ∧
        (Fam.famProj.{0} C).IsStronglyCartesian (TypeCat.ofHom φ.base) φ := by
  let X : Fam.{0} (Type 0) := ⟨Bool, fun _ ↦ Bool⟩
  let Y : Fam.{0} (Type 0) := ⟨PUnit, fun _ ↦ Bool⟩
  let φ : X ⟶ Y :=
    { base := fun _ ↦ PUnit.unit
      fiber := fun b ↦ if b then TypeCat.ofHom Bool.not else 𝟙 Bool }
  refine ⟨Type 0, inferInstance, nontrivial_type0, nontrivial_fam_type0, X, Y, φ, ?_, ?_⟩
  · intro hinj
    exact Bool.false_ne_true (hinj (rfl : φ.base false = φ.base true))
  · rw [Fam.isStronglyCartesian_base_iff]
    intro b
    cases b
    · exact inferInstanceAs (IsIso (𝟙 Bool))
    · refine ⟨⟨TypeCat.ofHom Bool.not, ?_, ?_⟩⟩ <;>
        · ext x
          cases x <;> rfl

/-- Negative non-tautology witness for cartesian morphisms in `Fam`: in `Fam.{0} (Fin 2)`, a
morphism over `𝟙 Bool` with a non-invertible fiber morphism `0 ⟶ 1` is not
`Fam.famProj`-cartesian. -/
theorem Fam.exists_nontrivial_not_isCartesian :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (_ : Nontrivial (Fam.{0} C))
      (X Y : Fam.{0} C) (φ : X ⟶ Y),
      ¬ (Fam.famProj.{0} C).IsCartesian (TypeCat.ofHom φ.base) φ := by
  let X : Fam.{0} (Fin 2) := ⟨Bool, fun _ ↦ (0 : Fin 2)⟩
  let Y : Fam.{0} (Fin 2) := ⟨Bool, fun b ↦ if b then (1 : Fin 2) else (0 : Fin 2)⟩
  let φ : X ⟶ Y :=
    { base := _root_.id
      fiber := fun b ↦ match b with
        | false => 𝟙 (0 : Fin 2)
        | true => homOfLE (Nat.zero_le 1) }
  refine ⟨Fin 2, inferInstance, inferInstance, nontrivial_fam_fin2, X, Y, φ, fun hcart ↦ ?_⟩
  rw [Fam.isCartesian_base_iff] at hcart
  have hiso := hcart true
  dsimp [φ] at hiso
  obtain ⟨⟨g, _, _⟩⟩ := hiso
  exact Nat.not_succ_le_zero 0 (leOfHom g)

/-- Positive witness for the products-via-Beck–Chevalley characterization: `Type 0` is nontrivial,
has `Type 0`-indexed products, and therefore admits right adjoints to `Fam.famReindex` along
projections satisfying Beck–Chevalley. -/
theorem Fam.exists_nontrivial_hasProducts_beckChevalley :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Nontrivial C),
      Limits.HasProducts.{0} C ∧
        (∀ I J : Type 0, (Fam.famReindex.{0} C (Fam.famProjFst I J)).IsLeftAdjoint) ∧
          ∀ {I J K : Type 0} (u : K → I)
            {R_IJ : (I × J → C) ⥤ (I → C)} {R_KJ : (K × J → C) ⥤ (K → C)}
            (adjIJ : Fam.famReindex.{0} C (Fam.famProjFst I J) ⊣ R_IJ)
            (adjKJ : Fam.famReindex.{0} C (Fam.famProjFst K J) ⊣ R_KJ),
            IsIso (Fam.famBeckChevalleyMate C u adjIJ adjKJ) := by
  refine ⟨Type 0, inferInstance, nontrivial_type0, inferInstance, ?_⟩
  exact (Fam.hasProducts_iff_isLeftAdjoint_and_beckChevalley.{0} (Type 0)).mp inferInstance

/-- Positive witness for the codomain fibration equivalence: `Type 0` is nontrivial and
`Arrow.rightFunc : Arrow (Type 0) ⥤ Type 0` is a Grothendieck fibration. -/
theorem Arrow.exists_nontrivial_isFibered_rightFunc :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Nontrivial C),
      (Arrow.rightFunc : Arrow C ⥤ C).IsFibered :=
  ⟨Type 0, inferInstance, nontrivial_type0,
    (Arrow.isFibered_rightFunc_iff_hasPullbacks (C := Type 0)).mpr inferInstance⟩

private lemma walkingCospan_hom_left_eq {X : Limits.WalkingCospan}
    (f : X ⟶ Limits.WalkingCospan.left) : X = Limits.WalkingCospan.left := by
  cases f
  rfl

private lemma walkingCospan_hom_right_eq {X : Limits.WalkingCospan}
    (f : X ⟶ Limits.WalkingCospan.right) : X = Limits.WalkingCospan.right := by
  cases f
  rfl

/-- Negative non-tautology witness for the codomain fibration converse: the nontrivial small
category `Limits.WalkingCospan` lacks the pullback of its two cospan legs, hence
`Arrow.rightFunc : Arrow WalkingCospan ⥤ WalkingCospan` is not even prefibered. -/
theorem Arrow.exists_nontrivial_not_isPreFibered_rightFunc :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C),
      ¬ (Arrow.rightFunc : Arrow C ⥤ C).IsPreFibered := by
  refine ⟨Limits.WalkingCospan, inferInstance,
    ⟨Limits.WalkingCospan.left, Limits.WalkingCospan.right, fun h ↦ by cases h⟩,
    fun hpre ↦ ?_⟩
  have hpb : Limits.HasPullbacks Limits.WalkingCospan :=
    (Arrow.isPreFibered_rightFunc_iff_hasPullbacks (C := Limits.WalkingCospan)).mp hpre
  have h1 := walkingCospan_hom_left_eq
    (Limits.pullback.fst Limits.WalkingCospan.Hom.inl Limits.WalkingCospan.Hom.inr)
  have h2 := walkingCospan_hom_right_eq
    (Limits.pullback.snd Limits.WalkingCospan.Hom.inl Limits.WalkingCospan.Hom.inr)
  cases h1.symm.trans h2

end Witnesses

end CategoryTheory
