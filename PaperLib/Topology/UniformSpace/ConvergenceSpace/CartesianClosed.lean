module

public import PaperLib.Topology.UniformSpace.ConvergenceSpace.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# The Symmetric Cartesian Closed Category of Convergence Spaces

This module defines the bundled category `PaperLib.CategoryTheory.ConvCat` of filter convergence
spaces and continuous maps, constructs its faithful forgetful functor to `Type u` and the full and
faithful neighborhood-convergence embedding `PaperLib.CategoryTheory.ConvCat.fromTopCat` from
`TopCat`, establishes its symmetric cartesian closed structure (`CartesianMonoidalCategory`,
`SymmetricCategory`, and `MonoidalClosed`) via continuous convergence on internal hom function
spaces, and proves representability of its forgetful functor by the monoidal unit.

## Main definitions

- `PaperLib.CategoryTheory.ConvCat`, `PaperLib.CategoryTheory.ConvCat.of`,
  `PaperLib.CategoryTheory.ConvCat.forgetFunctor`: the bundled category of convergence spaces and
  its faithful forgetful functor to `Type u`.
- `PaperLib.CategoryTheory.ConvCat.fromTopCat`,
  `PaperLib.CategoryTheory.ConvCat.fromTopCatFullyFaithful`: the full and faithful embedding of
  `TopCat` into `PaperLib.CategoryTheory.ConvCat`.
- `PaperLib.CategoryTheory.ConvCat.instMonoidalCategory`,
  `PaperLib.CategoryTheory.ConvCat.instCartesianMonoidalCategory`,
  `PaperLib.CategoryTheory.ConvCat.instBraidedCategory`,
  `PaperLib.CategoryTheory.ConvCat.instSymmetricCategory`: the symmetric cartesian monoidal
  category structure on `PaperLib.CategoryTheory.ConvCat`.
- `PaperLib.CategoryTheory.ConvCat.ihomFunctor`, `PaperLib.CategoryTheory.ConvCat.ihomUnit`,
  `PaperLib.CategoryTheory.ConvCat.ihomCounit`,
  `PaperLib.CategoryTheory.ConvCat.tensorProductAdjunction`,
  `PaperLib.CategoryTheory.ConvCat.instMonoidalClosed`: the internal hom functor,
  currying/evaluation adjunction, and cartesian closed structure on
  `PaperLib.CategoryTheory.ConvCat`.
- `PaperLib.CategoryTheory.ConvCat.globalElementEquiv`,
  `PaperLib.CategoryTheory.ConvCat.coyonedaTensorUnitIsoForget`: canonical global-element bijection
  and representability of `PaperLib.CategoryTheory.ConvCat.forgetFunctor` by the monoidal unit.

## Main results

- `PaperLib.CategoryTheory.ConvCat.fromTopCatFullyFaithful_preimage_hom_apply`,
  `PaperLib.CategoryTheory.ConvCat.ihomFunctor_map_apply_apply`,
  `PaperLib.CategoryTheory.ConvCat.ihomUnit_app_apply_apply`,
  `PaperLib.CategoryTheory.ConvCat.ihomCounit_app_apply`,
  `PaperLib.CategoryTheory.ConvCat.tensorProductAdjunction_unit`,
  `PaperLib.CategoryTheory.ConvCat.tensorProductAdjunction_counit`,
  `PaperLib.CategoryTheory.ConvCat.globalElementEquiv_symm_apply`: evaluation, currying,
  adjunction, and global-element laws in `PaperLib.CategoryTheory.ConvCat`.

## References

- R. Beattie and H.-P. Butzmann, *Convergence Structures and Applications to Functional Analysis*,
  Springer, 2002, doi:10.1007/978-94-015-9942-9.
- N. Bourbaki, *General Topology*, Springer, 1989 (original 1966),
  doi:10.1007/978-3-642-61703-4.
- L. D. Nel, *Initially structured categories and Cartesian closedness*, Canad. J. Math. **27**
  (1975), 1361–1377, doi:10.4153/cjm-1975-139-9.
- L. D. Nel, *Cartesian closed topological categories*, Lecture Notes in Math. **540** (1976),
  439–451, doi:10.1007/bfb0080870.
-/

public section

section ConvCat

open CategoryTheory MonoidalCategory Limits Opposite

namespace PaperLib.CategoryTheory

/- Bundled category `ConvCat.{u}` fixes carrier universe `u` so `Category.{u} ConvCat.{u}` is
locally `u`-small. -/
universe u

/-- Bundled category `PaperLib.CategoryTheory.ConvCat` of convergence spaces and continuous
maps. -/
structure ConvCat where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The convergence structure on the carrier. -/
  [str : ConvergenceSpace carrier]

attribute [instance] ConvCat.str

namespace ConvCat

/- Global categorical instances on `ConvCat.{u}` equip the bundled category type with its unique
canonical concrete, cartesian monoidal, symmetric, and cartesian closed category structures. -/

/-- Coercion of a bundled convergence space $X$ in `PaperLib.CategoryTheory.ConvCat` to its
underlying carrier type. -/
instance instCoeSort : CoeSort ConvCat.{u} (Type u) :=
  ⟨ConvCat.carrier⟩

/-- Construct a bundled `PaperLib.CategoryTheory.ConvCat` object from a type equipped with a
`PaperLib.ConvergenceSpace` instance. -/
abbrev of (X : Type u) [ConvergenceSpace X] : ConvCat.{u} :=
  ⟨X⟩

/-- Category structure on `PaperLib.CategoryTheory.ConvCat` whose morphisms are bundled continuous
maps (`PaperLib.ConvergenceSpace.ContinuousMap`) of convergence spaces. -/
instance category : Category.{u} ConvCat.{u} where
  Hom X Y := ConvergenceSpace.ContinuousMap X Y
  id X := ⟨id, ConvergenceSpace.IsContinuous.id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isContinuous_toFun.comp f.isContinuous_toFun⟩

/- Global `FunLike` instance on `X ⟶ Y` for `X Y : ConvCat.{u}`: safe because `Quiver.Hom` on
`ConvCat` delegates definitionally to `ConvergenceSpace.ContinuousMap`'s `FunLike` instance. -/
/-- Morphisms in `PaperLib.CategoryTheory.ConvCat` coerce to functions between carrier types. -/
instance instFunLike (X Y : ConvCat.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (ConvergenceSpace.ContinuousMap X Y) X Y)

/-- Coercing the identity morphism of an object $X$ in `CategoryTheory.ConvCat` to a function
yields the identity function `id` on $X$. -/
@[simp, defeq, grind =]
lemma coe_id (X : ConvCat.{u}) : ⇑(𝟙 X : X ⟶ X) = id :=
  rfl

/-- Coercing the composite of morphisms $f : X \to Y$ and $g : Y \to Z$ in
`CategoryTheory.ConvCat` to a function yields the composite function $g \circ f$. -/
@[simp, defeq, grind =]
lemma coe_comp {X Y Z : ConvCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ⇑(f ≫ g) = ⇑g ∘ ⇑f :=
  rfl

/-- Two morphisms in `CategoryTheory.ConvCat` are equal if they agree pointwise on the underlying
carrier. -/
@[ext]
lemma hom_ext {X Y : ConvCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f.toFun x = g.toFun x) :
    f = g := by
  apply ConvergenceSpace.ContinuousMap.ext
  ext x
  exact h x

/-- The faithful forgetful functor from `PaperLib.CategoryTheory.ConvCat` to the category of types
in universe $u$. -/
@[expose, simps]
def forgetFunctor : ConvCat.{u} ⥤ Type u where
  obj X := X
  map f := ↾f.toFun

/-- Unfolding equation for `PaperLib.CategoryTheory.ConvCat.forgetFunctor`. -/
lemma forgetFunctor_def :
    forgetFunctor.{u} =
      { obj := fun X ↦ X
        map := fun f ↦ ↾f.toFun } :=
  rfl

/-- The forgetful functor `PaperLib.CategoryTheory.ConvCat.forgetFunctor` satisfies
`CategoryTheory.Functor.Faithful`. -/
instance : forgetFunctor.{u}.Faithful where
  map_injective {X Y} f g h := by
    ext x
    exact ConcreteCategory.congr_hom h x

/-- The canonical functor from `TopCat` to `PaperLib.CategoryTheory.ConvCat` equipping each
topological space with `PaperLib.ConvergenceSpace.ofTopologicalSpace`. -/
@[expose, simps]
def fromTopCat : TopCat.{u} ⥤ ConvCat.{u} where
  obj T := @ConvCat.of T (ConvergenceSpace.ofTopologicalSpace T)
  map {T₁ T₂} f :=
    @ConvergenceSpace.ContinuousMap.mk T₁ T₂
      (ConvergenceSpace.ofTopologicalSpace T₁) (ConvergenceSpace.ofTopologicalSpace T₂)
      f ((ConvergenceSpace.isContinuous_ofTopologicalSpace_iff f).mpr f.hom.continuous)

/-- Unfolding equation for `PaperLib.CategoryTheory.ConvCat.fromTopCat`. -/
lemma fromTopCat_def :
    fromTopCat.{u} =
      { obj := fun T ↦ @ConvCat.of T (ConvergenceSpace.ofTopologicalSpace T)
        map := fun {T₁ T₂} f ↦
          @ConvergenceSpace.ContinuousMap.mk T₁ T₂
            (ConvergenceSpace.ofTopologicalSpace T₁) (ConvergenceSpace.ofTopologicalSpace T₂)
            f ((ConvergenceSpace.isContinuous_ofTopologicalSpace_iff f).mpr f.hom.continuous) } :=
  rfl

/-- Witness of `CategoryTheory.Functor.FullyFaithful` for
`PaperLib.CategoryTheory.ConvCat.fromTopCat`, embedding `TopCat` as a full subcategory of
`PaperLib.CategoryTheory.ConvCat`. -/
@[expose] def fromTopCatFullyFaithful : fromTopCat.{u}.FullyFaithful where
  preimage {T₁ T₂} f := TopCat.ofHom
    ⟨f.toFun, (ConvergenceSpace.isContinuous_ofTopologicalSpace_iff
      (T₁ := T₁) (T₂ := T₂) f.toFun).mp f.isContinuous_toFun⟩

/-- Unfolding equation for `CategoryTheory.ConvCat.fromTopCatFullyFaithful`. -/
lemma fromTopCatFullyFaithful_def :
    fromTopCatFullyFaithful.{u} =
      { preimage := fun {T₁ T₂} f ↦ TopCat.ofHom
          ⟨f.toFun, (ConvergenceSpace.isContinuous_ofTopologicalSpace_iff
            (T₁ := T₁) (T₂ := T₂) f.toFun).mp f.isContinuous_toFun⟩ } :=
  rfl

/-- Unfolding equation for the morphism preimage of
`CategoryTheory.ConvCat.fromTopCatFullyFaithful`. -/
lemma fromTopCatFullyFaithful_preimage_def {T₁ T₂ : TopCat.{u}}
    (f : fromTopCat.{u}.obj T₁ ⟶ fromTopCat.{u}.obj T₂) :
    fromTopCatFullyFaithful.{u}.preimage f =
      TopCat.ofHom (X := T₁) (Y := T₂)
        ⟨f.toFun, (ConvergenceSpace.isContinuous_ofTopologicalSpace_iff
          (T₁ := T₁) (T₂ := T₂) f.toFun).mp f.isContinuous_toFun⟩ :=
  rfl

/-- Evaluating the underlying continuous map of the `TopCat` morphism preimage under
`CategoryTheory.ConvCat.fromTopCatFullyFaithful` of $f$ at $x \in T_1$ agrees with evaluating $f$
at $x$. -/
@[simp, grind =]
lemma fromTopCatFullyFaithful_preimage_hom_apply {T₁ T₂ : TopCat.{u}}
    (f : fromTopCat.{u}.obj T₁ ⟶ fromTopCat.{u}.obj T₂) (x : T₁) :
    (fromTopCatFullyFaithful.{u}.preimage f).hom x = f.toFun x :=
  rfl

/-- The canonical functor `CategoryTheory.ConvCat.fromTopCat` from `TopCat` to
`CategoryTheory.ConvCat` satisfies `CategoryTheory.Functor.Full`. -/
instance : fromTopCat.{u}.Full :=
  fromTopCatFullyFaithful.full

/-- The canonical functor `CategoryTheory.ConvCat.fromTopCat` from `TopCat` to
`CategoryTheory.ConvCat` satisfies `CategoryTheory.Functor.Faithful`. -/
instance : fromTopCat.{u}.Faithful :=
  fromTopCatFullyFaithful.faithful

/-- Monoidal (`CategoryTheory.MonoidalCategory`) structure on `CategoryTheory.ConvCat` given by
binary products $X \times Y$ and terminal object `ULift` of `PUnit`. -/
instance instMonoidalCategory : MonoidalCategory ConvCat.{u} where
  tensorObj X Y := ConvCat.of (X × Y)
  whiskerLeft X {Y₁ Y₂} f := ⟨fun p : X × Y₁ ↦ (p.1, f.toFun p.2),
    ConvergenceSpace.IsContinuous.id.prodMap f.isContinuous_toFun⟩
  whiskerRight {X₁ X₂} f Y := ⟨fun p : X₁ × Y ↦ (f.toFun p.1, p.2),
    f.isContinuous_toFun.prodMap ConvergenceSpace.IsContinuous.id⟩
  tensorHom f g := ⟨fun p ↦ (f.toFun p.1, g.toFun p.2),
    f.isContinuous_toFun.prodMap g.isContinuous_toFun⟩
  tensorUnit := ConvCat.of (ULift.{u} PUnit)
  associator X Y Z :=
    { hom := ⟨Equiv.prodAssoc X Y Z,
        (ConvergenceSpace.isContinuous_fst.comp ConvergenceSpace.isContinuous_fst).prodMk
          ((ConvergenceSpace.isContinuous_snd.comp ConvergenceSpace.isContinuous_fst).prodMk
            ConvergenceSpace.isContinuous_snd)⟩
      inv := ⟨(Equiv.prodAssoc X Y Z).symm,
        (ConvergenceSpace.isContinuous_fst.prodMk
          (ConvergenceSpace.isContinuous_fst.comp ConvergenceSpace.isContinuous_snd)).prodMk
          (ConvergenceSpace.isContinuous_snd.comp ConvergenceSpace.isContinuous_snd)⟩ }
  leftUnitor X :=
    { hom := ⟨fun p ↦ p.2, ConvergenceSpace.isContinuous_snd⟩
      inv := ⟨fun x : X ↦ (ULift.up PUnit.unit, x),
        (ConvergenceSpace.isContinuous_const (ULift.up PUnit.unit)).prodMk
          ConvergenceSpace.IsContinuous.id⟩ }
  rightUnitor X :=
    { hom := ⟨fun p ↦ p.1, ConvergenceSpace.isContinuous_fst⟩
      inv := ⟨fun x : X ↦ (x, ULift.up PUnit.unit),
        ConvergenceSpace.IsContinuous.id.prodMk
          (ConvergenceSpace.isContinuous_const (ULift.up PUnit.unit))⟩ }

/-- The underlying carrier type of the monoidal product $X \otimes Y$ in
`PaperLib.CategoryTheory.ConvCat` is the Cartesian product type $X \times Y$. -/
@[simp, grind =]
lemma tensorObj_carrier (X Y : ConvCat.{u}) : (X ⊗ Y : ConvCat.{u}).carrier = (X × Y) :=
  rfl

/-- Cartesian monoidal (`CategoryTheory.CartesianMonoidalCategory`) structure on
`PaperLib.CategoryTheory.ConvCat` witnessing that `ULift` of `PUnit` is terminal and $X \times Y$
is the categorical binary product. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory ConvCat.{u} where
  isTerminalTensorUnit :=
    IsTerminal.ofUniqueHom
      (fun X ↦ ⟨fun _ ↦ ULift.up PUnit.unit,
        ConvergenceSpace.isContinuous_const (ULift.up PUnit.unit)⟩)
      (fun _ _ ↦ by ext; rfl)
  fst X Y := ⟨fun p ↦ p.1, ConvergenceSpace.isContinuous_fst⟩
  snd X Y := ⟨fun p ↦ p.2, ConvergenceSpace.isContinuous_snd⟩
  tensorProductIsBinaryProduct X Y :=
    BinaryFan.IsLimit.mk _
      (fun {T} f g ↦ ⟨fun t : T ↦ (f.toFun t, g.toFun t),
        f.isContinuous_toFun.prodMk g.isContinuous_toFun⟩)
      (fun _ _ ↦ by ext; rfl)
      (fun _ _ ↦ by ext; rfl)
      (fun {T} f g m hf hg ↦ by
        ext t
        exact Prod.ext (congr_arg (fun k : T ⟶ X ↦ k.toFun t) hf)
          (congr_arg (fun k : T ⟶ Y ↦ k.toFun t) hg))

/-- Braided monoidal (`CategoryTheory.BraidedCategory`) structure on
`PaperLib.CategoryTheory.ConvCat` induced by its cartesian monoidal structure. -/
instance instBraidedCategory : BraidedCategory ConvCat.{u} :=
  .ofCartesianMonoidalCategory

/-- Symmetric monoidal (`CategoryTheory.SymmetricCategory`) structure on
`PaperLib.CategoryTheory.ConvCat` induced by its cartesian monoidal structure. -/
instance instSymmetricCategory : SymmetricCategory ConvCat.{u} :=
  CartesianMonoidalCategory.toSymmetricCategory

/-- Internal hom functor `PaperLib.CategoryTheory.ConvCat.ihomFunctor` on
`PaperLib.CategoryTheory.ConvCat` sending $Y$ to `PaperLib.ConvergenceSpace.ContinuousMap` from
$X$ to $Y$ equipped with continuous convergence. -/
@[expose] def ihomFunctor (X : ConvCat.{u}) : ConvCat.{u} ⥤ ConvCat.{u} where
  obj Y := ConvCat.of (ConvergenceSpace.ContinuousMap X Y)
  map {Y₁ Y₂} g :=
    ⟨fun f : ConvergenceSpace.ContinuousMap X Y₁ ↦
      ⟨g.toFun ∘ f.toFun, g.isContinuous_toFun.comp f.isContinuous_toFun⟩,
      ConvergenceSpace.isContinuous_postcomp g⟩

/-- Unfolding equation for `PaperLib.CategoryTheory.ConvCat.ihomFunctor`. -/
lemma ihomFunctor_def (X : ConvCat.{u}) :
    ihomFunctor X =
      { obj := fun Y ↦ ConvCat.of (ConvergenceSpace.ContinuousMap X Y)
        map := fun {Y₁ Y₂} g ↦
          ⟨fun f : ConvergenceSpace.ContinuousMap X Y₁ ↦
            ⟨g.toFun ∘ f.toFun, g.isContinuous_toFun.comp f.isContinuous_toFun⟩,
            ConvergenceSpace.isContinuous_postcomp g⟩ } :=
  rfl

/-- Unfolding equation for the object action of `PaperLib.CategoryTheory.ConvCat.ihomFunctor`. -/
lemma ihomFunctor_obj_def (X Y : ConvCat.{u}) :
    (ihomFunctor X).obj Y = ConvCat.of (ConvergenceSpace.ContinuousMap X Y) :=
  rfl

/-- The underlying carrier type of the internal hom object of $X$ and $Y$ given by
`PaperLib.CategoryTheory.ConvCat.ihomFunctor` is `PaperLib.ConvergenceSpace.ContinuousMap` from
$X$ to $Y$. -/
@[simp, grind =]
lemma ihomFunctor_obj_carrier (X Y : ConvCat.{u}) :
    ((ihomFunctor X).obj Y).carrier = ConvergenceSpace.ContinuousMap X Y :=
  rfl

/- Global `FunLike` instance on `((ihomFunctor X).obj Y)` (keyed on the fresh nominal functor
`ConvCat.ihomFunctor`): delegates definitionally to `ConvergenceSpace.ContinuousMap.instFunLike`
without unfolding semireducible `ihomFunctor` during `implicit`-transparency `simp` matching. -/
/-- Elements of the internal hom object of `PaperLib.CategoryTheory.ConvCat` given by
`PaperLib.CategoryTheory.ConvCat.ihomFunctor` coerce to functions $X \to Y$. -/
instance instFunLikeIhomFunctorObj (X Y : ConvCat.{u}) :
    FunLike ((ihomFunctor X).obj Y) X Y :=
  inferInstanceAs (FunLike (ConvergenceSpace.ContinuousMap X Y) X Y)

/-- On morphisms $g : Y_1 \to Y_2$ in `PaperLib.CategoryTheory.ConvCat`, the internal hom functor
`PaperLib.CategoryTheory.ConvCat.ihomFunctor` acts by postcomposition, sending $f$ and $x \in X$ to
$g(f(x))$. -/
@[simp, grind =]
lemma ihomFunctor_map_apply_apply (X : ConvCat.{u}) {Y₁ Y₂ : ConvCat.{u}} (g : Y₁ ⟶ Y₂)
    (f : (ihomFunctor X).obj Y₁) (x : X) :
    dsimp% (((ihomFunctor X).map g) f) x = g (f x) :=
  rfl

/-- Canonical currying unit natural transformation from the identity functor on
`PaperLib.CategoryTheory.ConvCat` to the composite of `CategoryTheory.MonoidalCategory.tensorLeft`
and `PaperLib.CategoryTheory.ConvCat.ihomFunctor`. -/
@[expose] def ihomUnit (X : ConvCat.{u}) :
    𝟭 ConvCat.{u} ⟶ tensorLeft X ⋙ ihomFunctor X where
  app Z := ⟨fun z : Z ↦
    ⟨fun x : X ↦ (x, z),
      ConvergenceSpace.IsContinuous.id.prodMk (ConvergenceSpace.isContinuous_const z)⟩,
    ConvergenceSpace.isContinuous_curry ConvergenceSpace.IsContinuous.id⟩

/-- Unfolding equation for `PaperLib.CategoryTheory.ConvCat.ihomUnit`. -/
lemma ihomUnit_def (X : ConvCat.{u}) :
    ihomUnit X =
      { app := fun Z ↦ ⟨fun z : Z ↦
          ⟨fun x : X ↦ (x, z),
            ConvergenceSpace.IsContinuous.id.prodMk (ConvergenceSpace.isContinuous_const z)⟩,
          ConvergenceSpace.isContinuous_curry ConvergenceSpace.IsContinuous.id⟩ } :=
  rfl

/-- Unfolding equation for the components of `PaperLib.CategoryTheory.ConvCat.ihomUnit`. -/
lemma ihomUnit_app_def (X Z : ConvCat.{u}) :
    (ihomUnit X).app Z = ⟨fun z : Z ↦
      ⟨fun x : X ↦ (x, z),
        ConvergenceSpace.IsContinuous.id.prodMk (ConvergenceSpace.isContinuous_const z)⟩,
      ConvergenceSpace.isContinuous_curry ConvergenceSpace.IsContinuous.id⟩ :=
  rfl

/-- Applying the $Z$-component of the currying unit `PaperLib.CategoryTheory.ConvCat.ihomUnit` at
$X$ to $z \in Z$ and $x \in X$ produces the pair $(x, z)$. -/
@[simp, grind =]
lemma ihomUnit_app_apply_apply (X Z : ConvCat.{u}) (z : Z) (x : X) :
    (dsimp% ((ihomUnit X).app Z) z) x = (x, z) :=
  rfl

/-- Canonical evaluation counit natural transformation from the composite of
`PaperLib.CategoryTheory.ConvCat.ihomFunctor` and `CategoryTheory.MonoidalCategory.tensorLeft` to
the identity functor on `PaperLib.CategoryTheory.ConvCat`. -/
@[expose] def ihomCounit (X : ConvCat.{u}) :
    ihomFunctor X ⋙ tensorLeft X ⟶ 𝟭 ConvCat.{u} where
  app Y := ⟨fun p : X × ConvergenceSpace.ContinuousMap X Y ↦ p.2.toFun p.1,
    ConvergenceSpace.isContinuous_eval⟩

/-- Unfolding equation for `PaperLib.CategoryTheory.ConvCat.ihomCounit`. -/
lemma ihomCounit_def (X : ConvCat.{u}) :
    ihomCounit X =
      { app := fun Y ↦ ⟨fun p : X × ConvergenceSpace.ContinuousMap X Y ↦ p.2.toFun p.1,
          ConvergenceSpace.isContinuous_eval⟩ } :=
  rfl

/-- Unfolding equation for the components of `PaperLib.CategoryTheory.ConvCat.ihomCounit`. -/
lemma ihomCounit_app_def (X Y : ConvCat.{u}) :
    (ihomCounit X).app Y =
      ⟨fun p : X × ConvergenceSpace.ContinuousMap X Y ↦ p.2.toFun p.1,
        ConvergenceSpace.isContinuous_eval⟩ :=
  rfl

/-- Applying the $Y$-component of the evaluation counit `PaperLib.CategoryTheory.ConvCat.ihomCounit`
at $X$ to a pair $p$ evaluates its second coordinate at its first coordinate. -/
@[simp, grind =]
lemma ihomCounit_app_apply (X Y : ConvCat.{u}) (p : (X ⊗ (ihomFunctor X).obj Y : ConvCat.{u})) :
    dsimp% ((ihomCounit X).app Y) p = p.2 p.1 :=
  rfl

/-- Tensor-hom adjunction $X \otimes - \dashv [X, -]$ between
`CategoryTheory.MonoidalCategory.tensorLeft` and `PaperLib.CategoryTheory.ConvCat.ihomFunctor` on
`PaperLib.CategoryTheory.ConvCat`. -/
@[expose] def tensorProductAdjunction (X : ConvCat.{u}) :
    tensorLeft X ⊣ ihomFunctor X where
  unit := ihomUnit X
  counit := ihomCounit X

/-- Unfolding equation for `PaperLib.CategoryTheory.ConvCat.tensorProductAdjunction`. -/
lemma tensorProductAdjunction_def (X : ConvCat.{u}) :
    tensorProductAdjunction X =
      { unit := ihomUnit X
        counit := ihomCounit X } :=
  rfl

/-- The unit of `PaperLib.CategoryTheory.ConvCat.tensorProductAdjunction` at $X$ is
`PaperLib.CategoryTheory.ConvCat.ihomUnit` at $X$. -/
@[simp, grind =]
lemma tensorProductAdjunction_unit (X : ConvCat.{u}) :
    (tensorProductAdjunction X).unit = ihomUnit X :=
  rfl

/-- The counit of `PaperLib.CategoryTheory.ConvCat.tensorProductAdjunction` at $X$ is
`PaperLib.CategoryTheory.ConvCat.ihomCounit` at $X$. -/
@[simp, grind =]
lemma tensorProductAdjunction_counit (X : ConvCat.{u}) :
    (tensorProductAdjunction X).counit = ihomCounit X :=
  rfl

/-- Cartesian closed (`CategoryTheory.MonoidalClosed`) structure on
`PaperLib.CategoryTheory.ConvCat`. -/
instance instMonoidalClosed : MonoidalClosed ConvCat.{u} where
  closed X :=
    { rightAdj := ihomFunctor X
      adj := tensorProductAdjunction X }

/-- Canonical bijection $(\mathbf{1} \to X) \simeq X$ for an object $X$ of
`PaperLib.CategoryTheory.ConvCat`, evaluating a global element at the unique point of `ULift` of
`PUnit` and sending $x \in X$ to the constant continuous map. -/
@[expose] def globalElementEquiv (X : ConvCat.{u}) : (𝟙_ ConvCat.{u} ⟶ X) ≃ X where
  toFun f := f.toFun (ULift.up PUnit.unit)
  invFun x := ⟨fun _ ↦ x, ConvergenceSpace.isContinuous_const x⟩
  left_inv f := by
    ext ⟨⟨⟩⟩
    rfl
  right_inv _ := rfl

/-- Unfolding equation for `PaperLib.CategoryTheory.ConvCat.globalElementEquiv`. -/
lemma globalElementEquiv_def (X : ConvCat.{u}) :
    globalElementEquiv X =
      { toFun := fun f ↦ f.toFun (ULift.up PUnit.unit)
        invFun := fun x ↦ ⟨fun _ ↦ x, ConvergenceSpace.isContinuous_const x⟩
        left_inv := fun f ↦ by ext ⟨⟨⟩⟩; rfl
        right_inv := fun _ ↦ rfl } :=
  rfl

/-- Applying `PaperLib.CategoryTheory.ConvCat.globalElementEquiv` to a global element
$f : \mathbf{1} \to X$ evaluates $f$ at the unique element `ULift.up PUnit.unit` of the monoidal
unit. -/
@[simp, grind =]
lemma globalElementEquiv_apply (X : ConvCat.{u}) (f : 𝟙_ ConvCat.{u} ⟶ X) :
    globalElementEquiv X f = f (ULift.up PUnit.unit) :=
  rfl

/-- The inverse of `PaperLib.CategoryTheory.ConvCat.globalElementEquiv` sends $x \in X$ to the
constant morphism from the monoidal unit taking every $u$ to $x$. -/
@[simp, grind =]
lemma globalElementEquiv_symm_apply (X : ConvCat.{u}) (x : X) (u : 𝟙_ ConvCat.{u}) :
    (globalElementEquiv X).symm x u = x :=
  rfl

/-- Canonical natural isomorphism between the global elements functor (represented via
`CategoryTheory.coyoneda` by the monoidal unit $\mathbf{1}$) on `PaperLib.CategoryTheory.ConvCat`
and `PaperLib.CategoryTheory.ConvCat.forgetFunctor`. -/
@[expose] def coyonedaTensorUnitIsoForget :
    coyoneda.obj (op (𝟙_ ConvCat.{u})) ≅ forgetFunctor.{u} :=
  NatIso.ofComponents
    (fun X ↦ (globalElementEquiv X).toIso)
    (fun {X Y} _ ↦ by
      ext (f : 𝟙_ ConvCat.{u} ⟶ X)
      rfl)

/-- Unfolding equation for `PaperLib.CategoryTheory.ConvCat.coyonedaTensorUnitIsoForget`. -/
lemma coyonedaTensorUnitIsoForget_def :
    coyonedaTensorUnitIsoForget.{u} =
      NatIso.ofComponents
        (fun X ↦ (globalElementEquiv X).toIso)
        (fun {X Y} _ ↦ by ext (f : 𝟙_ ConvCat.{u} ⟶ X); rfl) :=
  rfl

/-- The forward $X$-component of `PaperLib.CategoryTheory.ConvCat.coyonedaTensorUnitIsoForget` is
the forward morphism of the isomorphism induced by
`PaperLib.CategoryTheory.ConvCat.globalElementEquiv` at $X$. -/
@[simp, grind =]
lemma coyonedaTensorUnitIsoForget_hom_app (X : ConvCat.{u}) :
    coyonedaTensorUnitIsoForget.{u}.hom.app X = (globalElementEquiv X).toIso.hom :=
  rfl

/-- The inverse $X$-component of `PaperLib.CategoryTheory.ConvCat.coyonedaTensorUnitIsoForget` is
the inverse morphism of the isomorphism induced by
`PaperLib.CategoryTheory.ConvCat.globalElementEquiv` at $X$. -/
@[simp, grind =]
lemma coyonedaTensorUnitIsoForget_inv_app (X : ConvCat.{u}) :
    coyonedaTensorUnitIsoForget.{u}.inv.app X = (globalElementEquiv X).toIso.inv :=
  rfl

/-- The global elements functor on `PaperLib.CategoryTheory.ConvCat`, represented via
`CategoryTheory.coyoneda` by the monoidal unit $\mathbf{1}$, satisfies
`CategoryTheory.Functor.Faithful`, witnessing well-pointedness. -/
instance : (coyoneda.obj (op (𝟙_ ConvCat.{u}))).Faithful :=
  Functor.Faithful.of_iso coyonedaTensorUnitIsoForget.{u}.symm

end ConvCat

end PaperLib.CategoryTheory

end ConvCat
