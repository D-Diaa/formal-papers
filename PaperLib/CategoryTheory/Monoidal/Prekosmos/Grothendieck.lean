module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction

/-!
# Grothendieck Prekosmoi

This module formalizes the foundational 2-categorical framework of Grothendieck prekosmoi,
their morphisms, monoidal 2-morphisms, the projection formula, the morphism lexicon
(connected, locally connected, étale, surjective, and embedding morphisms), the pseudoslice
of Grothendieck `K`-prekosmoi, fiber points, Grothendieck `K`-categories, and fundamental
morphisms.

All definitions are universe-polymorphic and proved under standard Lean axioms.

## Main Definitions

* `CategoryTheory.GrothendieckPrekosmos`: a symmetric monoidal category admitting all
  coreflexive equalizers.
* `CategoryTheory.GrothendieckMorphism`: a morphism `T' ⟶ T` of Grothendieck prekosmoi,
  oriented in the direction of the right adjoint `pushforward` (`f_*`), with strong symmetric
  monoidal left adjoint `pullback` (`f^*`).
* `CategoryTheory.GrothendieckPrekosmosTrans`: a monoidal natural transformation between
  pullback functors, equipping `GrothendieckPrekosmos` with a `Bicategory` structure.
* `CategoryTheory.GrothendieckMorphism.projFormula`: the canonical projection-formula
  morphism `Z ⊗ f_* X' ⟶ f_* (f^* Z ⊗ X')`.
* `CategoryTheory.GrothendieckMorphism.IsConnected`, `IsLocallyConnected`, `IsEtale`,
  `IsSurjective`, `IsEmbedding`: the basic morphism lexicon.
* `CategoryTheory.GrothendieckOver`: Grothendieck `K`-prekosmoi (objects over `K`), together
  with 1-morphisms `GrothendieckOver.Hom` and 2-morphisms `GrothendieckOver.TwoHom`.
* `CategoryTheory.GrothendieckFiberPoint`, `IsGrothendieckCategory`,
  `PointedGrothendieckCategory`, `GrothendieckOver.Hom.IsFundamental`: fiber points,
  Grothendieck `K`-categories, and fundamental morphisms.
-/

public section

universe u v u' v' u'' v'' u''' v'''

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-! ### Grothendieck prekosmoi -/

/-- A Grothendieck prekosmos is a symmetric monoidal category admitting all coreflexive
equalizers. -/
structure GrothendieckPrekosmos : Type (max (u + 1) (v + 1)) where
  /-- The underlying type of objects. -/
  obj : Type u
  /-- The category structure on `obj`. -/
  [instCategory : Category.{v} obj]
  /-- The monoidal category structure on `obj`. -/
  [instMonoidal : MonoidalCategory.{v} obj]
  /-- The symmetric braiding on `obj`. -/
  [instSymmetric : SymmetricCategory.{v} obj]
  /-- Existence of coreflexive equalizers in `obj`. -/
  [instHasCoreflexiveEqualizers : Limits.HasCoreflexiveEqualizers obj]

attribute [instance] GrothendieckPrekosmos.instCategory
  GrothendieckPrekosmos.instMonoidal
  GrothendieckPrekosmos.instSymmetric
  GrothendieckPrekosmos.instHasCoreflexiveEqualizers

namespace GrothendieckPrekosmos

/-- The canonical Grothendieck prekosmos of types in universe `u`, equipped with the cartesian
symmetric monoidal structure. -/
@[expose]
def ofType : GrothendieckPrekosmos.{u + 1, u} where
  obj := Type u
  instCategory := inferInstance
  instMonoidal := typesCartesianMonoidalCategory.toMonoidalCategory
  instSymmetric := inferInstance
  instHasCoreflexiveEqualizers := inferInstance

theorem ofType_def :
    ofType.{u} =
      { obj := Type u, instCategory := inferInstance
        instMonoidal := typesCartesianMonoidalCategory.toMonoidalCategory
        instSymmetric := inferInstance, instHasCoreflexiveEqualizers := inferInstance } := rfl

@[simp] theorem ofType_obj : (ofType.{u}).obj = Type u := rfl

/-- The terminal Grothendieck prekosmos on `Discrete PUnit.{u + 1}`. -/
@[expose]
def ofPUnit : GrothendieckPrekosmos.{u, u} where
  obj := Discrete PUnit.{u + 1}
  instCategory := inferInstance
  instMonoidal := inferInstance
  instSymmetric :=
    { toBraidedCategory := inferInstance
      symmetry := fun _ _ => Subsingleton.elim _ _ }
  instHasCoreflexiveEqualizers :=
    { has_eq := fun A _ _ _ _ =>
        ⟨⟨{ cone := Limits.Fork.ofι (𝟙 A) (Subsingleton.elim _ _)
            isLimit := Limits.Fork.IsLimit.mk _
              (fun s => eqToHom (Subsingleton.elim s.pt A))
              (fun _ => Subsingleton.elim _ _)
              (fun _ _ _ => Subsingleton.elim _ _) }⟩⟩ }

@[simp] theorem ofPUnit_obj : (ofPUnit.{u}).obj = Discrete PUnit.{u + 1} := rfl

end GrothendieckPrekosmos

/-! ### Morphisms of Grothendieck prekosmoi -/

/-- A morphism of Grothendieck prekosmoi `T' ⟶ T`, oriented in the direction of the right
adjoint `pushforward` (`f_* : T' ⥤ T`), with strong symmetric monoidal left adjoint
`pullback` (`f^* : T ⥤ T'`). -/
structure GrothendieckMorphism (T' : GrothendieckPrekosmos.{u', v'})
    (T : GrothendieckPrekosmos.{u, v}) : Type (max u v u' v') where
  /-- The pullback (inverse image) functor `f^* : T ⥤ T'`. -/
  pullback : T.obj ⥤ T'.obj
  /-- The pushforward (direct image) functor `f_* : T' ⥤ T`. -/
  pushforward : T'.obj ⥤ T.obj
  /-- The adjunction `f^* ⊣ f_*`. -/
  adj : pullback ⊣ pushforward
  /-- The strong symmetric (braided) monoidal structure on `f^*`. -/
  [instBraidedPullback : pullback.Braided]

attribute [instance] GrothendieckMorphism.instBraidedPullback

namespace GrothendieckMorphism

variable {T'' : GrothendieckPrekosmos.{u'', v''}}
variable {T' : GrothendieckPrekosmos.{u', v'}}
variable {T : GrothendieckPrekosmos.{u, v}}

/-- The doctrinal lax monoidal structure on the pushforward `f_*` induced by `f^* ⊣ f_*`. -/
@[expose, instance_reducible]
def pushforwardLaxMonoidal (f : GrothendieckMorphism T' T) : f.pushforward.LaxMonoidal :=
  f.adj.rightAdjointLaxMonoidal

theorem pushforwardLaxMonoidal_def (f : GrothendieckMorphism T' T) :
    f.pushforwardLaxMonoidal = f.adj.rightAdjointLaxMonoidal := rfl

/-- The adjunction `f^* ⊣ f_*` is monoidal with respect to `f.pushforwardLaxMonoidal`. -/
theorem isMonoidal_adj (f : GrothendieckMorphism T' T) :
    let _ := f.pushforwardLaxMonoidal
    f.adj.IsMonoidal := by
  let _ := f.pushforwardLaxMonoidal
  change let _ := f.adj.rightAdjointLaxMonoidal; f.adj.IsMonoidal
  infer_instance

/-- The doctrinal lax braided structure on `f_*` induced by the braided pullback `f^*`. -/
@[expose, instance_reducible]
def pushforwardLaxBraided (f : GrothendieckMorphism T' T) : f.pushforward.LaxBraided :=
  let _ := f.pushforwardLaxMonoidal
  have _ : f.adj.IsMonoidal := f.isMonoidal_adj
  f.adj.rightAdjointLaxBraided

theorem pushforwardLaxBraided_toLaxMonoidal (f : GrothendieckMorphism T' T) :
    f.pushforwardLaxBraided.toLaxMonoidal = f.pushforwardLaxMonoidal := by
  let _ := f.pushforwardLaxMonoidal
  have _ : f.adj.IsMonoidal := f.isMonoidal_adj
  exact f.adj.rightAdjointLaxBraided_toLaxMonoidal

/-- The identity morphism on a Grothendieck prekosmos. -/
@[expose]
def id (T : GrothendieckPrekosmos.{u, v}) : GrothendieckMorphism T T where
  pullback := 𝟭 T.obj
  pushforward := 𝟭 T.obj
  adj := Adjunction.id
  instBraidedPullback := inferInstance

theorem id_def (T : GrothendieckPrekosmos.{u, v}) :
    id T = { pullback := 𝟭 T.obj, pushforward := 𝟭 T.obj, adj := Adjunction.id
             instBraidedPullback := inferInstance } := rfl

@[simp] theorem id_pullback (T : GrothendieckPrekosmos.{u, v}) : (id T).pullback = 𝟭 T.obj := rfl

@[simp] theorem id_pushforward (T : GrothendieckPrekosmos.{u, v}) :
    (id T).pushforward = 𝟭 T.obj := rfl

@[simp] theorem id_adj (T : GrothendieckPrekosmos.{u, v}) : (id T).adj = Adjunction.id := rfl

/-- Composition of morphisms of Grothendieck prekosmoi: for `f' : T'' ⟶ T'` and `f : T' ⟶ T`,
the composite `f'.comp f : T'' ⟶ T` has pullback `f^* ⋙ (f')^*` and pushforward
`(f')_* ⋙ f_*`. -/
@[expose]
def comp (f' : GrothendieckMorphism T'' T') (f : GrothendieckMorphism T' T) :
    GrothendieckMorphism T'' T where
  pullback := f.pullback ⋙ f'.pullback
  pushforward := f'.pushforward ⋙ f.pushforward
  adj := f.adj.comp f'.adj
  instBraidedPullback := inferInstance

theorem comp_def (f' : GrothendieckMorphism T'' T') (f : GrothendieckMorphism T' T) :
    f'.comp f =
      { pullback := f.pullback ⋙ f'.pullback
        pushforward := f'.pushforward ⋙ f.pushforward
        adj := f.adj.comp f'.adj
        instBraidedPullback := inferInstance } := rfl

@[simp] theorem comp_pullback (f' : GrothendieckMorphism T'' T') (f : GrothendieckMorphism T' T) :
    (f'.comp f).pullback = f.pullback ⋙ f'.pullback := rfl

@[simp] theorem comp_pushforward (f' : GrothendieckMorphism T'' T')
    (f : GrothendieckMorphism T' T) :
    (f'.comp f).pushforward = f'.pushforward ⋙ f.pushforward := rfl

@[simp] theorem comp_adj (f' : GrothendieckMorphism T'' T') (f : GrothendieckMorphism T' T) :
    (f'.comp f).adj = f.adj.comp f'.adj := rfl

end GrothendieckMorphism

/-! ### 2-morphisms and bicategory structure -/

/-- A 2-morphism (Grothendieck transformation) between morphisms `f, g : T' ⟶ T` of Grothendieck
prekosmoi is a monoidal natural transformation `f^* ⟶ g^*` between their pullback functors. -/
@[ext]
structure GrothendieckPrekosmosTrans {T' : GrothendieckPrekosmos.{u', v'}}
    {T : GrothendieckPrekosmos.{u, v}} (f g : GrothendieckMorphism T' T) :
    Type (max u v') where
  /-- The underlying natural transformation `f^* ⟶ g^*`. -/
  hom : f.pullback ⟶ g.pullback
  /-- Monoidality of `hom`. -/
  [instIsMonoidal : NatTrans.IsMonoidal hom]

attribute [instance] GrothendieckPrekosmosTrans.instIsMonoidal

namespace GrothendieckPrekosmosTrans

variable {T''' : GrothendieckPrekosmos.{u''', v'''}}
variable {T'' : GrothendieckPrekosmos.{u'', v''}}
variable {T' : GrothendieckPrekosmos.{u', v'}}
variable {T : GrothendieckPrekosmos.{u, v}}

instance instCategoryGrothendieckMorphism :
    Category.{max u v'} (GrothendieckMorphism T' T) where
  Hom := GrothendieckPrekosmosTrans
  id f := { hom := 𝟙 f.pullback }
  comp α β := { hom := α.hom ≫ β.hom }
  id_comp α := by ext1; exact Category.id_comp α.hom
  comp_id α := by ext1; exact Category.comp_id α.hom
  assoc α β γ := by ext1; exact Category.assoc α.hom β.hom γ.hom

@[simp] theorem id_hom (f : GrothendieckMorphism T' T) :
    (𝟙 f : GrothendieckPrekosmosTrans f f).hom = 𝟙 f.pullback := rfl

@[simp] theorem comp_hom {f g h : GrothendieckMorphism T' T} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

@[ext] theorem hom_ext {f g : GrothendieckMorphism T' T} {α β : f ⟶ g}
    (h : α.hom = β.hom) : α = β := GrothendieckPrekosmosTrans.ext h

@[simp] theorem hom_inv_id_hom_app {f g : GrothendieckMorphism T' T} (e : f ≅ g) (X : T.obj) :
    e.hom.hom.app X ≫ e.inv.hom.app X = 𝟙 (f.pullback.obj X) :=
  congrArg (fun τ => τ.hom.app X) e.hom_inv_id

@[simp] theorem inv_hom_id_hom_app {f g : GrothendieckMorphism T' T} (e : f ≅ g) (X : T.obj) :
    e.inv.hom.app X ≫ e.hom.hom.app X = 𝟙 (g.pullback.obj X) :=
  congrArg (fun τ => τ.hom.app X) e.inv_hom_id

/-- Construct an isomorphism in `GrothendieckMorphism T' T` from a monoidal natural isomorphism
between pullback functors. -/
@[expose]
def isoMk {f g : GrothendieckMorphism T' T} (e : f.pullback ≅ g.pullback)
    [NatTrans.IsMonoidal e.hom] : f ≅ g where
  hom := { hom := e.hom }
  inv := { hom := e.inv }
  hom_inv_id := by ext1; exact e.hom_inv_id
  inv_hom_id := by ext1; exact e.inv_hom_id

@[simp] theorem isoMk_hom_hom {f g : GrothendieckMorphism T' T} (e : f.pullback ≅ g.pullback)
    [NatTrans.IsMonoidal e.hom] : (isoMk e).hom.hom = e.hom := rfl

@[simp] theorem isoMk_inv_hom {f g : GrothendieckMorphism T' T} (e : f.pullback ≅ g.pullback)
    [NatTrans.IsMonoidal e.hom] : (isoMk e).inv.hom = e.inv := rfl

/-- Left whiskering of a 2-morphism `η : g ⟶ h` by `f : T'' ⟶ T'`. -/
@[expose]
def whiskerLeft (f : GrothendieckMorphism T'' T') {g h : GrothendieckMorphism T' T}
    (η : g ⟶ h) : f.comp g ⟶ f.comp h where
  hom := Functor.whiskerRight η.hom f.pullback
  instIsMonoidal :=
    { unit := by
        change (ε f.pullback ≫ f.pullback.map (ε g.pullback)) ≫
            f.pullback.map (η.hom.app (𝟙_ T.obj)) = ε f.pullback ≫ f.pullback.map (ε h.pullback)
        rw [Category.assoc, ← Functor.map_comp, NatTrans.IsMonoidal.unit]
      tensor := fun X Y => by
        change (μ f.pullback (g.pullback.obj X) (g.pullback.obj Y) ≫
            f.pullback.map (μ g.pullback X Y)) ≫ f.pullback.map (η.hom.app (X ⊗ Y)) =
          (f.pullback.map (η.hom.app X) ⊗ₘ f.pullback.map (η.hom.app Y)) ≫
            μ f.pullback (h.pullback.obj X) (h.pullback.obj Y) ≫
            f.pullback.map (μ h.pullback X Y)
        rw [Category.assoc, ← Functor.map_comp, NatTrans.IsMonoidal.tensor, Functor.map_comp,
          Functor.LaxMonoidal.μ_natural_assoc] }

@[simp] theorem whiskerLeft_hom (f : GrothendieckMorphism T'' T') {g h : GrothendieckMorphism T' T}
    (η : g ⟶ h) : (whiskerLeft f η).hom = Functor.whiskerRight η.hom f.pullback := rfl

/-- Right whiskering of a 2-morphism `η : f ⟶ g` by `h : T' ⟶ T`. -/
@[expose]
def whiskerRight {f g : GrothendieckMorphism T'' T'} (η : f ⟶ g)
    (h : GrothendieckMorphism T' T) : f.comp h ⟶ g.comp h where
  hom := Functor.whiskerLeft h.pullback η.hom
  instIsMonoidal :=
    { unit := by
        change (ε f.pullback ≫ f.pullback.map (ε h.pullback)) ≫
            η.hom.app (h.pullback.obj (𝟙_ T.obj)) = ε g.pullback ≫ g.pullback.map (ε h.pullback)
        rw [Category.assoc, η.hom.naturality, NatTrans.IsMonoidal.unit_assoc]
      tensor := fun X Y => by
        change (μ f.pullback (h.pullback.obj X) (h.pullback.obj Y) ≫
            f.pullback.map (μ h.pullback X Y)) ≫ η.hom.app (h.pullback.obj (X ⊗ Y)) =
          (η.hom.app (h.pullback.obj X) ⊗ₘ η.hom.app (h.pullback.obj Y)) ≫
            μ g.pullback (h.pullback.obj X) (h.pullback.obj Y) ≫
            g.pullback.map (μ h.pullback X Y)
        rw [Category.assoc, η.hom.naturality, NatTrans.IsMonoidal.tensor_assoc] }

@[simp] theorem whiskerRight_hom {f g : GrothendieckMorphism T'' T'} (η : f ⟶ g)
    (h : GrothendieckMorphism T' T) :
    (whiskerRight η h).hom = Functor.whiskerLeft h.pullback η.hom := rfl

/-- Left whiskering of an isomorphism of Grothendieck morphisms. -/
@[expose]
def whiskerLeftIso (f : GrothendieckMorphism T'' T') {g h : GrothendieckMorphism T' T}
    (η : g ≅ h) : f.comp g ≅ f.comp h where
  hom := whiskerLeft f η.hom
  inv := whiskerLeft f η.inv
  hom_inv_id := by ext X; simp [← Functor.map_comp]
  inv_hom_id := by ext X; simp [← Functor.map_comp]

@[simp] theorem whiskerLeftIso_hom (f : GrothendieckMorphism T'' T')
    {g h : GrothendieckMorphism T' T} (η : g ≅ h) :
    (whiskerLeftIso f η).hom = whiskerLeft f η.hom := rfl

@[simp] theorem whiskerLeftIso_inv (f : GrothendieckMorphism T'' T')
    {g h : GrothendieckMorphism T' T} (η : g ≅ h) :
    (whiskerLeftIso f η).inv = whiskerLeft f η.inv := rfl

/-- Right whiskering of an isomorphism of Grothendieck morphisms. -/
@[expose]
def whiskerRightIso {f g : GrothendieckMorphism T'' T'} (η : f ≅ g)
    (h : GrothendieckMorphism T' T) : f.comp h ≅ g.comp h where
  hom := whiskerRight η.hom h
  inv := whiskerRight η.inv h
  hom_inv_id := by ext X; simp
  inv_hom_id := by ext X; simp

@[simp] theorem whiskerRightIso_hom {f g : GrothendieckMorphism T'' T'} (η : f ≅ g)
    (h : GrothendieckMorphism T' T) : (whiskerRightIso η h).hom = whiskerRight η.hom h := rfl

@[simp] theorem whiskerRightIso_inv {f g : GrothendieckMorphism T'' T'} (η : f ≅ g)
    (h : GrothendieckMorphism T' T) : (whiskerRightIso η h).inv = whiskerRight η.inv h := rfl

/-- The associator isomorphism `(f.comp g).comp h ≅ f.comp (g.comp h)`. -/
@[expose]
def associator (f : GrothendieckMorphism T''' T'') (g : GrothendieckMorphism T'' T')
    (h : GrothendieckMorphism T' T) :
    (f.comp g).comp h ≅ f.comp (g.comp h) where
  hom :=
    { hom := (Functor.associator h.pullback g.pullback f.pullback).inv
      instIsMonoidal :=
        { unit := by
            change ((ε f.pullback ≫ f.pullback.map (ε g.pullback)) ≫
                f.pullback.map (g.pullback.map (ε h.pullback))) ≫ 𝟙 _ =
              ε f.pullback ≫ f.pullback.map (ε g.pullback ≫ g.pullback.map (ε h.pullback))
            simp [Functor.map_comp, Category.assoc]
          tensor := fun X Y => by
            change ((μ f.pullback _ _ ≫ f.pullback.map (μ g.pullback _ _)) ≫
                f.pullback.map (g.pullback.map (μ h.pullback X Y))) ≫ 𝟙 _ =
              (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ f.pullback _ _ ≫
                f.pullback.map (μ g.pullback _ _ ≫ g.pullback.map (μ h.pullback X Y))
            simp [Functor.map_comp, Category.assoc] } }
  inv :=
    { hom := (Functor.associator h.pullback g.pullback f.pullback).hom
      instIsMonoidal :=
        { unit := by
            change (ε f.pullback ≫
                f.pullback.map (ε g.pullback ≫ g.pullback.map (ε h.pullback))) ≫ 𝟙 _ =
              (ε f.pullback ≫ f.pullback.map (ε g.pullback)) ≫
                f.pullback.map (g.pullback.map (ε h.pullback))
            simp [Functor.map_comp, Category.assoc]
          tensor := fun X Y => by
            change (μ f.pullback _ _ ≫
                f.pullback.map (μ g.pullback _ _ ≫ g.pullback.map (μ h.pullback X Y))) ≫ 𝟙 _ =
              (𝟙 _ ⊗ₘ 𝟙 _) ≫ (μ f.pullback _ _ ≫ f.pullback.map (μ g.pullback _ _)) ≫
                f.pullback.map (g.pullback.map (μ h.pullback X Y))
            simp [Functor.map_comp, Category.assoc] } }
  hom_inv_id := by ext X; simp
  inv_hom_id := by ext X; simp

@[simp] theorem associator_hom_hom (f : GrothendieckMorphism T''' T'')
    (g : GrothendieckMorphism T'' T') (h : GrothendieckMorphism T' T) :
    (associator f g h).hom.hom = (Functor.associator h.pullback g.pullback f.pullback).inv := rfl

@[simp] theorem associator_inv_hom (f : GrothendieckMorphism T''' T'')
    (g : GrothendieckMorphism T'' T') (h : GrothendieckMorphism T' T) :
    (associator f g h).inv.hom = (Functor.associator h.pullback g.pullback f.pullback).hom := rfl

/-- The left unitor isomorphism `(id T').comp f ≅ f`. -/
@[expose]
def leftUnitor (f : GrothendieckMorphism T' T) :
    (GrothendieckMorphism.id T').comp f ≅ f where
  hom :=
    { hom := (Functor.rightUnitor f.pullback).hom
      instIsMonoidal :=
        { unit := by change (𝟙 _ ≫ ε f.pullback) ≫ 𝟙 _ = ε f.pullback; simp
          tensor := fun X Y => by
            change (𝟙 _ ≫ μ f.pullback X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ f.pullback X Y; simp } }
  inv :=
    { hom := (Functor.rightUnitor f.pullback).inv
      instIsMonoidal :=
        { unit := by change ε f.pullback ≫ 𝟙 _ = 𝟙 _ ≫ ε f.pullback; simp
          tensor := fun X Y => by
            change μ f.pullback X Y ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ f.pullback X Y; simp } }
  hom_inv_id := by ext X; simp
  inv_hom_id := by ext X; simp

@[simp] theorem leftUnitor_hom_hom (f : GrothendieckMorphism T' T) :
    (leftUnitor f).hom.hom = (Functor.rightUnitor f.pullback).hom := rfl

@[simp] theorem leftUnitor_inv_hom (f : GrothendieckMorphism T' T) :
    (leftUnitor f).inv.hom = (Functor.rightUnitor f.pullback).inv := rfl

/-- The right unitor isomorphism `f.comp (id T) ≅ f`. -/
@[expose]
def rightUnitor (f : GrothendieckMorphism T' T) :
    f.comp (GrothendieckMorphism.id T) ≅ f where
  hom :=
    { hom := (Functor.leftUnitor f.pullback).hom
      instIsMonoidal :=
        { unit := by change (ε f.pullback ≫ f.pullback.map (𝟙 _)) ≫ 𝟙 _ = ε f.pullback; simp
          tensor := fun X Y => by
            change (μ f.pullback X Y ≫ f.pullback.map (𝟙 _)) ≫ 𝟙 _ =
              (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ f.pullback X Y; simp } }
  inv :=
    { hom := (Functor.leftUnitor f.pullback).inv
      instIsMonoidal :=
        { unit := by change ε f.pullback ≫ 𝟙 _ = ε f.pullback ≫ f.pullback.map (𝟙 _); simp
          tensor := fun X Y => by
            change μ f.pullback X Y ≫ 𝟙 _ =
              (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ f.pullback X Y ≫ f.pullback.map (𝟙 _); simp } }
  hom_inv_id := by ext X; simp
  inv_hom_id := by ext X; simp

@[simp] theorem rightUnitor_hom_hom (f : GrothendieckMorphism T' T) :
    (rightUnitor f).hom.hom = (Functor.leftUnitor f.pullback).hom := rfl

@[simp] theorem rightUnitor_inv_hom (f : GrothendieckMorphism T' T) :
    (rightUnitor f).inv.hom = (Functor.leftUnitor f.pullback).inv := rfl

instance instBicategoryGrothendieckPrekosmos :
    Bicategory.{max u v, max u v} (GrothendieckPrekosmos.{u, v}) where
  Hom := GrothendieckMorphism
  id := GrothendieckMorphism.id
  comp := GrothendieckMorphism.comp
  homCategory _ _ := inferInstance
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  whiskerLeft_id := by intros; ext X; simp
  whiskerLeft_comp := by intros; ext X; simp
  id_whiskerLeft := by intros; ext X; simp
  comp_whiskerLeft := by intros; ext X; simp
  id_whiskerRight := by intros; ext X; simp
  comp_whiskerRight := by intros; ext X; simp
  whiskerRight_id := by intros; ext X; simp
  whiskerRight_comp := by intros; ext X; simp
  whisker_assoc := by intros; ext X; simp
  whisker_exchange := by
    intro _ _ _ _ _ _ _ η θ
    ext X; dsimp [whiskerLeft, whiskerRight]; exact η.hom.naturality (θ.hom.app X)
  pentagon := by intros; ext X; simp
  triangle := by intros; ext X; simp

end GrothendieckPrekosmosTrans

/-! ### Projection formula and morphism lexicon -/

namespace GrothendieckMorphism

variable {T' : GrothendieckPrekosmos.{u', v'}}
variable {T : GrothendieckPrekosmos.{u, v}}

/-- The canonical projection-formula morphism `Z ⊗ f_* X' ⟶ f_* (f^* Z ⊗ X')` associated to a
morphism `f : T' ⟶ T` of Grothendieck prekosmoi. -/
@[expose]
def projFormula (f : GrothendieckMorphism T' T) (Z : T.obj) (X' : T'.obj) :
    Z ⊗ f.pushforward.obj X' ⟶ f.pushforward.obj (f.pullback.obj Z ⊗ X') :=
  let _ := f.pushforwardLaxMonoidal
  (f.adj.unit.app Z ▷ f.pushforward.obj X') ≫
    Functor.LaxMonoidal.μ f.pushforward (f.pullback.obj Z) X'

theorem projFormula_def (f : GrothendieckMorphism T' T) (Z : T.obj) (X' : T'.obj) :
    f.projFormula Z X' =
      let _ := f.pushforwardLaxMonoidal
      (f.adj.unit.app Z ▷ f.pushforward.obj X') ≫
        Functor.LaxMonoidal.μ f.pushforward (f.pullback.obj Z) X' := rfl

theorem projFormula_natural_left (f : GrothendieckMorphism T' T) {Z₁ Z₂ : T.obj}
    (g : Z₁ ⟶ Z₂) (X' : T'.obj) :
    (g ▷ f.pushforward.obj X') ≫ f.projFormula Z₂ X' =
      f.projFormula Z₁ X' ≫ f.pushforward.map (f.pullback.map g ▷ X') := by
  let _ := f.pushforwardLaxMonoidal
  dsimp only [projFormula]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, ← f.adj.unit_naturality g,
    MonoidalCategory.comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left, Category.assoc]

theorem projFormula_natural_right (f : GrothendieckMorphism T' T) (Z : T.obj)
    {X' Y' : T'.obj} (h : X' ⟶ Y') :
    (Z ◁ f.pushforward.map h) ≫ f.projFormula Z Y' =
      f.projFormula Z X' ≫ f.pushforward.map (f.pullback.obj Z ◁ h) := by
  let _ := f.pushforwardLaxMonoidal
  dsimp only [projFormula]
  rw [MonoidalCategory.whisker_exchange_assoc]
  dsimp only [Functor.comp_obj]
  rw [Functor.LaxMonoidal.μ_natural_right, Category.assoc]

@[simp]
theorem projFormula_id (T : GrothendieckPrekosmos.{u, v}) (Z X : T.obj) :
    (id T).projFormula Z X = 𝟙 (Z ⊗ X) := by
  let _ := (id T).pushforwardLaxMonoidal
  change (𝟙 Z ▷ X) ≫ Adjunction.id.rightAdjointLaxMonoidal.μ Z X = 𝟙 (Z ⊗ X)
  rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]
  simp

/-- A morphism `f : T' ⟶ T` is connected if its pullback functor `f^*` is full and faithful. -/
@[expose]
def IsConnected (f : GrothendieckMorphism T' T) : Prop :=
  f.pullback.Full ∧ f.pullback.Faithful

theorem isConnected_iff (f : GrothendieckMorphism T' T) :
    f.IsConnected ↔ f.pullback.Full ∧ f.pullback.Faithful := Iff.rfl

/-- A morphism `f : T' ⟶ T` is locally connected if its projection-formula morphism
`Z ⊗ f_* X' ⟶ f_* (f^* Z ⊗ X')` is an isomorphism for all `Z : T` and `X' : T'`. -/
@[expose]
def IsLocallyConnected (f : GrothendieckMorphism T' T) : Prop :=
  ∀ (Z : T.obj) (X' : T'.obj), IsIso (f.projFormula Z X')

theorem isLocallyConnected_iff (f : GrothendieckMorphism T' T) :
    f.IsLocallyConnected ↔ ∀ (Z : T.obj) (X' : T'.obj), IsIso (f.projFormula Z X') := Iff.rfl

/-- A morphism `f : T' ⟶ T` is étale if it is locally connected and its pushforward `f_*`
reflects isomorphisms. -/
@[expose]
def IsEtale (f : GrothendieckMorphism T' T) : Prop :=
  f.IsLocallyConnected ∧ f.pushforward.ReflectsIsomorphisms

theorem isEtale_iff (f : GrothendieckMorphism T' T) :
    f.IsEtale ↔ f.IsLocallyConnected ∧ f.pushforward.ReflectsIsomorphisms := Iff.rfl

/-- A morphism `f : T' ⟶ T` is surjective if its pullback `f^*` reflects isomorphisms and
preserves all coreflexive equalizers. -/
@[expose]
def IsSurjective (f : GrothendieckMorphism T' T) : Prop :=
  f.pullback.ReflectsIsomorphisms ∧
    ∀ ⦃A B : T.obj⦄ (u v : A ⟶ B) [IsCoreflexivePair u v],
      Limits.PreservesLimit (Limits.parallelPair u v) f.pullback

theorem isSurjective_iff (f : GrothendieckMorphism T' T) :
    f.IsSurjective ↔
      f.pullback.ReflectsIsomorphisms ∧
        ∀ ⦃A B : T.obj⦄ (u v : A ⟶ B) [IsCoreflexivePair u v],
          Limits.PreservesLimit (Limits.parallelPair u v) f.pullback := Iff.rfl

/-- A morphism `f : T' ⟶ T` is an embedding if its pushforward `f_*` is full and faithful. -/
@[expose]
def IsEmbedding (f : GrothendieckMorphism T' T) : Prop :=
  f.pushforward.Full ∧ f.pushforward.Faithful

theorem isEmbedding_iff (f : GrothendieckMorphism T' T) :
    f.IsEmbedding ↔ f.pushforward.Full ∧ f.pushforward.Faithful := Iff.rfl

/-- A surjective Grothendieck morphism preserves equalizers of all coreflexive pairs. -/
theorem IsSurjective.preservesLimitOfIsCoreflexivePair
    {T' : GrothendieckPrekosmos.{u', v}} {T : GrothendieckPrekosmos.{u, v}}
    {f : GrothendieckMorphism T' T} (hf : f.IsSurjective) :
    Comonad.PreservesLimitOfIsCoreflexivePair f.pullback :=
  ⟨fun _ _ u v _ => ((isSurjective_iff f).mp hf).2 u v⟩

/-- The pullback functor of a surjective Grothendieck morphism is comonadic. -/
@[expose, instance_reducible]
noncomputable def IsSurjective.comonadicLeftAdjoint
    {T' : GrothendieckPrekosmos.{u', v}} {T : GrothendieckPrekosmos.{u, v}}
    {f : GrothendieckMorphism T' T} (hf : f.IsSurjective) :
    ComonadicLeftAdjoint f.pullback :=
  have _ : f.pullback.ReflectsIsomorphisms := ((isSurjective_iff f).mp hf).1
  have _ : Comonad.PreservesLimitOfIsCoreflexivePair f.pullback :=
    IsSurjective.preservesLimitOfIsCoreflexivePair hf
  Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms f.adj

theorem IsSurjective.comonadicLeftAdjoint_def
    {T' : GrothendieckPrekosmos.{u', v}} {T : GrothendieckPrekosmos.{u, v}}
    {f : GrothendieckMorphism T' T} (hf : f.IsSurjective) :
    hf.comonadicLeftAdjoint =
      (have _ : f.pullback.ReflectsIsomorphisms := ((isSurjective_iff f).mp hf).1
      have _ : Comonad.PreservesLimitOfIsCoreflexivePair f.pullback :=
        IsSurjective.preservesLimitOfIsCoreflexivePair hf
      Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms f.adj) :=
  rfl

@[simp]
theorem IsSurjective.comonadicLeftAdjoint_adj
    {T' : GrothendieckPrekosmos.{u', v}} {T : GrothendieckPrekosmos.{u, v}}
    {f : GrothendieckMorphism T' T} (hf : f.IsSurjective) :
    hf.comonadicLeftAdjoint.adj = f.adj :=
  rfl

theorem isConnected_id (T : GrothendieckPrekosmos.{u, v}) : (id T).IsConnected := by
  exact ⟨by change (𝟭 T.obj).Full; infer_instance, by change (𝟭 T.obj).Faithful; infer_instance⟩

theorem isLocallyConnected_id (T : GrothendieckPrekosmos.{u, v}) :
    (id T).IsLocallyConnected := by
  intro Z X; rw [projFormula_id]; exact IsIso.id _

theorem isEtale_id (T : GrothendieckPrekosmos.{u, v}) : (id T).IsEtale :=
  ⟨isLocallyConnected_id T, by change (𝟭 T.obj).ReflectsIsomorphisms; infer_instance⟩

theorem isSurjective_id (T : GrothendieckPrekosmos.{u, v}) : (id T).IsSurjective :=
  ⟨by change (𝟭 T.obj).ReflectsIsomorphisms; infer_instance,
   fun _ _ u v _ => by change Limits.PreservesLimit (Limits.parallelPair u v) (𝟭 T.obj)
                       infer_instance⟩

theorem isEmbedding_id (T : GrothendieckPrekosmos.{u, v}) : (id T).IsEmbedding :=
  ⟨by change (𝟭 T.obj).Full; infer_instance, by change (𝟭 T.obj).Faithful; infer_instance⟩

end GrothendieckMorphism

/-! ### Grothendieck `K`-prekosmoi, fiber points, and fundamental morphisms -/

/-- A Grothendieck `K`-prekosmos: an object in the pseudoslice of Grothendieck prekosmoi over
`K`, consisting of a Grothendieck prekosmos `total` and a structure morphism `total ⟶ K`. -/
structure GrothendieckOver (K : GrothendieckPrekosmos.{u, v}) :
    Type (max u v (u' + 1) (v' + 1)) where
  /-- The underlying Grothendieck prekosmos. -/
  total : GrothendieckPrekosmos.{u', v'}
  /-- The structure morphism to the base prekosmos `K`. -/
  hom : GrothendieckMorphism total K

namespace GrothendieckOver

/-- The base prekosmos `K` regarded as a Grothendieck `K`-prekosmos via the identity morphism. -/
@[expose]
def id (K : GrothendieckPrekosmos.{u, v}) : GrothendieckOver.{u, v, u, v} K where
  total := K
  hom := GrothendieckMorphism.id K

@[simp] theorem id_total (K : GrothendieckPrekosmos.{u, v}) : (id K).total = K := rfl

@[simp] theorem id_hom (K : GrothendieckPrekosmos.{u, v}) :
    (id K).hom = GrothendieckMorphism.id K := rfl

section Morphisms

variable {K : GrothendieckPrekosmos.{u, v}}
variable {t'' : GrothendieckOver.{u, v, u''', v'''} K}
variable {t' : GrothendieckOver.{u, v, u'', v''} K}
variable {t : GrothendieckOver.{u, v, u', v'} K}

/-- A 1-morphism `t' ⟶ t` of Grothendieck `K`-prekosmoi: a morphism `hom : t'.total ⟶ t.total`
together with an invertible 2-morphism `t'.hom ≅ hom.comp t.hom`. -/
structure Hom (t' : GrothendieckOver.{u, v, u'', v''} K)
    (t : GrothendieckOver.{u, v, u', v'} K) : Type (max u v u' v' u'' v'') where
  /-- The underlying morphism of Grothendieck prekosmoi. -/
  hom : GrothendieckMorphism t'.total t.total
  /-- The compatibility 2-isomorphism `t'.hom ≅ hom.comp t.hom`. -/
  compat : t'.hom ≅ hom.comp t.hom

/-- A 2-morphism `f ⟶ g` between 1-morphisms of Grothendieck `K`-prekosmoi: a 2-morphism
`hom : f.hom ⟶ g.hom` compatible with the structure 2-isomorphisms. -/
@[ext]
structure TwoHom (f g : Hom t' t) : Type (max u' v'') where
  /-- The underlying 2-morphism `f.hom ⟶ g.hom`. -/
  hom : f.hom ⟶ g.hom
  /-- Compatibility with the structure 2-isomorphisms over `K`. -/
  compat_eq : f.compat.hom ≫ GrothendieckPrekosmosTrans.whiskerRight hom t.hom = g.compat.hom

instance instCategoryHom (t' : GrothendieckOver.{u, v, u'', v''} K)
    (t : GrothendieckOver.{u, v, u', v'} K) : Category.{max u' v''} (Hom t' t) where
  Hom := TwoHom
  id f := { hom := 𝟙 f.hom, compat_eq := by ext X; dsimp; exact Category.comp_id _ }
  comp {f g h} α β :=
    { hom := α.hom ≫ β.hom
      compat_eq := by
        have hw : GrothendieckPrekosmosTrans.whiskerRight (α.hom ≫ β.hom) t.hom =
            GrothendieckPrekosmosTrans.whiskerRight α.hom t.hom ≫
              GrothendieckPrekosmosTrans.whiskerRight β.hom t.hom := by ext X; simp
        rw [hw, ← Category.assoc, α.compat_eq, β.compat_eq] }
  id_comp α := by ext1; exact Category.id_comp α.hom
  comp_id α := by ext1; exact Category.comp_id α.hom
  assoc α β γ := by ext1; exact Category.assoc α.hom β.hom γ.hom

@[simp] theorem TwoHom.id_hom (f : Hom t' t) : (𝟙 f : f ⟶ f).hom = 𝟙 f.hom := rfl

@[simp] theorem TwoHom.comp_hom {f g h : Hom t' t} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

/-- The identity 1-morphism on a Grothendieck `K`-prekosmos. -/
@[expose]
def Hom.id (t : GrothendieckOver.{u, v, u', v'} K) : Hom t t where
  hom := GrothendieckMorphism.id t.total
  compat := (GrothendieckPrekosmosTrans.leftUnitor t.hom).symm

@[simp] theorem Hom.id_hom (t : GrothendieckOver.{u, v, u', v'} K) :
    (Hom.id t).hom = GrothendieckMorphism.id t.total := rfl

@[simp] theorem Hom.id_compat (t : GrothendieckOver.{u, v, u', v'} K) :
    (Hom.id t).compat = (GrothendieckPrekosmosTrans.leftUnitor t.hom).symm := rfl

/-- Composition of 1-morphisms of Grothendieck `K`-prekosmoi. -/
@[expose]
def Hom.comp (f' : Hom t'' t') (f : Hom t' t) : Hom t'' t where
  hom := f'.hom.comp f.hom
  compat :=
    f'.compat ≪≫
      GrothendieckPrekosmosTrans.whiskerLeftIso f'.hom f.compat ≪≫
      (GrothendieckPrekosmosTrans.associator f'.hom f.hom t.hom).symm

@[simp] theorem Hom.comp_hom (f' : Hom t'' t') (f : Hom t' t) :
    (f'.comp f).hom = f'.hom.comp f.hom := rfl

@[simp] theorem Hom.comp_compat (f' : Hom t'' t') (f : Hom t' t) :
    (f'.comp f).compat =
      f'.compat ≪≫
        GrothendieckPrekosmosTrans.whiskerLeftIso f'.hom f.compat ≪≫
        (GrothendieckPrekosmosTrans.associator f'.hom f.hom t.hom).symm := rfl

end Morphisms

end GrothendieckOver

/-- A fiber point of a Grothendieck `K`-prekosmos `t` is an étale `K`-morphism
`GrothendieckOver.id K ⟶ t`. -/
structure GrothendieckFiberPoint {K : GrothendieckPrekosmos.{u, v}}
    (t : GrothendieckOver.{u, v, u', v'} K) : Type (max u v u' v') where
  /-- The underlying `K`-morphism `id K ⟶ t`. -/
  hom : GrothendieckOver.Hom (GrothendieckOver.id K) t
  /-- The underlying Grothendieck morphism is étale. -/
  isEtale : hom.hom.IsEtale

namespace GrothendieckFiberPoint

/-- The canonical identity fiber point of `GrothendieckOver.id K`. -/
@[expose]
def id (K : GrothendieckPrekosmos.{u, v}) :
    GrothendieckFiberPoint (GrothendieckOver.id K) where
  hom := GrothendieckOver.Hom.id (GrothendieckOver.id K)
  isEtale := GrothendieckMorphism.isEtale_id K

@[simp] theorem id_hom (K : GrothendieckPrekosmos.{u, v}) :
    (id K).hom = GrothendieckOver.Hom.id (GrothendieckOver.id K) := rfl

end GrothendieckFiberPoint

/-- A Grothendieck `K`-prekosmos `t` is a Grothendieck `K`-category if it admits a surjective
fiber point. -/
@[expose]
def IsGrothendieckCategory {K : GrothendieckPrekosmos.{u, v}}
    (t : GrothendieckOver.{u, v, u', v'} K) : Prop :=
  ∃ ω : GrothendieckFiberPoint t, ω.hom.hom.IsSurjective

theorem isGrothendieckCategory_iff {K : GrothendieckPrekosmos.{u, v}}
    (t : GrothendieckOver.{u, v, u', v'} K) :
    IsGrothendieckCategory t ↔ ∃ ω : GrothendieckFiberPoint t, ω.hom.hom.IsSurjective := Iff.rfl

theorem isGrothendieckCategory_id (K : GrothendieckPrekosmos.{u, v}) :
    IsGrothendieckCategory (GrothendieckOver.id K) :=
  ⟨GrothendieckFiberPoint.id K, GrothendieckMorphism.isSurjective_id K⟩

/-- A pointed Grothendieck `K`-category: a Grothendieck `K`-prekosmos equipped with a chosen
surjective fiber point. -/
structure PointedGrothendieckCategory (K : GrothendieckPrekosmos.{u, v}) :
    Type (max u v (u' + 1) (v' + 1)) where
  /-- The underlying Grothendieck `K`-prekosmos. -/
  over : GrothendieckOver.{u, v, u', v'} K
  /-- The chosen fiber point. -/
  point : GrothendieckFiberPoint over
  /-- Surjectivity of the chosen fiber point. -/
  isSurjective : point.hom.hom.IsSurjective

namespace PointedGrothendieckCategory

/-- The underlying `K`-prekosmos of a pointed Grothendieck `K`-category is a Grothendieck
`K`-category. -/
theorem toIsGrothendieckCategory {K : GrothendieckPrekosmos.{u, v}}
    (C : PointedGrothendieckCategory.{u, v, u', v'} K) : IsGrothendieckCategory C.over :=
  ⟨C.point, C.isSurjective⟩

/-- The trivial pointed Grothendieck `K`-category on `GrothendieckOver.id K`. -/
@[expose]
def trivial (K : GrothendieckPrekosmos.{u, v}) :
    PointedGrothendieckCategory.{u, v, u, v} K where
  over := GrothendieckOver.id K
  point := GrothendieckFiberPoint.id K
  isSurjective := GrothendieckMorphism.isSurjective_id K

@[simp] theorem trivial_over (K : GrothendieckPrekosmos.{u, v}) :
    (trivial K).over = GrothendieckOver.id K := rfl

@[simp] theorem trivial_point (K : GrothendieckPrekosmos.{u, v}) :
    (trivial K).point = GrothendieckFiberPoint.id K := rfl

end PointedGrothendieckCategory

/-- A 1-morphism `f : t' ⟶ t` of Grothendieck `K`-prekosmoi is fundamental if `t'` admits a
surjective fiber point `ω'` whose composite `ω' ≫ f` is an étale surjective fiber point of `t`.
-/
@[expose]
def GrothendieckOver.Hom.IsFundamental {K : GrothendieckPrekosmos.{u, v}}
    {t' : GrothendieckOver.{u, v, u'', v''} K} {t : GrothendieckOver.{u, v, u', v'} K}
    (f : GrothendieckOver.Hom t' t) : Prop :=
  ∃ ω' : GrothendieckFiberPoint t',
    ω'.hom.hom.IsSurjective ∧
      (GrothendieckOver.Hom.comp ω'.hom f).hom.IsEtale ∧
      (GrothendieckOver.Hom.comp ω'.hom f).hom.IsSurjective

theorem GrothendieckOver.Hom.isFundamental_iff {K : GrothendieckPrekosmos.{u, v}}
    {t' : GrothendieckOver.{u, v, u'', v''} K} {t : GrothendieckOver.{u, v, u', v'} K}
    (f : GrothendieckOver.Hom t' t) :
    f.IsFundamental ↔
      ∃ ω' : GrothendieckFiberPoint t',
        ω'.hom.hom.IsSurjective ∧
          (GrothendieckOver.Hom.comp ω'.hom f).hom.IsEtale ∧
          (GrothendieckOver.Hom.comp ω'.hom f).hom.IsSurjective := Iff.rfl

theorem GrothendieckOver.Hom.isFundamental_id_id (K : GrothendieckPrekosmos.{u, v}) :
    (GrothendieckOver.Hom.id (GrothendieckOver.id K)).IsFundamental := by
  refine ⟨GrothendieckFiberPoint.id K, GrothendieckMorphism.isSurjective_id K, ?_, ?_⟩
  · constructor
    · intro Z X
      dsimp only [GrothendieckOver.id_total] at Z X
      change IsIso
        (((GrothendieckMorphism.id K).comp (GrothendieckMorphism.id K)).projFormula Z X)
      have h : ((GrothendieckMorphism.id K).comp (GrothendieckMorphism.id K)).projFormula Z X =
          𝟙 (Z ⊗ X) := by
        let _ :=
          ((GrothendieckMorphism.id K).comp (GrothendieckMorphism.id K)).pushforwardLaxMonoidal
        change ((Adjunction.id.comp Adjunction.id).unit.app Z ▷ X) ≫
            (Adjunction.id.comp Adjunction.id).rightAdjointLaxMonoidal.μ Z X = 𝟙 (Z ⊗ X)
        rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]
        simp [Adjunction.comp_unit_app, Adjunction.comp_counit_app]
      rw [h]; exact IsIso.id _
    · change (𝟭 K.obj ⋙ 𝟭 K.obj).ReflectsIsomorphisms; infer_instance
  · constructor
    · change (𝟭 K.obj ⋙ 𝟭 K.obj).ReflectsIsomorphisms; infer_instance
    · intro A B u v _
      dsimp only [GrothendieckOver.id_total] at A B u v
      change Limits.PreservesLimit (Limits.parallelPair u v) (𝟭 K.obj ⋙ 𝟭 K.obj)
      have _ : Limits.PreservesLimit (Limits.parallelPair u v) (𝟭 K.obj) := inferInstance
      exact Limits.comp_preservesLimit (𝟭 K.obj) (𝟭 K.obj)

/-! ### Compiled positive and negative sharpness witnesses -/

namespace GrothendieckMorphism

private theorem punit_obj_eq (X Y : GrothendieckPrekosmos.ofPUnit.{u}.obj) : X = Y :=
  Subsingleton.elim (α := Discrete PUnit.{u + 1}) X Y

private theorem punit_hom_eq {X Y : GrothendieckPrekosmos.ofPUnit.{u}.obj} (f g : X ⟶ Y) :
    f = g := by cases f; cases g; rfl

private theorem type_hom_to_punit_eq {X : GrothendieckPrekosmos.ofType.{u}.obj}
    (f g : X ⟶ (PUnit.{u + 1} : GrothendieckPrekosmos.ofType.{u}.obj)) : f = g :=
  ConcreteCategory.hom_ext (C := Type u) f g (fun _ => Subsingleton.elim _ _)

private def punitPullback :
    GrothendieckPrekosmos.ofType.{u}.obj ⥤ GrothendieckPrekosmos.ofPUnit.{u}.obj :=
  (Functor.const (Type u)).obj (Discrete.mk PUnit.unit)

private def punitPushforward :
    GrothendieckPrekosmos.ofPUnit.{u}.obj ⥤ GrothendieckPrekosmos.ofType.{u}.obj :=
  (Functor.const (Discrete PUnit.{u + 1})).obj PUnit.{u + 1}

private noncomputable def punitAdj : punitPullback.{u} ⊣ punitPushforward.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun _ => TypeCat.ofHom (fun _ => PUnit.unit)
          invFun := fun _ => eqToHom (punit_obj_eq _ _)
          left_inv := fun _ => punit_hom_eq _ _
          right_inv := fun f => type_hom_to_punit_eq _ f }
      homEquiv_naturality_left_symm := fun _ _ => punit_hom_eq _ _
      homEquiv_naturality_right := fun _ _ => type_hom_to_punit_eq _ _ }

@[instance_reducible]
private def punitPullbackBraided : punitPullback.{u}.Braided :=
  let hMon : punitPullback.{u}.Monoidal :=
    Functor.CoreMonoidal.toMonoidal
      { εIso := eqToIso (punit_obj_eq _ _)
        μIso := fun _ _ => eqToIso (punit_obj_eq _ _)
        μIso_hom_natural_left := fun _ _ => punit_hom_eq _ _
        μIso_hom_natural_right := fun _ _ => punit_hom_eq _ _
        associativity := fun _ _ _ => punit_hom_eq _ _
        left_unitality := fun _ => punit_hom_eq _ _
        right_unitality := fun _ => punit_hom_eq _ _ }
  { toMonoidal := hMon, braided := fun _ _ => punit_hom_eq _ _ }

/-- The canonical morphism from the terminal prekosmos `ofPUnit` to `ofType`. -/
noncomputable def ofPUnitToType :
    GrothendieckMorphism GrothendieckPrekosmos.ofPUnit.{u}
      GrothendieckPrekosmos.ofType.{u} where
  pullback := punitPullback.{u}
  pushforward := punitPushforward.{u}
  adj := punitAdj.{u}
  instBraidedPullback := punitPullbackBraided.{u}

/-- `ofPUnitToType` is an embedding (`pushforward` is full and faithful). -/
theorem isEmbedding_ofPUnitToType : (ofPUnitToType.{u}).IsEmbedding :=
  ⟨{ map_surjective := fun {X Y} g =>
       ⟨eqToHom (punit_obj_eq X Y), type_hom_to_punit_eq _ g⟩ },
   { map_injective := fun {_ _} {f g} _ => punit_hom_eq f g }⟩

/-- Sharpness witness: `ofPUnitToType` is not connected (its pullback is not faithful). -/
theorem not_isConnected_ofPUnitToType : ¬ (ofPUnitToType.{u}).IsConnected := by
  intro hConn
  have hFaith : (ofPUnitToType.{u}).pullback.Faithful := ((isConnected_iff _).mp hConn).2
  let f₁ : (PUnit.{u + 1} : GrothendieckPrekosmos.ofType.{u}.obj) ⟶ ULift.{u} Bool :=
    TypeCat.ofHom (fun _ => ULift.up true)
  let f₂ : (PUnit.{u + 1} : GrothendieckPrekosmos.ofType.{u}.obj) ⟶ ULift.{u} Bool :=
    TypeCat.ofHom (fun _ => ULift.up false)
  have hf : f₁ = f₂ := hFaith.map_injective (rfl : (ofPUnitToType.{u}).pullback.map f₁ = _)
  have hBool : ULift.up true = ULift.up false := by
    have := congrArg (fun k : (PUnit.{u + 1} : Type u) ⟶ ULift.{u} Bool => k PUnit.unit) hf
    simpa only [f₁, f₂, TypeCat.ofHom_apply] using this
  exact Bool.noConfusion (congrArg ULift.down hBool)

/-- Sharpness witness: `ofPUnitToType` is not surjective (its pullback does not reflect
isomorphisms). -/
theorem not_isSurjective_ofPUnitToType : ¬ (ofPUnitToType.{u}).IsSurjective := by
  intro hSurj
  have hRefl : (ofPUnitToType.{u}).pullback.ReflectsIsomorphisms :=
    ((isSurjective_iff _).mp hSurj).1
  let f : (ULift.{u} Bool : GrothendieckPrekosmos.ofType.{u}.obj) ⟶ PUnit.{u + 1} :=
    TypeCat.ofHom (fun _ => PUnit.unit)
  have _ : IsIso ((ofPUnitToType.{u}).pullback.map f) := IsIso.id _
  have hIso : IsIso f := hRefl.reflects f
  let g := inv f
  have hComp : f ≫ g = 𝟙 (ULift.{u} Bool) := IsIso.hom_inv_id f
  have hTrue : g PUnit.unit = ULift.up true := by
    have := congrArg (fun k : ULift.{u} Bool ⟶ ULift.{u} Bool => k (ULift.up true)) hComp
    simpa only [f, ConcreteCategory.comp_apply, TypeCat.ofHom_apply,
      ConcreteCategory.id_apply] using this
  have hFalse : g PUnit.unit = ULift.up false := by
    have := congrArg (fun k : ULift.{u} Bool ⟶ ULift.{u} Bool => k (ULift.up false)) hComp
    simpa only [f, ConcreteCategory.comp_apply, TypeCat.ofHom_apply,
      ConcreteCategory.id_apply] using this
  exact Bool.noConfusion (congrArg ULift.down (hTrue.symm.trans hFalse))

end GrothendieckMorphism

end CategoryTheory
