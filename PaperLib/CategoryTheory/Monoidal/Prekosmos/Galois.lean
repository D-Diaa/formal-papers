/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.HopfMonad.Basic
public import Mathlib.CategoryTheory.Monad.Monadicity
public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction

/-!
# Galois Prekosmoi

This module formalizes the foundational 2-categorical framework of Galois prekosmoi, their
morphisms, oplax monoidal 2-morphisms, the projection formula, the morphism lexicon (connected,
locally connected, étale, surjective, and embedding morphisms), the pseudoslice of Galois
`S`-prekosmoi, fiber points, Galois `S`-categories, and fundamental morphisms.

All definitions and results are universe-polymorphic and proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.GaloisPrekosmos`: a symmetric monoidal category admitting all reflexive
  coequalizers, with canonical instances `GaloisPrekosmos.ofType` and `GaloisPrekosmos.ofPUnit`.
* `CategoryTheory.GaloisMorphism`: a morphism `T' ⟶ T` of Galois prekosmoi, oriented in the
  direction of the left adjoint `pushforward` (`f_!`), with strong symmetric monoidal right
  adjoint `pullback` (`f^!`).
* `CategoryTheory.GaloisPrekosmosTrans`: an oplax monoidal natural transformation between
  pullback functors, equipping `GaloisPrekosmos` with a `Bicategory` structure.
* `CategoryTheory.GaloisMorphism.projFormula`: the canonical projection-formula morphism
  `f_! (X' ⊗ f^! Z) ⟶ f_! X' ⊗ Z`.
* `CategoryTheory.GaloisMorphism.IsConnected`, `CategoryTheory.GaloisMorphism.IsLocallyConnected`,
  `CategoryTheory.GaloisMorphism.IsEtale`, `CategoryTheory.GaloisMorphism.IsSurjective`,
  `CategoryTheory.GaloisMorphism.IsEmbedding`: the basic morphism lexicon.
* `CategoryTheory.GaloisOver`: Galois `S`-prekosmoi (objects over `S`), together with
  1-morphisms `GaloisOver.Hom` and 2-morphisms `GaloisOver.TwoHom`.
* `CategoryTheory.GaloisFiberPoint`, `CategoryTheory.IsGaloisCategory`,
  `CategoryTheory.PointedGaloisCategory`, `CategoryTheory.GaloisOver.Hom.IsFundamental`: fiber
  points, Galois `S`-categories, and fundamental morphisms.

## Main results

* `CategoryTheory.GaloisMorphism.isMonoidal_adj`,
  `CategoryTheory.GaloisMorphism.pushforwardOplaxBraided`: doctrinal monoidality of `f_! ⊣ f^!`
  and oplax braided structure on `f_!`.
* `CategoryTheory.GaloisPrekosmosTrans.instBicategoryGaloisPrekosmos`: bicategory structure on
  `GaloisPrekosmos`.
* `CategoryTheory.GaloisMorphism.projFormula_natural_left`,
  `CategoryTheory.GaloisMorphism.projFormula_natural_right`,
  `CategoryTheory.GaloisMorphism.projFormula_id`: naturality and unit law for the projection
  formula morphism.
* `CategoryTheory.GaloisMorphism.IsSurjective.monadicRightAdjoint`: Beck's reflexive monadicity
  for the pullback of a surjective Galois morphism.
* `CategoryTheory.GaloisMorphism.isConnected_id`, `GaloisMorphism.isLocallyConnected_id`,
  `GaloisMorphism.isEtale_id`, `GaloisMorphism.isSurjective_id`,
  `GaloisMorphism.isEmbedding_id`, `CategoryTheory.isGaloisCategory_id`,
  `CategoryTheory.GaloisOver.Hom.isFundamental_id_id`: closure of the lexicon on identity
  morphisms.
* `CategoryTheory.GaloisMorphism.ofPUnitToType`,
  `CategoryTheory.GaloisMorphism.isEmbedding_ofPUnitToType`,
  `CategoryTheory.GaloisMorphism.not_isConnected_ofPUnitToType`,
  `CategoryTheory.GaloisMorphism.not_isSurjective_ofPUnitToType`: examples separating embeddings
  from connected and surjective morphisms.

## References

* F. Borceux and G. Janelidze, *Galois Theories*, Cambridge Studies in Advanced Mathematics,
  Cambridge University Press, 2001, `doi:10.1017/CBO9780511619939`.
* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Documents Mathématiques
  **3**, Société Mathématique de France, 2003.
* G. Janelidze, M. Sobral, and W. Tholen, *Beyond Barr exactness: effective descent morphisms*,
  in *Categorical Foundations*, Cambridge University Press, 2004,
  `doi:10.1017/CBO9781107340985.011`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, 1971, `doi:10.1007/978-1-4612-9839-7`.
* B. Mesablishvili, *Monads of effective descent type and comonadicity*, Theory Appl. Categ.
  **16** (2006), no. 1, 1–45, `doi:10.70930/tac/ll0o2t2d`.

## Tags

Galois prekosmos, bicategory, oplax monoidal transformation, projection formula, monadicity,
fiber point, Galois category
-/

public section

universe u v u' v' u'' v'' u''' v'''

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-! ### Galois prekosmoi -/

/-- A Galois prekosmos is a symmetric monoidal category admitting all reflexive coequalizers. -/
structure GaloisPrekosmos : Type (max (u + 1) (v + 1)) where
  /-- The underlying type of objects. -/
  obj : Type u
  /-- The category structure on `obj`. -/
  [instCategory : Category.{v} obj]
  /-- The monoidal category structure on `obj`. -/
  [instMonoidal : MonoidalCategory.{v} obj]
  /-- The symmetric braiding on `obj`. -/
  [instSymmetric : SymmetricCategory.{v} obj]
  /-- Existence of reflexive coequalizers in `obj`. -/
  [instHasReflexiveCoequalizers : Limits.HasReflexiveCoequalizers obj]

attribute [instance] GaloisPrekosmos.instCategory
  GaloisPrekosmos.instMonoidal
  GaloisPrekosmos.instSymmetric
  GaloisPrekosmos.instHasReflexiveCoequalizers

namespace GaloisPrekosmos

/-- The canonical Galois prekosmos of types in universe `u`, equipped with the cartesian
symmetric monoidal structure. -/
@[expose]
def ofType : GaloisPrekosmos.{u + 1, u} where
  obj := Type u
  instCategory := inferInstance
  instMonoidal := typesCartesianMonoidalCategory.toMonoidalCategory
  instSymmetric := inferInstance
  instHasReflexiveCoequalizers := inferInstance

/-- Definitional unfolding of `GaloisPrekosmos.ofType`. -/
theorem ofType_def :
    ofType.{u} =
      { obj := Type u, instCategory := inferInstance
        instMonoidal := typesCartesianMonoidalCategory.toMonoidalCategory
        instSymmetric := inferInstance, instHasReflexiveCoequalizers := inferInstance } := rfl

@[simp]
theorem ofType_obj : (ofType.{u}).obj = Type u := rfl

/-- The terminal Galois prekosmos on `Discrete PUnit.{u + 1}`. -/
@[expose]
def ofPUnit : GaloisPrekosmos.{u, u} where
  obj := Discrete PUnit.{u + 1}
  instCategory := inferInstance
  instMonoidal := inferInstance
  instSymmetric :=
    { toBraidedCategory := inferInstance
      symmetry := fun _ _ ↦ Subsingleton.elim _ _ }
  instHasReflexiveCoequalizers :=
    { has_coeq := fun _ B _ _ _ ↦
        ⟨⟨{ cocone := Limits.Cofork.ofπ (𝟙 B) (Subsingleton.elim _ _)
            isColimit := Limits.Cofork.IsColimit.mk _
              (fun s ↦ eqToHom (Subsingleton.elim B s.pt))
              (fun _ ↦ Subsingleton.elim _ _)
              (fun _ _ _ ↦ Subsingleton.elim _ _) }⟩⟩ }

@[simp]
theorem ofPUnit_obj : (ofPUnit.{u}).obj = Discrete PUnit.{u + 1} := rfl

end GaloisPrekosmos

/-! ### Morphisms of Galois prekosmoi -/

/-- A morphism of Galois prekosmoi `T' ⟶ T`, oriented in the direction of the left adjoint
`pushforward` (`f_! : T' ⥤ T`), with strong symmetric monoidal right adjoint `pullback`
(`f^! : T ⥤ T'`). -/
structure GaloisMorphism (T' : GaloisPrekosmos.{u', v'})
    (T : GaloisPrekosmos.{u, v}) : Type (max u v u' v') where
  /-- The pushforward (direct image) functor `f_! : T' ⥤ T`. -/
  pushforward : T'.obj ⥤ T.obj
  /-- The pullback (inverse image) functor `f^! : T ⥤ T'`. -/
  pullback : T.obj ⥤ T'.obj
  /-- The adjunction `f_! ⊣ f^!`. -/
  adj : pushforward ⊣ pullback
  /-- The strong symmetric (braided) monoidal structure on `f^!`. -/
  [instBraidedPullback : pullback.Braided]

attribute [instance] GaloisMorphism.instBraidedPullback

namespace GaloisMorphism

variable {T'' : GaloisPrekosmos.{u'', v''}}
variable {T' : GaloisPrekosmos.{u', v'}}
variable {T : GaloisPrekosmos.{u, v}}

/-- The doctrinal oplax monoidal structure on the pushforward `f_!` induced by `f_! ⊣ f^!`. -/
@[expose, instance_reducible]
def pushforwardOplaxMonoidal (f : GaloisMorphism T' T) : f.pushforward.OplaxMonoidal :=
  f.adj.leftAdjointOplaxMonoidal

/-- Definitional unfolding of `GaloisMorphism.pushforwardOplaxMonoidal`. -/
theorem pushforwardOplaxMonoidal_def (f : GaloisMorphism T' T) :
    f.pushforwardOplaxMonoidal = f.adj.leftAdjointOplaxMonoidal := rfl

/-- The adjunction `f_! ⊣ f^!` is monoidal with respect to `f.pushforwardOplaxMonoidal`. -/
theorem isMonoidal_adj (f : GaloisMorphism T' T) :
    let _ := f.pushforwardOplaxMonoidal
    f.adj.IsMonoidal := by
  let _ := f.pushforwardOplaxMonoidal
  change let _ := f.adj.leftAdjointOplaxMonoidal; f.adj.IsMonoidal
  infer_instance

/-- The doctrinal oplax braided structure on `f_!` induced by the braided pullback `f^!`. -/
theorem pushforwardOplaxBraided (f : GaloisMorphism T' T) :
    let _ := f.pushforwardOplaxMonoidal
    f.pushforward.OplaxBraided := by
  let _ := f.pushforwardOplaxMonoidal
  have _ : f.adj.IsMonoidal := f.isMonoidal_adj
  exact ⟨fun X Y ↦ f.adj.map_braiding_hom_comp_δ X Y⟩

/-- The identity morphism on a Galois prekosmos. -/
@[expose]
def id (T : GaloisPrekosmos.{u, v}) : GaloisMorphism T T where
  pushforward := 𝟭 T.obj
  pullback := 𝟭 T.obj
  adj := Adjunction.id
  instBraidedPullback := inferInstance

/-- Definitional unfolding of `GaloisMorphism.id`. -/
theorem id_def (T : GaloisPrekosmos.{u, v}) :
    id T = { pushforward := 𝟭 T.obj, pullback := 𝟭 T.obj, adj := Adjunction.id
             instBraidedPullback := inferInstance } := rfl

@[simp]
theorem id_pushforward (T : GaloisPrekosmos.{u, v}) : (id T).pushforward = 𝟭 T.obj := rfl

@[simp]
theorem id_pullback (T : GaloisPrekosmos.{u, v}) : (id T).pullback = 𝟭 T.obj := rfl

@[simp]
theorem id_adj (T : GaloisPrekosmos.{u, v}) : (id T).adj = Adjunction.id := rfl

/-- Composition of morphisms of Galois prekosmoi: for `f' : T'' ⟶ T'` and `f : T' ⟶ T`,
the composite `f'.comp f : T'' ⟶ T` has pushforward `(f')_! ⋙ f_!` and pullback
`f^! ⋙ (f')^!`. -/
@[expose]
def comp (f' : GaloisMorphism T'' T') (f : GaloisMorphism T' T) :
    GaloisMorphism T'' T where
  pushforward := f'.pushforward ⋙ f.pushforward
  pullback := f.pullback ⋙ f'.pullback
  adj := f'.adj.comp f.adj
  instBraidedPullback := inferInstance

/-- Definitional unfolding of `GaloisMorphism.comp`. -/
theorem comp_def (f' : GaloisMorphism T'' T') (f : GaloisMorphism T' T) :
    f'.comp f =
      { pushforward := f'.pushforward ⋙ f.pushforward
        pullback := f.pullback ⋙ f'.pullback
        adj := f'.adj.comp f.adj
        instBraidedPullback := inferInstance } := rfl

@[simp]
theorem comp_pushforward (f' : GaloisMorphism T'' T') (f : GaloisMorphism T' T) :
    (f'.comp f).pushforward = f'.pushforward ⋙ f.pushforward := rfl

@[simp]
theorem comp_pullback (f' : GaloisMorphism T'' T') (f : GaloisMorphism T' T) :
    (f'.comp f).pullback = f.pullback ⋙ f'.pullback := rfl

@[simp]
theorem comp_adj (f' : GaloisMorphism T'' T') (f : GaloisMorphism T' T) :
    (f'.comp f).adj = f'.adj.comp f.adj := rfl

end GaloisMorphism

/-! ### 2-morphisms and bicategory structure -/

/-- A 2-morphism (Galois transformation) between morphisms `f, g : T' ⟶ T` of Galois
prekosmoi is an oplax monoidal natural transformation `f^! ⟶ g^!` between their pullback
functors. -/
@[ext]
structure GaloisPrekosmosTrans {T' : GaloisPrekosmos.{u', v'}}
    {T : GaloisPrekosmos.{u, v}} (f g : GaloisMorphism T' T) :
    Type (max u v') where
  /-- The underlying natural transformation `f^! ⟶ g^!`. -/
  hom : f.pullback ⟶ g.pullback
  /-- Oplax monoidality of `hom`. -/
  [instIsOplaxMonoidal : NatTrans.IsOplaxMonoidal hom]

attribute [instance] GaloisPrekosmosTrans.instIsOplaxMonoidal

namespace GaloisPrekosmosTrans

variable {T''' : GaloisPrekosmos.{u''', v'''}}
variable {T'' : GaloisPrekosmos.{u'', v''}}
variable {T' : GaloisPrekosmos.{u', v'}}
variable {T : GaloisPrekosmos.{u, v}}

/-- Since pullbacks are strong monoidal, every Galois transformation is also monoidal. -/
theorem isMonoidal_hom {f g : GaloisMorphism T' T} (α : GaloisPrekosmosTrans f g) :
    NatTrans.IsMonoidal α.hom :=
  (NatTrans.isOplaxMonoidal_iff_isMonoidal α.hom).mp α.instIsOplaxMonoidal

instance instCategoryGaloisMorphism :
    Category.{max u v'} (GaloisMorphism T' T) where
  Hom := GaloisPrekosmosTrans
  id f := { hom := 𝟙 f.pullback }
  comp α β := { hom := α.hom ≫ β.hom }
  id_comp α := by ext1; exact Category.id_comp α.hom
  comp_id α := by ext1; exact Category.comp_id α.hom
  assoc α β γ := by ext1; exact Category.assoc α.hom β.hom γ.hom

@[simp]
theorem id_hom (f : GaloisMorphism T' T) :
    (𝟙 f : GaloisPrekosmosTrans f f).hom = 𝟙 f.pullback := rfl

@[simp]
theorem comp_hom {f g h : GaloisMorphism T' T} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

@[ext]
theorem hom_ext {f g : GaloisMorphism T' T} {α β : f ⟶ g}
    (h : α.hom = β.hom) : α = β := GaloisPrekosmosTrans.ext h

@[simp]
theorem hom_inv_id_hom_app {f g : GaloisMorphism T' T} (e : f ≅ g) (X : T.obj) :
    e.hom.hom.app X ≫ e.inv.hom.app X = 𝟙 (f.pullback.obj X) :=
  congrArg (fun τ ↦ τ.hom.app X) e.hom_inv_id

@[simp]
theorem inv_hom_id_hom_app {f g : GaloisMorphism T' T} (e : f ≅ g) (X : T.obj) :
    e.inv.hom.app X ≫ e.hom.hom.app X = 𝟙 (g.pullback.obj X) :=
  congrArg (fun τ ↦ τ.hom.app X) e.inv_hom_id

/-- Construct an isomorphism in `GaloisMorphism T' T` from an oplax monoidal natural
isomorphism between pullback functors. -/
@[expose]
def isoMk {f g : GaloisMorphism T' T} (e : f.pullback ≅ g.pullback)
    [NatTrans.IsOplaxMonoidal e.hom] : f ≅ g where
  hom := { hom := e.hom }
  inv := { hom := e.inv }
  hom_inv_id := by ext1; exact e.hom_inv_id
  inv_hom_id := by ext1; exact e.inv_hom_id

@[simp]
theorem isoMk_hom_hom {f g : GaloisMorphism T' T} (e : f.pullback ≅ g.pullback)
    [NatTrans.IsOplaxMonoidal e.hom] : (isoMk e).hom.hom = e.hom := rfl

@[simp]
theorem isoMk_inv_hom {f g : GaloisMorphism T' T} (e : f.pullback ≅ g.pullback)
    [NatTrans.IsOplaxMonoidal e.hom] : (isoMk e).inv.hom = e.inv := rfl

/-- Left whiskering of a 2-morphism `η : g ⟶ h` by `f : T'' ⟶ T'`. -/
@[expose]
def whiskerLeft (f : GaloisMorphism T'' T') {g h : GaloisMorphism T' T}
    (η : g ⟶ h) : f.comp g ⟶ f.comp h where
  hom := Functor.whiskerRight η.hom f.pullback
  instIsOplaxMonoidal := inferInstanceAs
    (NatTrans.IsOplaxMonoidal
      (F₁ := g.pullback ⋙ f.pullback) (F₂ := h.pullback ⋙ f.pullback)
      (Functor.whiskerRight η.hom f.pullback))

@[simp]
theorem whiskerLeft_hom (f : GaloisMorphism T'' T') {g h : GaloisMorphism T' T}
    (η : g ⟶ h) : (whiskerLeft f η).hom = Functor.whiskerRight η.hom f.pullback := rfl

/-- Right whiskering of a 2-morphism `η : f ⟶ g` by `h : T' ⟶ T`. -/
@[expose]
def whiskerRight {f g : GaloisMorphism T'' T'} (η : f ⟶ g)
    (h : GaloisMorphism T' T) : f.comp h ⟶ g.comp h where
  hom := Functor.whiskerLeft h.pullback η.hom
  instIsOplaxMonoidal := inferInstanceAs
    (NatTrans.IsOplaxMonoidal
      (F₁ := h.pullback ⋙ f.pullback) (F₂ := h.pullback ⋙ g.pullback)
      (Functor.whiskerLeft h.pullback η.hom))

@[simp]
theorem whiskerRight_hom {f g : GaloisMorphism T'' T'} (η : f ⟶ g)
    (h : GaloisMorphism T' T) :
    (whiskerRight η h).hom = Functor.whiskerLeft h.pullback η.hom := rfl

/-- Left whiskering of an isomorphism of Galois morphisms. -/
@[expose]
def whiskerLeftIso (f : GaloisMorphism T'' T') {g h : GaloisMorphism T' T}
    (η : g ≅ h) : f.comp g ≅ f.comp h where
  hom := whiskerLeft f η.hom
  inv := whiskerLeft f η.inv
  hom_inv_id := by ext X; simp [← Functor.map_comp]
  inv_hom_id := by ext X; simp [← Functor.map_comp]

@[simp]
theorem whiskerLeftIso_hom (f : GaloisMorphism T'' T')
    {g h : GaloisMorphism T' T} (η : g ≅ h) :
    (whiskerLeftIso f η).hom = whiskerLeft f η.hom := rfl

@[simp]
theorem whiskerLeftIso_inv (f : GaloisMorphism T'' T')
    {g h : GaloisMorphism T' T} (η : g ≅ h) :
    (whiskerLeftIso f η).inv = whiskerLeft f η.inv := rfl

/-- Right whiskering of an isomorphism of Galois morphisms. -/
@[expose]
def whiskerRightIso {f g : GaloisMorphism T'' T'} (η : f ≅ g)
    (h : GaloisMorphism T' T) : f.comp h ≅ g.comp h where
  hom := whiskerRight η.hom h
  inv := whiskerRight η.inv h
  hom_inv_id := by ext X; simp
  inv_hom_id := by ext X; simp

@[simp]
theorem whiskerRightIso_hom {f g : GaloisMorphism T'' T'} (η : f ≅ g)
    (h : GaloisMorphism T' T) : (whiskerRightIso η h).hom = whiskerRight η.hom h := rfl

@[simp]
theorem whiskerRightIso_inv {f g : GaloisMorphism T'' T'} (η : f ≅ g)
    (h : GaloisMorphism T' T) : (whiskerRightIso η h).inv = whiskerRight η.inv h := rfl

/-- The associator isomorphism `(f.comp g).comp h ≅ f.comp (g.comp h)`. -/
@[expose]
def associator (f : GaloisMorphism T''' T'') (g : GaloisMorphism T'' T')
    (h : GaloisMorphism T' T) :
    (f.comp g).comp h ≅ f.comp (g.comp h) where
  hom :=
    { hom := (Functor.associator h.pullback g.pullback f.pullback).inv
      instIsOplaxMonoidal :=
        @Iso.instIsOplaxMonoidalInv _ _ _ _ _ _
          ((h.pullback ⋙ g.pullback) ⋙ f.pullback)
          (h.pullback ⋙ (g.pullback ⋙ f.pullback)) _ _
          (Functor.associator h.pullback g.pullback f.pullback)
          (NatTrans.IsOplaxMonoidal.instAssociatorHom h.pullback g.pullback f.pullback) }
  inv :=
    { hom := (Functor.associator h.pullback g.pullback f.pullback).hom
      instIsOplaxMonoidal := inferInstanceAs
        (NatTrans.IsOplaxMonoidal
          (F₁ := (h.pullback ⋙ g.pullback) ⋙ f.pullback)
          (F₂ := h.pullback ⋙ (g.pullback ⋙ f.pullback))
          (Functor.associator h.pullback g.pullback f.pullback).hom) }
  hom_inv_id := by ext X; simp
  inv_hom_id := by ext X; simp

@[simp]
theorem associator_hom_hom (f : GaloisMorphism T''' T'')
    (g : GaloisMorphism T'' T') (h : GaloisMorphism T' T) :
    (associator f g h).hom.hom = (Functor.associator h.pullback g.pullback f.pullback).inv := rfl

@[simp]
theorem associator_inv_hom (f : GaloisMorphism T''' T'')
    (g : GaloisMorphism T'' T') (h : GaloisMorphism T' T) :
    (associator f g h).inv.hom = (Functor.associator h.pullback g.pullback f.pullback).hom := rfl

/-- The left unitor isomorphism `(id T').comp f ≅ f`. -/
@[expose]
def leftUnitor (f : GaloisMorphism T' T) :
    (GaloisMorphism.id T').comp f ≅ f where
  hom :=
    { hom := (Functor.rightUnitor f.pullback).hom
      instIsOplaxMonoidal := inferInstanceAs
        (NatTrans.IsOplaxMonoidal
          (F₁ := f.pullback ⋙ 𝟭 T'.obj) (F₂ := f.pullback)
          (Functor.rightUnitor f.pullback).hom) }
  inv :=
    { hom := (Functor.rightUnitor f.pullback).inv
      instIsOplaxMonoidal :=
        @Iso.instIsOplaxMonoidalInv _ _ _ _ _ _
          (f.pullback ⋙ 𝟭 T'.obj) f.pullback _ _
          (Functor.rightUnitor f.pullback) inferInstance }
  hom_inv_id := by ext X; simp
  inv_hom_id := by ext X; simp

@[simp]
theorem leftUnitor_hom_hom (f : GaloisMorphism T' T) :
    (leftUnitor f).hom.hom = (Functor.rightUnitor f.pullback).hom := rfl

@[simp]
theorem leftUnitor_inv_hom (f : GaloisMorphism T' T) :
    (leftUnitor f).inv.hom = (Functor.rightUnitor f.pullback).inv := rfl

/-- The right unitor isomorphism `f.comp (id T) ≅ f`. -/
@[expose]
def rightUnitor (f : GaloisMorphism T' T) :
    f.comp (GaloisMorphism.id T) ≅ f where
  hom :=
    { hom := (Functor.leftUnitor f.pullback).hom
      instIsOplaxMonoidal := inferInstanceAs
        (NatTrans.IsOplaxMonoidal
          (F₁ := 𝟭 T.obj ⋙ f.pullback) (F₂ := f.pullback)
          (Functor.leftUnitor f.pullback).hom) }
  inv :=
    { hom := (Functor.leftUnitor f.pullback).inv
      instIsOplaxMonoidal :=
        @Iso.instIsOplaxMonoidalInv _ _ _ _ _ _
          (𝟭 T.obj ⋙ f.pullback) f.pullback _ _
          (Functor.leftUnitor f.pullback) inferInstance }
  hom_inv_id := by ext X; simp
  inv_hom_id := by ext X; simp

@[simp]
theorem rightUnitor_hom_hom (f : GaloisMorphism T' T) :
    (rightUnitor f).hom.hom = (Functor.leftUnitor f.pullback).hom := rfl

@[simp]
theorem rightUnitor_inv_hom (f : GaloisMorphism T' T) :
    (rightUnitor f).inv.hom = (Functor.leftUnitor f.pullback).inv := rfl

instance instBicategoryGaloisPrekosmos :
    Bicategory.{max u v, max u v} (GaloisPrekosmos.{u, v}) where
  Hom := GaloisMorphism
  id := GaloisMorphism.id
  comp := GaloisMorphism.comp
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

end GaloisPrekosmosTrans

/-! ### Projection formula and morphism lexicon -/

namespace GaloisMorphism

variable {T' : GaloisPrekosmos.{u', v'}}
variable {T : GaloisPrekosmos.{u, v}}

/-- The canonical projection-formula morphism `f_! (X' ⊗ f^! Z) ⟶ f_! X' ⊗ Z` associated to a
morphism `f : T' ⟶ T` of Galois prekosmoi. -/
@[expose]
def projFormula (f : GaloisMorphism T' T) (X' : T'.obj) (Z : T.obj) :
    f.pushforward.obj (X' ⊗ f.pullback.obj Z) ⟶ f.pushforward.obj X' ⊗ Z :=
  let _ := f.pushforwardOplaxMonoidal
  Functor.OplaxMonoidal.δ f.pushforward X' (f.pullback.obj Z) ≫
    (f.pushforward.obj X' ◁ f.adj.counit.app Z)

/-- Definitional unfolding of `GaloisMorphism.projFormula`. -/
theorem projFormula_def (f : GaloisMorphism T' T) (X' : T'.obj) (Z : T.obj) :
    f.projFormula X' Z =
      let _ := f.pushforwardOplaxMonoidal
      Functor.OplaxMonoidal.δ f.pushforward X' (f.pullback.obj Z) ≫
        (f.pushforward.obj X' ◁ f.adj.counit.app Z) := rfl

/-- Left naturality of `projFormula` in the source object `X' : T'.obj`. -/
theorem projFormula_natural_left (f : GaloisMorphism T' T) {X' Y' : T'.obj}
    (h : X' ⟶ Y') (Z : T.obj) :
    f.pushforward.map (h ▷ f.pullback.obj Z) ≫ f.projFormula Y' Z =
      f.projFormula X' Z ≫ (f.pushforward.map h ▷ Z) := by
  let _ := f.pushforwardOplaxMonoidal
  dsimp only [projFormula]
  rw [← Functor.OplaxMonoidal.δ_natural_left_assoc, ← MonoidalCategory.whisker_exchange,
    Category.assoc]

/-- Right naturality of `projFormula` in the target object `Z : T.obj`. -/
theorem projFormula_natural_right (f : GaloisMorphism T' T) (X' : T'.obj)
    {Z₁ Z₂ : T.obj} (g : Z₁ ⟶ Z₂) :
    f.pushforward.map (X' ◁ f.pullback.map g) ≫ f.projFormula X' Z₂ =
      f.projFormula X' Z₁ ≫ (f.pushforward.obj X' ◁ g) := by
  let _ := f.pushforwardOplaxMonoidal
  dsimp only [projFormula]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
    f.adj.counit_naturality g, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- On the identity Galois morphism, `projFormula` reduces to the identity morphism. -/
@[simp]
theorem projFormula_id (T : GaloisPrekosmos.{u, v}) (X Z : T.obj) :
    (id T).projFormula X Z = 𝟙 (X ⊗ Z) := by
  let _ := (id T).pushforwardOplaxMonoidal
  change Adjunction.id.leftAdjointOplaxMonoidal.δ X Z ≫ (X ◁ 𝟙 Z) = 𝟙 (X ⊗ Z)
  rw [Adjunction.leftAdjointOplaxMonoidal_δ, Adjunction.homEquiv_counit]
  simp

/-- A morphism `f : T' ⟶ T` is connected if its pullback functor `f^!` is full and faithful. -/
@[expose]
def IsConnected (f : GaloisMorphism T' T) : Prop :=
  f.pullback.Full ∧ f.pullback.Faithful

/-- Characterization of `GaloisMorphism.IsConnected`. -/
theorem isConnected_iff (f : GaloisMorphism T' T) :
    f.IsConnected ↔ f.pullback.Full ∧ f.pullback.Faithful := Iff.rfl

/-- A morphism `f : T' ⟶ T` is locally connected if its projection-formula morphism
`f_! (X' ⊗ f^! Z) ⟶ f_! X' ⊗ Z` is an isomorphism for all `X' : T'` and `Z : T`. -/
@[expose]
def IsLocallyConnected (f : GaloisMorphism T' T) : Prop :=
  ∀ (X' : T'.obj) (Z : T.obj), IsIso (f.projFormula X' Z)

/-- Characterization of `GaloisMorphism.IsLocallyConnected`. -/
theorem isLocallyConnected_iff (f : GaloisMorphism T' T) :
    f.IsLocallyConnected ↔ ∀ (X' : T'.obj) (Z : T.obj), IsIso (f.projFormula X' Z) := Iff.rfl

/-- A morphism `f : T' ⟶ T` is étale if it is locally connected and its pushforward `f_!`
reflects isomorphisms. -/
@[expose]
def IsEtale (f : GaloisMorphism T' T) : Prop :=
  f.IsLocallyConnected ∧ f.pushforward.ReflectsIsomorphisms

/-- Characterization of `GaloisMorphism.IsEtale`. -/
theorem isEtale_iff (f : GaloisMorphism T' T) :
    f.IsEtale ↔ f.IsLocallyConnected ∧ f.pushforward.ReflectsIsomorphisms := Iff.rfl

/-- A morphism `f : T' ⟶ T` is surjective if its pullback `f^!` reflects isomorphisms and
preserves all reflexive coequalizers. -/
@[expose]
def IsSurjective (f : GaloisMorphism T' T) : Prop :=
  f.pullback.ReflectsIsomorphisms ∧
    ∀ ⦃A B : T.obj⦄ (u v : A ⟶ B) [IsReflexivePair u v],
      Limits.PreservesColimit (Limits.parallelPair u v) f.pullback

/-- Characterization of `GaloisMorphism.IsSurjective`. -/
theorem isSurjective_iff (f : GaloisMorphism T' T) :
    f.IsSurjective ↔
      f.pullback.ReflectsIsomorphisms ∧
        ∀ ⦃A B : T.obj⦄ (u v : A ⟶ B) [IsReflexivePair u v],
          Limits.PreservesColimit (Limits.parallelPair u v) f.pullback := Iff.rfl

/-- A morphism `f : T' ⟶ T` is an embedding if its pushforward `f_!` is full and faithful. -/
@[expose]
def IsEmbedding (f : GaloisMorphism T' T) : Prop :=
  f.pushforward.Full ∧ f.pushforward.Faithful

/-- Characterization of `GaloisMorphism.IsEmbedding`. -/
theorem isEmbedding_iff (f : GaloisMorphism T' T) :
    f.IsEmbedding ↔ f.pushforward.Full ∧ f.pushforward.Faithful := Iff.rfl

/-- A surjective Galois morphism preserves coequalizers of all reflexive pairs. -/
theorem IsSurjective.preservesColimitOfIsReflexivePair
    {T' : GaloisPrekosmos.{u', v}} {T : GaloisPrekosmos.{u, v}}
    {f : GaloisMorphism T' T} (hf : f.IsSurjective) :
    Monad.PreservesColimitOfIsReflexivePair f.pullback :=
  ⟨fun _ _ u v _ ↦ hf.2 u v⟩

/-- The pullback functor of a surjective Galois morphism is monadic. -/
@[expose, instance_reducible]
noncomputable def IsSurjective.monadicRightAdjoint
    {T' : GaloisPrekosmos.{u', v}} {T : GaloisPrekosmos.{u, v}}
    {f : GaloisMorphism T' T} (hf : f.IsSurjective) :
    MonadicRightAdjoint f.pullback :=
  have _ : f.pullback.ReflectsIsomorphisms := hf.1
  have _ : Monad.PreservesColimitOfIsReflexivePair f.pullback :=
    IsSurjective.preservesColimitOfIsReflexivePair hf
  Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms f.adj

/-- Definitional unfolding of `IsSurjective.monadicRightAdjoint`. -/
theorem IsSurjective.monadicRightAdjoint_def
    {T' : GaloisPrekosmos.{u', v}} {T : GaloisPrekosmos.{u, v}}
    {f : GaloisMorphism T' T} (hf : f.IsSurjective) :
    hf.monadicRightAdjoint =
      (have _ : f.pullback.ReflectsIsomorphisms := ((isSurjective_iff f).mp hf).1
      have _ : Monad.PreservesColimitOfIsReflexivePair f.pullback :=
        IsSurjective.preservesColimitOfIsReflexivePair hf
      Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms f.adj) :=
  rfl

@[simp]
theorem IsSurjective.monadicRightAdjoint_adj
    {T' : GaloisPrekosmos.{u', v}} {T : GaloisPrekosmos.{u, v}}
    {f : GaloisMorphism T' T} (hf : f.IsSurjective) :
    hf.monadicRightAdjoint.adj = f.adj :=
  rfl

/-- The identity morphism of any Galois prekosmos is connected. -/
theorem isConnected_id (T : GaloisPrekosmos.{u, v}) : (id T).IsConnected :=
  ⟨inferInstanceAs (𝟭 T.obj).Full, inferInstanceAs (𝟭 T.obj).Faithful⟩

/-- The identity morphism of any Galois prekosmos is locally connected. -/
theorem isLocallyConnected_id (T : GaloisPrekosmos.{u, v}) :
    (id T).IsLocallyConnected := by
  intro X Z; rw [projFormula_id]; exact IsIso.id _

/-- The identity morphism of any Galois prekosmos is étale. -/
theorem isEtale_id (T : GaloisPrekosmos.{u, v}) : (id T).IsEtale :=
  ⟨isLocallyConnected_id T, inferInstanceAs (𝟭 T.obj).ReflectsIsomorphisms⟩

/-- The identity morphism of any Galois prekosmos is surjective. -/
theorem isSurjective_id (T : GaloisPrekosmos.{u, v}) : (id T).IsSurjective :=
  ⟨inferInstanceAs (𝟭 T.obj).ReflectsIsomorphisms,
   fun _ _ u v _ ↦ inferInstanceAs (Limits.PreservesColimit (Limits.parallelPair u v) (𝟭 T.obj))⟩

/-- The identity morphism of any Galois prekosmos is an embedding. -/
theorem isEmbedding_id (T : GaloisPrekosmos.{u, v}) : (id T).IsEmbedding :=
  ⟨inferInstanceAs (𝟭 T.obj).Full, inferInstanceAs (𝟭 T.obj).Faithful⟩

end GaloisMorphism

/-! ### Galois `S`-prekosmoi, fiber points, and fundamental morphisms -/

/-- A Galois `S`-prekosmos: an object in the pseudoslice of Galois prekosmoi over `S`,
consisting of a Galois prekosmos `total` and a structure morphism `total ⟶ S`. -/
structure GaloisOver (S : GaloisPrekosmos.{u, v}) :
    Type (max u v (u' + 1) (v' + 1)) where
  /-- The underlying Galois prekosmos. -/
  total : GaloisPrekosmos.{u', v'}
  /-- The structure morphism to the base prekosmos `S`. -/
  hom : GaloisMorphism total S

namespace GaloisOver

/-- The base prekosmos `S` regarded as a Galois `S`-prekosmos via the identity morphism. -/
@[expose]
def id (S : GaloisPrekosmos.{u, v}) : GaloisOver.{u, v, u, v} S where
  total := S
  hom := GaloisMorphism.id S

/-- Definitional unfolding of `GaloisOver.id`. -/
theorem id_def (S : GaloisPrekosmos.{u, v}) :
    id S = { total := S, hom := GaloisMorphism.id S } := rfl

@[simp]
theorem id_total (S : GaloisPrekosmos.{u, v}) : (id S).total = S := rfl

@[simp]
theorem id_hom (S : GaloisPrekosmos.{u, v}) :
    (id S).hom = GaloisMorphism.id S := rfl

section Morphisms

variable {S : GaloisPrekosmos.{u, v}}
variable {t'' : GaloisOver.{u, v, u''', v'''} S}
variable {t' : GaloisOver.{u, v, u'', v''} S}
variable {t : GaloisOver.{u, v, u', v'} S}

/-- A 1-morphism `t' ⟶ t` of Galois `S`-prekosmoi: a morphism `hom : t'.total ⟶ t.total`
together with an invertible 2-morphism `hom.comp t.hom ≅ t'.hom`. -/
structure Hom (t' : GaloisOver.{u, v, u'', v''} S)
    (t : GaloisOver.{u, v, u', v'} S) : Type (max u v u' v' u'' v'') where
  /-- The underlying morphism of Galois prekosmoi. -/
  hom : GaloisMorphism t'.total t.total
  /-- The compatibility 2-isomorphism `hom.comp t.hom ≅ t'.hom`. -/
  compat : hom.comp t.hom ≅ t'.hom

/-- A 2-morphism `f ⟶ g` between 1-morphisms of Galois `S`-prekosmoi: a 2-morphism
`hom : f.hom ⟶ g.hom` compatible with the structure 2-isomorphisms. -/
@[ext]
structure TwoHom (f g : Hom t' t) : Type (max u' v'') where
  /-- The underlying 2-morphism `f.hom ⟶ g.hom`. -/
  hom : f.hom ⟶ g.hom
  /-- Compatibility with the structure 2-isomorphisms over `S`. -/
  compat_eq : GaloisPrekosmosTrans.whiskerRight hom t.hom ≫ g.compat.hom = f.compat.hom

instance instCategoryHom (t' : GaloisOver.{u, v, u'', v''} S)
    (t : GaloisOver.{u, v, u', v'} S) : Category.{max u' v''} (Hom t' t) where
  Hom := TwoHom
  id f := { hom := 𝟙 f.hom, compat_eq := by ext X; dsimp; exact Category.id_comp _ }
  comp {f g h} α β :=
    { hom := α.hom ≫ β.hom
      compat_eq := by
        have hw : GaloisPrekosmosTrans.whiskerRight (α.hom ≫ β.hom) t.hom =
            GaloisPrekosmosTrans.whiskerRight α.hom t.hom ≫
              GaloisPrekosmosTrans.whiskerRight β.hom t.hom := by ext X; simp
        rw [hw, Category.assoc, β.compat_eq, α.compat_eq] }
  id_comp α := by ext1; exact Category.id_comp α.hom
  comp_id α := by ext1; exact Category.comp_id α.hom
  assoc α β γ := by ext1; exact Category.assoc α.hom β.hom γ.hom

@[simp]
theorem TwoHom.id_hom (f : Hom t' t) : (𝟙 f : f ⟶ f).hom = 𝟙 f.hom := rfl

@[simp]
theorem TwoHom.comp_hom {f g h : Hom t' t} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

/-- The identity 1-morphism on a Galois `S`-prekosmos. -/
@[expose]
def Hom.id (t : GaloisOver.{u, v, u', v'} S) : Hom t t where
  hom := GaloisMorphism.id t.total
  compat := GaloisPrekosmosTrans.leftUnitor t.hom

/-- Definitional unfolding of `GaloisOver.Hom.id`. -/
theorem Hom.id_def (t : GaloisOver.{u, v, u', v'} S) :
    Hom.id t = { hom := GaloisMorphism.id t.total
                 compat := GaloisPrekosmosTrans.leftUnitor t.hom } := rfl

@[simp]
theorem Hom.id_hom (t : GaloisOver.{u, v, u', v'} S) :
    (Hom.id t).hom = GaloisMorphism.id t.total := rfl

@[simp]
theorem Hom.id_compat (t : GaloisOver.{u, v, u', v'} S) :
    (Hom.id t).compat = GaloisPrekosmosTrans.leftUnitor t.hom := rfl

/-- Composition of 1-morphisms of Galois `S`-prekosmoi. -/
@[expose]
def Hom.comp (f' : Hom t'' t') (f : Hom t' t) : Hom t'' t where
  hom := f'.hom.comp f.hom
  compat :=
    GaloisPrekosmosTrans.associator f'.hom f.hom t.hom ≪≫
      GaloisPrekosmosTrans.whiskerLeftIso f'.hom f.compat ≪≫
      f'.compat

/-- Definitional unfolding of `GaloisOver.Hom.comp`. -/
theorem Hom.comp_def (f' : Hom t'' t') (f : Hom t' t) :
    f'.comp f =
      { hom := f'.hom.comp f.hom
        compat :=
          GaloisPrekosmosTrans.associator f'.hom f.hom t.hom ≪≫
            GaloisPrekosmosTrans.whiskerLeftIso f'.hom f.compat ≪≫
            f'.compat } := rfl

@[simp]
theorem Hom.comp_hom (f' : Hom t'' t') (f : Hom t' t) :
    (f'.comp f).hom = f'.hom.comp f.hom := rfl

@[simp]
theorem Hom.comp_compat (f' : Hom t'' t') (f : Hom t' t) :
    (f'.comp f).compat =
      GaloisPrekosmosTrans.associator f'.hom f.hom t.hom ≪≫
        GaloisPrekosmosTrans.whiskerLeftIso f'.hom f.compat ≪≫
        f'.compat := rfl

end Morphisms

end GaloisOver

/-- A fiber point of a Galois `S`-prekosmos `t` is an étale `S`-morphism
`GaloisOver.id S ⟶ t`. -/
structure GaloisFiberPoint {S : GaloisPrekosmos.{u, v}}
    (t : GaloisOver.{u, v, u', v'} S) : Type (max u v u' v') where
  /-- The underlying `S`-morphism `id S ⟶ t`. -/
  hom : GaloisOver.Hom (GaloisOver.id S) t
  /-- The underlying Galois morphism is étale. -/
  isEtale : hom.hom.IsEtale

namespace GaloisFiberPoint

/-- The canonical identity fiber point of `GaloisOver.id S`. -/
@[expose]
def id (S : GaloisPrekosmos.{u, v}) :
    GaloisFiberPoint (GaloisOver.id S) where
  hom := GaloisOver.Hom.id (GaloisOver.id S)
  isEtale := GaloisMorphism.isEtale_id S

/-- Definitional unfolding of `GaloisFiberPoint.id`. -/
theorem id_def (S : GaloisPrekosmos.{u, v}) :
    id S = { hom := GaloisOver.Hom.id (GaloisOver.id S)
             isEtale := GaloisMorphism.isEtale_id S } := rfl

@[simp]
theorem id_hom (S : GaloisPrekosmos.{u, v}) :
    (id S).hom = GaloisOver.Hom.id (GaloisOver.id S) := rfl

end GaloisFiberPoint

/-- A Galois `S`-prekosmos `t` is a Galois `S`-category if it admits a surjective fiber point. -/
@[expose]
def IsGaloisCategory {S : GaloisPrekosmos.{u, v}}
    (t : GaloisOver.{u, v, u', v'} S) : Prop :=
  ∃ ω : GaloisFiberPoint t, ω.hom.hom.IsSurjective

/-- Characterization of `IsGaloisCategory`. -/
theorem isGaloisCategory_iff {S : GaloisPrekosmos.{u, v}}
    (t : GaloisOver.{u, v, u', v'} S) :
    IsGaloisCategory t ↔ ∃ ω : GaloisFiberPoint t, ω.hom.hom.IsSurjective := Iff.rfl

/-- The trivial `S`-prekosmos `GaloisOver.id S` is a Galois `S`-category. -/
theorem isGaloisCategory_id (S : GaloisPrekosmos.{u, v}) :
    IsGaloisCategory (GaloisOver.id S) :=
  ⟨GaloisFiberPoint.id S, GaloisMorphism.isSurjective_id S⟩

/-- A pointed Galois `S`-category: a Galois `S`-prekosmos equipped with a chosen surjective
fiber point. -/
structure PointedGaloisCategory (S : GaloisPrekosmos.{u, v}) :
    Type (max u v (u' + 1) (v' + 1)) where
  /-- The underlying Galois `S`-prekosmos. -/
  over : GaloisOver.{u, v, u', v'} S
  /-- The chosen fiber point. -/
  point : GaloisFiberPoint over
  /-- Surjectivity of the chosen fiber point. -/
  isSurjective : point.hom.hom.IsSurjective

namespace PointedGaloisCategory

/-- The underlying `S`-prekosmos of a pointed Galois `S`-category is a Galois `S`-category. -/
theorem toIsGaloisCategory {S : GaloisPrekosmos.{u, v}}
    (C : PointedGaloisCategory.{u, v, u', v'} S) : IsGaloisCategory C.over :=
  ⟨C.point, C.isSurjective⟩

/-- The trivial pointed Galois `S`-category on `GaloisOver.id S`. -/
@[expose]
def trivial (S : GaloisPrekosmos.{u, v}) :
    PointedGaloisCategory.{u, v, u, v} S where
  over := GaloisOver.id S
  point := GaloisFiberPoint.id S
  isSurjective := GaloisMorphism.isSurjective_id S

/-- Definitional unfolding of `PointedGaloisCategory.trivial`. -/
theorem trivial_def (S : GaloisPrekosmos.{u, v}) :
    trivial S = { over := GaloisOver.id S, point := GaloisFiberPoint.id S
                  isSurjective := GaloisMorphism.isSurjective_id S } := rfl

@[simp]
theorem trivial_over (S : GaloisPrekosmos.{u, v}) :
    (trivial S).over = GaloisOver.id S := rfl

@[simp]
theorem trivial_point (S : GaloisPrekosmos.{u, v}) :
    (trivial S).point = GaloisFiberPoint.id S := rfl

end PointedGaloisCategory

/-- A 1-morphism `f : t' ⟶ t` of Galois `S`-prekosmoi is fundamental if `t'` admits a
surjective fiber point `ω'` whose composite `ω' ≫ f` is an étale surjective fiber point of
`t`. -/
@[expose]
def GaloisOver.Hom.IsFundamental {S : GaloisPrekosmos.{u, v}}
    {t' : GaloisOver.{u, v, u'', v''} S} {t : GaloisOver.{u, v, u', v'} S}
    (f : GaloisOver.Hom t' t) : Prop :=
  ∃ ω' : GaloisFiberPoint t',
    ω'.hom.hom.IsSurjective ∧
      (GaloisOver.Hom.comp ω'.hom f).hom.IsEtale ∧
      (GaloisOver.Hom.comp ω'.hom f).hom.IsSurjective

/-- Characterization of `GaloisOver.Hom.IsFundamental`. -/
theorem GaloisOver.Hom.isFundamental_iff {S : GaloisPrekosmos.{u, v}}
    {t' : GaloisOver.{u, v, u'', v''} S} {t : GaloisOver.{u, v, u', v'} S}
    (f : GaloisOver.Hom t' t) :
    f.IsFundamental ↔
      ∃ ω' : GaloisFiberPoint t',
        ω'.hom.hom.IsSurjective ∧
          (GaloisOver.Hom.comp ω'.hom f).hom.IsEtale ∧
          (GaloisOver.Hom.comp ω'.hom f).hom.IsSurjective := Iff.rfl

/-- The identity 1-morphism on `GaloisOver.id S` is fundamental. -/
theorem GaloisOver.Hom.isFundamental_id_id (S : GaloisPrekosmos.{u, v}) :
    (GaloisOver.Hom.id (GaloisOver.id S)).IsFundamental := by
  refine ⟨GaloisFiberPoint.id S, GaloisMorphism.isSurjective_id S, ?_, ?_⟩
  · constructor
    · intro X Z
      dsimp only [GaloisOver.id_total] at X Z
      change IsIso
        (((GaloisMorphism.id S).comp (GaloisMorphism.id S)).projFormula X Z)
      have h : ((GaloisMorphism.id S).comp (GaloisMorphism.id S)).projFormula X Z =
          𝟙 (X ⊗ Z) := by
        let _ :=
          ((GaloisMorphism.id S).comp (GaloisMorphism.id S)).pushforwardOplaxMonoidal
        change (Adjunction.id.comp Adjunction.id).leftAdjointOplaxMonoidal.δ X Z ≫
            (X ◁ (Adjunction.id.comp Adjunction.id).counit.app Z) = 𝟙 (X ⊗ Z)
        rw [Adjunction.leftAdjointOplaxMonoidal_δ, Adjunction.homEquiv_counit]
        simp [Adjunction.comp_unit_app, Adjunction.comp_counit_app]
      rw [h]; exact IsIso.id _
    · exact inferInstanceAs (𝟭 S.obj ⋙ 𝟭 S.obj).ReflectsIsomorphisms
  · constructor
    · exact inferInstanceAs (𝟭 S.obj ⋙ 𝟭 S.obj).ReflectsIsomorphisms
    · intro A B u v _
      dsimp only [GaloisOver.id_total] at A B u v
      exact inferInstanceAs
        (Limits.PreservesColimit (Limits.parallelPair u v) (𝟭 S.obj ⋙ 𝟭 S.obj))

/-! ### Separation examples -/

namespace GaloisMorphism

private theorem punit_obj_eq (X Y : GaloisPrekosmos.ofPUnit.{u}.obj) : X = Y :=
  Subsingleton.elim (α := Discrete PUnit.{u + 1}) X Y

private theorem punit_hom_eq {X Y : GaloisPrekosmos.ofPUnit.{u}.obj} (f g : X ⟶ Y) :
    f = g := by cases f; cases g; rfl

private theorem type_hom_from_pempty_eq {Y : GaloisPrekosmos.ofType.{u}.obj}
    (f g : (PEmpty.{u + 1} : GaloisPrekosmos.ofType.{u}.obj) ⟶ Y) : f = g :=
  ConcreteCategory.hom_ext (C := Type u) f g (fun x ↦ PEmpty.elim x)

private def punitPushforward :
    GaloisPrekosmos.ofPUnit.{u}.obj ⥤ GaloisPrekosmos.ofType.{u}.obj :=
  (Functor.const (Discrete PUnit.{u + 1})).obj PEmpty.{u + 1}

private def punitPullback :
    GaloisPrekosmos.ofType.{u}.obj ⥤ GaloisPrekosmos.ofPUnit.{u}.obj :=
  (Functor.const (Type u)).obj (Discrete.mk PUnit.unit)

private noncomputable def punitAdj : punitPushforward.{u} ⊣ punitPullback.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun _ ↦ eqToHom (punit_obj_eq _ _)
          invFun := fun _ ↦ TypeCat.ofHom PEmpty.elim
          left_inv := fun f ↦ type_hom_from_pempty_eq _ f
          right_inv := fun _ ↦ punit_hom_eq _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ type_hom_from_pempty_eq _ _
      homEquiv_naturality_right := fun _ _ ↦ punit_hom_eq _ _ }

@[instance_reducible]
private def punitPullbackBraided : punitPullback.{u}.Braided :=
  let hMon : punitPullback.{u}.Monoidal :=
    Functor.CoreMonoidal.toMonoidal
      { εIso := eqToIso (punit_obj_eq _ _)
        μIso := fun _ _ ↦ eqToIso (punit_obj_eq _ _)
        μIso_hom_natural_left := fun _ _ ↦ punit_hom_eq _ _
        μIso_hom_natural_right := fun _ _ ↦ punit_hom_eq _ _
        associativity := fun _ _ _ ↦ punit_hom_eq _ _
        left_unitality := fun _ ↦ punit_hom_eq _ _
        right_unitality := fun _ ↦ punit_hom_eq _ _ }
  { toMonoidal := hMon, braided := fun _ _ ↦ punit_hom_eq _ _ }

/-- The canonical morphism from the terminal Galois prekosmos `ofPUnit` to `ofType`, whose
pushforward selects the empty type and whose pullback is the constant functor. -/
noncomputable def ofPUnitToType :
    GaloisMorphism GaloisPrekosmos.ofPUnit.{u} GaloisPrekosmos.ofType.{u} where
  pushforward := punitPushforward.{u}
  pullback := punitPullback.{u}
  adj := punitAdj.{u}
  instBraidedPullback := punitPullbackBraided.{u}

@[simp]
theorem ofPUnitToType_pushforward_obj (X : GaloisPrekosmos.ofPUnit.{u}.obj) :
    (ofPUnitToType.{u}).pushforward.obj X = PEmpty.{u + 1} := by rfl

@[simp]
theorem ofPUnitToType_pullback_obj (X : GaloisPrekosmos.ofType.{u}.obj) :
    (ofPUnitToType.{u}).pullback.obj X = Discrete.mk PUnit.unit := by rfl

/-- `ofPUnitToType` is an embedding (`pushforward` is full and faithful). -/
theorem isEmbedding_ofPUnitToType : (ofPUnitToType.{u}).IsEmbedding :=
  ⟨{ map_surjective := fun {X Y} g ↦
       ⟨eqToHom (punit_obj_eq X Y), type_hom_from_pempty_eq _ g⟩ },
   { map_injective := fun {_ _} {f g} _ ↦ punit_hom_eq f g }⟩

/-- The morphism `ofPUnitToType` is not connected (its pullback is not faithful). -/
theorem not_isConnected_ofPUnitToType : ¬ (ofPUnitToType.{u}).IsConnected := by
  intro hConn
  have hFaith : (ofPUnitToType.{u}).pullback.Faithful := hConn.2
  let f₁ : (PUnit.{u + 1} : GaloisPrekosmos.ofType.{u}.obj) ⟶ ULift.{u} Bool :=
    TypeCat.ofHom (fun _ ↦ ULift.up true)
  let f₂ : (PUnit.{u + 1} : GaloisPrekosmos.ofType.{u}.obj) ⟶ ULift.{u} Bool :=
    TypeCat.ofHom (fun _ ↦ ULift.up false)
  have hf : f₁ = f₂ := hFaith.map_injective (rfl : (ofPUnitToType.{u}).pullback.map f₁ = _)
  have hBool : ULift.up true = ULift.up false := by
    have hEval := congrArg (fun k : (PUnit.{u + 1} : Type u) ⟶ ULift.{u} Bool ↦ k PUnit.unit) hf
    simpa only [f₁, f₂, TypeCat.ofHom_apply] using hEval
  exact Bool.noConfusion (congrArg ULift.down hBool)

/-- The morphism `ofPUnitToType` is not surjective (its pullback does not reflect
isomorphisms). -/
theorem not_isSurjective_ofPUnitToType : ¬ (ofPUnitToType.{u}).IsSurjective := by
  intro hSurj
  have hRefl : (ofPUnitToType.{u}).pullback.ReflectsIsomorphisms := hSurj.1
  let f : (ULift.{u} Bool : GaloisPrekosmos.ofType.{u}.obj) ⟶ PUnit.{u + 1} :=
    TypeCat.ofHom (fun _ ↦ PUnit.unit)
  have _ : IsIso ((ofPUnitToType.{u}).pullback.map f) := IsIso.id _
  have hIso : IsIso f := hRefl.reflects f
  let g := inv f
  have hComp : f ≫ g = 𝟙 (ULift.{u} Bool) := IsIso.hom_inv_id f
  have hTrue : g PUnit.unit = ULift.up true := by
    have hEval := congrArg (fun k : ULift.{u} Bool ⟶ ULift.{u} Bool ↦ k (ULift.up true)) hComp
    simpa only [f, ConcreteCategory.comp_apply, TypeCat.ofHom_apply,
      ConcreteCategory.id_apply] using hEval
  have hFalse : g PUnit.unit = ULift.up false := by
    have hEval := congrArg (fun k : ULift.{u} Bool ⟶ ULift.{u} Bool ↦ k (ULift.up false)) hComp
    simpa only [f, ConcreteCategory.comp_apply, TypeCat.ofHom_apply,
      ConcreteCategory.id_apply] using hEval
  exact Bool.noConfusion (congrArg ULift.down (hTrue.symm.trans hFalse))

end GaloisMorphism

end CategoryTheory
