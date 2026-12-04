module

public import PaperLib.AlgebraicGeometry.Stack.AlgebraicStack
public import PaperLib.AlgebraicGeometry.Stack.Groupoid
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Sheafification

import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import TauCeti.AlgebraicGeometry.Scheme.ConstantOnClosed

/-!
# Coarse Étale Sheaves, Homotopy-Cartesian `π₀` Squares, and Closed Support

This module develops the big-étale coarse sheaf `π₀(𝒴)` of a stack over `Scheme.{u}`, proves
that fully faithful morphisms of stacks induce homotopy-cartesian `π₀` squares, characterizes
reduced support of closed subschemes, and establishes the pointwise `k`-point support criterion
over algebraically closed fields:

1. **Groupoid `π₀` and homotopy pullback squares**: `CategoryTheory.CatPi0`,
   `CategoryTheory.GrpdPi0PullbackObj`, `CategoryTheory.toGrpdPi0Pullback`, and
   `CategoryTheory.isEquivalence_toGrpdPi0Pullback_of_fullyFaithful`.
2. **Big étale coarse sheaf `π₀(𝒴)` and cartesian squares for fully faithful stack morphisms**:
   `TauCeti.AlgebraicGeometry.coarseEtaleSheaf`, `TauCeti.AlgebraicGeometry.coarseEtaleSheafMap`,
   `TauCeti.AlgebraicGeometry.toCoarseEtaleSheaf`,
   `TauCeti.AlgebraicGeometry.coarseEtaleSheafDiscreteIso`,
   `TauCeti.AlgebraicGeometry.IsFullyFaithfulStackMorphism`,
   `TauCeti.AlgebraicGeometry.StackPi0PullbackObj`,
   `TauCeti.AlgebraicGeometry.toStackPi0PullbackApp`,
   `TauCeti.AlgebraicGeometry.isEquivalence_toStackPi0PullbackApp_of_isFullyFaithful`.
3. **Reduced support of closed subschemes and algebraically closed pointwise criterion**:
   `AlgebraicGeometry.reducedSubscheme`, `AlgebraicGeometry.reducedSubschemeι`,
   `AlgebraicGeometry.IsSchemeSupportedIn`,
   `AlgebraicGeometry.isSchemeSupportedIn_iff_range_subset`,
   `AlgebraicGeometry.isSchemeSupportedIn_of_algClosed_pointwise`, and separation
   witnesses (`AlgebraicGeometry.isSchemeSupportedIn_origin_affineLine`,
   `AlgebraicGeometry.not_isSchemeSupportedIn_affineLine_origin`).

## Main declarations

* `CategoryTheory.CatPi0`, `CategoryTheory.GrpdPi0PullbackObj`,
  `CategoryTheory.toGrpdPi0Pullback`,
  `CategoryTheory.isEquivalence_toGrpdPi0Pullback_of_fullyFaithful`
* `TauCeti.AlgebraicGeometry.coarseEtaleSheaf`, `TauCeti.AlgebraicGeometry.coarseEtaleSheafMap`,
  `TauCeti.AlgebraicGeometry.toCoarseEtaleSheaf`,
  `TauCeti.AlgebraicGeometry.coarseEtaleSheafDiscreteIso`
* `TauCeti.AlgebraicGeometry.IsFullyFaithfulStackMorphism`,
  `TauCeti.AlgebraicGeometry.StackPi0PullbackObj`,
  `TauCeti.AlgebraicGeometry.toStackPi0PullbackApp`,
  `TauCeti.AlgebraicGeometry.isEquivalence_toStackPi0PullbackApp_of_isFullyFaithful`
* `AlgebraicGeometry.reducedSubscheme`, `AlgebraicGeometry.reducedSubschemeι`,
  `AlgebraicGeometry.IsSchemeSupportedIn`,
  `AlgebraicGeometry.isSchemeSupportedIn_iff_range_subset`,
  `AlgebraicGeometry.isSchemeSupportedIn_of_algClosed_pointwise`
* `AlgebraicGeometry.isSchemeSupportedIn_origin_affineLine`,
  `AlgebraicGeometry.not_isSchemeSupportedIn_affineLine_origin`
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe v' u' v u

/-! ### 1. Groupoid `π₀` and Homotopy Pullback Squares -/

namespace CategoryTheory

section GrpdPi0

/-- The isomorphism setoid on objects of a category `G`. -/
def catIsoSetoid (G : Type u') [Category.{v'} G] : Setoid G where
  r x y := Nonempty (x ≅ y)
  iseqv :=
    { refl := fun x ↦ ⟨Iso.refl x⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩ }

/-- Connected components / isomorphism classes `π₀(G)` of a category `G`. -/
def CatPi0 (G : Type u') [Category.{v'} G] : Type u' :=
  _root_.Quotient (catIsoSetoid G)

/-- Canonical quotient map `G → CatPi0 G`. -/
def CatPi0.mk {G : Type u'} [Category.{v'} G] (x : G) : CatPi0 G :=
  _root_.Quotient.mk (catIsoSetoid G) x

/-- Two objects have the same class in `CatPi0 G` iff they are isomorphic. -/
@[simp, grind =]
theorem CatPi0.mk_eq_mk_iff {G : Type u'} [Category.{v'} G] {x y : G} :
    CatPi0.mk x = CatPi0.mk y ↔ Nonempty (x ≅ y) :=
  _root_.Quotient.eq

/-- Functorial map `CatPi0 G → CatPi0 H` induced by `F : G ⥤ H`. -/
def CatPi0.map {G H : Type u'} [Category.{v'} G] [Category.{v'} H] (F : G ⥤ H) :
    CatPi0 G → CatPi0 H :=
  _root_.Quotient.lift (fun x ↦ CatPi0.mk (F.obj x)) fun _ _ ⟨e⟩ ↦
    CatPi0.mk_eq_mk_iff.2 ⟨F.mapIso e⟩

@[simp, grind =]
theorem CatPi0.map_mk {G H : Type u'} [Category.{v'} G] [Category.{v'} H] (F : G ⥤ H) (x : G) :
    CatPi0.map F (CatPi0.mk x) = CatPi0.mk (F.obj x) := rfl

/-- Objects of the homotopy pullback `π₀(G) ×_{π₀(H)} H` of a functor `F : G ⥤ H`. -/
@[ext]
structure GrpdPi0PullbackObj {G H : Type u'} [Category.{v'} G] [Category.{v'} H]
    (F : G ⥤ H) : Type u' where
  /-- Component class in `π₀(G)`. -/
  comp : CatPi0 G
  /-- Object in `H`. -/
  obj : H
  /-- Compatibility of `π₀(F)(comp)` with `[obj]` in `π₀(H)`. -/
  comm : CatPi0.map F comp = CatPi0.mk obj

/-- Category structure on `GrpdPi0PullbackObj F`. -/
instance instCategoryGrpdPi0PullbackObj {G H : Type u'} [Category.{v'} G] [Category.{v'} H]
    (F : G ⥤ H) : Category.{v'} (GrpdPi0PullbackObj F) where
  Hom p q := { α : p.obj ⟶ q.obj // p.comp = q.comp }
  id p := ⟨𝟙 p.obj, rfl⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.trans g.2⟩

/-- Groupoid structure on `GrpdPi0PullbackObj F` when `H` is a groupoid. -/
instance instGroupoidGrpdPi0PullbackObj {G H : Type u'} [Category.{v'} G] [Groupoid.{v'} H]
    (F : G ⥤ H) : Groupoid.{v'} (GrpdPi0PullbackObj F) where
  inv f := ⟨Groupoid.inv f.1, f.2.symm⟩
  inv_comp f := Subtype.ext (Groupoid.inv_comp f.1)
  comp_inv f := Subtype.ext (Groupoid.comp_inv f.1)

/-- Canonical comparison functor `G ⥤ GrpdPi0PullbackObj F`. -/
def toGrpdPi0Pullback {G H : Type u'} [Groupoid.{v'} G] [Groupoid.{v'} H]
    (F : G ⥤ H) : G ⥤ GrpdPi0PullbackObj F where
  obj x := ⟨CatPi0.mk x, F.obj x, rfl⟩
  map f := ⟨F.map f, CatPi0.mk_eq_mk_iff.2 ⟨asIso f⟩⟩
  map_id x := Subtype.ext (F.map_id x)
  map_comp f g := Subtype.ext (F.map_comp f g)

/-- For any fully faithful functor `F : G ⥤ H` between groupoids, the homotopy-pullback
comparison functor `G ⥤ π₀(G) ×_{π₀(H)} H` is an equivalence of categories. -/
theorem isEquivalence_toGrpdPi0Pullback_of_fullyFaithful {G H : Type u'}
    [Groupoid.{v'} G] [Groupoid.{v'} H] (F : G ⥤ H) [F.Full] [F.Faithful] :
    (toGrpdPi0Pullback F).IsEquivalence where
  faithful := ⟨fun {x y} f₁ f₂ h ↦ F.map_injective (congrArg Subtype.val h)⟩
  full := ⟨fun {x y} ⟨α, _⟩ ↦ ⟨F.preimage α, Subtype.ext (F.map_preimage α)⟩⟩
  essSurj := ⟨fun p ↦ by
    rcases p with ⟨c, y, hc⟩
    induction c using _root_.Quotient.ind with
    | _ x =>
      obtain ⟨e⟩ := CatPi0.mk_eq_mk_iff.1 hc
      refine ⟨x, ⟨⟨e.hom, rfl⟩, ⟨e.inv, rfl⟩, Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩⟩⟩

end GrpdPi0

end CategoryTheory

/-! ### 2. Big Étale Coarse Sheaves and Homotopy-Cartesian Squares of Stacks -/

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open PaperLib.AlgebraicGeometry.Stack
open PaperLib.CategoryTheory.Pseudofunctor
  (IsInGroupoids isoClassPresheaf isoClassPresheafMap IsoClass)
open scoped PaperLib.CategoryTheory.Pseudofunctor

attribute [local instance] uliftCategory

/-- The big-étale coarse sheaf `π₀(𝒴)` obtained by sheafifying `isoClassPresheaf 𝒴` for
`Scheme.etaleTopology.{u}`. -/
noncomputable def coarseEtaleSheaf (𝒴 : SchPseudofunctor.{u}) :
    Sheaf Scheme.etaleTopology.{u} (Type (u + 1)) :=
  (presheafToSheaf Scheme.etaleTopology.{u} (Type (u + 1))).obj
    (isoClassPresheaf 𝒴)

/-- Definitional unfolding of `coarseEtaleSheaf`. -/
lemma coarseEtaleSheaf_def (𝒴 : SchPseudofunctor.{u}) :
    coarseEtaleSheaf 𝒴 =
      (presheafToSheaf Scheme.etaleTopology.{u} (Type (u + 1))).obj
        (isoClassPresheaf 𝒴) := rfl

/-- Functorial morphism `π₀(ℳ) ⟶ π₀(𝒩)` of big étale coarse sheaves induced by a strong
transformation `f : ℳ ⟶ 𝒩`. -/
noncomputable def coarseEtaleSheafMap {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) :
    coarseEtaleSheaf ℳ ⟶ coarseEtaleSheaf 𝒩 :=
  (presheafToSheaf Scheme.etaleTopology.{u} (Type (u + 1))).map
    (isoClassPresheafMap f)

/-- Canonical sheafification unit `isoClassPresheaf 𝒴 ⟶ (coarseEtaleSheaf 𝒴).obj`. -/
noncomputable def toCoarseEtaleSheaf (𝒴 : SchPseudofunctor.{u}) :
    isoClassPresheaf 𝒴 ⟶ (coarseEtaleSheaf 𝒴).obj :=
  toSheafify Scheme.etaleTopology.{u} (isoClassPresheaf 𝒴)

/-- Naturality of `toCoarseEtaleSheaf` along `f : ℳ ⟶ 𝒩`. -/
@[reassoc (attr := simp)]
theorem toCoarseEtaleSheaf_naturality {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) :
    isoClassPresheafMap f ≫ toCoarseEtaleSheaf 𝒩 =
      toCoarseEtaleSheaf ℳ ≫ (coarseEtaleSheafMap f).hom :=
  (sheafificationAdjunction Scheme.etaleTopology.{u} (Type (u + 1))).unit.naturality
    (isoClassPresheafMap f)

/-- For an étale sheaf `F` of sets, the big étale coarse sheaf `π₀(discreteSchPseudofunctor F)` is
naturally isomorphic to `F ⋙ uliftFunctor`. -/
noncomputable def coarseEtaleSheafDiscreteIso
    (F : Sheaf Scheme.etaleTopology.{u} (Type u)) :
    (coarseEtaleSheaf (discreteSchPseudofunctor F.obj)).obj ≅
      F.obj ⋙ uliftFunctor.{u + 1, u} := by
  have hsheaf : Presheaf.IsSheaf Scheme.etaleTopology.{u} (F.obj ⋙ uliftFunctor.{u + 1, u}) := by
    rw [isSheaf_iff_isSheaf_of_type]
    exact Presieve.isSheaf_of_nat_equiv
      (fun {X} ↦ Equiv.ulift.{u + 1, u}.symm) (fun _ _ _ _ ↦ rfl)
      ((isSheaf_iff_isSheaf_of_type _ _).1 F.property)
  let G : Sheaf Scheme.etaleTopology.{u} (Type (u + 1)) :=
    ⟨F.obj ⋙ uliftFunctor.{u + 1, u}, hsheaf⟩
  have h1 : coarseEtaleSheaf (discreteSchPseudofunctor F.obj) ≅
      (presheafToSheaf Scheme.etaleTopology.{u} (Type (u + 1))).obj G.obj :=
    (presheafToSheaf Scheme.etaleTopology.{u} (Type (u + 1))).mapIso
      (isoClassPresheafDiscreteSchIso F.obj)
  have h2 : (presheafToSheaf Scheme.etaleTopology.{u} (Type (u + 1))).obj G.obj ≅ G :=
    asIso ((sheafificationAdjunction Scheme.etaleTopology.{u} (Type (u + 1))).counit.app G)
  exact (sheafToPresheaf Scheme.etaleTopology.{u} (Type (u + 1))).mapIso (h1 ≪≫ h2)

/-- A strong transformation `f : ℳ ⟶ 𝒩` of scheme pseudofunctors is **fully faithful** if each
fiber functor `ℳ(T) ⥤ 𝒩(T)` is fully faithful. -/
def IsFullyFaithfulStackMorphism {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) : Prop :=
  ∀ (T : Scheme.{u}), Nonempty (f.app (.mk (op T))).toFunctor.FullyFaithful

/-- Definitional unfolding of `IsFullyFaithfulStackMorphism`. -/
lemma isFullyFaithfulStackMorphism_def {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) :
    IsFullyFaithfulStackMorphism f =
      ∀ (T : Scheme.{u}), Nonempty (f.app (.mk (op T))).toFunctor.FullyFaithful := rfl

/-- Fiber objects of the 2-fiber product `π₀(ℳ) ×_{π₀(𝒩)} 𝒩` over a scheme `T`. -/
@[ext]
structure StackPi0PullbackObj {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) (T : Scheme.{u}) : Type (u + 1) where
  /-- Section of the big étale coarse sheaf `π₀(ℳ)(T)`. -/
  sec : (coarseEtaleSheaf ℳ).obj.obj (op T)
  /-- Object `y ∈ 𝒩(T)`. -/
  obj : 𝒩.obj (.mk (op T))
  /-- Compatibility of `π₀(f)(sec)` with `[y]` in `π₀(𝒩)(T)`. -/
  comm : (coarseEtaleSheafMap f).hom.app (op T) sec =
    (toCoarseEtaleSheaf 𝒩).app (op T) (IsoClass.mk obj)

/-- Category structure on `StackPi0PullbackObj f T`. -/
instance instCategoryStackPi0PullbackObj {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) (T : Scheme.{u}) :
    Category.{u, u + 1} (StackPi0PullbackObj f T) where
  Hom p q := { α : p.obj ⟶ q.obj // p.sec = q.sec }
  id p := ⟨𝟙 p.obj, rfl⟩
  comp a b := ⟨a.1 ≫ b.1, a.2.trans b.2⟩

/-- Groupoid structure on `StackPi0PullbackObj f T` when `𝒩` is fibered in groupoids. -/
noncomputable instance instGroupoidStackPi0PullbackObj {ℳ 𝒩 : SchPseudofunctor.{u}}
    [IsInGroupoids 𝒩] (f : Pseudofunctor.StrongTrans ℳ 𝒩) (T : Scheme.{u}) :
    Groupoid.{u, u + 1} (StackPi0PullbackObj f T) where
  inv a := ⟨@inv _ _ _ _ a.1 (IsGroupoid.all_isIso a.1), a.2.symm⟩
  inv_comp a := Subtype.ext (@IsIso.inv_hom_id _ _ _ _ a.1 (IsGroupoid.all_isIso a.1))
  comp_inv a := Subtype.ext (@IsIso.hom_inv_id _ _ _ _ a.1 (IsGroupoid.all_isIso a.1))

/-- Canonical fiber comparison functor `ℳ(T) ⥤ StackPi0PullbackObj f T`. -/
noncomputable def toStackPi0PullbackApp {ℳ 𝒩 : SchPseudofunctor.{u}} [IsInGroupoids ℳ]
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) (T : Scheme.{u}) :
    ℳ.obj (.mk (op T)) ⥤ StackPi0PullbackObj f T where
  obj x :=
    { sec := (toCoarseEtaleSheaf ℳ).app (op T) (IsoClass.mk x)
      obj := (f.app (.mk (op T))).toFunctor.obj x
      comm := by
        have hnat := NatTrans.congr_app (toCoarseEtaleSheaf_naturality f) (op T)
        exact (congrArg (fun α ↦ α (IsoClass.mk x)) hnat).symm }
  map {x y} g :=
    let _ := IsGroupoid.all_isIso g
    { val := (f.app (.mk (op T))).toFunctor.map g
      property := congrArg ((toCoarseEtaleSheaf ℳ).app (op T))
        (IsoClass.mk_eq_mk_iff.2 ⟨asIso g⟩) }
  map_id x := Subtype.ext ((f.app (.mk (op T))).toFunctor.map_id x)
  map_comp g₁ g₂ := Subtype.ext ((f.app (.mk (op T))).toFunctor.map_comp g₁ g₂)

private theorem exists_cover_toSheafify (P : Scheme.{u}ᵒᵖ ⥤ Type (u + 1)) (T : Scheme.{u})
    (s : ((presheafToSheaf Scheme.etaleTopology.{u} (Type (u + 1))).obj P).obj.obj (op T)) :
    ∃ (B : Scheme.etaleTopology.{u}.Cover T) (w : ∀ I : B.Arrow, P.obj (op I.Y)),
      ∀ I : B.Arrow,
        (toSheafify Scheme.etaleTopology.{u} P).app (op I.Y) (w I) =
          ((presheafToSheaf Scheme.etaleTopology.{u} (Type (u + 1))).obj P).obj.map I.f.op s := by
  let S : Sieve T := Presheaf.imageSieve (toSheafify Scheme.etaleTopology.{u} P) s
  have hS : S ∈ Scheme.etaleTopology.{u} T :=
    Presheaf.imageSieve_mem Scheme.etaleTopology.{u} (toSheafify Scheme.etaleTopology.{u} P) s
  let B : Scheme.etaleTopology.{u}.Cover T := ⟨S, hS⟩
  have hw : ∀ I : B.Arrow, ∃ x : P.obj (op I.Y),
      (toSheafify Scheme.etaleTopology.{u} P).app (op I.Y) x =
        ((presheafToSheaf Scheme.etaleTopology.{u} (Type (u + 1))).obj P).obj.map I.f.op s :=
    fun I ↦ I.hf
  choose w hw using hw
  exact ⟨B, w, hw⟩

private theorem exists_cover_of_toSheafify_eq (P : Scheme.{u}ᵒᵖ ⥤ Type (u + 1)) (U : Scheme.{u})
    {a b : P.obj (op U)}
    (hab : (toSheafify Scheme.etaleTopology.{u} P).app (op U) a =
      (toSheafify Scheme.etaleTopology.{u} P).app (op U) b) :
    ∃ (W : Scheme.etaleTopology.{u}.Cover U),
      ∀ K : W.Arrow, P.map K.f.op a = P.map K.f.op b := by
  let S : Sieve U := Presheaf.equalizerSieve (F := P) a b
  have hS : S ∈ Scheme.etaleTopology.{u} U :=
    Presheaf.equalizerSieve_mem Scheme.etaleTopology.{u}
      (toSheafify Scheme.etaleTopology.{u} P) a b hab
  exact ⟨⟨S, hS⟩, fun K ↦ K.hf⟩

private def transportDescentDataOfIso {F : SchPseudofunctor.{u}}
    {ι : Type*} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S}
    (D : F.DescentData f) (obj' : ∀ i, F.obj (.mk (op (X i))))
    (e : ∀ i, obj' i ≅ D.obj i) : F.DescentData f where
  obj := obj'
  hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
    (F.map f₁.op.toLoc).toFunctor.map (e i₁).hom ≫
      D.hom q f₁ f₂ hf₁ hf₂ ≫
      (F.map f₂.op.toLoc).toFunctor.map (e i₂).inv
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
    have hD := D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
    dsimp [pullHom] at hD ⊢
    simp only [Functor.map_comp, Category.assoc]
    have nat1 :=
      (Cat.Hom.toNatIso (F.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
        (by rw [← hgf₁]; rfl))).hom.naturality (e i₁).hom
    have nat2 :=
      (Cat.Hom.toNatIso (F.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
        (by rw [← hgf₂]; rfl))).inv.naturality (e i₂).inv
    simp only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv] at nat1 nat2
    dsimp at nat1 nat2
    rw [← reassoc_of% nat1]
    calc
      (F.map gf₁.op.toLoc).toFunctor.map (e i₁).hom ≫
          ((F.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
            (by rw [← hgf₁]; rfl)).hom.toNatTrans.app (D.obj i₁) ≫
          (F.map g.op.toLoc).toFunctor.map (D.hom q f₁ f₂ hf₁ hf₂) ≫
          (F.map g.op.toLoc).toFunctor.map ((F.map f₂.op.toLoc).toFunctor.map (e i₂).inv) ≫
          (F.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
            (by rw [← hgf₂]; rfl)).inv.toNatTrans.app (obj' i₂))
        = (F.map gf₁.op.toLoc).toFunctor.map (e i₁).hom ≫
            (((F.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
              (by rw [← hgf₁]; rfl)).hom.toNatTrans.app (D.obj i₁) ≫
            (F.map g.op.toLoc).toFunctor.map (D.hom q f₁ f₂ hf₁ hf₂) ≫
            (F.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
              (by rw [← hgf₂]; rfl)).inv.toNatTrans.app (D.obj i₂)) ≫
            (F.map gf₂.op.toLoc).toFunctor.map (e i₂).inv) := by
          simp only [Category.assoc, nat2]
      _ = (F.map gf₁.op.toLoc).toFunctor.map (e i₁).hom ≫
            D.hom q' gf₁ gf₂ _ _ ≫
            (F.map gf₂.op.toLoc).toFunctor.map (e i₂).inv := by
          rw [hD]
  hom_self Y q i g hg := by
    rw [D.hom_self q g hg, Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id]
    exact (F.map g.op.toLoc).toFunctor.map_id _
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    simp only [Category.assoc]
    rw [← Category.assoc ((F.map f₂.op.toLoc).toFunctor.map (e i₂).inv),
      ← Functor.map_comp, Iso.inv_hom_id, (F.map f₂.op.toLoc).toFunctor.map_id, Category.id_comp,
      D.hom_comp_assoc q f₁ f₂ f₃ hf₁ hf₂ hf₃]

private lemma strongTrans_naturality_comp_app {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) {X Y Z : Scheme.{u}}
    (u : Y ⟶ X) (v : Z ⟶ Y) (w : Z ⟶ X) (h : v ≫ u = w)
    (x : ℳ.obj (.mk (op X))) :
    ((Cat.Hom.toNatIso (f.naturality w.op.toLoc)).app x).hom =
      (f.app (.mk (op Z))).toFunctor.map
        ((ℳ.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app x) ≫
      ((Cat.Hom.toNatIso (f.naturality v.op.toLoc)).app ((ℳ.map u.op.toLoc).toFunctor.obj x)).hom ≫
      (𝒩.map v.op.toLoc).toFunctor.map (((Cat.Hom.toNatIso (f.naturality u.op.toLoc)).app x).hom) ≫
      (𝒩.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc
        (by rw [← h]; rfl)).inv.toNatTrans.app ((f.app (.mk (op X))).toFunctor.obj x) := by
  subst h
  have nc := congrArg (fun η ↦ η.toNatTrans.app x)
    (f.naturality_comp u.op.toLoc v.op.toLoc)
  dsimp [Pseudofunctor.mapComp'] at nc ⊢
  simp only [Category.id_comp, Category.comp_id] at nc
  have hcancel :
      (𝒩.mapComp u.op.toLoc v.op.toLoc).hom.toNatTrans.app ((f.app (.mk (op X))).toFunctor.obj x) ≫
      (𝒩.mapComp u.op.toLoc v.op.toLoc).inv.toNatTrans.app ((f.app (.mk (op X))).toFunctor.obj x) =
      𝟙 _ :=
    congrArg (fun η ↦ η.toNatTrans.app ((f.app (.mk (op X))).toFunctor.obj x))
      (𝒩.mapComp u.op.toLoc v.op.toLoc).hom_inv_id
  have h1 := congrArg (· ≫ (𝒩.mapComp u.op.toLoc v.op.toLoc).inv.toNatTrans.app
    ((f.app (.mk (op X))).toFunctor.obj x)) nc
  simp only [Category.assoc, hcancel, Category.comp_id] at h1
  have hm1 :
      (((ℳ.mapFunctor { as := op X } { as := op Z }).map (𝟙 (u.op.toLoc ≫ v.op.toLoc)) ≫
        (ℳ.mapComp u.op.toLoc v.op.toLoc).hom).toNatTrans.app x) =
      (ℳ.mapComp u.op.toLoc v.op.toLoc).hom.toNatTrans.app x :=
    congrArg (fun η ↦ η.toNatTrans.app x)
      ((congrArg (· ≫ (ℳ.mapComp u.op.toLoc v.op.toLoc).hom)
        ((ℳ.mapFunctor { as := op X } { as := op Z }).map_id _)).trans (Category.id_comp _))
  have hn1 :
      (((𝒩.mapComp u.op.toLoc v.op.toLoc).inv ≫
        (𝒩.mapFunctor { as := op X } { as := op Z }).map
          (𝟙 (u.op.toLoc ≫ v.op.toLoc))).toNatTrans.app
          ((f.app (.mk (op X))).toFunctor.obj x)) =
      (𝒩.mapComp u.op.toLoc v.op.toLoc).inv.toNatTrans.app ((f.app (.mk (op X))).toFunctor.obj x) :=
    congrArg (fun η ↦ η.toNatTrans.app ((f.app (.mk (op X))).toFunctor.obj x))
      ((congrArg ((𝒩.mapComp u.op.toLoc v.op.toLoc).inv ≫ ·)
        ((𝒩.mapFunctor { as := op X } { as := op Z }).map_id _)).trans (Category.comp_id _))
  exact h1.trans (congrArg₂ (· ≫ ·)
    (congrArg ((f.app (.mk (op Z))).toFunctor.map) hm1.symm)
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hn1.symm)))

private lemma strongTrans_naturality_comp_symm_app {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) {X Y Z : Scheme.{u}}
    (u : Y ⟶ X) (v : Z ⟶ Y) (w : Z ⟶ X) (h : v ≫ u = w)
    (x : ℳ.obj (.mk (op X))) :
    ((Cat.Hom.toNatIso (f.naturality w.op.toLoc)).inv.app x) =
      (𝒩.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc
        (by rw [← h]; rfl)).hom.toNatTrans.app ((f.app (.mk (op X))).toFunctor.obj x) ≫
      (𝒩.map v.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (f.naturality u.op.toLoc)).inv.app x) ≫
      (Cat.Hom.toNatIso (f.naturality v.op.toLoc)).inv.app
        ((ℳ.map u.op.toLoc).toFunctor.obj x) ≫
      (f.app (.mk (op Z))).toFunctor.map
        ((ℳ.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc
          (by rw [← h]; rfl)).inv.toNatTrans.app x) := by
  apply (cancel_epi ((Cat.Hom.toNatIso (f.naturality w.op.toLoc)).hom.app x)).1
  have hid : ((Cat.Hom.toNatIso (f.naturality w.op.toLoc)).hom.app x) ≫
      ((Cat.Hom.toNatIso (f.naturality w.op.toLoc)).inv.app x) = 𝟙 _ :=
    (Cat.Hom.toNatIso (f.naturality w.op.toLoc)).hom_inv_id_app x
  rw [hid]
  have happ : ((Cat.Hom.toNatIso (f.naturality w.op.toLoc)).hom.app x) =
      (f.app (.mk (op Z))).toFunctor.map
        ((ℳ.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app x) ≫
      (Cat.Hom.toNatIso (f.naturality v.op.toLoc)).hom.app ((ℳ.map u.op.toLoc).toFunctor.obj x) ≫
      (𝒩.map v.op.toLoc).toFunctor.map ((Cat.Hom.toNatIso (f.naturality u.op.toLoc)).hom.app x) ≫
      (𝒩.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc
        (by rw [← h]; rfl)).inv.toNatTrans.app ((f.app (.mk (op X))).toFunctor.obj x) :=
    strongTrans_naturality_comp_app f u v w h x
  rw [happ]
  have hcN :
      (𝒩.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app
        ((f.app (.mk (op X))).toFunctor.obj x) ≫
      (𝒩.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app
        ((f.app (.mk (op X))).toFunctor.obj x) = 𝟙 _ :=
    congrArg (fun η ↦ η.toNatTrans.app ((f.app (.mk (op X))).toFunctor.obj x))
      (𝒩.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc (by rw [← h]; rfl)).inv_hom_id
  have hcU :
      ((Cat.Hom.toNatIso (f.naturality u.op.toLoc)).hom.app x) ≫
      ((Cat.Hom.toNatIso (f.naturality u.op.toLoc)).inv.app x) = 𝟙 _ :=
    (Cat.Hom.toNatIso (f.naturality u.op.toLoc)).hom_inv_id_app x
  have hcU_map :
      (𝒩.map v.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (f.naturality u.op.toLoc)).hom.app x) ≫
      (𝒩.map v.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (f.naturality u.op.toLoc)).inv.app x) = 𝟙 _ := by
    rw [← Functor.map_comp, hcU]
    exact (𝒩.map v.op.toLoc).toFunctor.map_id _
  have hcV :
      ((Cat.Hom.toNatIso (f.naturality v.op.toLoc)).hom.app
        ((ℳ.map u.op.toLoc).toFunctor.obj x)) ≫
      ((Cat.Hom.toNatIso (f.naturality v.op.toLoc)).inv.app
        ((ℳ.map u.op.toLoc).toFunctor.obj x)) = 𝟙 _ :=
    (Cat.Hom.toNatIso (f.naturality v.op.toLoc)).hom_inv_id_app
      ((ℳ.map u.op.toLoc).toFunctor.obj x)
  have hcM :
      (ℳ.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app x ≫
      (ℳ.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app x =
      𝟙 _ :=
    congrArg (fun η ↦ η.toNatTrans.app x)
      (ℳ.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc (by rw [← h]; rfl)).hom_inv_id
  have hcM_map :
      (f.app (.mk (op Z))).toFunctor.map
        ((ℳ.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app x) ≫
      (f.app (.mk (op Z))).toFunctor.map
        ((ℳ.mapComp' u.op.toLoc v.op.toLoc w.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app x) =
      𝟙 _ := by
    rw [← Functor.map_comp, hcM]
    exact (f.app (.mk (op Z))).toFunctor.map_id _
  simp only [Category.assoc]
  let tail3 :=
    (f.app (.mk (op Z))).toFunctor.map
      ((Pseudofunctor.mapComp' ℳ u.op.toLoc v.op.toLoc w.op.toLoc
        (by rw [← h]; rfl)).inv.toNatTrans.app x)
  let tail2 :=
    ((Cat.Hom.toNatIso (f.naturality v.op.toLoc)).inv.app
      ((ℳ.map u.op.toLoc).toFunctor.obj x)) ≫ tail3
  let tail1 :=
    (𝒩.map v.op.toLoc).toFunctor.map
      ((Cat.Hom.toNatIso (f.naturality u.op.toLoc)).inv.app x) ≫ tail2
  have hs1 := (Category.assoc _ _ tail1).symm.trans
    ((congrArg (· ≫ tail1) hcN).trans (Category.id_comp tail1))
  have hs2 := (congrArg (_ ≫ ·) hs1).trans
    ((Category.assoc _ _ tail2).symm.trans
      ((congrArg (· ≫ tail2) hcU_map).trans (Category.id_comp tail2)))
  have hs3 := (congrArg (_ ≫ ·) hs2).trans
    ((Category.assoc _ _ tail3).symm.trans
      ((congrArg (· ≫ tail3) hcV).trans (Category.id_comp tail3)))
  exact ((congrArg (_ ≫ ·) hs3).trans hcM_map).symm

private noncomputable def dHomN {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) {T : Scheme.{u}} {ι : Type*}
    {X : ι → Scheme.{u}} (covMap : ∀ i, X i ⟶ T) (pObj : 𝒩.obj (.mk (op T)))
    (xC : ∀ i, ℳ.obj (.mk (op (X i))))
    (αC : ∀ i, (f.app (.mk (op (X i)))).toFunctor.obj (xC i) ≅
      (𝒩.map (covMap i).op.toLoc).toFunctor.obj pObj)
    {Y : Scheme.{u}} (q : Y ⟶ T) {i₁ i₂ : ι} (g₁ : Y ⟶ X i₁) (g₂ : Y ⟶ X i₂)
    (hg₁ : g₁ ≫ covMap i₁ = q) (hg₂ : g₂ ≫ covMap i₂ = q) :
    (f.app (.mk (op (X i₁))) ≫ 𝒩.map g₁.op.toLoc).toFunctor.obj (xC i₁) ⟶
      (f.app (.mk (op (X i₂))) ≫ 𝒩.map g₂.op.toLoc).toFunctor.obj (xC i₂) :=
  (transportDescentDataOfIso ((𝒩.toDescentData covMap).obj pObj)
    (fun i ↦ (f.app (.mk (op (X i)))).toFunctor.obj (xC i)) αC).hom q g₁ g₂ hg₁ hg₂

private lemma dHomN_self {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) {T : Scheme.{u}} {ι : Type*}
    {X : ι → Scheme.{u}} (covMap : ∀ i, X i ⟶ T) (pObj : 𝒩.obj (.mk (op T)))
    (xC : ∀ i, ℳ.obj (.mk (op (X i))))
    (αC : ∀ i, (f.app (.mk (op (X i)))).toFunctor.obj (xC i) ≅
      (𝒩.map (covMap i).op.toLoc).toFunctor.obj pObj)
    {Y : Scheme.{u}} (q : Y ⟶ T) (i : ι) (g : Y ⟶ X i) (hg : g ≫ covMap i = q) :
    dHomN f covMap pObj xC αC q g g hg hg = 𝟙 _ :=
  (transportDescentDataOfIso ((𝒩.toDescentData covMap).obj pObj)
    (fun j ↦ (f.app (.mk (op (X j)))).toFunctor.obj (xC j)) αC).hom_self q g hg

private lemma dHomN_comp {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) {T : Scheme.{u}} {ι : Type*}
    {X : ι → Scheme.{u}} (covMap : ∀ i, X i ⟶ T) (pObj : 𝒩.obj (.mk (op T)))
    (xC : ∀ i, ℳ.obj (.mk (op (X i))))
    (αC : ∀ i, (f.app (.mk (op (X i)))).toFunctor.obj (xC i) ≅
      (𝒩.map (covMap i).op.toLoc).toFunctor.obj pObj)
    {Y : Scheme.{u}} (q : Y ⟶ T) {i₁ i₂ i₃ : ι}
    (g₁ : Y ⟶ X i₁) (g₂ : Y ⟶ X i₂) (g₃ : Y ⟶ X i₃)
    (hg₁ : g₁ ≫ covMap i₁ = q) (hg₂ : g₂ ≫ covMap i₂ = q) (hg₃ : g₃ ≫ covMap i₃ = q) :
    dHomN f covMap pObj xC αC q g₁ g₂ hg₁ hg₂ ≫
      dHomN f covMap pObj xC αC q g₂ g₃ hg₂ hg₃ =
    dHomN f covMap pObj xC αC q g₁ g₃ hg₁ hg₃ :=
  (transportDescentDataOfIso ((𝒩.toDescentData covMap).obj pObj)
    (fun j ↦ (f.app (.mk (op (X j)))).toFunctor.obj (xC j)) αC).hom_comp q g₁ g₂ g₃ hg₁ hg₂ hg₃

private lemma dHomN_pullHom {ℳ 𝒩 : SchPseudofunctor.{u}}
    (f : Pseudofunctor.StrongTrans ℳ 𝒩) {T : Scheme.{u}} {ι : Type*}
    {X : ι → Scheme.{u}} (covMap : ∀ i, X i ⟶ T) (pObj : 𝒩.obj (.mk (op T)))
    (xC : ∀ i, ℳ.obj (.mk (op (X i))))
    (αC : ∀ i, (f.app (.mk (op (X i)))).toFunctor.obj (xC i) ≅
      (𝒩.map (covMap i).op.toLoc).toFunctor.obj pObj)
    {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) (q : Y ⟶ T) (q' : Y' ⟶ T) (hq : g ≫ q = q')
    {i₁ i₂ : ι} (g₁ : Y ⟶ X i₁) (g₂ : Y ⟶ X i₂)
    (hg₁ : g₁ ≫ covMap i₁ = q) (hg₂ : g₂ ≫ covMap i₂ = q)
    (gf₁ : Y' ⟶ X i₁) (gf₂ : Y' ⟶ X i₂)
    (hgf₁ : g ≫ g₁ = gf₁) (hgf₂ : g ≫ g₂ = gf₂)
    (hgf₁' : gf₁ ≫ covMap i₁ = q') (hgf₂' : gf₂ ≫ covMap i₂ = q') :
    (𝒩.mapComp' g₁.op.toLoc g.op.toLoc gf₁.op.toLoc
        (by rw [← hgf₁]; rfl)).hom.toNatTrans.app
        ((f.app (.mk (op (X i₁)))).toFunctor.obj (xC i₁)) ≫
      (𝒩.map g.op.toLoc).toFunctor.map (dHomN f covMap pObj xC αC q g₁ g₂ hg₁ hg₂) ≫
      (𝒩.mapComp' g₂.op.toLoc g.op.toLoc gf₂.op.toLoc
        (by rw [← hgf₂]; rfl)).inv.toNatTrans.app
        ((f.app (.mk (op (X i₂)))).toFunctor.obj (xC i₂)) =
      dHomN f covMap pObj xC αC q' gf₁ gf₂ hgf₁' hgf₂' :=
  (transportDescentDataOfIso ((𝒩.toDescentData covMap).obj pObj)
    (fun j ↦ (f.app (.mk (op (X j)))).toFunctor.obj (xC j)) αC).pullHom_hom
    g q q' hq g₁ g₂ hg₁ hg₂ gf₁ gf₂ hgf₁ hgf₂

/-- **Homotopy-cartesian `π₀` square for fully faithful morphisms of étale stacks**: if `ℳ` and `𝒩`
are étale stacks in groupoids and `f : ℳ ⟶ 𝒩` is fully faithful, then for every scheme `T` the
canonical functor `ℳ(T) ⥤ π₀(ℳ)(T) ×_{π₀(𝒩)(T)} 𝒩(T)` is an equivalence of categories. -/
theorem isEquivalence_toStackPi0PullbackApp_of_isFullyFaithful
    {ℳ 𝒩 : SchPseudofunctor.{u}} [IsInGroupoids ℳ] [IsInGroupoids 𝒩]
    (hℳ : ℳ.IsStack Scheme.etaleTopology.{u}) (h𝒩 : 𝒩.IsStack Scheme.etaleTopology.{u})
    {f : Pseudofunctor.StrongTrans ℳ 𝒩} (hf : IsFullyFaithfulStackMorphism f)
    (T : Scheme.{u}) :
    (toStackPi0PullbackApp f T).IsEquivalence where
  faithful := ⟨fun {x y} g₁ g₂ h ↦
    (hf T).some.map_injective (congrArg Subtype.val h)⟩
  full := ⟨fun {x y} ⟨α, _⟩ ↦ by
    let α' : (f.app (.mk (op T))).toFunctor.obj x ⟶ (f.app (.mk (op T))).toFunctor.obj y := α
    exact ⟨(hf T).some.preimage α', Subtype.ext ((hf T).some.map_preimage α')⟩⟩
  essSurj := ⟨fun p ↦ by
    let J := Scheme.etaleTopology.{u}
    obtain ⟨B, c₀, hc₀⟩ := exists_cover_toSheafify (isoClassPresheaf ℳ) T p.sec
    have hlocal_iso : ∀ I : B.Arrow, ∃ (W : J.Cover I.Y)
        (xW : ∀ K : W.Arrow, ℳ.obj (.mk (op K.Y)))
        (αW : ∀ K : W.Arrow,
          (f.app (.mk (op K.Y))).toFunctor.obj (xW K) ≅
            (𝒩.map (K.f ≫ I.f).op.toLoc).toFunctor.obj p.obj),
        ∀ K : W.Arrow,
          (toCoarseEtaleSheaf ℳ).app (op K.Y) (IsoClass.mk (xW K)) =
            (coarseEtaleSheaf ℳ).obj.map (K.f ≫ I.f).op p.sec := by
      intro I
      induction hI : c₀ I using IsoClass.ind with
      | _ x₀ =>
        dsimp at x₀
        have hcommI : (toCoarseEtaleSheaf 𝒩).app (op I.Y)
            (IsoClass.mk ((f.app (.mk (op I.Y))).toFunctor.obj x₀)) =
            (toCoarseEtaleSheaf 𝒩).app (op I.Y)
              (IsoClass.mk ((𝒩.map I.f.op.toLoc).toFunctor.obj p.obj)) := by
          have h1 := congrArg (fun α ↦ α (IsoClass.mk x₀))
            (NatTrans.congr_app (toCoarseEtaleSheaf_naturality f) (op I.Y))
          have h2 := congrArg ((coarseEtaleSheafMap f).hom.app (op I.Y))
            (hI ▸ hc₀ I : (toCoarseEtaleSheaf ℳ).app (op I.Y) (IsoClass.mk x₀) =
              (coarseEtaleSheaf ℳ).obj.map I.f.op p.sec)
          have h3 := congrArg (fun α ↦ α p.sec)
            ((coarseEtaleSheafMap f).hom.naturality I.f.op)
          have h4 := congrArg ((coarseEtaleSheaf 𝒩).obj.map I.f.op) p.comm
          have h5 := congrArg (fun α ↦ α (IsoClass.mk p.obj))
            ((toCoarseEtaleSheaf 𝒩).naturality I.f.op)
          exact (h1.trans h2).trans (h3.trans (h4.trans h5.symm))
        obtain ⟨W, hW⟩ := exists_cover_of_toSheafify_eq (isoClassPresheaf 𝒩)
          I.Y hcommI
        have hW' : ∀ K : W.Arrow, Nonempty
            ((f.app (.mk (op K.Y))).toFunctor.obj ((ℳ.map K.f.op.toLoc).toFunctor.obj x₀) ≅
              (𝒩.map (K.f ≫ I.f).op.toLoc).toFunctor.obj p.obj) := by
          intro K
          obtain ⟨e₀⟩ := IsoClass.mk_eq_mk_iff.1 (hW K)
          let eNat : (f.app (.mk (op K.Y))).toFunctor.obj
              ((ℳ.map K.f.op.toLoc).toFunctor.obj x₀) ≅
              (𝒩.map K.f.op.toLoc).toFunctor.obj ((f.app (.mk (op I.Y))).toFunctor.obj x₀) :=
            (Cat.Hom.toNatIso (f.naturality K.f.op.toLoc)).app x₀
          let eComp : (𝒩.map K.f.op.toLoc).toFunctor.obj
              ((𝒩.map I.f.op.toLoc).toFunctor.obj p.obj) ≅
              (𝒩.map (K.f ≫ I.f).op.toLoc).toFunctor.obj p.obj :=
            (Cat.Hom.toNatIso
              (𝒩.mapComp' I.f.op.toLoc K.f.op.toLoc (K.f ≫ I.f).op.toLoc rfl)).symm.app p.obj
          exact ⟨eNat ≪≫ e₀ ≪≫ eComp⟩
        let αW : ∀ K : W.Arrow,
            (f.app (.mk (op K.Y))).toFunctor.obj ((ℳ.map K.f.op.toLoc).toFunctor.obj x₀) ≅
              (𝒩.map (K.f ≫ I.f).op.toLoc).toFunctor.obj p.obj := fun K ↦ (hW' K).some
        refine ⟨W, fun K ↦ (ℳ.map K.f.op.toLoc).toFunctor.obj x₀, αW, fun K ↦ ?_⟩
        have hnat := congrArg (fun α ↦ α (IsoClass.mk x₀))
          ((toCoarseEtaleSheaf ℳ).naturality K.f.op)
        have hcK := hI ▸ hc₀ I
        have hmap := congrArg ((coarseEtaleSheaf ℳ).obj.map K.f.op) hcK
        rw [op_comp, (coarseEtaleSheaf ℳ).obj.map_comp]
        exact hnat.trans hmap
    choose W xW αW hsecW using hlocal_iso
    let C : J.Cover T := B.bind W
    let covMap : ∀ M : C.Arrow, M.Y ⟶ T := fun M ↦ M.f
    have hcov : Sieve.ofArrows (fun M : C.Arrow ↦ M.Y) covMap ∈ J T := by
      convert C.2
      ext Y g
      refine ⟨?_, fun hg ↦ ⟨_, 𝟙 Y, g,
        Presieve.ofArrows.mk ({ Y := Y, f := g, hf := hg } : C.Arrow), Category.id_comp g⟩⟩
      rintro ⟨_, a, _, ⟨M⟩, rfl⟩
      exact Sieve.downward_closed C.1 M.hf a
    let xC : ∀ M : C.Arrow, ℳ.obj (.mk (op M.Y)) := fun M ↦ xW M.fromMiddle M.toMiddle
    let αC : ∀ M : C.Arrow,
        (f.app (.mk (op M.Y))).toFunctor.obj (xC M) ≅
          (𝒩.map (covMap M).op.toLoc).toFunctor.obj p.obj := fun M ↦
      αW M.fromMiddle M.toMiddle ≪≫
        eqToIso (congrArg (fun k ↦ (𝒩.map k.op.toLoc).toFunctor.obj p.obj) M.middle_spec)
    let fY : ∀ Y : Scheme.{u}, ℳ.obj (.mk (op Y)) ⥤ 𝒩.obj (.mk (op Y)) :=
      fun Y ↦ (f.app (.mk (op Y))).toFunctor
    let dHom : ∀ {Y : Scheme.{u}} (q : Y ⟶ T) {M₁ M₂ : C.Arrow} (g₁ : Y ⟶ M₁.Y) (g₂ : Y ⟶ M₂.Y),
        g₁ ≫ covMap M₁ = q → g₂ ≫ covMap M₂ = q →
        ((ℳ.map g₁.op.toLoc).toFunctor.obj (xC M₁) ⟶
          (ℳ.map g₂.op.toLoc).toFunctor.obj (xC M₂)) := by
      intro Y q M₁ M₂ g₁ g₂ hg₁ hg₂
      let e₁ := ((Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app (xC M₁)).hom
      let e₂ := ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).symm.app (xC M₂)).hom
      exact (hf Y).some.preimage (e₁ ≫ dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂ ≫ e₂)
    have hdHom_spec : ∀ {Y : Scheme.{u}} (q : Y ⟶ T) {M₁ M₂ : C.Arrow}
        (g₁ : Y ⟶ M₁.Y) (g₂ : Y ⟶ M₂.Y) (hg₁ : g₁ ≫ covMap M₁ = q) (hg₂ : g₂ ≫ covMap M₂ = q),
        (f.app (.mk (op Y))).toFunctor.map (dHom q g₁ g₂ hg₁ hg₂) =
          ((Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app (xC M₁)).hom ≫
            dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂ ≫
            ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).symm.app (xC M₂)).hom :=
      fun _ _ _ _ _ _ _ ↦ (hf _).some.map_preimage _
    let DM : ℳ.DescentData covMap :=
      { obj := xC
        hom := fun _ q _ _ g₁ g₂ hg₁ hg₂ ↦ dHom q g₁ g₂ hg₁ hg₂
        pullHom_hom := by
          intro Y' Y g q q' hq M₁ M₂ g₁ g₂ hg₁ hg₂ gf₁ gf₂ hgf₁ hgf₂
          apply (hf Y').some.map_injective
          have nat_map : (f.app (.mk (op Y'))).toFunctor.map ((ℳ.map g.op.toLoc).toFunctor.map
              (dHom q g₁ g₂ hg₁ hg₂)) =
              ((Cat.Hom.toNatIso (f.naturality g.op.toLoc)).app _).hom ≫
                (𝒩.map g.op.toLoc).toFunctor.map
                  ((f.app (.mk (op Y))).toFunctor.map (dHom q g₁ g₂ hg₁ hg₂)) ≫
                ((Cat.Hom.toNatIso (f.naturality g.op.toLoc)).symm.app _).hom := by
            have := ((Cat.Hom.toNatIso (f.naturality g.op.toLoc)).hom.naturality
              (dHom q g₁ g₂ hg₁ hg₂))
            dsimp at this
            have hnat := congrArg
              (· ≫ ((Cat.Hom.toNatIso (f.naturality g.op.toLoc)).app
                ((ℳ.map g₂.op.toLoc).toFunctor.obj (xC M₂))).inv) this
            have hc :
                ((Cat.Hom.toNatIso (f.naturality g.op.toLoc)).app
                  ((ℳ.map g₂.op.toLoc).toFunctor.obj (xC M₂))).hom ≫
                ((Cat.Hom.toNatIso (f.naturality g.op.toLoc)).app
                  ((ℳ.map g₂.op.toLoc).toFunctor.obj (xC M₂))).inv = 𝟙 _ :=
              (Cat.Hom.toNatIso (f.naturality g.op.toLoc)).hom_inv_id_app _
            exact ((Category.comp_id _).symm.trans
              ((congrArg (_ ≫ ·) hc.symm).trans
                ((Category.assoc _ _ _).symm.trans hnat))).trans (Category.assoc _ _ _)
          have hc₁ :
              (𝒩.mapComp' g₁.op.toLoc g.op.toLoc gf₁.op.toLoc
                  (by simp [← hgf₁, op_comp])).inv.toNatTrans.app
                ((f.app (.mk (op M₁.Y))).toFunctor.obj (xC M₁)) ≫
              (𝒩.mapComp' g₁.op.toLoc g.op.toLoc gf₁.op.toLoc
                  (by simp [← hgf₁, op_comp])).hom.toNatTrans.app
                ((f.app (.mk (op M₁.Y))).toFunctor.obj (xC M₁)) = 𝟙 _ :=
            congrArg (fun η ↦ η.toNatTrans.app ((f.app (.mk (op M₁.Y))).toFunctor.obj (xC M₁)))
              (𝒩.mapComp' g₁.op.toLoc g.op.toLoc gf₁.op.toLoc
                (by simp [← hgf₁, op_comp])).inv_hom_id
          have hc₂ :
              (𝒩.mapComp' g₂.op.toLoc g.op.toLoc gf₂.op.toLoc
                  (by simp [← hgf₂, op_comp])).inv.toNatTrans.app
                ((f.app (.mk (op M₂.Y))).toFunctor.obj (xC M₂)) ≫
              (𝒩.mapComp' g₂.op.toLoc g.op.toLoc gf₂.op.toLoc
                  (by simp [← hgf₂, op_comp])).hom.toNatTrans.app
                ((f.app (.mk (op M₂.Y))).toFunctor.obj (xC M₂)) = 𝟙 _ :=
            congrArg (fun η ↦ η.toNatTrans.app ((f.app (.mk (op M₂.Y))).toFunctor.obj (xC M₂)))
              (𝒩.mapComp' g₂.op.toLoc g.op.toLoc gf₂.op.toLoc
                (by simp [← hgf₂, op_comp])).inv_hom_id
          have hmid :
              (𝒩.map g.op.toLoc).toFunctor.map
                ((Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app (xC M₁)).hom ≫
              (𝒩.map g.op.toLoc).toFunctor.map (dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂) ≫
              (𝒩.map g.op.toLoc).toFunctor.map
                ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).symm.app (xC M₂)).hom =
              (𝒩.map g.op.toLoc).toFunctor.map
                ((f.app (.mk (op Y))).toFunctor.map (dHom q g₁ g₂ hg₁ hg₂)) := by
            have hcomp :=
              ((𝒩.map g.op.toLoc).toFunctor.map_comp
                ((Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app (xC M₁)).hom
                (dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂ ≫
                  ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).symm.app (xC M₂)).hom)).trans
              (congrArg (_ ≫ ·)
                ((𝒩.map g.op.toLoc).toFunctor.map_comp
                  (dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂)
                  ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).symm.app (xC M₂)).hom))
            exact hcomp.symm.trans (congrArg (𝒩.map g.op.toLoc).toFunctor.map
              (hdHom_spec q g₁ g₂ hg₁ hg₂).symm)
          let cM₁ :=
            (ℳ.mapComp' g₁.op.toLoc g.op.toLoc gf₁.op.toLoc
              (by simp [← hgf₁, op_comp])).hom.toNatTrans.app (xC M₁)
          let cM₂ :=
            (ℳ.mapComp' g₂.op.toLoc g.op.toLoc gf₂.op.toLoc
              (by simp [← hgf₂, op_comp])).inv.toNatTrans.app (xC M₂)
          let natG₁ :=
            ((Cat.Hom.toNatIso (f.naturality g.op.toLoc)).app
              ((ℳ.map g₁.op.toLoc).toFunctor.obj (xC M₁))).hom
          let natG₂Inv :=
            ((Cat.Hom.toNatIso (f.naturality g.op.toLoc)).symm.app
              ((ℳ.map g₂.op.toLoc).toFunctor.obj (xC M₂))).hom
          let nG₁ :=
            (𝒩.map g.op.toLoc).toFunctor.map
              ((Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app (xC M₁)).hom
          let nG₂Inv :=
            (𝒩.map g.op.toLoc).toFunctor.map
              ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).symm.app (xC M₂)).hom
          let cN₁Inv :=
            (𝒩.mapComp' g₁.op.toLoc g.op.toLoc gf₁.op.toLoc
              (by simp [← hgf₁, op_comp])).inv.toNatTrans.app
              ((f.app (.mk (op M₁.Y))).toFunctor.obj (xC M₁))
          let cN₁Hom :=
            (𝒩.mapComp' g₁.op.toLoc g.op.toLoc gf₁.op.toLoc
              (by simp [← hgf₁, op_comp])).hom.toNatTrans.app
              ((f.app (.mk (op M₁.Y))).toFunctor.obj (xC M₁))
          let cN₂Inv :=
            (𝒩.mapComp' g₂.op.toLoc g.op.toLoc gf₂.op.toLoc
              (by simp [← hgf₂, op_comp])).inv.toNatTrans.app
              ((f.app (.mk (op M₂.Y))).toFunctor.obj (xC M₂))
          let cN₂Hom :=
            (𝒩.mapComp' g₂.op.toLoc g.op.toLoc gf₂.op.toLoc
              (by simp [← hgf₂, op_comp])).hom.toNatTrans.app
              ((f.app (.mk (op M₂.Y))).toFunctor.obj (xC M₂))
          let dN := (𝒩.map g.op.toLoc).toFunctor.map (dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂)
          have hgf₁' : gf₁ ≫ covMap M₁ = q' := by rw [← hgf₁, Category.assoc, hg₁, hq]
          have hgf₂' : gf₂ ≫ covMap M₂ = q' := by rw [← hgf₂, Category.assoc, hg₂, hq]
          symm
          calc
            (f.app (.mk (op Y'))).toFunctor.map (dHom q' gf₁ gf₂ hgf₁' hgf₂')
              = ((Cat.Hom.toNatIso (f.naturality gf₁.op.toLoc)).app (xC M₁)).hom ≫
                  dHomN f covMap p.obj xC αC q' gf₁ gf₂ hgf₁' hgf₂' ≫
                  ((Cat.Hom.toNatIso (f.naturality gf₂.op.toLoc)).symm.app (xC M₂)).hom :=
                hdHom_spec q' gf₁ gf₂ hgf₁' hgf₂'
            _ = ((fY Y').map cM₁ ≫ natG₁ ≫ nG₁ ≫ cN₁Inv) ≫
                  (cN₁Hom ≫ dN ≫ cN₂Inv) ≫
                  (cN₂Hom ≫ nG₂Inv ≫ natG₂Inv ≫ (fY Y').map cM₂) := by
                have h1 := strongTrans_naturality_comp_app f g₁ g gf₁ hgf₁ (xC M₁)
                have h2 := strongTrans_naturality_comp_symm_app f g₂ g gf₂ hgf₂ (xC M₂)
                have h3 := (dHomN_pullHom f covMap p.obj xC αC g q q' hq g₁ g₂ hg₁ hg₂
                  gf₁ gf₂ hgf₁ hgf₂ hgf₁' hgf₂').symm
                exact congrArg₂ (· ≫ ·) h1 (congrArg₂ (· ≫ ·) h3 h2)
            _ = (fY Y').map cM₁ ≫
                  (natG₁ ≫ (nG₁ ≫ dN ≫ nG₂Inv) ≫ natG₂Inv) ≫
                  (fY Y').map cM₂ := by
                have hcancelL : cN₁Inv ≫ (cN₁Hom ≫ (dN ≫ cN₂Inv)) = dN ≫ cN₂Inv :=
                  (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ _) hc₁).trans (Category.id_comp _))
                have hcancelR :
                    cN₂Inv ≫ (cN₂Hom ≫ (nG₂Inv ≫ (natG₂Inv ≫ (fY Y').map cM₂))) =
                    nG₂Inv ≫ (natG₂Inv ≫ (fY Y').map cM₂) :=
                  (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ _) hc₂).trans (Category.id_comp _))
                have hL_ass :
                    ((fY Y').map cM₁ ≫ (natG₁ ≫ (nG₁ ≫ cN₁Inv))) ≫
                      (cN₁Hom ≫ (dN ≫ cN₂Inv)) =
                    (fY Y').map cM₁ ≫ (natG₁ ≫ (nG₁ ≫ (dN ≫ cN₂Inv))) :=
                  (Category.assoc _ _ _).trans (congrArg ((fY Y').map cM₁ ≫ ·)
                    ((Category.assoc _ _ _).trans (congrArg (natG₁ ≫ ·)
                      ((Category.assoc _ _ _).trans (congrArg (nG₁ ≫ ·) hcancelL)))))
                have hR_ass :
                    (dN ≫ cN₂Inv) ≫ (cN₂Hom ≫ (nG₂Inv ≫ (natG₂Inv ≫ (fY Y').map cM₂))) =
                    dN ≫ (nG₂Inv ≫ (natG₂Inv ≫ (fY Y').map cM₂)) :=
                  (Category.assoc _ _ _).trans (congrArg (dN ≫ ·) hcancelR)
                have hstep1 :=
                  (congrArg (· ≫ (cN₂Hom ≫ (nG₂Inv ≫ (natG₂Inv ≫ (fY Y').map cM₂)))) hL_ass).trans
                    ((Category.assoc _ _ _).trans (congrArg ((fY Y').map cM₁ ≫ ·)
                      ((Category.assoc _ _ _).trans (congrArg (natG₁ ≫ ·)
                        ((Category.assoc _ _ _).trans (congrArg (nG₁ ≫ ·) hR_ass))))))
                have hregrp :
                    (fY Y').map cM₁ ≫
                      (natG₁ ≫ (nG₁ ≫ (dN ≫ (nG₂Inv ≫ (natG₂Inv ≫ (fY Y').map cM₂))))) =
                    (fY Y').map cM₁ ≫
                      ((natG₁ ≫ ((nG₁ ≫ (dN ≫ nG₂Inv)) ≫ natG₂Inv)) ≫ (fY Y').map cM₂) :=
                  congrArg ((fY Y').map cM₁ ≫ ·)
                    (((congrArg (natG₁ ≫ ·)
                      ((congrArg (nG₁ ≫ ·) (Category.assoc _ _ _).symm).trans
                        ((Category.assoc _ _ _).symm.trans
                          (Category.assoc _ _ _).symm))).trans
                      (Category.assoc _ _ _).symm))
                exact (Category.assoc _ _ _).symm.trans (hstep1.trans hregrp)
            _ = (fY Y').map cM₁ ≫
                  (fY Y').map ((ℳ.map g.op.toLoc).toFunctor.map (dHom q g₁ g₂ hg₁ hg₂)) ≫
                  (fY Y').map cM₂ :=
                congrArg ((fY Y').map cM₁ ≫ ·) (congrArg (· ≫ (fY Y').map cM₂)
                  ((congrArg (natG₁ ≫ ·) (congrArg (· ≫ natG₂Inv) hmid)).trans nat_map.symm))
            _ = (f.app (.mk (op Y'))).toFunctor.map
                  (cM₁ ≫ (ℳ.map g.op.toLoc).toFunctor.map (dHom q g₁ g₂ hg₁ hg₂) ≫ cM₂) :=
                (congrArg ((fY Y').map cM₁ ≫ ·) ((fY Y').map_comp _ _).symm).trans
                  ((fY Y').map_comp _ _).symm
        hom_self := by
          intro Y q M g hg
          apply (hf Y).some.map_injective
          rw [(f.app (.mk (op Y))).toFunctor.map_id, hdHom_spec,
            dHomN_self f covMap p.obj xC αC q M g hg, Category.id_comp]
          exact ((Cat.Hom.toNatIso (f.naturality g.op.toLoc)).hom_inv_id_app (xC M))
        hom_comp := by
          intro Y q M₁ M₂ M₃ g₁ g₂ g₃ hg₁ hg₂ hg₃
          apply (hf Y).some.map_injective
          rw [(f.app (.mk (op Y))).toFunctor.map_comp, hdHom_spec, hdHom_spec, hdHom_spec]
          simp only [Category.assoc]
          have hcancel₂ :
              ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).symm.app (xC M₂)).hom ≫
              ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom = 𝟙 _ :=
            ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).inv_hom_id
          rw [← Category.assoc _ ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom,
            hcancel₂, Category.id_comp,
            ← Category.assoc (dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂),
            dHomN_comp] }
    have : (ℳ.toDescentData covMap).IsEquivalence := ℳ.isEquivalence_toDescentData covMap hcov
    have : (𝒩.toDescentData covMap).IsEquivalence := 𝒩.isEquivalence_toDescentData covMap hcov
    let x := (ℳ.toDescentData covMap).objPreimage DM
    let β : (ℳ.toDescentData covMap).obj x ≅ DM := (ℳ.toDescentData covMap).objObjPreimageIso DM
    let ψ : (𝒩.toDescentData covMap).obj ((fY T).obj x) ⟶ (𝒩.toDescentData covMap).obj p.obj :=
      { hom := fun M ↦
          ((Cat.Hom.toNatIso (f.naturality (covMap M).op.toLoc)).symm.app x).hom ≫
            (fY M.Y).map (β.hom.hom M) ≫ (αC M).hom
        comm := fun Y q M₁ M₂ g₁ g₂ hg₁ hg₂ ↦ by
          have hβ := β.hom.comm q g₁ g₂ hg₁ hg₂
          have hfβ := congrArg (fun k ↦ (f.app (.mk (op Y))).toFunctor.map k) hβ
          rw [Functor.map_comp, Functor.map_comp, hdHom_spec] at hfβ
          dsimp [Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj]
          have hL := strongTrans_naturality_comp_symm_app f (covMap M₁) g₁ q hg₁ x
          have hR := strongTrans_naturality_comp_symm_app f (covMap M₂) g₂ q hg₂ x
          have hL' :
              (𝒩.map g₁.op.toLoc).toFunctor.map
                  ((Cat.Hom.toNatIso (f.naturality (covMap M₁).op.toLoc)).inv.app x) ≫
                (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).inv.app
                  ((ℳ.map (covMap M₁).op.toLoc).toFunctor.obj x) ≫
                (fY Y).map
                  ((Pseudofunctor.mapComp' ℳ (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                    (by simp [← hg₁, op_comp])).inv.toNatTrans.app x) =
              (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                (by simp [← hg₁, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫
                (Cat.Hom.toNatIso (f.naturality q.op.toLoc)).inv.app x := by
            have h1 := congrArg
              ((Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                (by simp [← hg₁, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫ ·) hL
            have hcancel :
                (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                  (by simp [← hg₁, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫
                (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                  (by simp [← hg₁, op_comp])).hom.toNatTrans.app ((fY T).obj x) = 𝟙 _ :=
              congrArg (fun η ↦ η.toNatTrans.app ((fY T).obj x))
                (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                  (by simp [← hg₁, op_comp])).inv_hom_id
            exact (h1.trans ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) hcancel).trans (Category.id_comp _)))).symm
          have hR' :
              (𝒩.map g₂.op.toLoc).toFunctor.map
                  ((Cat.Hom.toNatIso (f.naturality (covMap M₂).op.toLoc)).inv.app x) =
              (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                (by simp [← hg₂, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫
                (Cat.Hom.toNatIso (f.naturality q.op.toLoc)).inv.app x ≫
                (fY Y).map
                  ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                    (by simp [← hg₂, op_comp])).hom.toNatTrans.app x) ≫
                (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).hom.app
                  ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) := by
            have h1 := congrArg
              ((Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                (by simp [← hg₂, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫ ·) hR
            have hcancelN :
                (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                  (by simp [← hg₂, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫
                (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                  (by simp [← hg₂, op_comp])).hom.toNatTrans.app ((fY T).obj x) = 𝟙 _ :=
              congrArg (fun η ↦ η.toNatTrans.app ((fY T).obj x))
                (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                  (by simp [← hg₂, op_comp])).inv_hom_id
            have h1' :
                (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                  (by simp [← hg₂, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫
                  (Cat.Hom.toNatIso (f.naturality q.op.toLoc)).inv.app x =
                (𝒩.map g₂.op.toLoc).toFunctor.map
                    ((Cat.Hom.toNatIso (f.naturality (covMap M₂).op.toLoc)).inv.app x) ≫
                  (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv.app
                    ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) ≫
                  (fY Y).map
                    ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                      (by simp [← hg₂, op_comp])).inv.toNatTrans.app x) :=
              h1.trans ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) hcancelN).trans (Category.id_comp _)))
            have hcancelM :
                (fY Y).map
                  ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                    (by simp [← hg₂, op_comp])).inv.toNatTrans.app x) ≫
                (fY Y).map
                  ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                    (by simp [← hg₂, op_comp])).hom.toNatTrans.app x) = 𝟙 _ :=
              ((fY Y).map_comp _ _).symm.trans
                ((congrArg (fY Y).map
                  (congrArg (fun η ↦ η.toNatTrans.app x)
                    (Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                      (by simp [← hg₂, op_comp])).inv_hom_id)).trans
                  ((fY Y).map_id _))
            have hcancelF :
                (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv.app
                  ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) ≫
                (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).hom.app
                  ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) = 𝟙 _ :=
              (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv_hom_id_app _
            let tailM :=
              (fY Y).map ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                (by simp [← hg₂, op_comp])).hom.toNatTrans.app x) ≫
              (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).hom.app
                ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x)
            have h2 := congrArg (· ≫ tailM) h1'
            have hcancel_rhs :
                ((𝒩.map g₂.op.toLoc).toFunctor.map
                    ((Cat.Hom.toNatIso (f.naturality (covMap M₂).op.toLoc)).inv.app x) ≫
                  (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv.app
                    ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) ≫
                  (fY Y).map
                    ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                      (by simp [← hg₂, op_comp])).inv.toNatTrans.app x)) ≫ tailM =
                (𝒩.map g₂.op.toLoc).toFunctor.map
                    ((Cat.Hom.toNatIso (f.naturality (covMap M₂).op.toLoc)).inv.app x) := by
              have hs1 :
                  (fY Y).map
                    ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                      (by simp [← hg₂, op_comp])).inv.toNatTrans.app x) ≫ tailM =
                  (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).hom.app
                    ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) :=
                (Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ _) hcancelM).trans (Category.id_comp _))
              have hs2 :
                  (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv.app
                    ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) ≫
                    ((fY Y).map
                      ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                        (by simp [← hg₂, op_comp])).inv.toNatTrans.app x) ≫ tailM) = 𝟙 _ :=
                (congrArg (_ ≫ ·) hs1).trans hcancelF
              exact (Category.assoc _ _ _).trans
                (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans hs2) |>.trans (Category.comp_id _))
            exact ((Category.assoc _ _ _).symm.trans (h2.trans hcancel_rhs)).symm
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
          have nat_g₁ :=
            (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).symm.hom.naturality (β.hom.hom M₁)
          have nat_g₂ :=
            (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).symm.hom.naturality (β.hom.hom M₂)
          dsimp at nat_g₁ nat_g₂
          have hcancel_g₂ :
              (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).hom.app
                ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) ≫
              (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv.app
                ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) = 𝟙 _ :=
            (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).hom_inv_id_app _
          calc
            (𝒩.map g₁.op.toLoc).toFunctor.map
                ((Cat.Hom.toNatIso (f.naturality (covMap M₁).op.toLoc)).inv.app x) ≫
              (𝒩.map g₁.op.toLoc).toFunctor.map ((fY M₁.Y).map (β.hom.hom M₁)) ≫
              (𝒩.map g₁.op.toLoc).toFunctor.map (αC M₁).hom ≫
              (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                (by simp [← hg₁, op_comp])).inv.toNatTrans.app p.obj ≫
              (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                (by simp [← hg₂, op_comp])).hom.toNatTrans.app p.obj
            _ = (𝒩.map g₁.op.toLoc).toFunctor.map
                  ((Cat.Hom.toNatIso (f.naturality (covMap M₁).op.toLoc)).inv.app x) ≫
                (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).inv.app
                  ((ℳ.map (covMap M₁).op.toLoc).toFunctor.obj x) ≫
                (fY Y).map ((ℳ.map g₁.op.toLoc).toFunctor.map (β.hom.hom M₁)) ≫
                ((Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app (xC M₁)).hom ≫
                (𝒩.map g₁.op.toLoc).toFunctor.map (αC M₁).hom ≫
                (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                  (by simp [← hg₁, op_comp])).inv.toNatTrans.app p.obj ≫
                (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                  (by simp [← hg₂, op_comp])).hom.toNatTrans.app p.obj := by
              have hnat1 :
                  (𝒩.map g₁.op.toLoc).toFunctor.map
                    ((f.app { as := op M₁.Y }).toFunctor.map (β.hom.hom M₁)) =
                  (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).inv.app
                    ((ℳ.map (covMap M₁).op.toLoc).toFunctor.obj x) ≫
                  (f.app { as := op Y }).toFunctor.map
                    ((ℳ.map g₁.op.toLoc).toFunctor.map (β.hom.hom M₁)) ≫
                  ((Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app (xC M₁)).hom := by
                have h0 := congrArg
                  (· ≫ ((Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app (xC M₁)).hom) nat_g₁
                have hc :
                    (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).inv.app (DM.obj M₁) ≫
                    ((Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app (xC M₁)).hom = 𝟙 _ :=
                  (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).inv_hom_id_app (xC M₁)
                exact ((Category.comp_id _).symm.trans
                  ((congrArg (_ ≫ ·) hc.symm).trans
                    ((Category.assoc _ _ _).symm.trans h0))).trans (Category.assoc _ _ _)
              change (𝒩.map g₁.op.toLoc).toFunctor.map
                  ((Cat.Hom.toNatIso (f.naturality (covMap M₁).op.toLoc)).inv.app x) ≫
                (𝒩.map g₁.op.toLoc).toFunctor.map
                  ((f.app { as := op M₁.Y }).toFunctor.map (β.hom.hom M₁)) ≫
                (𝒩.map g₁.op.toLoc).toFunctor.map (αC M₁).hom ≫
                (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                  (by simp [← hg₁, op_comp])).inv.toNatTrans.app p.obj ≫
                (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                  (by simp [← hg₂, op_comp])).hom.toNatTrans.app p.obj = _
              exact congrArg
                ((𝒩.map g₁.op.toLoc).toFunctor.map
                  ((Cat.Hom.toNatIso (f.naturality (covMap M₁).op.toLoc)).inv.app x) ≫ ·)
                ((congrArg (· ≫ _) hnat1).trans
                  ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
            _ = ((𝒩.map g₁.op.toLoc).toFunctor.map
                  ((Cat.Hom.toNatIso (f.naturality (covMap M₁).op.toLoc)).inv.app x) ≫
                (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).inv.app
                  ((ℳ.map (covMap M₁).op.toLoc).toFunctor.obj x) ≫
                (fY Y).map
                  ((Pseudofunctor.mapComp' ℳ (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                    (by simp [← hg₁, op_comp])).inv.toNatTrans.app x)) ≫
                (fY Y).map
                  ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                    (by simp [← hg₂, op_comp])).hom.toNatTrans.app x) ≫
                (fY Y).map ((ℳ.map g₂.op.toLoc).toFunctor.map (β.hom.hom M₂)) ≫
                ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom ≫
                (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom := by
              simp only [Category.assoc]
              have hdN : (𝒩.map g₁.op.toLoc).toFunctor.map (αC M₁).hom ≫
                  (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                    (by simp [← hg₁, op_comp])).inv.toNatTrans.app p.obj ≫
                  (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                    (by simp [← hg₂, op_comp])).hom.toNatTrans.app p.obj =
                  dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂ ≫
                    (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom := by
                let mid :=
                  (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                    (by simp [← hg₁, op_comp])).inv.toNatTrans.app p.obj ≫
                  (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                    (by simp [← hg₂, op_comp])).hom.toNatTrans.app p.obj
                have hcancelα :
                    (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).inv ≫
                    (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom = 𝟙 _ :=
                  ((𝒩.map g₂.op.toLoc).toFunctor.map_comp _ _).symm.trans
                    ((congrArg ((𝒩.map g₂.op.toLoc).toFunctor.map) (αC M₂).inv_hom_id).trans
                      ((𝒩.map g₂.op.toLoc).toFunctor.map_id _))
                have hrhs :
                    dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂ ≫
                      (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom =
                    (𝒩.map g₁.op.toLoc).toFunctor.map (αC M₁).hom ≫ mid :=
                  (Category.assoc _ _ _).trans (congrArg
                    ((𝒩.map g₁.op.toLoc).toFunctor.map (αC M₁).hom ≫ ·)
                    ((Category.assoc _ _ _).trans
                      ((congrArg (mid ≫ ·) hcancelα).trans (Category.comp_id mid))))
                exact hrhs.symm
              rw [hdN]
              have hfβ' :
                  (fY Y).map ((ℳ.map g₁.op.toLoc).toFunctor.map (β.hom.hom M₁)) ≫
                    ((Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app (xC M₁)).hom ≫
                    dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂ ≫
                    ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).symm.app (xC M₂)).hom =
                  (fY Y).map
                    ((Pseudofunctor.mapComp' ℳ (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                      (by simp [← hg₁, op_comp])).inv.toNatTrans.app x) ≫
                    (fY Y).map
                      ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                        (by simp [← hg₂, op_comp])).hom.toNatTrans.app x) ≫
                    (fY Y).map ((ℳ.map g₂.op.toLoc).toFunctor.map (β.hom.hom M₂)) :=
                hfβ.trans ((congrArg (· ≫
                  (fY Y).map ((ℳ.map g₂.op.toLoc).toFunctor.map (β.hom.hom M₂)))
                    ((fY Y).map_comp _ _)).trans (Category.assoc _ _ _))
              have hfβ'' := congrArg
                ((𝒩.map g₁.op.toLoc).toFunctor.map
                  ((Cat.Hom.toNatIso (f.naturality (covMap M₁).op.toLoc)).inv.app x) ≫
                (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).inv.app
                  ((ℳ.map (covMap M₁).op.toLoc).toFunctor.obj x) ≫ ·)
                (congrArg (· ≫
                  ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom ≫
                  (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom) hfβ')
              have hcancel_nat2 :
                  ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).symm.app (xC M₂)).hom ≫
                  ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom = 𝟙 _ :=
                (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv_hom_id_app (xC M₂)
              have hstep :
                  dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂ ≫
                    (((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).symm.app (xC M₂)).hom ≫
                    (((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom ≫
                      (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom)) =
                  dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂ ≫
                    (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom :=
                congrArg (dHomN f covMap p.obj xC αC q g₁ g₂ hg₁ hg₂ ≫ ·)
                  ((Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom)
                      hcancel_nat2).trans (Category.id_comp _)))
              have hbridge := congrArg
                ((𝒩.map g₁.op.toLoc).toFunctor.map
                  ((Cat.Hom.toNatIso (f.naturality (covMap M₁).op.toLoc)).inv.app x) ≫
                (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).inv.app
                  ((ℳ.map (covMap M₁).op.toLoc).toFunctor.obj x) ≫
                (fY Y).map ((ℳ.map g₁.op.toLoc).toFunctor.map (β.hom.hom M₁)) ≫
                ((Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app (xC M₁)).hom ≫ ·) hstep
              have hfβ''' := (congrArg
                ((𝒩.map g₁.op.toLoc).toFunctor.map
                  ((Cat.Hom.toNatIso (f.naturality (covMap M₁).op.toLoc)).inv.app x) ≫
                (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).inv.app
                  ((ℳ.map (covMap M₁).op.toLoc).toFunctor.obj x) ≫ ·)
                ((Category.assoc _ _ _).trans
                  (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
                    (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))).symm.trans
                hfβ''
              exact (hbridge.symm.trans hfβ''').trans (congrArg
                ((𝒩.map g₁.op.toLoc).toFunctor.map
                  ((Cat.Hom.toNatIso (f.naturality (covMap M₁).op.toLoc)).inv.app x) ≫
                (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).inv.app
                  ((ℳ.map (covMap M₁).op.toLoc).toFunctor.obj x) ≫ ·)
                ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
            _ = (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                  (by simp [← hg₁, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫
                (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                  (by simp [← hg₂, op_comp])).hom.toNatTrans.app ((fY T).obj x) ≫
                (𝒩.map g₂.op.toLoc).toFunctor.map
                  ((Cat.Hom.toNatIso (f.naturality (covMap M₂).op.toLoc)).inv.app x) ≫
                (𝒩.map g₂.op.toLoc).toFunctor.map
                  ((f.app { as := op M₂.Y }).toFunctor.map (β.hom.hom M₂)) ≫
                (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom := by
              have hnat2 :
                  (𝒩.map g₂.op.toLoc).toFunctor.map
                    ((f.app { as := op M₂.Y }).toFunctor.map (β.hom.hom M₂)) =
                  (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv.app
                    ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) ≫
                  (f.app { as := op Y }).toFunctor.map
                    ((ℳ.map g₂.op.toLoc).toFunctor.map (β.hom.hom M₂)) ≫
                  ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom := by
                have h0 := congrArg
                  (· ≫ ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom) nat_g₂
                have hc :
                    (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv.app (DM.obj M₂) ≫
                    ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom = 𝟙 _ :=
                  (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv_hom_id_app (xC M₂)
                simp only [Category.assoc] at h0
                rw [hc] at h0
                exact (Category.comp_id _).symm.trans h0
              calc
                ((𝒩.map g₁.op.toLoc).toFunctor.map
                    ((Cat.Hom.toNatIso (f.naturality (covMap M₁).op.toLoc)).inv.app x) ≫
                  (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).inv.app
                    ((ℳ.map (covMap M₁).op.toLoc).toFunctor.obj x) ≫
                  (fY Y).map
                    ((Pseudofunctor.mapComp' ℳ (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                      (by simp [← hg₁, op_comp])).inv.toNatTrans.app x)) ≫
                  (fY Y).map
                    ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                      (by simp [← hg₂, op_comp])).hom.toNatTrans.app x) ≫
                  (fY Y).map ((ℳ.map g₂.op.toLoc).toFunctor.map (β.hom.hom M₂)) ≫
                  ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom ≫
                  (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom
                _ = ((Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                      (by simp [← hg₁, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫
                    (Cat.Hom.toNatIso (f.naturality q.op.toLoc)).inv.app x) ≫
                    (fY Y).map
                      ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                        (by simp [← hg₂, op_comp])).hom.toNatTrans.app x) ≫
                    (fY Y).map ((ℳ.map g₂.op.toLoc).toFunctor.map (β.hom.hom M₂)) ≫
                    ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom ≫
                    (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom :=
                  congrArg (· ≫
                    (fY Y).map
                      ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                        (by simp [← hg₂, op_comp])).hom.toNatTrans.app x) ≫
                    (fY Y).map ((ℳ.map g₂.op.toLoc).toFunctor.map (β.hom.hom M₂)) ≫
                    ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom ≫
                    (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom) hL'
                _ = (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                      (by simp [← hg₁, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫
                    (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                      (by simp [← hg₂, op_comp])).hom.toNatTrans.app ((fY T).obj x) ≫
                    (𝒩.map g₂.op.toLoc).toFunctor.map
                      ((Cat.Hom.toNatIso (f.naturality (covMap M₂).op.toLoc)).inv.app x) ≫
                    ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv.app
                      ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) ≫
                    (f.app { as := op Y }).toFunctor.map
                      ((ℳ.map g₂.op.toLoc).toFunctor.map (β.hom.hom M₂)) ≫
                    ((Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).app (xC M₂)).hom) ≫
                    (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom := by
                  have hmid :
                      (Cat.Hom.toNatIso (f.naturality q.op.toLoc)).inv.app x ≫
                        (fY Y).map
                          ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                            (by simp [← hg₂, op_comp])).hom.toNatTrans.app x) =
                      (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                        (by simp [← hg₂, op_comp])).hom.toNatTrans.app ((fY T).obj x) ≫
                        (𝒩.map g₂.op.toLoc).toFunctor.map
                          ((Cat.Hom.toNatIso (f.naturality (covMap M₂).op.toLoc)).inv.app x) ≫
                        (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv.app
                          ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) := by
                    have h0 := congrArg (· ≫
                      (fY Y).map
                        ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                          (by simp [← hg₂, op_comp])).hom.toNatTrans.app x)) hR
                    have hc :
                        (fY Y).map
                          ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                            (by simp [← hg₂, op_comp])).inv.toNatTrans.app x) ≫
                        (fY Y).map
                          ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                            (by simp [← hg₂, op_comp])).hom.toNatTrans.app x) = 𝟙 _ := by
                      rw [← CategoryTheory.Functor.map_comp]
                      have hinv :
                          (Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                            (by simp [← hg₂, op_comp])).inv.toNatTrans.app x ≫
                          (Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                            (by simp [← hg₂, op_comp])).hom.toNatTrans.app x = 𝟙 _ :=
                        congrArg (fun η ↦ η.toNatTrans.app x)
                          (Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                            (by simp [← hg₂, op_comp])).inv_hom_id
                      rw [hinv]
                      exact (fY Y).map_id _
                    have h0'' :
                        (Cat.Hom.toNatIso (f.naturality q.op.toLoc)).inv.app x ≫
                          (fY Y).map
                            ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                              (by simp [← hg₂, op_comp])).hom.toNatTrans.app x) =
                        (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                          (by simp [← hg₂, op_comp])).hom.toNatTrans.app ((fY T).obj x) ≫
                          (𝒩.map g₂.op.toLoc).toFunctor.map
                            ((Cat.Hom.toNatIso (f.naturality (covMap M₂).op.toLoc)).inv.app x) ≫
                          (Cat.Hom.toNatIso (f.naturality g₂.op.toLoc)).inv.app
                            ((ℳ.map (covMap M₂).op.toLoc).toFunctor.obj x) ≫
                          ((fY Y).map
                            ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                              (by simp [← hg₂, op_comp])).inv.toNatTrans.app x) ≫
                          (fY Y).map
                            ((Pseudofunctor.mapComp' ℳ (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                              (by simp [← hg₂, op_comp])).hom.toNatTrans.app x)) := by
                      simpa only [Category.assoc, fY] using h0
                    rw [hc] at h0''
                    exact h0''.trans (congrArg
                      ((Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                        (by simp [← hg₂, op_comp])).hom.toNatTrans.app ((fY T).obj x) ≫
                        (𝒩.map g₂.op.toLoc).toFunctor.map
                          ((Cat.Hom.toNatIso (f.naturality (covMap M₂).op.toLoc)).inv.app x) ≫ ·)
                      (Category.comp_id _))
                  refine (Category.assoc _ _ _).trans (congrArg
                    ((Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                      (by simp [← hg₁, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫ ·) ?_)
                  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hmid).trans ?_)
                  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
                  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                    (((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm).trans
                      (congrArg (· ≫ _) (Category.assoc _ _ _))))
                _ = (Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                      (by simp [← hg₁, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫
                    (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                      (by simp [← hg₂, op_comp])).hom.toNatTrans.app ((fY T).obj x) ≫
                    (𝒩.map g₂.op.toLoc).toFunctor.map
                      ((Cat.Hom.toNatIso (f.naturality (covMap M₂).op.toLoc)).inv.app x) ≫
                    (𝒩.map g₂.op.toLoc).toFunctor.map
                      ((f.app { as := op M₂.Y }).toFunctor.map (β.hom.hom M₂)) ≫
                    (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom := by
                  have htail := congrArg
                    ((Pseudofunctor.mapComp' 𝒩 (covMap M₁).op.toLoc g₁.op.toLoc q.op.toLoc
                      (by simp [← hg₁, op_comp])).inv.toNatTrans.app ((fY T).obj x) ≫
                    (Pseudofunctor.mapComp' 𝒩 (covMap M₂).op.toLoc g₂.op.toLoc q.op.toLoc
                      (by simp [← hg₂, op_comp])).hom.toNatTrans.app ((fY T).obj x) ≫
                    (𝒩.map g₂.op.toLoc).toFunctor.map
                      ((Cat.Hom.toNatIso (f.naturality (covMap M₂).op.toLoc)).inv.app x) ≫ ·)
                    (congrArg (· ≫ (𝒩.map g₂.op.toLoc).toFunctor.map (αC M₂).hom) hnat2.symm)
                  exact htail }
    let gN : (fY T).obj x ⟶ p.obj := (𝒩.toDescentData covMap).preimage ψ
    have hsec_eq : (toCoarseEtaleSheaf ℳ).app (op T) (IsoClass.mk x) = p.sec := by
      refine (Presieve.IsSheaf.isSeparated
        ((isSheaf_iff_isSheaf_of_type Scheme.etaleTopology.{u} _).1 (coarseEtaleSheaf ℳ).2)
        _ hcov).ext fun Y u hu ↦ ?_
      rcases hu with ⟨_, a, _, ⟨M⟩, rfl⟩
      rw [op_comp, (coarseEtaleSheaf ℳ).obj.map_comp, ConcreteCategory.comp_apply]
      suffices hM : (coarseEtaleSheaf ℳ).obj.map (covMap M).op
          ((toCoarseEtaleSheaf ℳ).app (op T) (IsoClass.mk x)) =
          (coarseEtaleSheaf ℳ).obj.map (covMap M).op p.sec from
        congrArg ((coarseEtaleSheaf ℳ).obj.map a.op) hM
      have hnat := congrArg (fun α ↦ α (IsoClass.mk x))
        ((toCoarseEtaleSheaf ℳ).naturality (covMap M).op)
      change (toCoarseEtaleSheaf ℳ).app (op M.Y)
        (IsoClass.mk ((ℳ.map (covMap M).op.toLoc).toFunctor.obj x)) =
        (coarseEtaleSheaf ℳ).obj.map (covMap M).op
          ((toCoarseEtaleSheaf ℳ).app (op T) (IsoClass.mk x)) at hnat
      have hiso : IsoClass.mk ((ℳ.map (covMap M).op.toLoc).toFunctor.obj x) =
          IsoClass.mk (xC M) :=
        IsoClass.mk_eq_mk_iff.2
          ⟨{ hom := β.hom.hom M
             inv := β.inv.hom M
             hom_inv_id := congrFun (congrArg Pseudofunctor.DescentData.Hom.hom β.hom_inv_id) M
             inv_hom_id := congrFun (congrArg Pseudofunctor.DescentData.Hom.hom β.inv_hom_id) M }⟩
      rw [← hnat, hiso]
      dsimp [xC, covMap]
      rw [← M.middle_spec]
      exact hsecW M.fromMiddle M.toMiddle
    refine ⟨x, ⟨⟨gN, hsec_eq⟩, ⟨@inv _ _ _ _ gN (IsGroupoid.all_isIso gN), hsec_eq.symm⟩,
      Subtype.ext (@IsIso.hom_inv_id _ _ _ _ gN (IsGroupoid.all_isIso gN)),
      Subtype.ext (@IsIso.inv_hom_id _ _ _ _ gN (IsGroupoid.all_isIso gN))⟩⟩⟩

end TauCeti.AlgebraicGeometry

/-! ### 3. Reduced Support of Closed Subschemes and Algebraically Closed Criterion -/

namespace AlgebraicGeometry

/-- The reduced closed subscheme `Z_red` associated to a scheme `Z`. -/
noncomputable def reducedSubscheme (Z : Scheme.{u}) : Scheme.{u} :=
  (Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds Z)).subscheme

/-- The canonical closed immersion `Z_red ⟶ Z`. -/
noncomputable def reducedSubschemeι (Z : Scheme.{u}) : reducedSubscheme Z ⟶ Z :=
  (Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds Z)).subschemeι

instance instIsClosedImmersionReducedSubschemeι (Z : Scheme.{u}) :
    IsClosedImmersion (reducedSubschemeι Z) :=
  inferInstanceAs (IsClosedImmersion
    (Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds Z)).subschemeι)

/-- For closed immersions `iC : C ⟶ N` and `iD : D ⟶ N`, `C` is **supported in** `D` if the
reduced subscheme `C_red ⟶ N` factors through `D ⟶ N`. -/
def IsSchemeSupportedIn {N C D : Scheme.{u}} (iC : C ⟶ N) (iD : D ⟶ N) : Prop :=
  ∃ h : reducedSubscheme C ⟶ D, h ≫ iD = reducedSubschemeι C ≫ iC

/-- Definitional unfolding of `IsSchemeSupportedIn`. -/
lemma isSchemeSupportedIn_def {N C D : Scheme.{u}} (iC : C ⟶ N) (iD : D ⟶ N) :
    IsSchemeSupportedIn iC iD =
      ∃ h : reducedSubscheme C ⟶ D, h ≫ iD = reducedSubschemeι C ≫ iC := rfl

private theorem range_reducedSubschemeι (Z : Scheme.{u}) :
    Set.range (reducedSubschemeι Z).base = Set.univ := by
  change Set.range (Scheme.IdealSheafData.vanishingIdeal
    (⊤ : TopologicalSpace.Closeds Z)).subschemeι.base = Set.univ
  rw [Scheme.IdealSheafData.range_subschemeι,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

/-- A closed subscheme `iC : C ⟶ N` is supported in a closed subscheme `iD : D ⟶ N` if and only
if the underlying topological image of `C` is contained in that of `D`. -/
theorem isSchemeSupportedIn_iff_range_subset {N C D : Scheme.{u}}
    {iC : C ⟶ N} {iD : D ⟶ N} [IsClosedImmersion iD] :
    IsSchemeSupportedIn iC iD ↔ Set.range iC.base ⊆ Set.range iD.base := by
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · have hr1 : Set.range (reducedSubschemeι C ≫ iC).base = Set.range iC.base := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, range_reducedSubschemeι,
        Set.image_univ]
    rw [← hr1, ← hh, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  · have H : iD.ker ≤ (reducedSubschemeι C ≫ iC).ker := by
      change iD.ker ≤
        ((Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds C)).subschemeι ≫
          iC).ker
      rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
        Scheme.IdealSheafData.map_vanishingIdeal,
        ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal,
        TopologicalSpace.Closeds.closure_le]
      exact Set.image_univ ▸ hsub.trans iD.range_subset_ker_support
    exact ⟨IsClosedImmersion.lift _ _ H, IsClosedImmersion.lift_fac _ _ H⟩

/-- **Pointwise `k`-point support criterion over algebraically closed fields (`Lemma \ref{loc}`
for schemes)**: let `k` be an algebraically closed field, `π : N ⟶ X` a morphism of schemes
locally of finite type over `k`, and `iC : C ⟶ N`, `iD : D ⟶ N` closed immersions. If over every
`k`-point `ξ : Spec k ⟶ X`, every `k`-point of `N` lying over `ξ` and factoring through `C` also
factors through `D`, then `C` is supported in `D`. -/
theorem isSchemeSupportedIn_of_algClosed_pointwise {k : Type u} [Field k] [IsAlgClosed k]
    {X N C D : Scheme.{u}} (pX : X ⟶ Spec (CommRingCat.of k)) (pN : N ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType pN]
    (π : N ⟶ X) (hπ : π ≫ pX = pN)
    {iC : C ⟶ N} {iD : D ⟶ N} [IsClosedImmersion iC] [IsClosedImmersion iD]
    (hpt : ∀ (ξ : Spec (CommRingCat.of k) ⟶ X), ξ ≫ pX = 𝟙 _ →
      ∀ (η : Spec (CommRingCat.of k) ⟶ N), η ≫ π = ξ →
        (∃ c : Spec (CommRingCat.of k) ⟶ C, c ≫ iC = η) →
        ∃ d : Spec (CommRingCat.of k) ⟶ D, d ≫ iD = η) :
    IsSchemeSupportedIn iC iD := by
  have : JacobsonSpace N := LocallyOfFiniteType.jacobsonSpace pN
  rw [isSchemeSupportedIn_iff_range_subset]
  have hclosed_pt : ∀ y ∈ Set.range iC.base, IsClosed {y} → y ∈ Set.range iD.base := by
    rintro y ⟨c₀, rfl⟩ hy
    have hyC : IsClosed {c₀} :=
      iC.isClosedEmbedding.isClosed_iff_image_isClosed.2 (by simpa using hy)
    let c : Spec (CommRingCat.of k) ⟶ C := pointOfClosedPoint (iC ≫ pN) c₀ hyC
    let η : Spec (CommRingCat.of k) ⟶ N := c ≫ iC
    let ξ : Spec (CommRingCat.of k) ⟶ X := η ≫ π
    have hξ : ξ ≫ pX = 𝟙 _ := by
      dsimp [ξ, η]
      rw [Category.assoc, Category.assoc, hπ, ← Category.assoc c]
      exact pointOfClosedPoint_comp (iC ≫ pN) c₀ hyC
    obtain ⟨d, hd⟩ := hpt ξ hξ η rfl ⟨c, rfl⟩
    let pt : Spec (CommRingCat.of k) := IsLocalRing.closedPoint (CommRingCat.of k)
    refine ⟨d pt, ?_⟩
    have h1 := congrArg (fun f : Spec (CommRingCat.of k) ⟶ N ↦ f pt) hd
    refine h1.trans ?_
    change (c ≫ iC) pt = iC c₀
    rw [Scheme.Hom.comp_apply, pointOfClosedPoint_apply]
  have hsub_closed : Set.range iC.base ∩ closedPoints N ⊆ Set.range iD.base :=
    fun y ⟨hyC, hy⟩ ↦ hclosed_pt y hyC hy
  have hcl := closure_mono hsub_closed
  rw [iD.isClosedEmbedding.isClosed_range.closure_eq,
    JacobsonSpace.closure_inter_closedPoints_eq_closure
      iC.isClosedEmbedding.isClosed_range.isLocallyClosed,
    iC.isClosedEmbedding.isClosed_range.closure_eq] at hcl
  exact hcl

/-! ### 4. Separation Witnesses for Reduced Support -/

section Witnesses

open Polynomial

/-- The origin `Spec k ⟶ Spec k[X]` is supported in the affine line `Spec k[X]`. -/
theorem isSchemeSupportedIn_origin_affineLine (k : Type u) [Field k] :
    let origin : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k[X]) :=
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : k)).toRingHom)
    IsSchemeSupportedIn origin (𝟙 (Spec (CommRingCat.of k[X]))) := by
  intro origin
  refine ⟨reducedSubschemeι _ ≫ origin, by rw [Category.comp_id]⟩

/-- The affine line `Spec k[X]` is **not** supported in the origin `Spec k ⟶ Spec k[X]` over
any field `k`, separating reduced support from inclusion. -/
theorem not_isSchemeSupportedIn_affineLine_origin (k : Type u) [Field k] :
    let origin : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k[X]) :=
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : k)).toRingHom)
    ¬ IsSchemeSupportedIn (𝟙 (Spec (CommRingCat.of k[X]))) origin := by
  intro origin hsupp
  have hsurj : Function.Surjective (Polynomial.aeval (0 : k)).toRingHom :=
    fun c ↦ ⟨C c, by simp⟩
  have : IsClosedImmersion origin := IsClosedImmersion.spec_of_surjective _ hsurj
  have hsub := (isSchemeSupportedIn_iff_range_subset (iC := 𝟙 _) (iD := origin)).1 hsupp
  have h0_mem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k[X]) ∈ Set.range origin.base :=
    hsub ⟨⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
  have hX_mem : (⟨Ideal.span {X},
      (Ideal.span_singleton_prime X_ne_zero).2 Polynomial.irreducible_X.prime⟩ :
      PrimeSpectrum k[X]) ∈ Set.range origin.base :=
    hsub ⟨⟨Ideal.span {X},
      (Ideal.span_singleton_prime X_ne_zero).2 Polynomial.irreducible_X.prime⟩, rfl⟩
  obtain ⟨x₀, hx₀⟩ := h0_mem
  obtain ⟨x₁, hx₁⟩ := hX_mem
  have heq : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k[X]) =
      ⟨Ideal.span {X},
        (Ideal.span_singleton_prime X_ne_zero).2 Polynomial.irreducible_X.prime⟩ := by
    rw [← hx₀, ← hx₁, Subsingleton.elim x₀ x₁]
  have hbot : (⊥ : Ideal k[X]) = Ideal.span {X} := congrArg PrimeSpectrum.asIdeal heq
  exact X_ne_zero (Ideal.mem_bot.1 (hbot ▸ Ideal.subset_span (Set.mem_singleton X)))
end Witnesses

end AlgebraicGeometry
