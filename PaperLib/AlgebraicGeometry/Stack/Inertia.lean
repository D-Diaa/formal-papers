module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.Data.ZMod.Defs

import PaperLib.AlgebraicGeometry.Stack.Groupoid
import Mathlib.CategoryTheory.Groupoid.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Automorphism Group Sheaves, the Inertia Stack, and Rigidity

For a category $D$, the *inertia category* $\mathrm{Inertia}(D)$ (`CategoryTheory.InertiaCat D`)
has objects $(x, g)$ with $x \in D$ and $g \in \mathrm{Aut}_D(x)$, and morphisms
$\phi : (x, g) \to (y, h)$ given by arrows $\phi : x \to y$ satisfying
$g \mathbin{;} \phi = \phi \mathbin{;} h$. Applying $\mathrm{Inertia}(-)$ fiberwise to a
category-valued pseudofunctor $\mathcal{F}$ yields the *inertia pseudofunctor*
$\mathcal{I}_{\mathcal{F}}$ (`CategoryTheory.Pseudofunctor.inertiaPseudofunctor`), equipped with
its forgetful strong transformation $\pi_{\mathcal{F}} : \mathcal{I}_{\mathcal{F}} \to \mathcal{F}$
(`CategoryTheory.Pseudofunctor.inertiaForget`) and identity section
$e_{\mathcal{F}} : \mathcal{F} \to \mathcal{I}_{\mathcal{F}}$
(`CategoryTheory.Pseudofunctor.inertiaIdSection`). For $x \in \mathcal{F}(S)$, automorphisms of
pullbacks $p^* x$ form the contravariant group presheaf
$\underline{\mathrm{Aut}}_{\mathcal{F}}(x) : (\mathcal{C}/S)^{\mathrm{op}} \to \mathrm{Grp}$
(`CategoryTheory.Pseudofunctor.autPresheaf`), which is a $(J/S)$-sheaf of groups (`autSheaf`) when
$\mathcal{F}$ is a prestack. We prove groupoid, prestack, and stack permanence for
$\mathcal{I}_{\mathcal{F}}$, the `List.TFAE` rigidity criterion on groupoid fibers, and exhibit
`[Nontrivial]` non-rigid (`constSingleObjPseudofunctor`) and rigid (`Discrete Bool`) witnesses.

## Main declarations

- `CategoryTheory.InertiaCat`, `CategoryTheory.InertiaCat.Hom`, `CategoryTheory.InertiaCat.isoMk`,
  `CategoryTheory.InertiaCat.forget`, `CategoryTheory.InertiaCat.idSection`,
  `CategoryTheory.InertiaCat.map`, `CategoryTheory.InertiaCat.mapNatTrans`,
  `CategoryTheory.InertiaCat.mapNatIso`: the inertia category and its 2-functoriality.
- `CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullAut`,
  `CategoryTheory.Pseudofunctor.autPresheaf`, `CategoryTheory.Pseudofunctor.autPresheafObjAutEquiv`,
  `CategoryTheory.Pseudofunctor.isSheaf_autPresheaf`, `CategoryTheory.Pseudofunctor.autSheaf`.
- `CategoryTheory.Pseudofunctor.inertiaPseudofunctor`,
  `CategoryTheory.Pseudofunctor.inertiaForget`, `CategoryTheory.Pseudofunctor.inertiaIdSection`.
- `CategoryTheory.InertiaCat.instIsGroupoid`,
  `CategoryTheory.Pseudofunctor.instIsGroupoidInertiaPseudofunctorObj`,
  `CategoryTheory.Pseudofunctor.isPrestackFor_inertiaPseudofunctor`,
  `CategoryTheory.Pseudofunctor.instIsPrestackInertiaPseudofunctor`,
  `CategoryTheory.Pseudofunctor.isStackFor_inertiaPseudofunctor`,
  `CategoryTheory.Pseudofunctor.instIsStackInertiaPseudofunctor`.
- `CategoryTheory.InertiaCat.isEquivalence_forget_iff_forall_subsingleton_aut`,
  `CategoryTheory.InertiaCat.rigidity_tfae`, `CategoryTheory.Pseudofunctor.fiber_rigidity_tfae`.
- `CategoryTheory.singleObjAutMulEquiv`, `CategoryTheory.Pseudofunctor.constSingleObjPseudofunctor`,
  `CategoryTheory.Pseudofunctor.isStack_bot_inertia_constSingleObj`,
  `CategoryTheory.Pseudofunctor.not_isEquivalence_inertiaForget_constSingleObj`,
  `CategoryTheory.Pseudofunctor.not_isEquivalence_inertiaForget_constSingleObj_zmod2`,
  `CategoryTheory.InertiaCat.isEquivalence_forget_discrete_bool`.
-/

@[expose] public section

universe t w' v' v u' u

namespace CategoryTheory

open Opposite Bicategory

/-! ### 1. The Inertia Category of a Category -/
/-- The inertia (or automorphism) category $\mathrm{Inertia}(D)$ of a category $D$: an object
consists of an object $x \in D$ together with an automorphism $g \in \mathrm{Aut}_D(x)$. -/
structure InertiaCat (D : Type u') [Category.{v'} D] where
  /-- The underlying object in $D$. -/
  obj : D
  /-- The distinguished automorphism of `obj` in $D$. -/
  aut : Aut obj

namespace InertiaCat

section Basic

variable {D : Type u'} [Category.{v'} D]
/-- A morphism $(x, g) \to (y, h)$ in `InertiaCat D` is a morphism $\phi : x \to y$ in $D$
intertwining the distinguished automorphisms: $g \mathbin{;} \phi = \phi \mathbin{;} h$. -/
@[ext]
structure Hom (X Y : InertiaCat D) where
  /-- The underlying morphism in $D$. -/
  hom : X.obj ⟶ Y.obj
  /-- The intertwining relation $g \mathbin{;} \phi = \phi \mathbin{;} h$ in $D$. -/
  comm : X.aut.asIso.hom ≫ hom = hom ≫ Y.aut.asIso.hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm
/-- Category structure on `InertiaCat D` with identities and composition inherited from $D$. -/
instance instCategory : Category.{v'} (InertiaCat D) where
  Hom := Hom
  id X := { hom := 𝟙 X.obj }
  comp f g := { hom := f.hom ≫ g.hom }

/-- Two morphisms in `InertiaCat D` are equal if their underlying morphisms in $D$ are equal. -/
@[ext]
lemma hom_ext {X Y : InertiaCat D} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

/-- The underlying morphism of the identity in `InertiaCat D` is the identity in $D$. -/
@[simp, grind =]
lemma id_hom (X : InertiaCat D) : Hom.hom (𝟙 X) = 𝟙 X.obj := rfl

/-- Composition in `InertiaCat D` acts on underlying morphisms by composition in $D$. -/
@[simp, reassoc, grind =]
lemma comp_hom {X Y Z : InertiaCat D} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism in `InertiaCat D` from an isomorphism of underlying objects in $D$
intertwining the distinguished automorphisms. -/
@[simps]
def isoMk {X Y : InertiaCat D} (e : X.obj ≅ Y.obj)
    (comm : X.aut.asIso.hom ≫ e.hom = e.hom ≫ Y.aut.asIso.hom := by cat_disch) : X ≅ Y where
  hom := { hom := e.hom, comm := comm }
  inv :=
    { hom := e.inv
      comm := by
        rw [← cancel_mono e.hom, Category.assoc, Category.assoc, e.inv_hom_id,
          Category.comp_id, ← cancel_epi e.hom, e.hom_inv_id_assoc, comm] }

/-- Unfolding formula for the forward underlying morphism of `InertiaCat.isoMk`. -/
lemma isoMk_def {X Y : InertiaCat D} (e : X.obj ≅ Y.obj)
    (comm : X.aut.asIso.hom ≫ e.hom = e.hom ≫ Y.aut.asIso.hom) :
    (isoMk e comm).hom.hom = e.hom := rfl

variable (D) in
/-- The canonical forgetful functor $\pi_D : \mathrm{Inertia}(D) \to D$ forgetting the
automorphism. -/
@[simps, implicit_reducible]
def forget : InertiaCat D ⥤ D where
  obj X := X.obj
  map f := f.hom

/-- Explicit formula for the forgetful functor `InertiaCat.forget`. -/
lemma forget_def : forget D = { obj := fun X ↦ X.obj, map := fun f ↦ f.hom } := rfl

variable (D) in
/-- The canonical identity-automorphism section functor $e_D : D \to \mathrm{Inertia}(D)$ sending
each object $x \in D$ to $(x, \mathrm{id}_x)$. -/
@[simps, implicit_reducible]
def idSection : D ⥤ InertiaCat D where
  obj X := { obj := X, aut := 1 }
  map f := { hom := f, comm := by simp }

/-- Explicit formula for the identity-automorphism section functor `InertiaCat.idSection`. -/
lemma idSection_def :
    idSection D =
      { obj := fun X ↦ { obj := X, aut := 1 }, map := fun f ↦ { hom := f, comm := by simp } } := rfl

/-- The identity section $e_D$ is a strict section of the forgetful functor $\pi_D$. -/
@[simp, grind =]
lemma idSection_comp_forget : idSection D ⋙ forget D = 𝟭 D := rfl

/-- The forgetful functor $\mathrm{Inertia}(D) \to D$ is faithful. -/
instance instFaithfulForget : (forget D).Faithful where
  map_injective h := hom_ext h

/-- The identity-automorphism section functor $D \to \mathrm{Inertia}(D)$ is faithful. -/
instance instFaithfulIdSection : (idSection D).Faithful :=
  Functor.Faithful.of_comp_iso (G := forget D) (Iso.refl (𝟭 D))

/-- The forgetful functor $\mathrm{Inertia}(D) \to D$ is essentially surjective. -/
instance instEssSurjForget : (forget D).EssSurj where
  mem_essImage X := ⟨(idSection D).obj X, ⟨Iso.refl X⟩⟩

/-- The forgetful functor $\mathrm{Inertia}(D) \to D$ reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget D).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have : IsIso f.hom := hf
    let e : X.obj ≅ Y.obj := asIso f.hom
    exact ⟨(isoMk e (by exact f.comm)).inv, by ext; exact e.hom_inv_id, by ext; exact e.inv_hom_id⟩

/-- If $D$ is a groupoid, then its inertia category $\mathrm{Inertia}(D)$ is a groupoid. -/
instance instIsGroupoid [IsGroupoid D] : IsGroupoid (InertiaCat D) :=
  isGroupoid_of_reflects_iso (forget D)

end Basic

section Functoriality

variable {D : Type u'} [Category.{v'} D]
/-- A functor $G : D \to E$ induces a functor $\mathrm{Inertia}(D) \to \mathrm{Inertia}(E)$ sending
$(x, g)$ to $(G(x), G(g))$. -/
@[simps, implicit_reducible]
def map {E : Type*} [Category* E] (G : D ⥤ E) : InertiaCat D ⥤ InertiaCat E where
  obj X := { obj := G.obj X.obj, aut := Functor.mapAut X.obj G X.aut }
  map f := { hom := G.map f.hom, comm := by dsimp; rw [← G.map_comp, f.comm, G.map_comp] }

/-- Explicit formula for `InertiaCat.map`. -/
lemma map_def {E : Type*} [Category* E] (G : D ⥤ E) :
    map G =
      { obj := fun X ↦ { obj := G.obj X.obj, aut := Functor.mapAut X.obj G X.aut }
        map := fun f ↦
          { hom := G.map f.hom, comm := by dsimp; rw [← G.map_comp, f.comm, G.map_comp] } } := rfl

/-- Applying `InertiaCat.map` to the identity functor gives the identity functor. -/
@[simp, grind =]
lemma map_id (D : Type u') [Category.{v'} D] : map (𝟭 D) = 𝟭 (InertiaCat D) := rfl

/-- `InertiaCat.map` commutes strictly with composition of functors. -/
@[simp, grind =]
lemma map_comp {E K : Type*} [Category* E] [Category* K] (G : D ⥤ E) (H : E ⥤ K) :
    map (G ⋙ H) = map G ⋙ map H := rfl

/-- `InertiaCat.map` intertwines the forgetful functors `InertiaCat.forget`. -/
@[simp, grind =]
lemma map_comp_forget {E : Type*} [Category* E] (G : D ⥤ E) :
    map G ⋙ forget E = forget D ⋙ G := rfl

/-- A natural transformation $\eta : G \to H$ induces a natural transformation between the induced
functors on inertia categories. -/
@[simps]
def mapNatTrans {E : Type*} [Category* E] {G H : D ⥤ E} (η : G ⟶ H) : map G ⟶ map H where
  app X := { hom := η.app X.obj, comm := η.naturality X.aut.asIso.hom }
  naturality _ _ f := by ext; exact η.naturality f.hom

/-- Explicit component formula for `InertiaCat.mapNatTrans`. -/
lemma mapNatTrans_def {E : Type*} [Category* E] {G H : D ⥤ E} (η : G ⟶ H) :
    (mapNatTrans η).app = fun X ↦ { hom := η.app X.obj, comm := η.naturality X.aut.asIso.hom } :=
  rfl

/-- `InertiaCat.mapNatTrans` sends identity natural transformations to identities. -/
@[simp, grind =]
lemma mapNatTrans_id {E : Type*} [Category* E] (G : D ⥤ E) : mapNatTrans (𝟙 G) = 𝟙 (map G) := rfl

/-- `InertiaCat.mapNatTrans` preserves vertical composition of natural transformations. -/
@[simp, grind =]
lemma mapNatTrans_comp {E : Type*} [Category* E] {G H K : D ⥤ E} (η : G ⟶ H) (θ : H ⟶ K) :
    mapNatTrans (η ≫ θ) = mapNatTrans η ≫ mapNatTrans θ := rfl

/-- A natural isomorphism $e : G \cong H$ induces a natural isomorphism between the induced
functors on inertia categories. -/
@[simps]
def mapNatIso {E : Type*} [Category* E] {G H : D ⥤ E} (e : G ≅ H) : map G ≅ map H where
  hom := mapNatTrans e.hom
  inv := mapNatTrans e.inv
  hom_inv_id := by rw [← mapNatTrans_comp, e.hom_inv_id, mapNatTrans_id]
  inv_hom_id := by rw [← mapNatTrans_comp, e.inv_hom_id, mapNatTrans_id]

/-- Explicit forward-hom formula for `InertiaCat.mapNatIso`. -/
lemma mapNatIso_def {E : Type*} [Category* E] {G H : D ⥤ E} (e : G ≅ H) :
    (mapNatIso e).hom = mapNatTrans e.hom := rfl

end Functoriality

/-! ### 2. Abstract Rigidity Criterion on a Category / Groupoid -/

section Rigidity

variable {D : Type u'} [Category.{v'} D]
/-- `Aut x` is a subsingleton if and only if every automorphism of `x` equals `1`. -/
@[grind =]
lemma subsingleton_aut_iff_forall_eq_one {x : D} :
    Subsingleton (Aut x) ↔ ∀ g : Aut x, g = 1 :=
  ⟨fun _ g ↦ Subsingleton.elim g 1, fun h ↦ ⟨fun g₁ g₂ ↦ (h g₁).trans (h g₂).symm⟩⟩

/-- The forgetful functor $\pi_D : \mathrm{Inertia}(D) \to D$ is an equivalence of categories if
and only if its identity section $e_D : D \to \mathrm{Inertia}(D)$ is an equivalence. -/
theorem isEquivalence_forget_iff_isEquivalence_idSection :
    (forget D).IsEquivalence ↔ (idSection D).IsEquivalence := by
  have : (idSection D ⋙ forget D).IsEquivalence := by rw [idSection_comp_forget]; infer_instance
  exact ⟨fun _ ↦ Functor.isEquivalence_of_comp_right (idSection D) (forget D),
    fun _ ↦ Functor.isEquivalence_of_comp_left (idSection D) (forget D)⟩

/-- For any category $D$, the inertia forgetful functor $\pi_D : \mathrm{Inertia}(D) \to D$ is an
equivalence of categories if and only if every object of $D$ has trivial automorphism group. -/
theorem isEquivalence_forget_iff_forall_subsingleton_aut :
    (forget D).IsEquivalence ↔ ∀ x : D, Subsingleton (Aut x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hSec : (idSection D).IsEquivalence := isEquivalence_forget_iff_isEquivalence_idSection.1 h
    refine Subsingleton.intro fun g₁ g₂ ↦ ?_
    have hg : ∀ g : Aut x, g = 1 := fun g ↦ by
      let X : InertiaCat D := { obj := x, aut := g }
      let ψ : (idSection D).obj ((idSection D).objPreimage X) ≅ X :=
        (idSection D).objObjPreimageIso X
      have hcomm : g.asIso.hom ≫ ψ.inv.hom = ψ.inv.hom ≫ 𝟙 _ := ψ.inv.comm
      have hcomm' : g.asIso.hom ≫ ψ.inv.hom = 𝟙 x ≫ ψ.inv.hom := by simpa using hcomm
      have : IsIso ψ.inv.hom := ((forget D).mapIso ψ.symm).isIso_hom
      exact Aut.ext (Iso.ext ((cancel_mono ψ.inv.hom).1 hcomm'))
    exact (hg g₁).trans (hg g₂).symm
  · have : (forget D).Full :=
      { map_surjective {X Y} (φ : X.obj ⟶ Y.obj) :=
          ⟨{ hom := φ
             comm := by rw [Subsingleton.elim X.aut 1, Subsingleton.elim Y.aut 1]; simp }, rfl⟩ }
    exact { }

/-- In a groupoid $D$, every object has trivial automorphism group if and only if $D$ is thin
(at most one morphism between any two objects). -/
theorem forall_subsingleton_aut_iff_isThin [IsGroupoid D] :
    (∀ x : D, Subsingleton (Aut x)) ↔ Quiver.IsThin D := by
  let _ : Groupoid D := Groupoid.ofIsGroupoid
  rw [Groupoid.isThin_iff]
  exact forall_congr' fun x ↦
    ((Groupoid.isoEquivHom x x).symm.trans Aut.isoEquiv.symm).subsingleton_congr.symm

/-- **Rigidity criterion for groupoids**: for a groupoid $D$, the following conditions are
equivalent: (1) every automorphism in $D$ equals `1`, (2) every `Aut x` is a subsingleton,
(3) `Quiver.IsThin D`, (4) `(forget D).IsEquivalence`, and (5) `(idSection D).IsEquivalence`. -/
theorem rigidity_tfae [IsGroupoid D] :
    List.TFAE
      [ ∀ (x : D) (g : Aut x), g = 1,
        ∀ x : D, Subsingleton (Aut x),
        Quiver.IsThin D,
        (forget D).IsEquivalence,
        (idSection D).IsEquivalence ] := by
  have h12 : (∀ (x : D) (g : Aut x), g = 1) ↔ ∀ x : D, Subsingleton (Aut x) :=
    forall_congr' fun _ ↦ subsingleton_aut_iff_forall_eq_one.symm
  have h23 : (∀ x : D, Subsingleton (Aut x)) ↔ Quiver.IsThin D := forall_subsingleton_aut_iff_isThin
  have h24 : (∀ x : D, Subsingleton (Aut x)) ↔ (forget D).IsEquivalence :=
    isEquivalence_forget_iff_forall_subsingleton_aut.symm
  have h45 : (forget D).IsEquivalence ↔ (idSection D).IsEquivalence :=
    isEquivalence_forget_iff_isEquivalence_idSection
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Positive `[Nontrivial]` rigidity witness: the discrete groupoid on `Bool` has two distinct
objects, is a thin groupoid, and has an equivalence `InertiaCat.forget (Discrete Bool)`. -/
theorem isEquivalence_forget_discrete_bool :
    Nontrivial (Discrete Bool) ∧
      IsGroupoid (Discrete Bool) ∧
      Quiver.IsThin (Discrete Bool) ∧
      (forget (Discrete Bool)).IsEquivalence :=
  ⟨⟨⟨false⟩, ⟨true⟩, by decide⟩, inferInstance, inferInstance,
    isEquivalence_forget_iff_forall_subsingleton_aut.2
      (forall_subsingleton_aut_iff_isThin.2 inferInstance)⟩

end Rigidity

end InertiaCat

/-! ### 3. Automorphism Group Presheaves and Group Sheaves -/

namespace Pseudofunctor

namespace LocallyDiscreteOpToCat

section PullAut

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
  {S : C} (x : F.obj (.mk (op S)))
/-- Pullback of automorphisms of $p^* x$ along a morphism $u : T_1 \to T_2$ in
$(\mathcal{C}/S)^{\mathrm{op}}$ (corresponding to a morphism $T_2 \to T_1$ over $S$), packaged as a
group homomorphism via `pullHom`. -/
@[simps]
def pullAut {T₁ T₂ : (Over S)ᵒᵖ} (u : T₁ ⟶ T₂) :
    Aut ((F.map T₁.unop.hom.op.toLoc).toFunctor.obj x) →*
      Aut ((F.map T₂.unop.hom.op.toLoc).toFunctor.obj x) where
  toFun g := .of
    { hom := pullHom g.asIso.hom u.unop.left T₂.unop.hom T₂.unop.hom
      inv := pullHom g.asIso.inv u.unop.left T₂.unop.hom T₂.unop.hom
      hom_inv_id := by simp [pullHom, ← Functor.map_comp_assoc, ← reassoc_of% Cat.Hom₂.comp_app]
      inv_hom_id := by simp [pullHom, ← Functor.map_comp_assoc, ← reassoc_of% Cat.Hom₂.comp_app] }
  map_one' := by ext; simp [pullHom]
  map_mul' f g := by ext; dsimp [pullHom]; simp [Functor.map_comp, ← reassoc_of% Cat.Hom₂.comp_app]

/-- Explicit formula for the underlying morphism of `pullAut`. -/
lemma pullAut_def {T₁ T₂ : (Over S)ᵒᵖ} (u : T₁ ⟶ T₂)
    (g : Aut ((F.map T₁.unop.hom.op.toLoc).toFunctor.obj x)) :
    (pullAut F x u g).asIso.hom = pullHom g.asIso.hom u.unop.left T₂.unop.hom T₂.unop.hom := rfl

end PullAut

end LocallyDiscreteOpToCat

open LocallyDiscreteOpToCat

section AutPresheaf

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
  {S : C} (x : F.obj (.mk (op S)))
/-- The contravariant automorphism group presheaf
$\underline{\mathrm{Aut}}_{\mathcal{F}}(x) : (\mathcal{C}/S)^{\mathrm{op}} \to \mathrm{Grp}$ sending
each object $(p : X \to S) \in \mathcal{C}/S$ to $\mathrm{Aut}_{\mathcal{F}(X)}(p^* x)$. -/
@[simps, implicit_reducible]
def autPresheaf : (Over S)ᵒᵖ ⥤ GrpCat.{v'} where
  obj T := GrpCat.of (Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x))
  map u := GrpCat.ofHom (pullAut F x u)
  map_id _ := GrpCat.hom_ext <| MonoidHom.ext fun g ↦
    Aut.ext <| Iso.ext <| by change pullHom g.asIso.hom (𝟙 _) _ _ = _; simp
  map_comp u v := GrpCat.hom_ext <| MonoidHom.ext fun g ↦ Aut.ext <| Iso.ext <| by
    change pullHom g.asIso.hom (v.unop.left ≫ u.unop.left) _ _ =
      pullHom (pullHom g.asIso.hom u.unop.left _ _) v.unop.left _ _; simp

/-- Object evaluation formula for `Pseudofunctor.autPresheaf`. -/
lemma autPresheaf_def {T : (Over S)ᵒᵖ} :
    (F.autPresheaf x).obj T = GrpCat.of (Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x)) := rfl

/-- Restriction maps of `Pseudofunctor.autPresheaf` act on underlying morphisms via `pullHom`. -/
@[grind =]
lemma autPresheaf_map_apply_asIso_hom {T₁ T₂ : (Over S)ᵒᵖ} (u : T₁ ⟶ T₂)
    (g : Aut ((F.map T₁.unop.hom.op.toLoc).toFunctor.obj x)) :
    (((F.autPresheaf x).map u).hom g).asIso.hom =
      pullHom g.asIso.hom u.unop.left T₂.unop.hom T₂.unop.hom := rfl

/-- Canonical group isomorphism between `Aut x` and the sections of `F.autPresheaf x` over the
terminal slice object `Over.mk (𝟙 S)`. -/
@[simps! -isSimp]
def autPresheafObjAutEquiv :
    Aut x ≃* (F.autPresheaf x).obj (op (Over.mk (𝟙 S))) :=
  Aut.autMulEquivOfIso ((Cat.Hom.toNatIso (F.mapId (.mk (op S)))).symm.app x)

/-- Explicit formula for `Pseudofunctor.autPresheafObjAutEquiv`. -/
lemma autPresheafObjAutEquiv_def :
    F.autPresheafObjAutEquiv x =
      Aut.autMulEquivOfIso ((Cat.Hom.toNatIso (F.mapId (.mk (op S)))).symm.app x) := rfl

/-- If $\mathcal{F}$ is a prestack for $J$, then for every $S \in \mathcal{C}$ and
$x \in \mathcal{F}(S)$, the automorphism group presheaf $\underline{\mathrm{Aut}}_{\mathcal{F}}(x)$
is a sheaf of groups on the localized site $(\mathcal{C}/S, J/S)$. -/
theorem isSheaf_autPresheaf (J : GrothendieckTopology C) [F.IsPrestack J] :
    Presheaf.IsSheaf (J.over S) (F.autPresheaf x) := by
  have hHom : Presieve.IsSheaf (J.over S) (F.presheafHom x x) :=
    (isSheaf_iff_isSheaf_of_type _ _).1 (IsPrestack.isSheaf J x x)
  have hForget : Presieve.IsSheaf (J.over S) (F.autPresheaf x ⋙ forget GrpCat.{v'}) := by
    intro T R hR s hs
    have hR_hom : Presieve.IsSheafFor (F.presheafHom x x) R.arrows := hHom R hR
    let sHom : Presieve.FamilyOfElements (F.presheafHom x x) R.arrows :=
      fun Z u hu ↦ (s u hu).asIso.hom
    let sInv : Presieve.FamilyOfElements (F.presheafHom x x) R.arrows :=
      fun Z u hu ↦ (s u hu).asIso.inv
    have hsHom : sHom.Compatible := fun _ _ _ g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm ↦
      congrArg (fun a : Aut _ ↦ a.asIso.hom) (hs g₁ g₂ hf₁ hf₂ hcomm)
    have hsInv : sInv.Compatible := fun _ _ _ g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm ↦
      congrArg (fun a : Aut _ ↦ a.asIso.inv) (hs g₁ g₂ hf₁ hf₂ hcomm)
    let gHom := hR_hom.amalgamate sHom hsHom
    let gInv := hR_hom.amalgamate sInv hsInv
    have hgHom (Z : Over S) (u : Z ⟶ T) (hu : R.arrows u) :
        pullHom gHom u.left Z.hom Z.hom = (s u hu).asIso.hom := hR_hom.valid_glue hsHom u hu
    have hgInv (Z : Over S) (u : Z ⟶ T) (hu : R.arrows u) :
        pullHom gInv u.left Z.hom Z.hom = (s u hu).asIso.inv := hR_hom.valid_glue hsInv u hu
    have hpull_comp (φ ψ : (F.map T.hom.op.toLoc).toFunctor.obj x ⟶
        (F.map T.hom.op.toLoc).toFunctor.obj x) (Z : Over S) (u : Z ⟶ T) :
        pullHom (φ ≫ ψ) u.left Z.hom Z.hom =
          pullHom φ u.left Z.hom Z.hom ≫ pullHom ψ u.left Z.hom Z.hom := by
      simp [pullHom, Functor.map_comp, ← reassoc_of% Cat.Hom₂.comp_app]
    have hpull_id (Z : Over S) (u : Z ⟶ T) :
        pullHom (𝟙 ((F.map T.hom.op.toLoc).toFunctor.obj x)) u.left Z.hom Z.hom = 𝟙 _ := by
      simp [pullHom]
    have h1 : gHom ≫ gInv = 𝟙 _ := by
      apply hR_hom.isSeparatedFor.ext; intro Z u hu
      change pullHom (gHom ≫ gInv) u.left Z.hom Z.hom = pullHom (𝟙 _) u.left Z.hom Z.hom
      rw [hpull_comp, hpull_id, hgHom Z u hu, hgInv Z u hu, (s u hu).asIso.hom_inv_id]
    have h2 : gInv ≫ gHom = 𝟙 _ := by
      apply hR_hom.isSeparatedFor.ext; intro Z u hu
      change pullHom (gInv ≫ gHom) u.left Z.hom Z.hom = pullHom (𝟙 _) u.left Z.hom Z.hom
      rw [hpull_comp, hpull_id, hgInv Z u hu, hgHom Z u hu, (s u hu).asIso.inv_hom_id]
    refine ⟨Aut.of ⟨gHom, gInv, h1, h2⟩, fun Z u hu ↦ Aut.ext (Iso.ext (hgHom Z u hu)),
      fun y hy ↦ Aut.ext (Iso.ext (hR_hom.isSeparatedFor.ext fun Z u hu ↦
        (congrArg (fun a : Aut _ ↦ a.asIso.hom) (hy u hu)).trans (hgHom Z u hu).symm))⟩
  intro E T R hR s hs
  have hR_for := hForget R hR
  have hs_eval (e : E) :
      Presieve.FamilyOfElements.Compatible (P := F.autPresheaf x ⋙ forget GrpCat.{v'})
        (fun Z u hu ↦ (s u hu).hom e) :=
    fun _ _ _ g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm ↦ ConcreteCategory.congr_hom (hs g₁ g₂ hf₁ hf₂ hcomm) e
  let φ_fun (e : E) : (F.autPresheaf x).obj (op T) :=
    hR_for.amalgamate (fun Z u hu ↦ (s u hu).hom e) (hs_eval e)
  have hφ_glue (e : E) {Z : Over S} (u : Z ⟶ T) (hu : R.arrows u) :
      ((F.autPresheaf x).map u.op).hom (φ_fun e) = (s u hu).hom e :=
    hR_for.valid_glue (hs_eval e) u hu
  let φ : E ⟶ (F.autPresheaf x).obj (op T) := GrpCat.ofHom
    { toFun := φ_fun
      map_one' := by
        apply hR_for.isSeparatedFor.ext; intro Z u hu
        change ((F.autPresheaf x).map u.op).hom (φ_fun 1) = ((F.autPresheaf x).map u.op).hom 1
        rw [hφ_glue 1 u hu, map_one, map_one]
      map_mul' e₁ e₂ := by
        apply hR_for.isSeparatedFor.ext; intro Z u hu
        change ((F.autPresheaf x).map u.op).hom (φ_fun (e₁ * e₂)) =
          ((F.autPresheaf x).map u.op).hom (φ_fun e₁ * φ_fun e₂)
        rw [hφ_glue (e₁ * e₂) u hu, map_mul, map_mul, hφ_glue e₁ u hu, hφ_glue e₂ u hu] }
  refine ⟨φ, fun Z u hu ↦ by apply GrpCat.hom_ext; ext e : 1; exact hφ_glue e u hu, fun ψ hψ ↦ ?_⟩
  apply GrpCat.hom_ext; ext e : 1
  exact hR_for.isSeparatedFor.ext fun Z u hu ↦
    (ConcreteCategory.congr_hom (hψ u hu) e).trans (hφ_glue e u hu).symm

/-- The sheaf of automorphism groups $\underline{\mathrm{Aut}}_{\mathcal{F}}(x)$ on
$(\mathcal{C}/S, J/S)$ attached to an object $x \in \mathcal{F}(S)$ of a prestack $\mathcal{F}$. -/
@[simps]
def autSheaf (J : GrothendieckTopology C) [F.IsPrestack J] :
    Sheaf (J.over S) GrpCat.{v'} where
  obj := F.autPresheaf x
  property := F.isSheaf_autPresheaf x J

/-- Underlying presheaf formula for `Pseudofunctor.autSheaf`. -/
lemma autSheaf_def (J : GrothendieckTopology C) [F.IsPrestack J] :
    (F.autSheaf x J).obj = F.autPresheaf x := rfl

end AutPresheaf

/-! ### 4. The Inertia Pseudofunctor and Canonical Strong Transformations -/

section InertiaPseudofunctor

variable {B : Type u} [Bicategory.{v, u'} B]
/-- The inertia pseudofunctor $\mathcal{I}_{\mathcal{F}}$ of a category-valued pseudofunctor
$\mathcal{F} : B \to \mathrm{Cat}$, sending each object $X \in B$ to the inertia category
$\mathrm{Inertia}(\mathcal{F}(X))$ and each 1-morphism $f$ to `InertiaCat.map (F.map f)`. -/
@[simps, implicit_reducible]
def inertiaPseudofunctor (F : B ⥤ᵖ Cat.{v', w'}) : B ⥤ᵖ Cat.{v', max w' v'} where
  obj X := Cat.of (InertiaCat (F.obj X))
  map f := (InertiaCat.map (F.map f).toFunctor).toCatHom
  map₂ η := (InertiaCat.mapNatTrans (F.map₂ η).toNatTrans).toCatHom₂
  mapId X := Cat.Hom.isoMk (InertiaCat.mapNatIso (Cat.Hom.toNatIso (F.mapId X)))
  mapComp f g := Cat.Hom.isoMk (InertiaCat.mapNatIso (Cat.Hom.toNatIso (F.mapComp f g)))
  map₂_id _ := by apply Cat.Hom₂.ext; ext X; apply InertiaCat.hom_ext; simp
  map₂_comp _ _ := by apply Cat.Hom₂.ext; ext X; apply InertiaCat.hom_ext; simp
  map₂_whisker_left f _ _ η := by
    apply Cat.Hom₂.ext; ext X; apply InertiaCat.hom_ext
    have H := congrArg (·.toNatTrans.app X.obj) (F.map₂_whisker_left f η); dsimp at H ⊢; exact H
  map₂_whisker_right η h := by
    apply Cat.Hom₂.ext; ext X; apply InertiaCat.hom_ext
    have H := congrArg (·.toNatTrans.app X.obj) (F.map₂_whisker_right η h); dsimp at H ⊢; exact H
  map₂_associator f g h := by
    apply Cat.Hom₂.ext; ext X; apply InertiaCat.hom_ext
    have H := congrArg (·.toNatTrans.app X.obj) (F.map₂_associator f g h); dsimp at H ⊢; exact H
  map₂_left_unitor f := by
    apply Cat.Hom₂.ext; ext X; apply InertiaCat.hom_ext
    have H := congrArg (·.toNatTrans.app X.obj) (F.map₂_left_unitor f); dsimp at H ⊢; exact H
  map₂_right_unitor f := by
    apply Cat.Hom₂.ext; ext X; apply InertiaCat.hom_ext
    have H := congrArg (·.toNatTrans.app X.obj) (F.map₂_right_unitor f); dsimp at H ⊢; exact H

/-- Object evaluation formula for `Pseudofunctor.inertiaPseudofunctor`. -/
lemma inertiaPseudofunctor_def (F : B ⥤ᵖ Cat.{v', w'}) (X : B) :
    F.inertiaPseudofunctor.obj X = Cat.of (InertiaCat (F.obj X)) := rfl

/-- Fiberwise groupoid permanence: whenever a fiber $\mathcal{F}(X)$ is a groupoid, the
corresponding inertia fiber $\mathcal{I}_{\mathcal{F}}(X)$ is also a groupoid. -/
instance instIsGroupoidInertiaPseudofunctorObj (F : B ⥤ᵖ Cat.{v', w'}) (X : B)
    [IsGroupoid (F.obj X)] :
    IsGroupoid (F.inertiaPseudofunctor.obj X) := by
  change IsGroupoid (InertiaCat (F.obj X))
  infer_instance

section StrongTransformations

variable (F : B ⥤ᵖ Cat.{v', max w' v'})
/-- The canonical forgetful strong transformation
$\pi_{\mathcal{F}} : \mathcal{I}_{\mathcal{F}} \to \mathcal{F}$ whose component at $X$ forgets the
distinguished automorphism. Note that `Cat.{v', max w' v'}` unifies directly with same-universe
fibers `Cat.{v', v'}` as well as large module/scheme fibers `Cat.{u, u + 1}`. -/
@[simps]
def inertiaForget : StrongTrans F.inertiaPseudofunctor F where
  app X := (InertiaCat.forget (F.obj X)).toCatHom
  naturality f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun X ↦ Iso.refl ((F.map f).toFunctor.obj X.obj))
    (fun φ ↦ by
      change (F.map f).toFunctor.map φ.hom ≫ 𝟙 _ = 𝟙 _ ≫ (F.map f).toFunctor.map φ.hom; simp))
  naturality_naturality η := by
    apply Cat.Hom₂.ext; ext X
    change (F.map₂ η).toNatTrans.app X.obj ≫ 𝟙 _ = 𝟙 _ ≫ (F.map₂ η).toNatTrans.app X.obj; simp
  naturality_id a := by
    apply Cat.Hom₂.ext; ext X
    change 𝟙 _ ≫ (F.mapId a).hom.toNatTrans.app X.obj =
      (F.mapId a).hom.toNatTrans.app X.obj ≫ 𝟙 _ ≫ 𝟙 _; simp
  naturality_comp f g := by
    apply Cat.Hom₂.ext; ext X
    change 𝟙 _ ≫ (F.mapComp f g).hom.toNatTrans.app X.obj =
      (F.mapComp f g).hom.toNatTrans.app X.obj ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        (F.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _; simp

/-- Component functor formula for `Pseudofunctor.inertiaForget`. -/
lemma inertiaForget_def (X : B) :
    (F.inertiaForget.app X).toFunctor = InertiaCat.forget (F.obj X) := rfl

/-- The canonical identity-automorphism section strong transformation
$e_{\mathcal{F}} : \mathcal{F} \to \mathcal{I}_{\mathcal{F}}$ equipping each object $x$ in the
fiber over $X$ with $\mathrm{id}_x$. -/
@[simps]
def inertiaIdSection : StrongTrans F F.inertiaPseudofunctor where
  app X := (InertiaCat.idSection (F.obj X)).toCatHom
  naturality f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun X ↦ InertiaCat.isoMk (X := { obj := (F.map f).toFunctor.obj X, aut := 1 })
      (Y := (InertiaCat.map (F.map f).toFunctor).obj { obj := X, aut := 1 })
      (Iso.refl _) (by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (F.map f).toFunctor.map (𝟙 X); simp))
    (fun φ ↦ by
      apply InertiaCat.hom_ext
      change (F.map f).toFunctor.map φ ≫ 𝟙 _ = 𝟙 _ ≫ (F.map f).toFunctor.map φ; simp))
  naturality_naturality η := by
    apply Cat.Hom₂.ext; ext X; apply InertiaCat.hom_ext
    change (F.map₂ η).toNatTrans.app X ≫ 𝟙 _ = 𝟙 _ ≫ (F.map₂ η).toNatTrans.app X; simp
  naturality_id a := by
    apply Cat.Hom₂.ext; ext X; apply InertiaCat.hom_ext
    change 𝟙 _ ≫ (F.mapId a).hom.toNatTrans.app X =
      (F.mapId a).hom.toNatTrans.app X ≫ 𝟙 _ ≫ 𝟙 _; simp
  naturality_comp f g := by
    apply Cat.Hom₂.ext; ext X; apply InertiaCat.hom_ext
    change 𝟙 _ ≫ (F.mapComp f g).hom.toNatTrans.app X =
      (F.mapComp f g).hom.toNatTrans.app X ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        (F.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _; simp

/-- Component functor formula for `Pseudofunctor.inertiaIdSection`. -/
lemma inertiaIdSection_def (X : B) :
    (F.inertiaIdSection.app X).toFunctor = InertiaCat.idSection (F.obj X) := rfl

/-- Composing `inertiaIdSection` with `inertiaForget` yields the identity component 1-morphism on
every object $X \in B$. -/
@[simp, grind =]
lemma inertiaIdSection_vcomp_inertiaForget_app (X : B) :
    (F.inertiaIdSection.vcomp F.inertiaForget).app X = (StrongTrans.id F).app X := rfl

end StrongTransformations

end InertiaPseudofunctor

/-! ### 5. Prestack and Stack Permanence for the Inertia Pseudofunctor -/

section DescentPermanence

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

private lemma inertiaPseudofunctor_mapComp'_hom_app_hom
    {X₀ X₁ X₂ : LocallyDiscrete Cᵒᵖ} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (fg : X₀ ⟶ X₂)
    (hfg : f ≫ g = fg) (M : InertiaCat (F.obj X₀)) :
    ((F.inertiaPseudofunctor.mapComp' f g fg hfg).hom.toNatTrans.app M).hom =
      (F.mapComp' f g fg hfg).hom.toNatTrans.app M.obj := by
  subst hfg; simp [mapComp'_eq_mapComp]

private lemma inertiaPseudofunctor_mapComp'_inv_app_hom
    {X₀ X₁ X₂ : LocallyDiscrete Cᵒᵖ} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (fg : X₀ ⟶ X₂)
    (hfg : f ≫ g = fg) (M : InertiaCat (F.obj X₀)) :
    ((F.inertiaPseudofunctor.mapComp' f g fg hfg).inv.toNatTrans.app M).hom =
      (F.mapComp' f g fg hfg).inv.toNatTrans.app M.obj := by
  subst hfg; simp [mapComp'_eq_mapComp]

private lemma inertiaPseudofunctor_pullHom_hom
    ⦃X₁ X₂ : C⦄ ⦃M₁ : F.inertiaPseudofunctor.obj (.mk (op X₁))⦄
    ⦃M₂ : F.inertiaPseudofunctor.obj (.mk (op X₂))⦄ ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : (F.inertiaPseudofunctor.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      (F.inertiaPseudofunctor.map f₂.op.toLoc).toFunctor.obj M₂) ⦃Y' : C⦄
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁ := by cat_disch)
    (hgf₂ : g ≫ f₂ = gf₂ := by cat_disch) :
    (pullHom (F := F.inertiaPseudofunctor) φ g gf₁ gf₂ hgf₁ hgf₂).hom =
      pullHom (F := F) φ.hom g gf₁ gf₂ hgf₁ hgf₂ := by
  dsimp [pullHom]
  rw [inertiaPseudofunctor_mapComp'_hom_app_hom, inertiaPseudofunctor_mapComp'_inv_app_hom]

/-- Forgetful functor from descent data for `F.inertiaPseudofunctor` to descent data for `F`,
forgetting the local automorphisms on each piece of the covering family. -/
@[simps, implicit_reducible]
def descentDataInertiaForget {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    F.inertiaPseudofunctor.DescentData f ⥤ F.DescentData f where
  obj D :=
    { obj i := (D.obj i).obj
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := (D.hom q f₁ f₂ hf₁ hf₂).hom
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        have H := congrArg InertiaCat.Hom.hom
          (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
        rwa [inertiaPseudofunctor_pullHom_hom] at H
      hom_self Y q i g hg := congrArg InertiaCat.Hom.hom (D.hom_self q g hg)
      hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ :=
        congrArg InertiaCat.Hom.hom (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃) }
  map φ :=
    { hom i := (φ.hom i).hom
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := congrArg InertiaCat.Hom.hom (φ.comm q f₁ f₂ hf₁ hf₂) }

/-- Component object formula for `Pseudofunctor.descentDataInertiaForget`. -/
lemma descentDataInertiaForget_def {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)
    (D : F.inertiaPseudofunctor.DescentData f) (i : ι) :
    ((F.descentDataInertiaForget f).obj D).obj i = (D.obj i).obj := rfl

/-- Descent of morphisms along a presieve $R$ transfers from $\mathcal{F}$ to its inertia
pseudofunctor $\mathcal{I}_{\mathcal{F}}$. -/
theorem isPrestackFor_inertiaPseudofunctor {S : C} {R : Presieve S} (hF : F.IsPrestackFor R) :
    F.inertiaPseudofunctor.IsPrestackFor R := by
  rw [isPrestackFor_iff, Functor.FullyFaithful.nonempty_iff_map_bijective]
  have hFF := hF.fullyFaithful
  intro M N
  refine ⟨fun φ₁ φ₂ hφ ↦ InertiaCat.hom_ext (hFF.map_injective (by
      ext i
      exact congrArg (fun α : (F.inertiaPseudofunctor.toDescentData _).obj M ⟶ _ ↦
        (α.hom i).hom) hφ)),
    fun ψ ↦ ?_⟩
  let ψ_bar : DescentData.ofObj (F := F) (f := fun g : R.category ↦ g.obj.hom) M.obj ⟶
      DescentData.ofObj (F := F) (f := fun g : R.category ↦ g.obj.hom) N.obj :=
    { hom i := (ψ.hom i).hom
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
        have H := congrArg InertiaCat.Hom.hom (ψ.comm q f₁ f₂ hf₁ hf₂)
        change (F.map f₁.op.toLoc).toFunctor.map (ψ.hom i₁).hom ≫
            (((F.inertiaPseudofunctor.mapComp' _ _ _ _).inv.toNatTrans.app N).hom ≫
              ((F.inertiaPseudofunctor.mapComp' _ _ _ _).hom.toNatTrans.app N).hom) =
          (((F.inertiaPseudofunctor.mapComp' _ _ _ _).inv.toNatTrans.app M).hom ≫
            ((F.inertiaPseudofunctor.mapComp' _ _ _ _).hom.toNatTrans.app M).hom) ≫
            (F.map f₂.op.toLoc).toFunctor.map (ψ.hom i₂).hom at H
        rwa [inertiaPseudofunctor_mapComp'_inv_app_hom, inertiaPseudofunctor_mapComp'_hom_app_hom,
          inertiaPseudofunctor_mapComp'_inv_app_hom, inertiaPseudofunctor_mapComp'_hom_app_hom]
          at H }
  let φ₀ : M.obj ⟶ N.obj := hFF.preimage ψ_bar
  have hφ₀_i (i : R.category) : (F.map i.obj.hom.op.toLoc).toFunctor.map φ₀ = (ψ.hom i).hom :=
    congrArg (fun α ↦ α.hom i) (hFF.map_preimage ψ_bar)
  refine ⟨{ hom := φ₀, comm := hFF.map_injective (by
      ext i
      change (F.map i.obj.hom.op.toLoc).toFunctor.map (M.aut.asIso.hom ≫ φ₀) =
        (F.map i.obj.hom.op.toLoc).toFunctor.map (φ₀ ≫ N.aut.asIso.hom)
      rw [Functor.map_comp, Functor.map_comp, hφ₀_i i]
      exact (ψ.hom i).comm) },
    by ext i; exact InertiaCat.hom_ext (hφ₀_i i)⟩

/-- **Prestack permanence for inertia**: if $\mathcal{F}$ is a prestack for $J$, then its inertia
pseudofunctor $\mathcal{I}_{\mathcal{F}}$ is a prestack for $J$. -/
instance instIsPrestackInertiaPseudofunctor {J : GrothendieckTopology C} [F.IsPrestack J] :
    F.inertiaPseudofunctor.IsPrestack J :=
  IsPrestack.of_isPrestackFor fun _ R hR ↦
    F.isPrestackFor_inertiaPseudofunctor (F.isPrestackFor' R hR)

private lemma conj_descent_comm {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {x : F.obj (.mk (op S))} {D_bar : F.DescentData f}
    (α : (F.toDescentData f).obj x ≅ D_bar) (e : ∀ i, D_bar.obj i ⟶ D_bar.obj i)
    (he : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
      (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q),
      (F.map f₁.op.toLoc).toFunctor.map (e i₁) ≫ D_bar.hom q f₁ f₂ hf₁ hf₂ =
        D_bar.hom q f₁ f₂ hf₁ hf₂ ≫ (F.map f₂.op.toLoc).toFunctor.map (e i₂))
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (F.map f₁.op.toLoc).toFunctor.map
        (DescentData.Hom.hom α.hom i₁ ≫ e i₁ ≫ DescentData.Hom.hom α.inv i₁) ≫
      ((F.toDescentData f).obj x).hom q f₁ f₂ hf₁ hf₂ =
    ((F.toDescentData f).obj x).hom q f₁ f₂ hf₁ hf₂ ≫
      (F.map f₂.op.toLoc).toFunctor.map
        (DescentData.Hom.hom α.hom i₂ ≫ e i₂ ≫ DescentData.Hom.hom α.inv i₂) := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, α.inv.comm q f₁ f₂ hf₁ hf₂,
    ← Category.assoc ((F.map f₁.op.toLoc).toFunctor.map (e i₁)),
    he q f₁ f₂ hf₁ hf₂, Category.assoc, ← Category.assoc, α.hom.comm q f₁ f₂ hf₁ hf₂,
    Category.assoc]

/-- Effective descent along a presieve $R$ transfers from $\mathcal{F}$ to its inertia
pseudofunctor $\mathcal{I}_{\mathcal{F}}$. -/
theorem isStackFor_inertiaPseudofunctor {S : C} {R : Presieve S} (hF : F.IsStackFor R) :
    F.inertiaPseudofunctor.IsStackFor R := by
  rw [isStackFor_iff]
  have hFF_in := (F.isPrestackFor_inertiaPseudofunctor hF.isPrestackFor).fullyFaithful
  have := hFF_in.full; have := hFF_in.faithful
  have hFF := hF.isPrestackFor.fullyFaithful
  have : (F.toDescentData (fun g : R.category ↦ g.obj.hom)).EssSurj := hF.essSurj
  let f : ∀ (g : R.category), g.obj.left ⟶ S := fun g ↦ g.obj.hom
  have : (F.inertiaPseudofunctor.toDescentData f).EssSurj :=
    { mem_essImage D := by
        let D_bar : F.DescentData f := (F.descentDataInertiaForget f).obj D
        let x : F.obj (.mk (op S)) := (F.toDescentData f).objPreimage D_bar
        let α : (F.toDescentData f).obj x ≅ D_bar := (F.toDescentData f).objObjPreimageIso D_bar
        let α_iso (i : R.category) : ((F.toDescentData f).obj x).obj i ≅ (D.obj i).obj :=
          { hom := DescentData.Hom.hom α.hom i
            inv := DescentData.Hom.hom α.inv i
            hom_inv_id := congrArg (fun β ↦ DescentData.Hom.hom β i) α.hom_inv_id
            inv_hom_id := congrArg (fun β ↦ DescentData.Hom.hom β i) α.inv_hom_id }
        have hD_comm : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : R.category⦄
            (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
            (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q),
            (F.map f₁.op.toLoc).toFunctor.map (D.obj i₁).aut.asIso.hom ≫
              D_bar.hom q f₁ f₂ hf₁ hf₂ =
            D_bar.hom q f₁ f₂ hf₁ hf₂ ≫
              (F.map f₂.op.toLoc).toFunctor.map (D.obj i₂).aut.asIso.hom :=
          fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ (D.hom q f₁ f₂ hf₁ hf₂).comm
        have hD_inv_comm : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : R.category⦄
            (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
            (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q),
            (F.map f₁.op.toLoc).toFunctor.map (D.obj i₁).aut.asIso.inv ≫
              D_bar.hom q f₁ f₂ hf₁ hf₂ =
            D_bar.hom q f₁ f₂ hf₁ hf₂ ≫
              (F.map f₂.op.toLoc).toFunctor.map (D.obj i₂).aut.asIso.inv := by
          intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
          let i₁_iso := (F.map f₁.op.toLoc).toFunctor.mapIso (D.obj i₁).aut.asIso
          let i₂_iso := (F.map f₂.op.toLoc).toFunctor.mapIso (D.obj i₂).aut.asIso
          have h' : i₁_iso.hom ≫ D_bar.hom q f₁ f₂ hf₁ hf₂ =
              D_bar.hom q f₁ f₂ hf₁ hf₂ ≫ i₂_iso.hom := hD_comm q f₁ f₂ hf₁ hf₂
          calc
            i₁_iso.inv ≫ D_bar.hom q f₁ f₂ hf₁ hf₂ =
                i₁_iso.inv ≫ (D_bar.hom q f₁ f₂ hf₁ hf₂ ≫ i₂_iso.hom) ≫ i₂_iso.inv := by simp
            _ = i₁_iso.inv ≫ (i₁_iso.hom ≫ D_bar.hom q f₁ f₂ hf₁ hf₂) ≫ i₂_iso.inv := by rw [← h']
            _ = D_bar.hom q f₁ f₂ hf₁ hf₂ ≫ i₂_iso.inv := by simp
        let g_tilde : (F.toDescentData f).obj x ⟶ (F.toDescentData f).obj x :=
          { hom i := (α_iso i).hom ≫ (D.obj i).aut.asIso.hom ≫ (α_iso i).inv
            comm := conj_descent_comm F α (fun i ↦ (D.obj i).aut.asIso.hom) hD_comm }
        let g_tilde_inv : (F.toDescentData f).obj x ⟶ (F.toDescentData f).obj x :=
          { hom i := (α_iso i).hom ≫ (D.obj i).aut.asIso.inv ≫ (α_iso i).inv
            comm := conj_descent_comm F α (fun i ↦ (D.obj i).aut.asIso.inv) hD_inv_comm }
        have hg_id1 : g_tilde ≫ g_tilde_inv = 𝟙 _ := by
          ext i; rw [DescentData.comp_hom, DescentData.id_hom]; dsimp [g_tilde, g_tilde_inv]; simp
        have hg_id2 : g_tilde_inv ≫ g_tilde = 𝟙 _ := by
          ext i; rw [DescentData.comp_hom, DescentData.id_hom]; dsimp [g_tilde, g_tilde_inv]; simp
        let g_iso : x ≅ x := hFF.preimageIso ⟨g_tilde, g_tilde_inv, hg_id1, hg_id2⟩
        let X_in : F.inertiaPseudofunctor.obj (.mk (op S)) := { obj := x, aut := Aut.of g_iso }
        refine ⟨X_in, ⟨DescentData.isoMk
          (D₁ := (F.inertiaPseudofunctor.toDescentData f).obj X_in) (D₂ := D)
          (fun i ↦ InertiaCat.isoMk
            (X := ((F.inertiaPseudofunctor.toDescentData f).obj X_in).obj i)
            (Y := D.obj i) (α_iso i) ?_) ?_⟩⟩
        · have hi : ((F.toDescentData f).map g_iso.hom).hom i =
              (α_iso i).hom ≫ (D.obj i).aut.asIso.hom ≫ (α_iso i).inv :=
            congrArg (fun β ↦ DescentData.Hom.hom β i) (hFF.map_preimage g_tilde)
          change ((F.toDescentData f).map g_iso.hom).hom i ≫ (α_iso i).hom =
            (α_iso i).hom ≫ (D.obj i).aut.asIso.hom
          rw [hi, Category.assoc, Category.assoc, (α_iso i).inv_hom_id, Category.comp_id]
        · intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
          apply InertiaCat.hom_ext
          have H := α.hom.comm q f₁ f₂ hf₁ hf₂
          change (F.map f₁.op.toLoc).toFunctor.map (α_iso i₁).hom ≫ (D.hom q f₁ f₂ hf₁ hf₂).hom =
            (((F.inertiaPseudofunctor.mapComp' _ _ _ _).inv.toNatTrans.app X_in).hom ≫
              ((F.inertiaPseudofunctor.mapComp' _ _ _ _).hom.toNatTrans.app X_in).hom) ≫
              (F.map f₂.op.toLoc).toFunctor.map (α_iso i₂).hom
          rwa [inertiaPseudofunctor_mapComp'_inv_app_hom,
            inertiaPseudofunctor_mapComp'_hom_app_hom] }
  exact { }

/-- **Stack permanence for inertia**: if $\mathcal{F}$ is a stack for $J$, then its inertia
pseudofunctor $\mathcal{I}_{\mathcal{F}}$ is a stack for $J$. -/
instance instIsStackInertiaPseudofunctor {J : GrothendieckTopology C} [F.IsStack J] :
    F.inertiaPseudofunctor.IsStack J :=
  IsStack.of_isStackFor fun _ R hR ↦ F.isStackFor_inertiaPseudofunctor (F.isStackFor' R hR)

end DescentPermanence

/-! ### 6. Fiberwise Rigidity Criterion for Pseudofunctors in Groupoids -/

section FiberRigidity

variable {C : Type u} [Category.{v} C]
/-- **Fiberwise rigidity criterion**: for a contravariant category-valued pseudofunctor
$\mathcal{F}$ on $\mathcal{C}$ and $S \in \mathcal{C}$ whose fiber $\mathcal{F}(S)$ is a groupoid,
the five conditions of `InertiaCat.rigidity_tfae` on $\mathcal{F}(S)$ are equivalent. -/
theorem fiber_rigidity_tfae (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (S : C)
    [IsGroupoid (F.obj (.mk (op S)))] :
    List.TFAE
      [ ∀ (x : F.obj (.mk (op S))) (g : Aut x), g = 1,
        ∀ x : F.obj (.mk (op S)), Subsingleton (Aut x),
        Quiver.IsThin (F.obj (.mk (op S))),
        (InertiaCat.forget (F.obj (.mk (op S)))).IsEquivalence,
        (InertiaCat.idSection (F.obj (.mk (op S)))).IsEquivalence ] :=
  InertiaCat.rigidity_tfae

/-- When `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max w' v'}`, the component functor of the strong
transformation `F.inertiaForget` over $S$ is an equivalence if and only if the groupoid fiber
$\mathcal{F}(S)$ is thin. -/
theorem isEquivalence_inertiaForget_app_iff_isThin
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max w' v'}) (S : C) [IsGroupoid (F.obj (.mk (op S)))] :
    (F.inertiaForget.app (.mk (op S))).toFunctor.IsEquivalence ↔
      Quiver.IsThin (F.obj (.mk (op S))) := by
  change (InertiaCat.forget (F.obj (.mk (op S)))).IsEquivalence ↔ _
  rw [InertiaCat.isEquivalence_forget_iff_forall_subsingleton_aut,
    InertiaCat.forall_subsingleton_aut_iff_isThin]

end FiberRigidity

end Pseudofunctor

/-! ### 7. Constant Classifying Groupoid Pseudofunctors and Non-Rigidity Witnesses -/
/-- Canonical multiplicative isomorphism between a group $G$ and the automorphism group of the
unique object `SingleObj.star G` of the one-object groupoid $\mathsf{B}G$. -/
@[simps]
def singleObjAutMulEquiv (G : Type u') [Group G] : G ≃* Aut (SingleObj.star G) where
  toFun g := .of
    { hom := g
      inv := g⁻¹
      hom_inv_id := inv_mul_cancel g
      inv_hom_id := mul_inv_cancel g }
  invFun e := e.asIso.hom
  left_inv _ := rfl
  right_inv e := by ext; exact rfl
  map_mul' _ _ := by ext; exact rfl

/-- Explicit forward-hom formula for `CategoryTheory.singleObjAutMulEquiv`. -/
lemma singleObjAutMulEquiv_def (G : Type u') [Group G] (g : G) :
    (singleObjAutMulEquiv G g).asIso.hom = g := rfl

/-- For any nontrivial group $G$, the unique object of `SingleObj G` has a nontrivial automorphism
group. -/
theorem nontrivial_aut_singleObj (G : Type u') [Group G] [Nontrivial G] :
    Nontrivial (Aut (SingleObj.star G)) :=
  (singleObjAutMulEquiv G).symm.toEquiv.nontrivial

/-- For any nontrivial group $G$, the one-object groupoid `SingleObj G` is not thin. -/
theorem not_isThin_singleObj (G : Type u') [Group G] [Nontrivial G] :
    ¬ Quiver.IsThin (SingleObj G) := by
  rw [← InertiaCat.forall_subsingleton_aut_iff_isThin]
  intro hSub
  have := hSub (SingleObj.star G)
  have := nontrivial_aut_singleObj G
  exact false_of_nontrivial_of_subsingleton (Aut (SingleObj.star G))

/-- For any nontrivial group $G$, the inertia forgetful functor on `SingleObj G` is not an
equivalence of categories. -/
theorem not_isEquivalence_forget_singleObj (G : Type u') [Group G] [Nontrivial G] :
    ¬ (InertiaCat.forget (SingleObj G)).IsEquivalence := by
  rw [InertiaCat.isEquivalence_forget_iff_forall_subsingleton_aut,
    InertiaCat.forall_subsingleton_aut_iff_isThin]
  exact not_isThin_singleObj G

namespace Pseudofunctor

section ConstSingleObj

open scoped PaperLib.CategoryTheory.Pseudofunctor

variable (C : Type u) [Category.{v} C] (G : Type u') [Group G]
/-- The constant contravariant pseudofunctor on $\mathcal{C}$ sending every object $S \in
\mathcal{C}$ to the one-object groupoid $\mathsf{B}G = \mathrm{SingleObj}(G)$ and every morphism to
the identity functor. -/
def constSingleObjPseudofunctor : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u', 0} :=
  ((Functor.const Cᵒᵖ).obj (Cat.of (SingleObj G))).toPseudofunctor'

/-- Every fiber of `constSingleObjPseudofunctor C G` is `Cat.of (SingleObj G)`. -/
@[simp, grind =]
lemma constSingleObjPseudofunctor_obj (X : LocallyDiscrete Cᵒᵖ) :
    (constSingleObjPseudofunctor C G).obj X = Cat.of (SingleObj G) := rfl

/-- Every 1-morphism under `constSingleObjPseudofunctor C G` maps to the identity on
`Cat.of (SingleObj G)`. -/
@[simp, grind =]
lemma constSingleObjPseudofunctor_map {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    (constSingleObjPseudofunctor C G).map f = 𝟙 (Cat.of (SingleObj G)) := rfl

/-- Unfolding formula for `Pseudofunctor.constSingleObjPseudofunctor`. -/
lemma constSingleObjPseudofunctor_def :
    constSingleObjPseudofunctor C G =
      ((Functor.const Cᵒᵖ).obj (Cat.of (SingleObj G))).toPseudofunctor' := rfl

/-- Every fiber of `constSingleObjPseudofunctor C G` is a groupoid. -/
scoped instance instIsGroupoidConstSingleObjPseudofunctorObj (X : LocallyDiscrete Cᵒᵖ) :
    IsGroupoid ((constSingleObjPseudofunctor C G).obj X) := by
  change IsGroupoid (SingleObj G)
  infer_instance

/-- Over the trivial Grothendieck topology $\bot$, `constSingleObjPseudofunctor C G` is a stack in
groupoids, and consequently its inertia pseudofunctor is also a stack in groupoids. -/
theorem isStack_bot_inertia_constSingleObj :
    (constSingleObjPseudofunctor C G).IsStack (⊥ : GrothendieckTopology C) ∧
      (constSingleObjPseudofunctor C G).inertiaPseudofunctor.IsStack
        (⊥ : GrothendieckTopology C) := by
  have hBase : (constSingleObjPseudofunctor C G).IsStack (⊥ : GrothendieckTopology C) :=
    inferInstance
  exact ⟨hBase, inferInstance⟩

/-- For any nontrivial group $G$ and any object $S \in \mathcal{C}$, the fiber of
`constSingleObjPseudofunctor C G` over $S$ has nontrivial inertia (`Nontrivial` inertia objects)
and fails all equivalent rigidity conditions. -/
theorem not_isEquivalence_inertiaForget_constSingleObj [Nontrivial G] (S : C) :
    Nontrivial ((constSingleObjPseudofunctor C G).inertiaPseudofunctor.obj (.mk (op S))) ∧
      ¬ Quiver.IsThin ((constSingleObjPseudofunctor C G).obj (.mk (op S))) ∧
      ¬ (InertiaCat.forget ((constSingleObjPseudofunctor C G).obj (.mk (op S)))).IsEquivalence := by
  obtain ⟨g₁, g₂, hne⟩ := nontrivial_aut_singleObj G
  have hNontriv : Nontrivial (InertiaCat (SingleObj G)) :=
    ⟨{ obj := SingleObj.star G, aut := g₁ },
      { obj := SingleObj.star G, aut := g₂ },
      fun h ↦ by cases h; exact hne rfl⟩
  exact ⟨hNontriv, not_isThin_singleObj G, not_isEquivalence_forget_singleObj G⟩

/-- Concrete specialization of the non-rigidity witness to the cyclic group of order $2$,
`Multiplicative (ZMod 2)`, over any base category $\mathcal{C}$. -/
theorem not_isEquivalence_inertiaForget_constSingleObj_zmod2 (S : C) :
    Nontrivial ((constSingleObjPseudofunctor C (Multiplicative (ZMod 2))).inertiaPseudofunctor.obj
        (.mk (op S))) ∧
      (constSingleObjPseudofunctor C (Multiplicative (ZMod 2))).inertiaPseudofunctor.IsStack ⊥ ∧
      ¬ (InertiaCat.forget ((constSingleObjPseudofunctor C (Multiplicative (ZMod 2))).obj
          (.mk (op S)))).IsEquivalence :=
  ⟨(not_isEquivalence_inertiaForget_constSingleObj C (Multiplicative (ZMod 2)) S).1,
    (isStack_bot_inertia_constSingleObj C (Multiplicative (ZMod 2))).2,
    (not_isEquivalence_inertiaForget_constSingleObj C (Multiplicative (ZMod 2)) S).2.2⟩

end ConstSingleObj

end Pseudofunctor

end CategoryTheory
