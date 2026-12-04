module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Coherent Involutive Endofunctors and Categories of Real Objects

Given a category `C`, a *coherent involutive endofunctor* `S = (F, η)` consists of an endofunctor
`F : C ⥤ C` and a natural isomorphism `η : F ⋙ F ≅ 𝟭 C` satisfying the coherence identity
`F.map (η.hom.app X) = η.hom.app (F.obj X)` for every object `X : C`. Relative to `S`, a morphism
`φ : X ⟶ F.obj X` is a *real structure* (`CoherentInvolution.IsRealStructure`) when
`φ ≫ F.map φ ≫ η.hom.app X = 𝟙 X`. Every such morphism is automatically an isomorphism in `C`
with inverse `F.map φ ≫ η.hom.app X`, and pairs `(X, σ_X)` with `σ_X : X ≅ F.obj X` satisfying the
real-structure law assemble into the category `S.RealObject` equipped with a faithful,
isomorphism-reflecting forgetful functor `S.forget : S.RealObject ⥤ C`.

Coherence of `(F, η)` implies `F.map (η.inv.app X) = η.inv.app (F.obj X)` and upgrades
`(F, F, η.symm, η)` into an adjoint self-equivalence `C ≌ C`. Between categories equipped with
coherent involutive endofunctors `S₁` and `S₂`, a *real functor* `Φ : RealFunctor S₁ S₂` pairs
`Φ.functor : C₁ ⥤ C₂` with a natural isomorphism
`γ : Φ.functor ⋙ S₂.functor ≅ S₁.functor ⋙ Φ.functor`
satisfying `Φ.functor.map (S₁.iso.hom.app X) = γ.inv.app (S₁.functor.obj X) ≫
S₂.functor.map (γ.inv.app X) ≫ S₂.iso.hom.app (Φ.functor.obj X)`. It induces a functor
`Φ.mapRealObject : S₁.RealObject ⥤ S₂.RealObject`, composes up to canonical natural isomorphism,
and upgrades any categorical equivalence `C₁ ≌ C₂` with underlying functor `Φ.functor` to an
equivalence `S₁.RealObject ≌ S₂.RealObject`.

## Main declarations

- `CategoryTheory.CoherentInvolution`, `CategoryTheory.CoherentInvolution.id`: coherent involutive
  endofunctors `S = (F, η)` on `C` and the canonical identity coherent involution.
- `CategoryTheory.CoherentInvolution.IsRealStructure`,
  `CategoryTheory.CoherentInvolution.RealObject`,
  `CategoryTheory.CoherentInvolution.RealObject.Hom`,
  `CategoryTheory.CoherentInvolution.forget`: real structure morphisms, the category `S.RealObject`
  of real objects, and its faithful forgetful functor to `C`.
- `CategoryTheory.CoherentInvolution.map_iso_inv_app`,
  `CategoryTheory.CoherentInvolution.equivalence`,
  `CategoryTheory.CoherentInvolution.adjunction`: inverse coherence, adjoint self-equivalence
  `(F, F, η.symm, η) : C ≌ C`, and self-adjunction `F ⊣ F`.
- `CategoryTheory.CoherentInvolution.RealObject.isoMk`,
  `CategoryTheory.CoherentInvolution.IsRealStructure.toIso`,
  `CategoryTheory.CoherentInvolution.IsRealStructure.isIso`,
  `CategoryTheory.CoherentInvolution.IsRealStructure.inv_eq`,
  `CategoryTheory.CoherentInvolution.RealObject.ofIsRealStructure`: reflection of isomorphisms by
  `S.forget` and automatic invertibility of real structure morphisms.
- `CategoryTheory.RealFunctor`, `CategoryTheory.RealFunctor.mapRealObject`,
  `CategoryTheory.RealFunctor.id`, `CategoryTheory.RealFunctor.comp`,
  `CategoryTheory.RealFunctor.mapRealObjectIdIso`,
  `CategoryTheory.RealFunctor.mapRealObjectCompIso`,
  `CategoryTheory.RealFunctor.realObjectEquivalence`,
  `CategoryTheory.RealFunctor.equivalenceOfEquivalence`: real functors, their induced functors on
  real objects, identity and composition isomorphisms, and equivalence upgrades.
- `CategoryTheory.CoherentInvolution.exists_isRealStructure_ne_id_fin_two`,
  `CategoryTheory.CoherentInvolution.exists_not_isRealStructure_fin_two`,
  `CategoryTheory.CoherentInvolution.exists_isIso_not_isRealStructure_fin_three`: concrete
  nontrivial positive and negative witnesses on `Fin 2` and `Fin 3`.
-/

@[expose] public section

namespace CategoryTheory

universe v u v₁ u₁ v₂ u₂ v₃ u₃

section CoherentInvolution

variable (C : Type u) [Category.{v} C]

/-- A *coherent involutive endofunctor* on a category `C` consists of an endofunctor `F : C ⥤ C`
and a natural isomorphism `η : F ⋙ F ≅ 𝟭 C` satisfying `F.map (η.hom.app X) = η.hom.app (F.obj X)`
for every object `X : C`. -/
structure CoherentInvolution where
  /-- The underlying endofunctor `F : C ⥤ C`. -/
  functor : C ⥤ C
  /-- The involutivity natural isomorphism `η : F ⋙ F ≅ 𝟭 C`. -/
  iso : functor ⋙ functor ≅ 𝟭 C
  /-- Coherence of `iso` with `functor` at every object `X : C`. -/
  map_iso_hom_app (X : C) : functor.map (iso.hom.app X) = iso.hom.app (functor.obj X)

end CoherentInvolution

namespace CoherentInvolution

section Basic

variable {C : Type u} [Category.{v} C]

attribute [reassoc] CoherentInvolution.map_iso_hom_app

/-- The canonical identity coherent involutive endofunctor `(𝟭 C, λ_{𝟭 C})` on `C`. -/
def id (C : Type u) [Category.{v} C] : CoherentInvolution C where
  functor := 𝟭 C
  iso := Functor.leftUnitor (𝟭 C)
  map_iso_hom_app _ := rfl

/-- Definitional unfolding of `CoherentInvolution.id`. -/
lemma id_def (C : Type u) [Category.{v} C] :
    CoherentInvolution.id C =
      { functor := 𝟭 C, iso := Functor.leftUnitor (𝟭 C), map_iso_hom_app := fun _ ↦ rfl } :=
  rfl

/-- The underlying functor of `CoherentInvolution.id C` is `𝟭 C`. -/
@[simp, grind =]
lemma id_functor (C : Type u) [Category.{v} C] : (CoherentInvolution.id C).functor = 𝟭 C :=
  rfl

/-- The forward involutivity component of `CoherentInvolution.id C` at `X` is `𝟙 X`. -/
@[simp, grind =]
lemma id_iso_hom_app (X : C) : (CoherentInvolution.id C).iso.hom.app X = 𝟙 X :=
  rfl

/-- The inverse involutivity component of `CoherentInvolution.id C` at `X` is `𝟙 X`. -/
@[simp, grind =]
lemma id_iso_inv_app (X : C) : (CoherentInvolution.id C).iso.inv.app X = 𝟙 X :=
  rfl

/-- Given a coherent involutive endofunctor `S = (F, η)` on `C`, a morphism `φ : X ⟶ F.obj X` is a
*real structure* on `X` relative to `S` if `φ ≫ F.map φ ≫ η.hom.app X = 𝟙 X`. -/
def IsRealStructure (S : CoherentInvolution C) {X : C} (φ : X ⟶ S.functor.obj X) : Prop :=
  φ ≫ S.functor.map φ ≫ S.iso.hom.app X = 𝟙 X

/-- Definitional unfolding of `CoherentInvolution.IsRealStructure`. -/
lemma isRealStructure_def (S : CoherentInvolution C) {X : C} (φ : X ⟶ S.functor.obj X) :
    S.IsRealStructure φ = (φ ≫ S.functor.map φ ≫ S.iso.hom.app X = 𝟙 X) :=
  rfl

/-- Characterization of `CoherentInvolution.IsRealStructure` by the involutive equation
`φ ≫ S.functor.map φ ≫ S.iso.hom.app X = 𝟙 X`. -/
@[simp, grind =]
theorem isRealStructure_iff {S : CoherentInvolution C} {X : C} {φ : X ⟶ S.functor.obj X} :
    S.IsRealStructure φ ↔ φ ≫ S.functor.map φ ≫ S.iso.hom.app X = 𝟙 X :=
  Iff.rfl

/-- Relative to the identity coherent involution on `C`, a morphism `φ : X ⟶ X` is a real structure
if and only if `φ ≫ φ = 𝟙 X`. -/
theorem isRealStructure_id_iff {X : C} {φ : X ⟶ X} :
    (CoherentInvolution.id C).IsRealStructure φ ↔ φ ≫ φ = 𝟙 X := by
  simp [IsRealStructure]

/-- A *real object* relative to a coherent involutive endofunctor `S = (F, η)` on `C` consists of
an object `X : C` together with an isomorphism `σ_X : X ≅ F.obj X` whose forward morphism is a real
structure relative to `S`. -/
structure RealObject (S : CoherentInvolution C) where
  /-- The underlying object in `C`. -/
  obj : C
  /-- The real-structure isomorphism `obj ≅ S.functor.obj obj`. -/
  iso : obj ≅ S.functor.obj obj
  /-- The real-structure identity `iso.hom ≫ S.functor.map iso.hom ≫ S.iso.hom.app obj = 𝟙 obj`. -/
  isRealStructure : S.IsRealStructure iso.hom

namespace RealObject

variable {S : CoherentInvolution C}

/-- Reassociated form of the real-structure law on a real object `A : S.RealObject`. -/
@[reassoc (attr := simp)]
theorem hom_map_hom_iso_hom_app (A : S.RealObject) :
    A.iso.hom ≫ S.functor.map A.iso.hom ≫ S.iso.hom.app A.obj = 𝟙 A.obj :=
  A.isRealStructure

/-- A *morphism of real objects* `f : A ⟶ B` relative to `S` is a morphism `f : A.obj ⟶ B.obj` in
`C` satisfying `f ≫ B.iso.hom = A.iso.hom ≫ S.functor.map f`. -/
@[ext]
structure Hom (A B : S.RealObject) where
  /-- The underlying morphism in `C`. -/
  hom : A.obj ⟶ B.obj
  /-- Equivariance with respect to the real structures on `A` and `B`. -/
  comm : hom ≫ B.iso.hom = A.iso.hom ≫ S.functor.map hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

/-- Real objects and real morphisms relative to `S` form a category. -/
instance instCategory : Category S.RealObject where
  Hom := Hom
  id A :=
    { hom := 𝟙 A.obj
      comm := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm := by rw [Category.assoc, g.comm, f.comm_assoc, ← S.functor.map_comp] }

/-- Two morphisms of real objects are equal if their underlying morphisms in `C` coincide. -/
@[ext]
theorem hom_ext {A B : S.RealObject} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The underlying morphism of the identity morphism on a real object `A` is `𝟙 A.obj`. -/
@[simp, grind =]
theorem id_hom (A : S.RealObject) : (𝟙 A : A ⟶ A).hom = 𝟙 A.obj :=
  rfl

/-- Composition of morphisms of real objects composes their underlying morphisms in `C`. -/
@[simp, grind =, reassoc]
theorem comp_hom {A B D : S.RealObject} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- The underlying morphism of `Hom.mk f hf` is `f`. -/
@[simp]
theorem mk_hom {A B : S.RealObject} (f : A.obj ⟶ B.obj)
    (hf : f ≫ B.iso.hom = A.iso.hom ≫ S.functor.map f) :
    (Hom.mk f hf : A ⟶ B).hom = f :=
  rfl

end RealObject

/-- The forgetful functor `S.RealObject ⥤ C` sending a real object `(X, σ_X)` to `X`. -/
@[simps]
def forget (S : CoherentInvolution C) : S.RealObject ⥤ C where
  obj A := A.obj
  map f := f.hom

/-- Definitional unfolding of `CoherentInvolution.forget`. -/
lemma forget_def (S : CoherentInvolution C) :
    S.forget = { obj := fun A ↦ A.obj, map := fun f ↦ f.hom } :=
  rfl

/-- The forgetful functor `S.forget : S.RealObject ⥤ C` is faithful. -/
instance instFaithfulForget (S : CoherentInvolution C) : S.forget.Faithful where
  map_injective h := RealObject.hom_ext h

/-! ### Self-equivalence, reflection of isomorphisms, and automatic invertibility -/

/-- Coherence of `S` transfers to the inverse natural transformation `S.iso.inv`:
`S.functor.map (S.iso.inv.app X) = S.iso.inv.app (S.functor.obj X)` for every `X : C`. -/
@[reassoc]
theorem map_iso_inv_app (S : CoherentInvolution C) (X : C) :
    S.functor.map (S.iso.inv.app X) = S.iso.inv.app (S.functor.obj X) := by
  rw [← cancel_mono (S.iso.hom.app (S.functor.obj X)), Iso.inv_hom_id_app,
    ← S.map_iso_hom_app, ← S.functor.map_comp, Iso.inv_hom_id_app, S.functor.map_id]
  rfl

/-- Every coherent involutive endofunctor `S = (F, η)` defines a canonical adjoint
self-equivalence `(F, F, η.symm, η) : C ≌ C` whose functor and quasi-inverse are both `F`. -/
@[simps functor inverse]
def equivalence (S : CoherentInvolution C) : C ≌ C where
  functor := S.functor
  inverse := S.functor
  unitIso := S.iso.symm
  counitIso := S.iso
  functor_unitIso_comp X := by
    dsimp
    rw [S.map_iso_inv_app X, Iso.inv_hom_id_app]
    rfl

/-- The unit forward component of `S.equivalence` at `X` is `S.iso.inv.app X`. -/
@[simp, grind =]
theorem equivalence_unitIso_hom_app (S : CoherentInvolution C) (X : C) :
    S.equivalence.unitIso.hom.app X = S.iso.inv.app X :=
  rfl

/-- The unit inverse component of `S.equivalence` at `X` is `S.iso.hom.app X`. -/
@[simp, grind =]
theorem equivalence_unitIso_inv_app (S : CoherentInvolution C) (X : C) :
    S.equivalence.unitIso.inv.app X = S.iso.hom.app X :=
  rfl

/-- The counit forward component of `S.equivalence` at `X` is `S.iso.hom.app X`. -/
@[simp, grind =]
theorem equivalence_counitIso_hom_app (S : CoherentInvolution C) (X : C) :
    S.equivalence.counitIso.hom.app X = S.iso.hom.app X :=
  rfl

/-- The counit inverse component of `S.equivalence` at `X` is `S.iso.inv.app X`. -/
@[simp, grind =]
theorem equivalence_counitIso_inv_app (S : CoherentInvolution C) (X : C) :
    S.equivalence.counitIso.inv.app X = S.iso.inv.app X :=
  rfl

/-- The underlying endofunctor of a coherent involution is an equivalence of categories. -/
instance instIsEquivalenceFunctor (S : CoherentInvolution C) : S.functor.IsEquivalence :=
  S.equivalence.isEquivalence_functor

/-- The canonical self-adjunction `S.functor ⊣ S.functor` with unit `S.iso.inv` and counit
`S.iso.hom` induced by a coherent involutive endofunctor `S`. -/
def adjunction (S : CoherentInvolution C) : S.functor ⊣ S.functor :=
  S.equivalence.toAdjunction

/-- Definitional unfolding of `CoherentInvolution.adjunction`. -/
lemma adjunction_def (S : CoherentInvolution C) :
    S.adjunction = S.equivalence.toAdjunction :=
  rfl

/-- The unit component of `S.adjunction` at `X` is `S.iso.inv.app X`. -/
@[simp, grind =]
theorem adjunction_unit_app (S : CoherentInvolution C) (X : C) :
    S.adjunction.unit.app X = S.iso.inv.app X :=
  rfl

/-- The counit component of `S.adjunction` at `X` is `S.iso.hom.app X`. -/
@[simp, grind =]
theorem adjunction_counit_app (S : CoherentInvolution C) (X : C) :
    S.adjunction.counit.app X = S.iso.hom.app X :=
  rfl

/-- Construct an isomorphism `A ≅ B` in `S.RealObject` from an underlying isomorphism
`e : A.obj ≅ B.obj` in `C` whose forward morphism intertwines the real structures. -/
def RealObject.isoMk {S : CoherentInvolution C} {A B : S.RealObject} (e : A.obj ≅ B.obj)
    (he : e.hom ≫ B.iso.hom = A.iso.hom ≫ S.functor.map e.hom := by cat_disch) : A ≅ B where
  hom := ⟨e.hom, he⟩
  inv :=
    { hom := e.inv
      comm := by
        rw [← cancel_epi e.hom, ← Category.assoc, e.hom_inv_id, Category.id_comp, ← Category.assoc,
          he, Category.assoc, ← S.functor.map_comp, e.hom_inv_id, S.functor.map_id,
          Category.comp_id] }
  hom_inv_id := RealObject.hom_ext e.hom_inv_id
  inv_hom_id := RealObject.hom_ext e.inv_hom_id

/-- The underlying forward morphism of `RealObject.isoMk e he` is `e.hom`. -/
@[simp, grind =]
theorem RealObject.isoMk_hom_hom {S : CoherentInvolution C} {A B : S.RealObject} (e : A.obj ≅ B.obj)
    (he : e.hom ≫ B.iso.hom = A.iso.hom ≫ S.functor.map e.hom) :
    (RealObject.isoMk e he).hom.hom = e.hom :=
  rfl

/-- The underlying inverse morphism of `RealObject.isoMk e he` is `e.inv`. -/
@[simp, grind =]
theorem RealObject.isoMk_inv_hom {S : CoherentInvolution C} {A B : S.RealObject} (e : A.obj ≅ B.obj)
    (he : e.hom ≫ B.iso.hom = A.iso.hom ≫ S.functor.map e.hom) :
    (RealObject.isoMk e he).inv.hom = e.inv :=
  rfl

/-- Definitional unfolding of `RealObject.isoMk` on forward and inverse underlying morphisms. -/
lemma RealObject.isoMk_def {S : CoherentInvolution C} {A B : S.RealObject} (e : A.obj ≅ B.obj)
    (he : e.hom ≫ B.iso.hom = A.iso.hom ≫ S.functor.map e.hom) :
    (RealObject.isoMk e he).hom.hom = e.hom ∧ (RealObject.isoMk e he).inv.hom = e.inv :=
  ⟨rfl, rfl⟩

/-- The forgetful functor `S.forget : S.RealObject ⥤ C` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget (S : CoherentInvolution C) :
    S.forget.ReflectsIsomorphisms where
  reflects {A B} f hf := by
    have : IsIso f.hom := hf
    change IsIso (RealObject.isoMk (asIso f.hom) f.comm).hom
    infer_instance

/-- Right-inverse identity `(F(φ) ≫ η_X) ≫ φ = 𝟙 (F(X))` for any real structure morphism
`φ : X ⟶ F.obj X` relative to a coherent involutive endofunctor `S = (F, η)`. -/
@[reassoc]
theorem IsRealStructure.map_comp_iso_hom_comp {S : CoherentInvolution C} {X : C}
    {φ : X ⟶ S.functor.obj X} (hφ : S.IsRealStructure φ) :
    (S.functor.map φ ≫ S.iso.hom.app X) ≫ φ = 𝟙 (S.functor.obj X) := by
  have hnat := S.iso.hom.naturality φ
  dsimp at hnat
  rw [Category.assoc, ← hnat, ← S.map_iso_hom_app, ← S.functor.map_comp, ← S.functor.map_comp,
    hφ, S.functor.map_id]

/-- **Automatic invertibility of real structure morphisms.** Every morphism
`φ : X ⟶ S.functor.obj X`
satisfying `S.IsRealStructure φ` upgrades to an explicit isomorphism `X ≅ S.functor.obj X` with
inverse `S.functor.map φ ≫ S.iso.hom.app X`. -/
@[simps]
def IsRealStructure.toIso {S : CoherentInvolution C} {X : C} {φ : X ⟶ S.functor.obj X}
    (hφ : S.IsRealStructure φ) : X ≅ S.functor.obj X where
  hom := φ
  inv := S.functor.map φ ≫ S.iso.hom.app X
  hom_inv_id := hφ
  inv_hom_id := hφ.map_comp_iso_hom_comp

/-- Definitional unfolding of `IsRealStructure.toIso`. -/
lemma IsRealStructure.toIso_def {S : CoherentInvolution C} {X : C} {φ : X ⟶ S.functor.obj X}
    (hφ : S.IsRealStructure φ) :
    hφ.toIso =
      { hom := φ
        inv := S.functor.map φ ≫ S.iso.hom.app X
        hom_inv_id := hφ
        inv_hom_id := hφ.map_comp_iso_hom_comp } :=
  rfl

/-- Every morphism `φ : X ⟶ S.functor.obj X` satisfying `S.IsRealStructure φ` is an isomorphism in
`C`. -/
theorem IsRealStructure.isIso {S : CoherentInvolution C} {X : C} {φ : X ⟶ S.functor.obj X}
    (hφ : S.IsRealStructure φ) : IsIso φ :=
  hφ.toIso.isIso_hom

/-- The categorical inverse of any real structure morphism `φ : X ⟶ S.functor.obj X` equals
`S.functor.map φ ≫ S.iso.hom.app X`. -/
theorem IsRealStructure.inv_eq {S : CoherentInvolution C} {X : C} {φ : X ⟶ S.functor.obj X}
    (hφ : S.IsRealStructure φ) [IsIso φ] :
    inv φ = S.functor.map φ ≫ S.iso.hom.app X :=
  IsIso.inv_eq_of_hom_inv_id hφ

/-- Package an object `X : C` and a real structure morphism `φ : X ⟶ S.functor.obj X` directly into
an object of `S.RealObject` using automatic invertibility. -/
@[simps]
def RealObject.ofIsRealStructure {S : CoherentInvolution C} {X : C} (φ : X ⟶ S.functor.obj X)
    (hφ : S.IsRealStructure φ) : S.RealObject where
  obj := X
  iso := hφ.toIso
  isRealStructure := hφ

/-- Definitional unfolding of `RealObject.ofIsRealStructure`. -/
lemma RealObject.ofIsRealStructure_def {S : CoherentInvolution C} {X : C} (φ : X ⟶ S.functor.obj X)
    (hφ : S.IsRealStructure φ) :
    RealObject.ofIsRealStructure φ hφ = { obj := X, iso := hφ.toIso, isRealStructure := hφ } :=
  rfl

end Basic

end CoherentInvolution

/-! ### Real functors, composition, and equivalence upgrades -/

section RealFunctor

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃]

/-- A *real functor* `(Φ, γ)` between categories equipped with coherent involutive endofunctors
`S₁ = (F₁, η₁)` and `S₂ = (F₂, η₂)` consists of a functor `Φ : C₁ ⥤ C₂` and a natural isomorphism
`γ : Φ ⋙ F₂ ≅ F₁ ⋙ Φ` (with components `γ_X : F₂(Φ(X)) ≅ Φ(F₁(X))`) satisfying the coherence law
`Φ(η₁_X) = γ_{F₁(X)}⁻¹ ≫ F₂(γ_X⁻¹) ≫ η₂_{Φ(X)}` for all `X : C₁`. -/
structure RealFunctor (S₁ : CoherentInvolution C₁) (S₂ : CoherentInvolution C₂) where
  /-- The underlying functor `C₁ ⥤ C₂`. -/
  functor : C₁ ⥤ C₂
  /-- The commutation natural isomorphism `functor ⋙ S₂.functor ≅ S₁.functor ⋙ functor`. -/
  commIso : functor ⋙ S₂.functor ≅ S₁.functor ⋙ functor
  /-- Coherence of `commIso` with the involutivity natural isomorphisms of `S₁` and `S₂`. -/
  map_iso_hom_app (X : C₁) :
    functor.map (S₁.iso.hom.app X) =
      commIso.inv.app (S₁.functor.obj X) ≫ S₂.functor.map (commIso.inv.app X) ≫
        S₂.iso.hom.app (functor.obj X)

namespace RealFunctor

attribute [reassoc] RealFunctor.map_iso_hom_app

section InducedFunctor

variable {S₁ : CoherentInvolution C₁} {S₂ : CoherentInvolution C₂}

/-- For any real object `A : S₁.RealObject`, `Φ.functor.map A.iso.hom ≫ Φ.commIso.inv.app A.obj`
is a real structure on `Φ.functor.obj A.obj` relative to `S₂`. -/
theorem isRealStructure_map_comp_commIso_inv (Φ : RealFunctor S₁ S₂) (A : S₁.RealObject) :
    S₂.IsRealStructure (Φ.functor.map A.iso.hom ≫ Φ.commIso.inv.app A.obj) := by
  rw [CoherentInvolution.isRealStructure_iff, S₂.functor.map_comp, Category.assoc, Category.assoc]
  have hnat := Φ.commIso.inv.naturality A.iso.hom
  dsimp at hnat
  rw [← Category.assoc (Φ.commIso.inv.app A.obj), ← hnat, Category.assoc, ← Φ.map_iso_hom_app,
    ← Φ.functor.map_comp, ← Φ.functor.map_comp, A.isRealStructure, Φ.functor.map_id]

/-- The functor `Φ.mapRealObject : S₁.RealObject ⥤ S₂.RealObject` induced by a real functor `Φ`,
sending `(X, σ_X)` to `(Φ(X), Φ(σ_X) ≫ γ_X⁻¹)`. -/
@[simps! obj_obj obj_iso_hom obj_iso_inv map_hom]
def mapRealObject (Φ : RealFunctor S₁ S₂) : S₁.RealObject ⥤ S₂.RealObject where
  obj A :=
    { obj := Φ.functor.obj A.obj
      iso := Φ.functor.mapIso A.iso ≪≫ (Φ.commIso.app A.obj).symm
      isRealStructure := Φ.isRealStructure_map_comp_commIso_inv A }
  map {A B} f :=
    { hom := Φ.functor.map f.hom
      comm := by
        dsimp
        have hnat := Φ.commIso.inv.naturality f.hom
        dsimp at hnat
        rw [← Category.assoc, ← Φ.functor.map_comp, f.comm, Φ.functor.map_comp, Category.assoc,
          hnat, Category.assoc] }

/-- Definitional unfolding of `RealFunctor.mapRealObject` on objects and morphisms. -/
lemma mapRealObject_def (Φ : RealFunctor S₁ S₂) (A : S₁.RealObject) :
    (Φ.mapRealObject.obj A).obj = Φ.functor.obj A.obj ∧
      (Φ.mapRealObject.obj A).iso = Φ.functor.mapIso A.iso ≪≫ (Φ.commIso.app A.obj).symm :=
  ⟨rfl, rfl⟩

/-- The induced functor on real objects strictly commutes with the forgetful functors. -/
theorem mapRealObject_comp_forget (Φ : RealFunctor S₁ S₂) :
    Φ.mapRealObject ⋙ S₂.forget = S₁.forget ⋙ Φ.functor :=
  rfl

end InducedFunctor

section Composition

variable {C : Type u} [Category.{v} C]

/-- The identity real functor `(𝟭 C, λ_F ≪≫ ρ_F⁻¹)` on `(C, S)`. -/
def id (S : CoherentInvolution C) : RealFunctor S S where
  functor := 𝟭 C
  commIso := Functor.leftUnitor S.functor ≪≫ (Functor.rightUnitor S.functor).symm
  map_iso_hom_app X := by simp

/-- The underlying functor of `RealFunctor.id S` is `𝟭 C`. -/
@[simp, grind =]
theorem id_functor (S : CoherentInvolution C) : (RealFunctor.id S).functor = 𝟭 C :=
  rfl

/-- The forward commutation component of `RealFunctor.id S` at `X` is `𝟙 (S.functor.obj X)`. -/
@[simp, grind =]
theorem id_commIso_hom_app (S : CoherentInvolution C) (X : C) :
    (RealFunctor.id S).commIso.hom.app X = 𝟙 (S.functor.obj X) := by
  simp [RealFunctor.id]

/-- The inverse commutation component of `RealFunctor.id S` at `X` is `𝟙 (S.functor.obj X)`. -/
@[simp, grind =]
theorem id_commIso_inv_app (S : CoherentInvolution C) (X : C) :
    (RealFunctor.id S).commIso.inv.app X = 𝟙 (S.functor.obj X) := by
  simp [RealFunctor.id]

/-- Canonical natural isomorphism `(RealFunctor.id S).mapRealObject ≅ 𝟭 S.RealObject`. -/
def mapRealObjectIdIso (S : CoherentInvolution C) :
    (RealFunctor.id S).mapRealObject ≅ 𝟭 S.RealObject :=
  NatIso.ofComponents
    (fun A ↦
      { hom :=
          { hom := 𝟙 A.obj
            comm := by dsimp [RealFunctor.id, mapRealObject]; simp }
        inv :=
          { hom := 𝟙 A.obj
            comm := by dsimp [RealFunctor.id, mapRealObject]; simp }
        hom_inv_id := CoherentInvolution.RealObject.hom_ext (Category.id_comp (𝟙 A.obj))
        inv_hom_id := CoherentInvolution.RealObject.hom_ext (Category.id_comp (𝟙 A.obj)) })
    (fun f ↦ CoherentInvolution.RealObject.hom_ext
      ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))

/-- The forward component of `mapRealObjectIdIso S` at `A` has underlying morphism `𝟙 A.obj`. -/
@[simp, grind =]
theorem mapRealObjectIdIso_hom_app_hom (S : CoherentInvolution C) (A : S.RealObject) :
    ((mapRealObjectIdIso S).hom.app A).hom = 𝟙 A.obj :=
  rfl

/-- The inverse component of `mapRealObjectIdIso S` at `A` has underlying morphism `𝟙 A.obj`. -/
@[simp, grind =]
theorem mapRealObjectIdIso_inv_app_hom (S : CoherentInvolution C) (A : S.RealObject) :
    ((mapRealObjectIdIso S).inv.app A).hom = 𝟙 A.obj :=
  rfl

/-- Composition `Φ.comp Ψ : RealFunctor S₁ S₃` of real functors `Φ : RealFunctor S₁ S₂` and
`Ψ : RealFunctor S₂ S₃`. -/
def comp {S₁ : CoherentInvolution C₁} {S₂ : CoherentInvolution C₂} {S₃ : CoherentInvolution C₃}
    (Φ : RealFunctor S₁ S₂) (Ψ : RealFunctor S₂ S₃) : RealFunctor S₁ S₃ where
  functor := Φ.functor ⋙ Ψ.functor
  commIso :=
    Functor.associator Φ.functor Ψ.functor S₃.functor ≪≫
      Functor.isoWhiskerLeft Φ.functor Ψ.commIso ≪≫
      (Functor.associator Φ.functor S₂.functor Ψ.functor).symm ≪≫
      Functor.isoWhiskerRight Φ.commIso Ψ.functor ≪≫
      Functor.associator S₁.functor Φ.functor Ψ.functor
  map_iso_hom_app X := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_inv, Iso.symm_inv,
      Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Category.id_comp, Category.comp_id, S₃.functor.map_comp,
      Category.assoc]
    have hnat := Ψ.commIso.inv.naturality (Φ.commIso.inv.app X)
    dsimp at hnat
    rw [Φ.map_iso_hom_app X, Ψ.functor.map_comp, Ψ.functor.map_comp,
      Ψ.map_iso_hom_app (Φ.functor.obj X)]
    rw [reassoc_of% hnat]

/-- The underlying functor of `Φ.comp Ψ` is `Φ.functor ⋙ Ψ.functor`. -/
@[simp, grind =]
theorem comp_functor {S₁ : CoherentInvolution C₁} {S₂ : CoherentInvolution C₂}
    {S₃ : CoherentInvolution C₃} (Φ : RealFunctor S₁ S₂) (Ψ : RealFunctor S₂ S₃) :
    (Φ.comp Ψ).functor = Φ.functor ⋙ Ψ.functor :=
  rfl

/-- The forward commutation component of `Φ.comp Ψ` at `X`. -/
@[simp, grind =]
theorem comp_commIso_hom_app {S₁ : CoherentInvolution C₁} {S₂ : CoherentInvolution C₂}
    {S₃ : CoherentInvolution C₃} (Φ : RealFunctor S₁ S₂) (Ψ : RealFunctor S₂ S₃) (X : C₁) :
    (Φ.comp Ψ).commIso.hom.app X =
      Ψ.commIso.hom.app (Φ.functor.obj X) ≫ Ψ.functor.map (Φ.commIso.hom.app X) := by
  simp [RealFunctor.comp]

/-- The inverse commutation component of `Φ.comp Ψ` at `X`. -/
@[simp, grind =]
theorem comp_commIso_inv_app {S₁ : CoherentInvolution C₁} {S₂ : CoherentInvolution C₂}
    {S₃ : CoherentInvolution C₃} (Φ : RealFunctor S₁ S₂) (Ψ : RealFunctor S₂ S₃) (X : C₁) :
    (Φ.comp Ψ).commIso.inv.app X =
      Ψ.functor.map (Φ.commIso.inv.app X) ≫ Ψ.commIso.inv.app (Φ.functor.obj X) := by
  simp [RealFunctor.comp]

/-- Canonical natural isomorphism `(Φ.comp Ψ).mapRealObject ≅ Φ.mapRealObject ⋙ Ψ.mapRealObject`
exhibiting functoriality of `mapRealObject` up to canonical natural isomorphism. -/
def mapRealObjectCompIso {S₁ : CoherentInvolution C₁} {S₂ : CoherentInvolution C₂}
    {S₃ : CoherentInvolution C₃} (Φ : RealFunctor S₁ S₂) (Ψ : RealFunctor S₂ S₃) :
    (Φ.comp Ψ).mapRealObject ≅ Φ.mapRealObject ⋙ Ψ.mapRealObject :=
  NatIso.ofComponents
    (fun A ↦
      { hom :=
          { hom := 𝟙 (Ψ.functor.obj (Φ.functor.obj A.obj))
            comm := by dsimp [RealFunctor.comp, mapRealObject]; simp }
        inv :=
          { hom := 𝟙 (Ψ.functor.obj (Φ.functor.obj A.obj))
            comm := by dsimp [RealFunctor.comp, mapRealObject]; simp }
        hom_inv_id := CoherentInvolution.RealObject.hom_ext (Category.id_comp (𝟙 _))
        inv_hom_id := CoherentInvolution.RealObject.hom_ext (Category.id_comp (𝟙 _)) })
    (fun f ↦ CoherentInvolution.RealObject.hom_ext
      ((Category.comp_id (Ψ.functor.map (Φ.functor.map f.hom))).trans
        (Category.id_comp (Ψ.functor.map (Φ.functor.map f.hom))).symm))

/-- The forward component of `mapRealObjectCompIso Φ Ψ` at `A` has identity underlying morphism. -/
@[simp, grind =]
theorem mapRealObjectCompIso_hom_app_hom {S₁ : CoherentInvolution C₁} {S₂ : CoherentInvolution C₂}
    {S₃ : CoherentInvolution C₃} (Φ : RealFunctor S₁ S₂) (Ψ : RealFunctor S₂ S₃)
    (A : S₁.RealObject) :
    ((mapRealObjectCompIso Φ Ψ).hom.app A).hom = 𝟙 (Ψ.functor.obj (Φ.functor.obj A.obj)) :=
  rfl

/-- The inverse component of `mapRealObjectCompIso Φ Ψ` at `A` has identity underlying morphism. -/
@[simp, grind =]
theorem mapRealObjectCompIso_inv_app_hom {S₁ : CoherentInvolution C₁} {S₂ : CoherentInvolution C₂}
    {S₃ : CoherentInvolution C₃} (Φ : RealFunctor S₁ S₂) (Ψ : RealFunctor S₂ S₃)
    (A : S₁.RealObject) :
    ((mapRealObjectCompIso Φ Ψ).inv.app A).hom = 𝟙 (Ψ.functor.obj (Φ.functor.obj A.obj)) :=
  rfl

end Composition

section EquivalenceUpgrade

variable {S₁ : CoherentInvolution C₁} {S₂ : CoherentInvolution C₂}

/-- If the underlying functor of a real functor `Φ` is faithful, so is `Φ.mapRealObject`. -/
instance instFaithfulMapRealObject (Φ : RealFunctor S₁ S₂) [Φ.functor.Faithful] :
    Φ.mapRealObject.Faithful where
  map_injective h := by
    ext
    exact Φ.functor.map_injective (congrArg CoherentInvolution.RealObject.Hom.hom h)

/-- If the underlying functor of a real functor `Φ` is full and faithful, then `Φ.mapRealObject` is
full. -/
instance instFullMapRealObject (Φ : RealFunctor S₁ S₂) [Φ.functor.Full] [Φ.functor.Faithful] :
    Φ.mapRealObject.Full where
  map_surjective {A B} g := by
    let g_hom : Φ.functor.obj A.obj ⟶ Φ.functor.obj B.obj := g.hom
    refine ⟨⟨Φ.functor.preimage g_hom, ?_⟩, CoherentInvolution.RealObject.hom_ext
      (Φ.functor.map_preimage g_hom)⟩
    apply Φ.functor.map_injective
    rw [← cancel_mono (Φ.commIso.inv.app B.obj)]
    have hnat := Φ.commIso.inv.naturality (Φ.functor.preimage g_hom)
    dsimp at hnat
    have hcomm := g.comm
    change g_hom ≫ (Φ.functor.map B.iso.hom ≫ Φ.commIso.inv.app B.obj) =
      (Φ.functor.map A.iso.hom ≫ Φ.commIso.inv.app A.obj) ≫ S₂.functor.map g_hom at hcomm
    rw [Φ.functor.map_comp, Φ.functor.map_preimage, Category.assoc, hcomm, Category.assoc,
      Φ.functor.map_comp, Category.assoc (Φ.functor.map A.iso.hom), hnat, Φ.functor.map_preimage]

/-- If the underlying functor of a real functor `Φ` is full, faithful, and essentially surjective,
then `Φ.mapRealObject` is essentially surjective. -/
instance instEssSurjMapRealObject (Φ : RealFunctor S₁ S₂) [Φ.functor.EssSurj] [Φ.functor.Full]
    [Φ.functor.Faithful] : Φ.mapRealObject.EssSurj where
  mem_essImage B := by
    let X : C₁ := Φ.functor.objPreimage B.obj
    let ε : Φ.functor.obj X ≅ B.obj := Φ.functor.objObjPreimageIso B.obj
    let ψ : Φ.functor.obj X ⟶ Φ.functor.obj (S₁.functor.obj X) :=
      ε.hom ≫ B.iso.hom ≫ S₂.functor.map ε.inv ≫ Φ.commIso.hom.app X
    let α : X ⟶ S₁.functor.obj X := Φ.functor.preimage ψ
    have hα_map : Φ.functor.map α = ψ := Φ.functor.map_preimage ψ
    have hτ : ψ ≫ Φ.commIso.inv.app X = ε.hom ≫ B.iso.hom ≫ S₂.functor.map ε.inv := by
      simp [ψ]
    have hα : S₁.IsRealStructure α := by
      rw [CoherentInvolution.isRealStructure_iff]
      apply Φ.functor.map_injective
      have hnat := Φ.commIso.inv.naturality α
      dsimp at hnat
      have hnat₂ := S₂.iso.hom.naturality ε.inv
      dsimp at hnat₂
      rw [Φ.functor.map_comp, Φ.functor.map_comp, Φ.map_iso_hom_app,
        ← Category.assoc (Φ.functor.map (S₁.functor.map α)), hnat, hα_map]
      simp only [ψ, Iso.hom_inv_id_app_assoc, S₂.functor.map_comp, Category.assoc]
      rw [← Category.assoc (S₂.functor.map ε.inv), ← S₂.functor.map_comp, ε.inv_hom_id,
        S₂.functor.map_id, Category.id_comp,
        ← Category.assoc (S₂.functor.map (Φ.commIso.hom.app X)), ← S₂.functor.map_comp,
        Iso.hom_inv_id_app, S₂.functor.map_id, Category.id_comp, hnat₂,
        B.hom_map_hom_iso_hom_app_assoc, ε.hom_inv_id, Φ.functor.map_id]
    let A : S₁.RealObject := CoherentInvolution.RealObject.ofIsRealStructure α hα
    refine ⟨A, ⟨CoherentInvolution.RealObject.isoMk ε ?_⟩⟩
    change ε.hom ≫ B.iso.hom = (Φ.functor.map α ≫ Φ.commIso.inv.app X) ≫ S₂.functor.map ε.hom
    rw [hα_map, hτ, Category.assoc, Category.assoc, ← S₂.functor.map_comp, ε.inv_hom_id,
      S₂.functor.map_id, Category.comp_id]

/-- Whenever `Φ.functor` is an equivalence of categories, the induced functor `Φ.mapRealObject` is
an equivalence `S₁.RealObject ⥤ S₂.RealObject`. -/
instance instIsEquivalenceMapRealObject (Φ : RealFunctor S₁ S₂) [Φ.functor.IsEquivalence] :
    Φ.mapRealObject.IsEquivalence :=
  { }

/-- **Equivalence upgrade for real functors.** When `Φ.functor` is an equivalence of categories,
`Φ` induces an equivalence `S₁.RealObject ≌ S₂.RealObject` whose forward functor is
`Φ.mapRealObject`. -/
noncomputable def realObjectEquivalence (Φ : RealFunctor S₁ S₂) [Φ.functor.IsEquivalence] :
    S₁.RealObject ≌ S₂.RealObject :=
  Φ.mapRealObject.asEquivalence

/-- The forward functor of `Φ.realObjectEquivalence` is `Φ.mapRealObject`. -/
@[simp]
theorem realObjectEquivalence_functor (Φ : RealFunctor S₁ S₂) [Φ.functor.IsEquivalence] :
    Φ.realObjectEquivalence.functor = Φ.mapRealObject :=
  rfl

/-- Upgrade an explicit equivalence of categories `e : C₁ ≌ C₂` with `e.functor = Φ.functor` along
a real functor `Φ : RealFunctor S₁ S₂` to an equivalence of categories
`S₁.RealObject ≌ S₂.RealObject`. -/
noncomputable def equivalenceOfEquivalence (Φ : RealFunctor S₁ S₂) (e : C₁ ≌ C₂)
    (he : e.functor = Φ.functor) : S₁.RealObject ≌ S₂.RealObject :=
  have : Φ.functor.IsEquivalence := he ▸ e.isEquivalence_functor
  Φ.realObjectEquivalence

/-- The forward functor of `Φ.equivalenceOfEquivalence e he` is `Φ.mapRealObject`. -/
@[simp]
theorem equivalenceOfEquivalence_functor (Φ : RealFunctor S₁ S₂) (e : C₁ ≌ C₂)
    (he : e.functor = Φ.functor) :
    (Φ.equivalenceOfEquivalence e he).functor = Φ.mapRealObject :=
  rfl

end EquivalenceUpgrade

end RealFunctor

end RealFunctor

/-! ### Nontrivial witnesses -/

namespace CoherentInvolution

/-- On the nontrivial type `Fin 2`, swapping `0` and `1` is a non-identity real structure relative
to `CoherentInvolution.id Type`. -/
theorem exists_isRealStructure_ne_id_fin_two :
    ∃ φ : Fin 2 ⟶ Fin 2,
      (CoherentInvolution.id Type).IsRealStructure φ ∧ φ ≠ 𝟙 (Fin 2) := by
  refine ⟨TypeCat.ofHom (Equiv.swap (0 : Fin 2) 1), ?_, ?_⟩
  · rw [isRealStructure_id_iff]
    ext x
    simp
  · intro h
    have h0 : Equiv.swap (0 : Fin 2) 1 0 = 0 := ConcreteCategory.congr_hom h 0
    simp at h0

/-- On the nontrivial type `Fin 2`, there exists a morphism `φ : Fin 2 ⟶ Fin 2` that fails
`IsRealStructure` relative to `CoherentInvolution.id Type`. -/
theorem exists_not_isRealStructure_fin_two :
    ∃ φ : Fin 2 ⟶ Fin 2, ¬ (CoherentInvolution.id Type).IsRealStructure φ := by
  refine ⟨TypeCat.ofHom (fun _ ↦ (0 : Fin 2)), ?_⟩
  rw [isRealStructure_id_iff]
  intro h
  have h1 : (0 : Fin 2) = 1 := ConcreteCategory.congr_hom h 1
  exact Fin.zero_ne_one h1

/-- On the nontrivial type `Fin 3`, the 3-cycle `(0 1)(1 2)` is an isomorphism in `Type` that is
not a real structure relative to `CoherentInvolution.id Type`. -/
theorem exists_isIso_not_isRealStructure_fin_three :
    ∃ φ : Fin 3 ⟶ Fin 3, IsIso φ ∧ ¬ (CoherentInvolution.id Type).IsRealStructure φ := by
  let rot : Fin 3 ≃ Fin 3 := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)
  let e : Fin 3 ≅ Fin 3 := Equiv.toIso rot
  refine ⟨e.hom, inferInstance, ?_⟩
  rw [isRealStructure_id_iff]
  intro h
  have h0 : rot (rot 0) = 0 := ConcreteCategory.congr_hom h 0
  exact absurd h0 (by decide)

end CoherentInvolution

end CategoryTheory
