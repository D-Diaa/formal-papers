module

/-!
# Type-Valued Setoids, Extensional Functions, and e-Categories

This module formalizes proof-relevant (type-valued) setoids (`PaperLib.TypeSetoid`), extensional
functions (`PaperLib.ExtFun`) forming a setoid, discrete and codiscrete setoids (including the
isomorphism between any inhabited codiscrete setoid and the discrete unit setoid), e-categories
(`PaperLib.ECategory`), e-functors (`PaperLib.EFunctor`), natural transformations
(`PaperLib.ENatTrans`), natural isomorphisms (`PaperLib.ENatIso`), and the e-category
`PaperLib.TypeSetoid.stdECat` of type-valued setoids.

All setoid equalities and categorical witnesses live in `Type u` (propositions-as-types) without
assuming Uniqueness of Identity Proofs (UIP) or recursion into a universe.

## Main definitions

- `PaperLib.TypeSetoid`: carrier type equipped with a `Type u`-valued equivalence relation (`Eqv`,
  `refl`, `symm`, `trans`).
- `PaperLib.TypeSetoid.discrete`, `PaperLib.TypeSetoid.codiscrete`, `PaperLib.TypeSetoid.unit`:
  discrete, codiscrete, and unit setoids.
- `PaperLib.ExtFun`, `PaperLib.ExtFun.setoid`, `PaperLib.ExtFun.id`, `PaperLib.ExtFun.comp`,
  `PaperLib.ExtFun.Iso`: extensional functions between type-valued setoids, their pointwise setoid
  structure, composition, and setoid isomorphisms.
- `PaperLib.ECategory`, `PaperLib.EFunctor`, `PaperLib.ENatTrans`, `PaperLib.ENatIso`,
  `PaperLib.ENatTrans.setoid`, `PaperLib.ENatTrans.functorECat`: e-categories, e-functors, natural
  transformations, natural isomorphisms, and the functor e-category `Fun(A, B)`.
- `PaperLib.TypeSetoid.stdECat`: the e-category `Std` of small type-valued setoids and extensional
  functions.

## Main results

- `PaperLib.TypeSetoid.codiscreteIsoUnit`, `PaperLib.TypeSetoid.codiscreteToUnitUnique`,
  `PaperLib.TypeSetoid.unitToCodiscreteUnique`, `PaperLib.TypeSetoid.codiscreteIsoUnitUnique`:
  isomorphism between any inhabited codiscrete setoid and the discrete setoid on `PUnit`, unique
  up to setoid equivalence.

## References

- Erik Palmgren, *Proof-relevance of families of setoids and identity in type theory*,
  Archive for Mathematical Logic (2011), DOI: `10.1007/s00153-011-0252-9`.
- Emily Riehl, *Category Theory in Context*, Dover Publications (2017), ISBN: `048680903X`.
-/

public section

universe u v w z

namespace PaperLib

/-- A proof-relevant (type-valued) setoid in `Type u`, consisting of a carrier type `Carrier`
and a `Type u`-valued equivalence relation `Eqv` equipped with explicit reflexivity, symmetry,
and transitivity witnesses. -/
structure TypeSetoid where
  /-- Underlying carrier type `X_0`. -/
  Carrier : Type u
  /-- Type-valued equivalence relation `≈_X`. -/
  Eqv : Carrier → Carrier → Type u
  /-- Reflexivity witness `r_X`. -/
  refl : ∀ x : Carrier, Eqv x x
  /-- Symmetry witness `s_X`. -/
  symm : ∀ {x y : Carrier}, Eqv x y → Eqv y x
  /-- Transitivity witness `t_X`. -/
  trans : ∀ {x y z : Carrier}, Eqv x y → Eqv y z → Eqv x z

namespace TypeSetoid

/-- The discrete setoid on a type `α : Type u`, with equality `ULift (PLift (a = b))`. -/
@[expose]
def discrete (α : Type u) : TypeSetoid.{u} where
  Carrier := α
  Eqv a b := ULift.{u} (PLift (a = b))
  refl _ := ⟨⟨rfl⟩⟩
  symm h := ⟨⟨h.down.down.symm⟩⟩
  trans h₁ h₂ := ⟨⟨h₁.down.down.trans h₂.down.down⟩⟩

/-- The codiscrete setoid on a type `α : Type u`, with trivial equality `PUnit`. -/
@[expose]
def codiscrete (α : Type u) : TypeSetoid.{u} where
  Carrier := α
  Eqv _ _ := PUnit.{u + 1}
  refl _ := PUnit.unit
  symm _ := PUnit.unit
  trans _ _ := PUnit.unit

/-- The discrete setoid on the unit type `PUnit`. -/
@[expose]
def unit : TypeSetoid.{u} :=
  discrete PUnit.{u + 1}

/-- The carrier of `discrete α` is `α`. -/
theorem discrete_carrier (α : Type u) : (discrete α).Carrier = α :=
  rfl

/-- The equivalence relation of `discrete α` is lifted propositional equality. -/
theorem discrete_eqv (α : Type u) (a b : α) :
    (discrete α).Eqv a b = ULift.{u} (PLift (a = b)) :=
  rfl

/-- The carrier of `codiscrete α` is `α`. -/
theorem codiscrete_carrier (α : Type u) : (codiscrete α).Carrier = α :=
  rfl

/-- The equivalence relation of `codiscrete α` is the unit type `PUnit`. -/
theorem codiscrete_eqv (α : Type u) (a b : α) : (codiscrete α).Eqv a b = PUnit.{u + 1} :=
  rfl

/-- The carrier of `unit` is `PUnit`. -/
theorem unit_carrier : unit.{u}.Carrier = PUnit.{u + 1} :=
  rfl

end TypeSetoid

/-- An extensional function `f : X ⇒ Y` between type-valued setoids, consisting of a map on
carriers together with a witness that it preserves setoid equivalence. -/
structure ExtFun (X Y : TypeSetoid.{u}) where
  /-- Underlying function on carriers `f_0 : X_0 → Y_0`. -/
  toFun : X.Carrier → Y.Carrier
  /-- Proof of extensionality `f ⇶ α : f x ≈_Y f x'`. -/
  mapEqv : ∀ {x x' : X.Carrier}, X.Eqv x x' → Y.Eqv (toFun x) (toFun x')

namespace ExtFun

section Basic

variable {X Y Z W : TypeSetoid.{u}}

/-- Coercion from an extensional function `ExtFun X Y` to its underlying carrier map. -/
instance instCoeFun : CoeFun (ExtFun X Y) (fun _ ↦ X.Carrier → Y.Carrier) where
  coe := ExtFun.toFun

/-- Pointwise equivalence of extensional functions `f ≈ g := ∀ x, f x ≈_Y g x`. -/
@[expose]
def Eqv (f g : ExtFun X Y) : Type u :=
  ∀ x : X.Carrier, Y.Eqv (f x) (g x)

/-- Definitional unfolding of `ExtFun.Eqv`. -/
theorem eqv_def (f g : ExtFun X Y) : Eqv f g = (∀ x : X.Carrier, Y.Eqv (f x) (g x)) :=
  rfl

/-- Reflexivity of pointwise equivalence on extensional functions. -/
def eqvRefl (f : ExtFun X Y) : Eqv f f :=
  fun x ↦ Y.refl (f x)

/-- Symmetry of pointwise equivalence on extensional functions. -/
def eqvSymm {f g : ExtFun X Y} (h : Eqv f g) : Eqv g f :=
  fun x ↦ Y.symm (h x)

/-- Transitivity of pointwise equivalence on extensional functions. -/
def eqvTrans {f g k : ExtFun X Y} (h₁ : Eqv f g) (h₂ : Eqv g k) : Eqv f k :=
  fun x ↦ Y.trans (h₁ x) (h₂ x)

/-- The setoid `X ⇒ Y` of extensional functions from `X` to `Y`. -/
@[expose]
def setoid (X Y : TypeSetoid.{u}) : TypeSetoid.{u} where
  Carrier := ExtFun X Y
  Eqv := Eqv
  refl := eqvRefl
  symm := eqvSymm
  trans := eqvTrans

/-- The carrier of `ExtFun.setoid X Y` is `ExtFun X Y`. -/
theorem setoid_carrier (X Y : TypeSetoid.{u}) : (setoid X Y).Carrier = ExtFun X Y :=
  rfl

/-- The equivalence relation of `ExtFun.setoid X Y` is `ExtFun.Eqv`. -/
theorem setoid_eqv (X Y : TypeSetoid.{u}) (f g : ExtFun X Y) :
    (setoid X Y).Eqv f g = Eqv f g :=
  rfl

/-- Identity extensional function on a setoid `X`. -/
@[expose]
def id (X : TypeSetoid.{u}) : ExtFun X X where
  toFun x := x
  mapEqv h := h

/-- Composition of extensional functions `g ∘ f`. -/
@[expose]
def comp (g : ExtFun Y Z) (f : ExtFun X Y) : ExtFun X Z where
  toFun x := g (f x)
  mapEqv h := g.mapEqv (f.mapEqv h)

@[simp, grind =]
theorem id_apply (x : X.Carrier) : id X x = x :=
  rfl

@[simp, grind =]
theorem comp_apply (g : ExtFun Y Z) (f : ExtFun X Y) (x : X.Carrier) :
    comp g f x = g (f x) :=
  rfl

/-- Composition respects pointwise setoid equivalence in both arguments. -/
def compCongr {g g' : ExtFun Y Z} {f f' : ExtFun X Y}
    (hg : Eqv g g') (hf : Eqv f f') : Eqv (comp g f) (comp g' f') :=
  fun x ↦ Z.trans (g.mapEqv (hf x)) (hg (f' x))

/-- Left identity law `id ∘ f ≈ f`. -/
def idComp (f : ExtFun X Y) : Eqv (comp (id Y) f) f :=
  fun x ↦ Y.refl (f x)

/-- Right identity law `f ∘ id ≈ f`. -/
def compId (f : ExtFun X Y) : Eqv (comp f (id X)) f :=
  fun x ↦ Y.refl (f x)

/-- Associativity of extensional function composition `(h ∘ g) ∘ f ≈ h ∘ (g ∘ f)`. -/
def compAssoc (k : ExtFun Z W) (g : ExtFun Y Z) (f : ExtFun X Y) :
    Eqv (comp (comp k g) f) (comp k (comp g f)) :=
  fun x ↦ W.refl (k (g (f x)))

/-- Left-argument curried composition as an extensional function `(X ⇒ Y) ⇒ (X ⇒ Z)`. -/
@[expose]
def compLeft (g : ExtFun Y Z) : ExtFun (setoid X Y) (setoid X Z) where
  toFun f := comp g f
  mapEqv hf := compCongr (eqvRefl g) hf

/-- Curried composition `(Y ⇒ Z) ⇒ ((X ⇒ Y) ⇒ (X ⇒ Z))`. -/
@[expose]
def compExtFun (X Y Z : TypeSetoid.{u}) :
    ExtFun (setoid Y Z) (setoid (setoid X Y) (setoid X Z)) where
  toFun g := compLeft g
  mapEqv hg f := compCongr hg (eqvRefl f)

@[simp, grind =]
theorem compLeft_apply (g : ExtFun Y Z) (f : ExtFun X Y) : compLeft g f = comp g f :=
  rfl

@[simp, grind =]
theorem compExtFun_apply (X Y Z : TypeSetoid.{u}) (g : ExtFun Y Z) (f : ExtFun X Y) :
    ((compExtFun X Y Z).toFun g).toFun f = comp g f :=
  rfl

/-- An isomorphism in the e-category of setoids: mutually inverse extensional functions up to
pointwise setoid equivalence. -/
structure Iso (X Y : TypeSetoid.{u}) where
  /-- Forward extensional function. -/
  hom : ExtFun X Y
  /-- Inverse extensional function. -/
  inv : ExtFun Y X
  /-- Left inverse witness `inv ∘ hom ≈ id_X`. -/
  invCompHom : Eqv (comp inv hom) (id X)
  /-- Right inverse witness `hom ∘ inv ≈ id_Y`. -/
  homCompInv : Eqv (comp hom inv) (id Y)

/-- Identity setoid isomorphism. -/
@[expose]
def Iso.refl (X : TypeSetoid.{u}) : Iso X X where
  hom := id X
  inv := id X
  invCompHom := eqvRefl (id X)
  homCompInv := eqvRefl (id X)

/-- Symmetry of setoid isomorphisms. -/
@[expose]
def Iso.symm (e : Iso X Y) : Iso Y X where
  hom := e.inv
  inv := e.hom
  invCompHom := e.homCompInv
  homCompInv := e.invCompHom

/-- Transitivity (composition) of setoid isomorphisms. -/
@[expose]
def Iso.trans (e₁ : Iso X Y) (e₂ : Iso Y Z) : Iso X Z where
  hom := comp e₂.hom e₁.hom
  inv := comp e₁.inv e₂.inv
  invCompHom x := X.trans (e₁.inv.mapEqv (e₂.invCompHom (e₁.hom x))) (e₁.invCompHom x)
  homCompInv z := Z.trans (e₂.hom.mapEqv (e₁.homCompInv (e₂.inv z))) (e₂.homCompInv z)

end Basic

end ExtFun

namespace TypeSetoid

/-- Any codiscrete setoid on an inhabited type `α` is isomorphic to the discrete unit setoid. -/
@[expose]
def codiscreteIsoUnit {α : Type u} (a₀ : α) : ExtFun.Iso (codiscrete α) unit.{u} where
  hom :=
    { toFun := fun _ ↦ PUnit.unit
      mapEqv := fun _ ↦ ⟨⟨rfl⟩⟩ }
  inv :=
    { toFun := fun _ ↦ a₀
      mapEqv := fun _ ↦ PUnit.unit }
  invCompHom _ := PUnit.unit
  homCompInv _ := ⟨⟨rfl⟩⟩

@[simp, grind =]
theorem codiscreteIsoUnit_hom_apply {α : Type u} (a₀ a : α) :
    (codiscreteIsoUnit a₀).hom a = PUnit.unit :=
  rfl

@[simp, grind =]
theorem codiscreteIsoUnit_inv_apply {α : Type u} (a₀ : α) (u : PUnit.{u + 1}) :
    (codiscreteIsoUnit a₀).inv u = a₀ :=
  rfl

/-- Any two extensional functions `codiscrete α ⇒ unit` are setoid-equivalent. -/
def codiscreteToUnitUnique {α : Type u}
    (f g : ExtFun (codiscrete α) unit.{u}) : ExtFun.Eqv f g :=
  fun _ ↦ ⟨⟨rfl⟩⟩

/-- Any two extensional functions `unit ⇒ codiscrete α` are setoid-equivalent. -/
def unitToCodiscreteUnique {α : Type u}
    (f g : ExtFun unit.{u} (codiscrete α)) : ExtFun.Eqv f g :=
  fun _ ↦ PUnit.unit

/-- Any setoid isomorphism `codiscrete α ≅ unit` agrees up to setoid equivalence with
`codiscreteIsoUnit a₀` in both directions. -/
def codiscreteIsoUnitUnique {α : Type u} (a₀ : α)
    (e : ExtFun.Iso (codiscrete α) unit.{u}) :
    ExtFun.Eqv e.hom (codiscreteIsoUnit a₀).hom ×
      ExtFun.Eqv e.inv (codiscreteIsoUnit a₀).inv :=
  (codiscreteToUnitUnique e.hom (codiscreteIsoUnit a₀).hom,
   unitToCodiscreteUnique e.inv (codiscreteIsoUnit a₀).inv)

end TypeSetoid

/-- A locally small e-category in intensional type theory: a type of objects, hom-setoids,
identities, extensional composition, and identity/associativity laws up to hom-setoid
equivalence. -/
structure ECategory where
  /-- Type of objects `Obj_A`. -/
  Obj : Type v
  /-- Hom-setoids `Hom_A(a, b) : Std`. -/
  Hom : Obj → Obj → TypeSetoid.{u}
  /-- Identity morphism on each object. -/
  id : ∀ a : Obj, (Hom a a).Carrier
  /-- Extensional composition `Hom(b, c) ⇒ (Hom(a, b) ⇒ Hom(a, c))`. -/
  compFun : ∀ {a b c : Obj},
    ExtFun (Hom b c) (ExtFun.setoid (Hom a b) (Hom a c))
  /-- Left identity axiom `id_b ∘ f ≈ f`. -/
  idComp : ∀ {a b : Obj} (f : (Hom a b).Carrier),
    (Hom a b).Eqv ((compFun.toFun (id b)).toFun f) f
  /-- Right identity axiom `f ∘ id_a ≈ f`. -/
  compId : ∀ {a b : Obj} (f : (Hom a b).Carrier),
    (Hom a b).Eqv ((compFun.toFun f).toFun (id a)) f
  /-- Associativity axiom `(k ∘ g) ∘ f ≈ k ∘ (g ∘ f)`. -/
  compAssoc : ∀ {a b c d : Obj}
    (k : (Hom c d).Carrier) (g : (Hom b c).Carrier) (f : (Hom a b).Carrier),
    (Hom a d).Eqv
      ((compFun.toFun ((compFun.toFun k).toFun g)).toFun f)
      ((compFun.toFun k).toFun ((compFun.toFun g).toFun f))

namespace ECategory

section Ops

variable (A : ECategory.{u, v})

/-- Composition of two morphisms `g : b → c` and `f : a → b` in an e-category `A`. -/
@[expose]
def comp {a b c : A.Obj} (g : (A.Hom b c).Carrier) (f : (A.Hom a b).Carrier) :
    (A.Hom a c).Carrier :=
  (A.compFun.toFun g).toFun f

/-- Extensionality of composition in both arguments. -/
def compCongr {a b c : A.Obj} {g g' : (A.Hom b c).Carrier} {f f' : (A.Hom a b).Carrier}
    (hg : (A.Hom b c).Eqv g g') (hf : (A.Hom a b).Eqv f f') :
    (A.Hom a c).Eqv (A.comp g f) (A.comp g' f') :=
  (A.Hom a c).trans
    ((A.compFun.toFun g).mapEqv hf)
    ((A.compFun.mapEqv hg) f')

/-- Extensionality of composition in the left argument. -/
def compCongrLeft {a b c : A.Obj} {g g' : (A.Hom b c).Carrier}
    (hg : (A.Hom b c).Eqv g g') (f : (A.Hom a b).Carrier) :
    (A.Hom a c).Eqv (A.comp g f) (A.comp g' f) :=
  (A.compFun.mapEqv hg) f

/-- Extensionality of composition in the right argument. -/
def compCongrRight {a b c : A.Obj} (g : (A.Hom b c).Carrier) {f f' : (A.Hom a b).Carrier}
    (hf : (A.Hom a b).Eqv f f') :
    (A.Hom a c).Eqv (A.comp g f) (A.comp g f') :=
  (A.compFun.toFun g).mapEqv hf

/-- An isomorphism in an e-category `A` between objects `a` and `b`. -/
structure Iso (a b : A.Obj) where
  /-- Forward morphism `a → b`. -/
  hom : (A.Hom a b).Carrier
  /-- Inverse morphism `b → a`. -/
  inv : (A.Hom b a).Carrier
  /-- Left inverse law `inv ∘ hom ≈ id_a`. -/
  invCompHom : (A.Hom a a).Eqv (A.comp inv hom) (A.id a)
  /-- Right inverse law `hom ∘ inv ≈ id_b`. -/
  homCompInv : (A.Hom b b).Eqv (A.comp hom inv) (A.id b)

end Ops

end ECategory

/-- An e-functor `F : A → B` between e-categories, preserving identities and composition up to
hom-setoid equivalence. -/
structure EFunctor (A : ECategory.{u, v}) (B : ECategory.{u, w}) where
  /-- Action on objects. -/
  obj : A.Obj → B.Obj
  /-- Extensional action on hom-setoids. -/
  map : ∀ {a a' : A.Obj}, ExtFun (A.Hom a a') (B.Hom (obj a) (obj a'))
  /-- Preservation of identities `F(id_a) ≈ id_{F a}`. -/
  mapId : ∀ a : A.Obj, (B.Hom (obj a) (obj a)).Eqv (map (A.id a)) (B.id (obj a))
  /-- Preservation of composition `F(g ∘ f) ≈ F(g) ∘ F(f)`. -/
  mapComp : ∀ {a b c : A.Obj} (g : (A.Hom b c).Carrier) (f : (A.Hom a b).Carrier),
    (B.Hom (obj a) (obj c)).Eqv (map (A.comp g f)) (B.comp (map g) (map f))

namespace EFunctor

/-- Identity e-functor on an e-category `A`. -/
@[expose]
def id (A : ECategory.{u, v}) : EFunctor A A where
  obj a := a
  map := ExtFun.id _
  mapId a := (A.Hom a a).refl (A.id a)
  mapComp g f := (A.Hom _ _).refl (A.comp g f)

/-- Composition of e-functors `G ∘ F`. -/
@[expose]
def comp {A : ECategory.{u, v}} {B : ECategory.{u, w}} {C : ECategory.{u, z}}
    (G : EFunctor B C) (F : EFunctor A B) : EFunctor A C where
  obj a := G.obj (F.obj a)
  map := ExtFun.comp G.map F.map
  mapId a := (C.Hom _ _).trans (G.map.mapEqv (F.mapId a)) (G.mapId (F.obj a))
  mapComp g f :=
    (C.Hom _ _).trans (G.map.mapEqv (F.mapComp g f)) (G.mapComp (F.map g) (F.map f))

@[simp, grind =]
theorem id_obj (A : ECategory.{u, v}) (a : A.Obj) : (id A).obj a = a :=
  rfl

@[simp, grind =]
theorem comp_obj {A : ECategory.{u, v}} {B : ECategory.{u, w}} {C : ECategory.{u, z}}
    (G : EFunctor B C) (F : EFunctor A B) (a : A.Obj) :
    (comp G F).obj a = G.obj (F.obj a) :=
  rfl

end EFunctor

/-- A natural transformation `η : F ⇒ G` between e-functors `F, G : A → B`. -/
structure ENatTrans {A : ECategory.{u, v}} {B : ECategory.{u, w}}
    (F G : EFunctor A B) where
  /-- Component at each object `a : A.Obj`. -/
  app : ∀ a : A.Obj, (B.Hom (F.obj a) (G.obj a)).Carrier
  /-- Naturality square `G(f) ∘ η_a ≈ η_{a'} ∘ F(f)`. -/
  naturality : ∀ {a a' : A.Obj} (f : (A.Hom a a').Carrier),
    (B.Hom (F.obj a) (G.obj a')).Eqv (B.comp (G.map f) (app a)) (B.comp (app a') (F.map f))

namespace ENatTrans

section Basic

variable {A : ECategory.{u, v}} {B : ECategory.{u, w}}

/-- Componentwise equivalence of natural transformations. -/
@[expose]
def Eqv {F G : EFunctor A B} (η θ : ENatTrans F G) : Type (max v u) :=
  ∀ a : A.Obj, (B.Hom (F.obj a) (G.obj a)).Eqv (η.app a) (θ.app a)

/-- Identity natural transformation on an e-functor `F`. -/
@[expose]
def id (F : EFunctor A B) : ENatTrans F F where
  app a := B.id (F.obj a)
  naturality f :=
    (B.Hom _ _).trans (B.compId (F.map f)) ((B.Hom _ _).symm (B.idComp (F.map f)))

/-- Vertical composition of natural transformations `θ ∘ η`. -/
@[expose]
def vcomp {F G H : EFunctor A B} (θ : ENatTrans G H) (η : ENatTrans F G) :
    ENatTrans F H where
  app a := B.comp (θ.app a) (η.app a)
  naturality {a a'} f :=
    let Hhom := B.Hom (F.obj a) (H.obj a')
    have h1 : Hhom.Eqv (B.comp (H.map f) (B.comp (θ.app a) (η.app a)))
        (B.comp (B.comp (H.map f) (θ.app a)) (η.app a)) :=
      Hhom.symm (B.compAssoc (H.map f) (θ.app a) (η.app a))
    have h2 : Hhom.Eqv (B.comp (B.comp (H.map f) (θ.app a)) (η.app a))
        (B.comp (B.comp (θ.app a') (G.map f)) (η.app a)) :=
      B.compCongrLeft (θ.naturality f) (η.app a)
    have h3 : Hhom.Eqv (B.comp (B.comp (θ.app a') (G.map f)) (η.app a))
        (B.comp (θ.app a') (B.comp (G.map f) (η.app a))) :=
      B.compAssoc (θ.app a') (G.map f) (η.app a)
    have h4 : Hhom.Eqv (B.comp (θ.app a') (B.comp (G.map f) (η.app a)))
        (B.comp (θ.app a') (B.comp (η.app a') (F.map f))) :=
      B.compCongrRight (θ.app a') (η.naturality f)
    have h5 : Hhom.Eqv (B.comp (θ.app a') (B.comp (η.app a') (F.map f)))
        (B.comp (B.comp (θ.app a') (η.app a')) (F.map f)) :=
      Hhom.symm (B.compAssoc (θ.app a') (η.app a') (F.map f))
    Hhom.trans h1 (Hhom.trans h2 (Hhom.trans h3 (Hhom.trans h4 h5)))

@[simp, grind =]
theorem id_app (F : EFunctor A B) (a : A.Obj) : (id F).app a = B.id (F.obj a) :=
  rfl

@[simp, grind =]
theorem vcomp_app {F G H : EFunctor A B} (θ : ENatTrans G H) (η : ENatTrans F G) (a : A.Obj) :
    (vcomp θ η).app a = B.comp (θ.app a) (η.app a) :=
  rfl

end Basic

section SmallDomain

variable {A : ECategory.{u, u}} {B : ECategory.{u, w}}

/-- The hom-setoid of natural transformations `F ⇒ G` when `A` has small object type. -/
@[expose]
def setoid (F G : EFunctor A B) : TypeSetoid.{u} where
  Carrier := ENatTrans F G
  Eqv := Eqv
  refl η a := (B.Hom (F.obj a) (G.obj a)).refl (η.app a)
  symm h a := (B.Hom (F.obj a) (G.obj a)).symm (h a)
  trans h₁ h₂ a := (B.Hom (F.obj a) (G.obj a)).trans (h₁ a) (h₂ a)

/-- The functor e-category `Fun(A, B)` when `A` has small object type `Type u`. -/
@[expose]
def functorECat (A : ECategory.{u, u}) (B : ECategory.{u, w}) :
    ECategory.{u, max u w} where
  Obj := EFunctor A B
  Hom := setoid
  id := id
  compFun :=
    { toFun := fun θ ↦
        { toFun := fun η ↦ vcomp θ η
          mapEqv := fun h a ↦ B.compCongrRight (θ.app a) (h a) }
      mapEqv := fun h η a ↦ B.compCongrLeft (h a) (η.app a) }
  idComp η a := B.idComp (η.app a)
  compId η a := B.compId (η.app a)
  compAssoc ξ θ η a := B.compAssoc (ξ.app a) (θ.app a) (η.app a)

end SmallDomain

end ENatTrans

/-- A natural isomorphism `F ≅ G` between e-functors `F, G : A → B`. -/
structure ENatIso {A : ECategory.{u, v}} {B : ECategory.{u, w}}
    (F G : EFunctor A B) where
  /-- Forward natural transformation `F ⇒ G`. -/
  hom : ENatTrans F G
  /-- Inverse natural transformation `G ⇒ F`. -/
  inv : ENatTrans G F
  /-- Left inverse law `inv_a ∘ hom_a ≈ id_{F a}`. -/
  invHomId : ENatTrans.Eqv (ENatTrans.vcomp inv hom) (ENatTrans.id F)
  /-- Right inverse law `hom_a ∘ inv_a ≈ id_{G a}`. -/
  homInvId : ENatTrans.Eqv (ENatTrans.vcomp hom inv) (ENatTrans.id G)

namespace ENatIso

variable {A : ECategory.{u, v}} {B : ECategory.{u, w}}

/-- Reflexive (identity) natural isomorphism `F ≅ F`. -/
@[expose]
def refl (F : EFunctor A B) : ENatIso F F where
  hom := ENatTrans.id F
  inv := ENatTrans.id F
  invHomId a := B.idComp (B.id (F.obj a))
  homInvId a := B.idComp (B.id (F.obj a))

/-- Symmetric natural isomorphism `G ≅ F` from `F ≅ G`. -/
@[expose]
def symm {F G : EFunctor A B} (e : ENatIso F G) : ENatIso G F where
  hom := e.inv
  inv := e.hom
  invHomId := e.homInvId
  homInvId := e.invHomId

end ENatIso

namespace TypeSetoid

/-- The e-category `Std` of small type-valued setoids and extensional functions. -/
@[expose]
def stdECat : ECategory.{u, u + 1} where
  Obj := TypeSetoid.{u}
  Hom := ExtFun.setoid
  id := ExtFun.id
  compFun := ExtFun.compExtFun _ _ _
  idComp := ExtFun.idComp
  compId := ExtFun.compId
  compAssoc := ExtFun.compAssoc

end TypeSetoid

end PaperLib
