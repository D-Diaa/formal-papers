module

public import PaperLib.Logic.Constructive.SetoidWType.ECategory

/-!
# Setoid Families, Setoid Fibres, and the Slice Equivalence

This module formalizes the discrete posetal groupoid `A#` (`PaperLib.TypeSetoid.discreteGroupoid`)
on a type-valued setoid `A`, setoid families `Fam(A) := Fun(A#, Std)` (`PaperLib.SetoidFam`) with
proof-irrelevant transport maps `B_α : B a ⇒ B a'`, the total setoid `Σ_A B` and its first
projection to `A`, setoid fibres `f#` (`PaperLib.ExtFun.fibreFam`), the slice e-category `Std/A`
(`PaperLib.TypeSetoid.Slice`), and the equivalence of e-categories between `Std/A` and `Fam(A)`.

## Main definitions

- `PaperLib.EEquivalence`: equivalence between two e-categories.
- `PaperLib.TypeSetoid.discreteGroupoid`: the discrete posetal groupoid e-category `A#` on a
  setoid `A`, with objects `A.Carrier` and codiscrete hom-setoids on `A.Eqv a a'`.
- `PaperLib.SetoidFam`, `PaperLib.SetoidFam.eCat`, `PaperLib.SetoidFam.tr`,
  `PaperLib.SetoidFam.DepEqv`: setoid families `Fam(A)`, transport maps, and dependent equality
  `b ≈_α b'`.
- `PaperLib.SetoidFam.sigmaSetoid`, `PaperLib.SetoidFam.sigmaFst`: total setoid
  `(Σ a : A, B a, ≈)` and its extensional first projection to `A`.
- `PaperLib.ExtFun.fibreSetoid`, `PaperLib.ExtFun.fibreFam`: setoid fibre `f#(a)` and setoid
  family `f# : Fam(A)` associated to an extensional map `f : X ⇒ A`.
- `PaperLib.TypeSetoid.Slice`, `PaperLib.TypeSetoid.sliceECat`, `PaperLib.TypeSetoid.sliceToFam`,
  `PaperLib.TypeSetoid.famToSlice`: the slice e-category `Std/A` and the functors between `Std/A`
  and `Fam(A)`.

## Main results

- `PaperLib.SetoidFam.trIrrel`, `PaperLib.SetoidFam.trRefl`, `PaperLib.SetoidFam.trTrans`,
  `PaperLib.SetoidFam.trIso`: proof-irrelevance, functoriality, and invertibility of transport.
- `PaperLib.TypeSetoid.sliceEquivFam`: equivalence of e-categories between the slice e-category
  `Std/A` and `Fam(A)`.

## References

- Erik Palmgren, *Proof-relevance of families of setoids and identity in type theory*,
  Archive for Mathematical Logic (2011), DOI: `10.1007/s00153-011-0252-9`.
- Emily Riehl, *Category Theory in Context*, Dover Publications (2017), ISBN: `048680903X`.
-/

public section

universe u v w

namespace PaperLib

/-- An equivalence between two e-categories `A` and `B`, consisting of mutually quasi-inverse
e-functors equipped with unit and counit natural isomorphisms. -/
structure EEquivalence (A : ECategory.{u, v}) (B : ECategory.{u, w}) where
  /-- Forward e-functor `F : A → B`. -/
  functor : EFunctor A B
  /-- Inverse e-functor `G : B → A`. -/
  inverse : EFunctor B A
  /-- Unit natural isomorphism `id_A ≅ G ∘ F`. -/
  unitIso : ENatIso (EFunctor.id A) (EFunctor.comp inverse functor)
  /-- Counit natural isomorphism `F ∘ G ≅ id_B`. -/
  counitIso : ENatIso (EFunctor.comp functor inverse) (EFunctor.id B)

namespace TypeSetoid

/-- The discrete posetal groupoid e-category `A#` on a type-valued setoid `A`: objects are
elements of `A.Carrier`, and arrows from `a` to `a'` form the codiscrete setoid on `A.Eqv a a'`. -/
@[expose]
def discreteGroupoid (A : TypeSetoid.{u}) : ECategory.{u, u} where
  Obj := A.Carrier
  Hom a a' := codiscrete (A.Eqv a a')
  id a := A.refl a
  compFun :=
    { toFun := fun β ↦
        { toFun := fun α ↦ A.trans α β
          mapEqv := fun _ ↦ PUnit.unit }
      mapEqv := fun _ _ ↦ PUnit.unit }
  idComp _ := PUnit.unit
  compId _ := PUnit.unit
  compAssoc _ _ _ := PUnit.unit

@[simp, grind =]
theorem discreteGroupoid_id (A : TypeSetoid.{u}) (a : A.Carrier) :
    (discreteGroupoid A).id a = A.refl a :=
  rfl

@[simp, grind =]
theorem discreteGroupoid_comp (A : TypeSetoid.{u}) {a b c : A.Carrier}
    (β : A.Eqv b c) (α : A.Eqv a b) :
    (discreteGroupoid A).comp β α = A.trans α β :=
  rfl

end TypeSetoid

/-- A setoid family `B : Fam(A)` over a setoid `A`, defined as an e-functor `A# → Std`. -/
abbrev SetoidFam (A : TypeSetoid.{u}) : Type (u + 1) :=
  EFunctor (TypeSetoid.discreteGroupoid A) TypeSetoid.stdECat.{u}

namespace SetoidFam

section Basic

variable {A : TypeSetoid.{u}}

/-- The e-category `Fam(A) := Fun(A#, Std)` of setoid families over `A`. -/
@[expose]
def eCat (A : TypeSetoid.{u}) : ECategory.{u, u + 1} :=
  ENatTrans.functorECat (TypeSetoid.discreteGroupoid A) TypeSetoid.stdECat.{u}

/-- Transport extensional function `B_α : B a ⇒ B a'` of a setoid family `B` along
`α : a ≈_A a'`. -/
@[expose]
def tr (B : SetoidFam A) {a a' : A.Carrier} (α : A.Eqv a a') :
    ExtFun (B.obj a) (B.obj a') :=
  B.map.toFun α

/-- Definitional unfolding of `SetoidFam.tr`. -/
theorem tr_def (B : SetoidFam A) {a a' : A.Carrier} (α : A.Eqv a a') :
    tr B α = B.map.toFun α :=
  rfl

/-- Proof-irrelevance of transport: `B_α ≈ B_{α'}` for any two equality witnesses
`α, α' : a ≈_A a'`. -/
def trIrrel (B : SetoidFam A) {a a' : A.Carrier} (α α' : A.Eqv a a') :
    ExtFun.Eqv (tr B α) (tr B α') :=
  B.map.mapEqv PUnit.unit

/-- Transport along reflexivity `r_A a` is equivalent to the identity `B_{r_A a} ≈ id_{B a}`. -/
def trRefl (B : SetoidFam A) (a : A.Carrier) :
    ExtFun.Eqv (tr B (A.refl a)) (ExtFun.id (B.obj a)) :=
  B.mapId a

/-- Self-transport along any `α : a ≈_A a` is equivalent to the identity `B_α ≈ id_{B a}`. -/
def trSelf (B : SetoidFam A) {a : A.Carrier} (α : A.Eqv a a) :
    ExtFun.Eqv (tr B α) (ExtFun.id (B.obj a)) :=
  ExtFun.eqvTrans (trIrrel B α (A.refl a)) (trRefl B a)

/-- Functoriality of transport: `B_{t_A α β} ≈ B_β ∘ B_α`. -/
def trTrans (B : SetoidFam A) {a b c : A.Carrier} (α : A.Eqv a b) (β : A.Eqv b c) :
    ExtFun.Eqv (tr B (A.trans α β)) (ExtFun.comp (tr B β) (tr B α)) :=
  B.mapComp β α

/-- Cancellation `B_{s_A α} ∘ B_α ≈ id_{B a}` for `α : a ≈_A a'`. -/
def trSymmComp (B : SetoidFam A) {a a' : A.Carrier} (α : A.Eqv a a') :
    ExtFun.Eqv (ExtFun.comp (tr B (A.symm α)) (tr B α)) (ExtFun.id (B.obj a)) :=
  ExtFun.eqvTrans
    (ExtFun.eqvSymm (trTrans B α (A.symm α)))
    (trSelf B (A.trans α (A.symm α)))

/-- Cancellation `B_α ∘ B_{s_A α} ≈ id_{B a'}` for `α : a ≈_A a'`. -/
def trCompSymm (B : SetoidFam A) {a a' : A.Carrier} (α : A.Eqv a a') :
    ExtFun.Eqv (ExtFun.comp (tr B α) (tr B (A.symm α))) (ExtFun.id (B.obj a')) :=
  ExtFun.eqvTrans
    (ExtFun.eqvSymm (trTrans B (A.symm α) α))
    (trSelf B (A.trans (A.symm α) α))

/-- Each equality witness `α : a ≈_A a'` induces an isomorphism `B a ≅ B a'` in `Std`. -/
@[expose]
def trIso (B : SetoidFam A) {a a' : A.Carrier} (α : A.Eqv a a') :
    ExtFun.Iso (B.obj a) (B.obj a') where
  hom := tr B α
  inv := tr B (A.symm α)
  invCompHom := trSymmComp B α
  homCompInv := trCompSymm B α

/-- Constructor helper for building a `SetoidFam A` from fibres, transport maps, proof-irrelevance,
identity, and composition laws. -/
@[expose]
def mkFam (fib : A.Carrier → TypeSetoid.{u})
    (trMap : ∀ {a a' : A.Carrier}, A.Eqv a a' → ExtFun (fib a) (fib a'))
    (hirrel : ∀ {a a' : A.Carrier} (α α' : A.Eqv a a'), ExtFun.Eqv (trMap α) (trMap α'))
    (hid : ∀ a : A.Carrier, ExtFun.Eqv (trMap (A.refl a)) (ExtFun.id (fib a)))
    (hcomp : ∀ {a b c : A.Carrier} (α : A.Eqv a b) (β : A.Eqv b c),
      ExtFun.Eqv (trMap (A.trans α β)) (ExtFun.comp (trMap β) (trMap α))) :
    SetoidFam A where
  obj := fib
  map :=
    { toFun := trMap
      mapEqv := fun {α α'} _ ↦ hirrel α α' }
  mapId := hid
  mapComp β α := hcomp α β

@[simp, grind =]
theorem mkFam_obj (fib : A.Carrier → TypeSetoid.{u})
    (trMap : ∀ {a a' : A.Carrier}, A.Eqv a a' → ExtFun (fib a) (fib a'))
    (hirrel : ∀ {a a' : A.Carrier} (α α' : A.Eqv a a'), ExtFun.Eqv (trMap α) (trMap α'))
    (hid : ∀ a : A.Carrier, ExtFun.Eqv (trMap (A.refl a)) (ExtFun.id (fib a)))
    (hcomp : ∀ {a b c : A.Carrier} (α : A.Eqv a b) (β : A.Eqv b c),
      ExtFun.Eqv (trMap (A.trans α β)) (ExtFun.comp (trMap β) (trMap α)))
    (a : A.Carrier) :
    (mkFam fib trMap hirrel hid hcomp).obj a = fib a :=
  rfl

@[simp, grind =]
theorem mkFam_tr (fib : A.Carrier → TypeSetoid.{u})
    (trMap : ∀ {a a' : A.Carrier}, A.Eqv a a' → ExtFun (fib a) (fib a'))
    (hirrel : ∀ {a a' : A.Carrier} (α α' : A.Eqv a a'), ExtFun.Eqv (trMap α) (trMap α'))
    (hid : ∀ a : A.Carrier, ExtFun.Eqv (trMap (A.refl a)) (ExtFun.id (fib a)))
    (hcomp : ∀ {a b c : A.Carrier} (α : A.Eqv a b) (β : A.Eqv b c),
      ExtFun.Eqv (trMap (A.trans α β)) (ExtFun.comp (trMap β) (trMap α)))
    {a a' : A.Carrier} (α : A.Eqv a a') :
    tr (mkFam fib trMap hirrel hid hcomp) α = trMap α :=
  rfl

/-- Dependent equality `b ≈_α b'` over `α : a ≈_A a'`, defined as `B_α b ≈_{B a'} b'`. -/
@[expose]
def DepEqv (B : SetoidFam A) {a a' : A.Carrier} (α : A.Eqv a a')
    (b : (B.obj a).Carrier) (b' : (B.obj a').Carrier) : Type u :=
  (B.obj a').Eqv ((tr B α).toFun b) b'

/-- Definitional unfolding of `SetoidFam.DepEqv`. -/
theorem depEqv_def (B : SetoidFam A) {a a' : A.Carrier} (α : A.Eqv a a')
    (b : (B.obj a).Carrier) (b' : (B.obj a').Carrier) :
    DepEqv B α b b' = (B.obj a').Eqv ((tr B α).toFun b) b' :=
  rfl

/-- Reflexivity of dependent equality along `r_A a`. -/
def depEqvRefl (B : SetoidFam A) {a : A.Carrier} (b : (B.obj a).Carrier) :
    DepEqv B (A.refl a) b b :=
  trRefl B a b

/-- Symmetry of dependent equality: from `b ≈_α b'` obtain `b' ≈_{s_A α} b`. -/
def depEqvSymm (B : SetoidFam A) {a a' : A.Carrier} {α : A.Eqv a a'}
    {b : (B.obj a).Carrier} {b' : (B.obj a').Carrier}
    (h : DepEqv B α b b') : DepEqv B (A.symm α) b' b :=
  (B.obj a).trans
    ((tr B (A.symm α)).mapEqv ((B.obj a').symm h))
    (trSymmComp B α b)

/-- Transitivity of dependent equality: from `b ≈_α b'` and `b' ≈_β b''` obtain
`b ≈_{t_A α β} b''`. -/
def depEqvTrans (B : SetoidFam A) {a b c : A.Carrier} {α : A.Eqv a b} {β : A.Eqv b c}
    {x : (B.obj a).Carrier} {y : (B.obj b).Carrier} {z : (B.obj c).Carrier}
    (h₁ : DepEqv B α x y) (h₂ : DepEqv B β y z) :
    DepEqv B (A.trans α β) x z :=
  (B.obj c).trans
    (trTrans B α β x)
    ((B.obj c).trans ((tr B β).mapEqv h₁) h₂)

/-- Proof-irrelevance transfer of dependent equality across `α, α' : a ≈_A a'`. -/
def depEqvIrrel (B : SetoidFam A) {a a' : A.Carrier} (α α' : A.Eqv a a')
    {b : (B.obj a).Carrier} {b' : (B.obj a').Carrier}
    (h : DepEqv B α b b') : DepEqv B α' b b' :=
  (B.obj a').trans (trIrrel B α' α b) h

/-- The total setoid `(Σ a : A, B a, ≈)` associated to a setoid family `B : Fam(A)`. -/
@[expose]
def sigmaSetoid (B : SetoidFam A) : TypeSetoid.{u} where
  Carrier := Σ a : A.Carrier, (B.obj a).Carrier
  Eqv p q := Σ α : A.Eqv p.1 q.1, DepEqv B α p.2 q.2
  refl p := ⟨A.refl p.1, depEqvRefl B p.2⟩
  symm h := ⟨A.symm h.1, depEqvSymm B h.2⟩
  trans h₁ h₂ := ⟨A.trans h₁.1 h₂.1, depEqvTrans B h₁.2 h₂.2⟩

/-- The extensional first projection `(Σ a : A, B a, ≈) ⇒ A`. -/
@[expose]
def sigmaFst (B : SetoidFam A) : ExtFun (sigmaSetoid B) A where
  toFun p := p.1
  mapEqv h := h.1

@[simp, grind =]
theorem sigmaFst_apply (B : SetoidFam A) (p : (sigmaSetoid B).Carrier) :
    (sigmaFst B).toFun p = p.1 :=
  rfl

/-- Given setoids `B : Fam(A)` and a target setoid `C`, the exponential family
`a ↦ (B a ⇒ C)` is a setoid family over `A` with contravariant precomposition transport
`k ↦ k ∘ B_{s_A α}`. -/
@[expose]
def expRightFam (B : SetoidFam A) (C : TypeSetoid.{u}) : SetoidFam A :=
  mkFam
    (fun a ↦ ExtFun.setoid (B.obj a) C)
    (fun α ↦
      { toFun := fun k ↦ ExtFun.comp k (tr B (A.symm α))
        mapEqv := fun hk b' ↦ hk ((tr B (A.symm α)).toFun b') })
    (fun α α' k b' ↦ k.mapEqv (trIrrel B (A.symm α) (A.symm α') b'))
    (fun a k b ↦ k.mapEqv (trSelf B (A.symm (A.refl a)) b))
    (fun α β k b'' ↦
      C.trans
        (k.mapEqv (trIrrel B (A.symm (A.trans α β)) (A.trans (A.symm β) (A.symm α)) b''))
        (k.mapEqv (trTrans B (A.symm β) (A.symm α) b'')))

@[simp, grind =]
theorem expRightFam_obj (B : SetoidFam A) (C : TypeSetoid.{u}) (a : A.Carrier) :
    (expRightFam B C).obj a = ExtFun.setoid (B.obj a) C :=
  rfl

@[simp, grind =]
theorem expRightFam_tr_apply (B : SetoidFam A) (C : TypeSetoid.{u})
    {a a' : A.Carrier} (α : A.Eqv a a') (k : ExtFun (B.obj a) C) (b' : (B.obj a').Carrier) :
    ((tr (expRightFam B C) α).toFun k).toFun b' = k.toFun ((tr B (A.symm α)).toFun b') :=
  rfl

end Basic

end SetoidFam

namespace ExtFun

section Fibre

variable {X A : TypeSetoid.{u}}

/-- The setoid fibre `f#(a)` of an extensional function `f : X ⇒ A` over `a : A.Carrier`, with
carrier `Σ x : X, f x ≈_A a` and equality inherited from `X`. -/
@[expose]
def fibreSetoid (f : ExtFun X A) (a : A.Carrier) : TypeSetoid.{u} where
  Carrier := Σ x : X.Carrier, A.Eqv (f.toFun x) a
  Eqv p q := X.Eqv p.1 q.1
  refl p := X.refl p.1
  symm h := X.symm h
  trans h₁ h₂ := X.trans h₁ h₂

/-- The setoid family `f# : Fam(A)` of fibres of an extensional function `f : X ⇒ A`. -/
@[expose]
def fibreFam (f : ExtFun X A) : SetoidFam A :=
  SetoidFam.mkFam
    (fibreSetoid f)
    (fun α ↦
      { toFun := fun p ↦ ⟨p.1, A.trans p.2 α⟩
        mapEqv := fun h ↦ h })
    (fun _ _ p ↦ X.refl p.1)
    (fun _ p ↦ X.refl p.1)
    (fun _ _ p ↦ X.refl p.1)

@[simp, grind =]
theorem fibreFam_obj (f : ExtFun X A) (a : A.Carrier) :
    (fibreFam f).obj a = fibreSetoid f a :=
  rfl

@[simp, grind =]
theorem fibreFam_tr_fst (f : ExtFun X A) {a a' : A.Carrier} (α : A.Eqv a a')
    (p : (fibreSetoid f a).Carrier) :
    ((SetoidFam.tr (fibreFam f) α).toFun p).1 = p.1 :=
  rfl

end Fibre

end ExtFun

namespace TypeSetoid

/-- Objects of the slice e-category `Std/A`: a domain setoid `dom` equipped with an extensional
map `proj : dom ⇒ A`. -/
structure Slice (A : TypeSetoid.{u}) where
  /-- Domain setoid `X`. -/
  dom : TypeSetoid.{u}
  /-- Projection map `f : X ⇒ A`. -/
  proj : ExtFun dom A

namespace Slice

variable {A : TypeSetoid.{u}}

/-- Morphisms in the slice e-category `Std/A` between `(X, f)` and `(Y, g)`: an extensional map
`hom : X ⇒ Y` together with a commutativity witness `g ∘ hom ≈ f`. -/
structure Hom (P Q : Slice A) where
  /-- Underlying extensional map `X ⇒ Y`. -/
  hom : ExtFun P.dom Q.dom
  /-- Commutativity triangle witness `g ∘ hom ≈ f`. -/
  comm : ExtFun.Eqv (ExtFun.comp Q.proj hom) P.proj

/-- Hom-setoid between two slice objects `P, Q : Std/A`. -/
@[expose]
def homSetoid (P Q : Slice A) : TypeSetoid.{u} where
  Carrier := Hom P Q
  Eqv h₁ h₂ := ExtFun.Eqv h₁.hom h₂.hom
  refl h := ExtFun.eqvRefl h.hom
  symm e := ExtFun.eqvSymm e
  trans e₁ e₂ := ExtFun.eqvTrans e₁ e₂

/-- Identity morphism in `Std/A`. -/
@[expose]
def idHom (P : Slice A) : Hom P P where
  hom := ExtFun.id P.dom
  comm := ExtFun.compId P.proj

/-- Composition of morphisms in `Std/A`. -/
@[expose]
def compHom {P Q R : Slice A} (g : Hom Q R) (f : Hom P Q) : Hom P R where
  hom := ExtFun.comp g.hom f.hom
  comm x := A.trans (g.comm (f.hom.toFun x)) (f.comm x)

end Slice

/-- The slice e-category `Std/A` over a type-valued setoid `A`. -/
@[expose]
def sliceECat (A : TypeSetoid.{u}) : ECategory.{u, u + 1} where
  Obj := Slice A
  Hom := Slice.homSetoid
  id := Slice.idHom
  compFun :=
    { toFun := fun g ↦
        { toFun := fun f ↦ Slice.compHom g f
          mapEqv := fun hf ↦ ExtFun.compCongr (ExtFun.eqvRefl g.hom) hf }
      mapEqv := fun hg f ↦ ExtFun.compCongr hg (ExtFun.eqvRefl f.hom) }
  idComp f := ExtFun.idComp f.hom
  compId f := ExtFun.compId f.hom
  compAssoc k g f := ExtFun.compAssoc k.hom g.hom f.hom

/-- The fibre e-functor `(-)♯ : Std/A → Fam(A)` sending `(X, f)` to `f#`. -/
@[expose]
def sliceToFam (A : TypeSetoid.{u}) :
    EFunctor (sliceECat A) (SetoidFam.eCat A) where
  obj P := P.proj.fibreFam
  map {P Q} :=
    { toFun := fun (h : Slice.Hom P Q) ↦
        ({ app := fun a ↦
             { toFun := fun (p : (P.proj.fibreSetoid a).Carrier) ↦
                 (⟨h.hom.toFun p.1, A.trans (h.comm p.1) p.2⟩ :
                   (Q.proj.fibreSetoid a).Carrier)
               mapEqv := fun hp ↦ h.hom.mapEqv hp }
           naturality := fun _ p ↦ Q.dom.refl (h.hom.toFun p.1) } :
          ENatTrans P.proj.fibreFam Q.proj.fibreFam)
      mapEqv := fun hh _ p ↦ hh p.1 }
  mapId P _ p := P.dom.refl p.1
  mapComp {_ _ R} g f _ p := R.dom.refl (g.hom.toFun (f.hom.toFun p.1))

/-- The total-setoid e-functor `Σ_A : Fam(A) → Std/A` sending `B` to `(Σ_A B, π₁)`. -/
@[expose]
def famToSlice (A : TypeSetoid.{u}) :
    EFunctor (SetoidFam.eCat A) (sliceECat A) where
  obj B := ⟨SetoidFam.sigmaSetoid B, SetoidFam.sigmaFst B⟩
  map {B C} :=
    { toFun := fun (η : ENatTrans B C) ↦
        ({ hom :=
             { toFun := fun (p : (SetoidFam.sigmaSetoid B).Carrier) ↦
                 (⟨p.1, (η.app p.1).toFun p.2⟩ : (SetoidFam.sigmaSetoid C).Carrier)
               mapEqv := fun {p q} h ↦
                 ⟨h.1,
                   (C.obj q.1).trans
                     (η.naturality h.1 p.2)
                     ((η.app q.1).mapEqv h.2)⟩ }
           comm := fun p ↦ A.refl p.1 } :
          Slice.Hom ⟨SetoidFam.sigmaSetoid B, SetoidFam.sigmaFst B⟩
            ⟨SetoidFam.sigmaSetoid C, SetoidFam.sigmaFst C⟩)
      mapEqv := fun {η _} h p ↦
        ⟨A.refl p.1,
          (C.obj p.1).trans
            (SetoidFam.trRefl C p.1 ((η.app p.1).toFun p.2))
            (h p.1 p.2)⟩ }
  mapId B p := ⟨A.refl p.1, SetoidFam.trRefl B p.1 p.2⟩
  mapComp {_ _ D} θ η p :=
    ⟨A.refl p.1, SetoidFam.trRefl D p.1 ((θ.app p.1).toFun ((η.app p.1).toFun p.2))⟩

/-- Unit forward natural transformation `id_{Std/A} ⇒ famToSlice ∘ sliceToFam`. -/
def sliceFamUnitHom (A : TypeSetoid.{u}) :
    ENatTrans (EFunctor.id (sliceECat A)) (EFunctor.comp (famToSlice A) (sliceToFam A)) where
  app P :=
    ({ hom :=
         { toFun := fun (x : P.dom.Carrier) ↦
             (⟨P.proj.toFun x, ⟨x, A.refl (P.proj.toFun x)⟩⟩ :
               (SetoidFam.sigmaSetoid P.proj.fibreFam).Carrier)
           mapEqv := fun hx ↦ ⟨P.proj.mapEqv hx, hx⟩ }
       comm := fun x ↦ A.refl (P.proj.toFun x) } :
      Slice.Hom P ⟨SetoidFam.sigmaSetoid P.proj.fibreFam, SetoidFam.sigmaFst P.proj.fibreFam⟩)
  naturality {_ Q} h x := ⟨A.symm (h.comm x), Q.dom.refl (h.hom.toFun x)⟩

/-- Unit inverse natural transformation `famToSlice ∘ sliceToFam ⇒ id_{Std/A}`. -/
def sliceFamUnitInv (A : TypeSetoid.{u}) :
    ENatTrans (EFunctor.comp (famToSlice A) (sliceToFam A)) (EFunctor.id (sliceECat A)) where
  app P :=
    ({ hom :=
         { toFun := fun (q : (SetoidFam.sigmaSetoid P.proj.fibreFam).Carrier) ↦ q.2.1
           mapEqv := fun hq ↦ hq.2 }
       comm := fun (q : (SetoidFam.sigmaSetoid P.proj.fibreFam).Carrier) ↦ q.2.2 } :
      Slice.Hom ⟨SetoidFam.sigmaSetoid P.proj.fibreFam, SetoidFam.sigmaFst P.proj.fibreFam⟩ P)
  naturality {P Q} (h : Slice.Hom P Q) (q : (SetoidFam.sigmaSetoid P.proj.fibreFam).Carrier) :=
    Q.dom.refl (h.hom.toFun q.2.1)

/-- Counit forward natural transformation `sliceToFam ∘ famToSlice ⇒ id_{Fam(A)}`. -/
def sliceFamCounitHom (A : TypeSetoid.{u}) :
    ENatTrans (EFunctor.comp (sliceToFam A) (famToSlice A)) (EFunctor.id (SetoidFam.eCat A)) where
  app B :=
    ({ app := fun a ↦
         { toFun := fun (q : ((SetoidFam.sigmaFst B).fibreSetoid a).Carrier) ↦
             (SetoidFam.tr B q.2).toFun q.1.2
           mapEqv := fun {q r} hqr ↦
             (B.obj a).trans
               (SetoidFam.trIrrel B q.2 (A.trans hqr.1 r.2) q.1.2)
               ((B.obj a).trans
                 (SetoidFam.trTrans B hqr.1 r.2 q.1.2)
                 ((SetoidFam.tr B r.2).mapEqv hqr.2)) }
       naturality := fun {_ a'} α q ↦
         (B.obj a').symm (SetoidFam.trTrans B q.2 α q.1.2) } :
      ENatTrans (SetoidFam.sigmaFst B).fibreFam B)
  naturality {_ C} η a (q : ((SetoidFam.sigmaFst _).fibreSetoid a).Carrier) :=
    (C.obj a).trans
      ((C.obj a).symm (η.naturality q.2 q.1.2))
      (SetoidFam.trIrrel C q.2 (A.trans (A.refl q.1.1) q.2) ((η.app q.1.1).toFun q.1.2))

/-- Counit inverse natural transformation `id_{Fam(A)} ⇒ sliceToFam ∘ famToSlice`. -/
def sliceFamCounitInv (A : TypeSetoid.{u}) :
    ENatTrans (EFunctor.id (SetoidFam.eCat A)) (EFunctor.comp (sliceToFam A) (famToSlice A)) where
  app B :=
    ({ app := fun a ↦
         { toFun := fun (b : (B.obj a).Carrier) ↦
             (⟨⟨a, b⟩, A.refl a⟩ : ((SetoidFam.sigmaFst B).fibreSetoid a).Carrier)
           mapEqv := fun {b _} hb ↦
             ⟨A.refl a, (B.obj a).trans (SetoidFam.trRefl B a b) hb⟩ }
       naturality := fun {_ a'} α b ↦ ⟨α, (B.obj a').refl ((SetoidFam.tr B α).toFun b)⟩ } :
      ENatTrans B (SetoidFam.sigmaFst B).fibreFam)
  naturality {_ C} η a b :=
    ⟨A.refl a, SetoidFam.trRefl C a ((η.app a).toFun b)⟩

/-- Equivalence of e-categories between the slice category `Std/A` and the category of setoid
families `Fam(A) := Fun(A#, Std)`. -/
def sliceEquivFam (A : TypeSetoid.{u}) :
    EEquivalence (sliceECat A) (SetoidFam.eCat A) where
  functor := sliceToFam A
  inverse := famToSlice A
  unitIso :=
    { hom := sliceFamUnitHom A
      inv := sliceFamUnitInv A
      invHomId := fun P x ↦ P.dom.refl x
      homInvId := fun P (q : (SetoidFam.sigmaSetoid P.proj.fibreFam).Carrier) ↦
        ⟨q.2.2, P.dom.refl q.2.1⟩ }
  counitIso :=
    { hom := sliceFamCounitHom A
      inv := sliceFamCounitInv A
      invHomId := fun B a (q : ((SetoidFam.sigmaFst B).fibreSetoid a).Carrier) ↦
        ⟨A.symm q.2, SetoidFam.trSymmComp B q.2 q.1.2⟩
      homInvId := fun B a (b : (B.obj a).Carrier) ↦ SetoidFam.trRefl B a b }

end TypeSetoid

end PaperLib
