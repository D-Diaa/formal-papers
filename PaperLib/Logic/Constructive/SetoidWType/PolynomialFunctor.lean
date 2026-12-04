module

public import PaperLib.Logic.Constructive.SetoidWType.SetoidFamily

/-!
# Polynomial Endofunctors and Endofunctor Algebras on Setoids

This module formalizes polynomial endofunctors `P_B : Std → Std` associated to setoid families
`B : Fam(A)`, the general notion of polynomial endofunctor (naturally isomorphic to `P_B`),
algebras and algebra morphisms (`PaperLib.EFunctor.Algebra`, `PaperLib.EFunctor.Algebra.Hom`,
`PaperLib.EFunctor.Algebra.homSetoid`), initiality of algebras, Lambek's lemma
(`PaperLib.EFunctor.Algebra.IsInitial.strIso`), and transport of initial algebras across natural
isomorphisms of e-endofunctors (`PaperLib.EFunctor.Algebra.IsInitial.ofNatIso`).

## Main definitions

- `PaperLib.SetoidFam.polySetoid`, `PaperLib.SetoidFam.polyMap`,
  `PaperLib.SetoidFam.polyFunctor`: polynomial endofunctor `P_B : Std → Std` associated to
  `B : Fam(A)`.
- `PaperLib.EFunctor.IsPolynomial`: witness that an endofunctor `F : Std → Std` is naturally
  isomorphic to `P_B` for some `A : Std` and `B : Fam(A)`.
- `PaperLib.EFunctor.Algebra`, `PaperLib.EFunctor.Algebra.Hom`,
  `PaperLib.EFunctor.Algebra.homSetoid`, `PaperLib.EFunctor.Algebra.eCat`,
  `PaperLib.EFunctor.Algebra.IsInitial`: algebras for an endofunctor `F : Std → Std`, their setoid
  of morphisms `Alg_F(s_X, t_Y)`, the e-category of `F`-algebras, and initiality.

## Main results

- `PaperLib.EFunctor.Algebra.IsInitial.strIso`: Lambek's lemma that the structure map of an
  initial `F`-algebra is an isomorphism in `Std`.
- `PaperLib.EFunctor.Algebra.IsInitial.ofNatIso`,
  `PaperLib.EFunctor.IsPolynomial.initialAlgebraOfPoly`: transfer of initial algebras along natural
  isomorphisms `F ≅ G`.

## References

- Nicola Gambino and Martin Hyland, *Wellfounded Trees and Dependent Polynomial Functors*,
  Types for Proofs and Programs (LNCS), Springer (2004), DOI: `10.1007/b98246`.
- Joachim Lambek, *A fixpoint theorem for complete categories*, Mathematische Zeitschrift (1968),
  DOI: `10.1007/bf01110627`.
- Ieke Moerdijk and Erik Palmgren, *Wellfounded trees in categories*, Annals of Pure and Applied
  Logic (2000), DOI: `10.1016/s0168-0072(00)00012-9`.
- Erik Palmgren, *Proof-relevance of families of setoids and identity in type theory*,
  Archive for Mathematical Logic (2011), DOI: `10.1007/s00153-011-0252-9`.
-/

public section

universe u

namespace PaperLib

namespace SetoidFam

section Polynomial

/-- The setoid `P_B X` assigned to `X : Std` by the polynomial functor associated to `B : Fam(A)`:
carrier `Σ a : A, (B a ⇒ X)` and equality `(a, k) ≈ (a', k') := Σ α : a ≈ a', k ≈ k' ∘ B_α`. -/
@[expose]
def polySetoid {A : TypeSetoid.{u}} (B : SetoidFam A) (X : TypeSetoid.{u}) : TypeSetoid.{u} where
  Carrier := Σ a : A.Carrier, ExtFun (B.obj a) X
  Eqv p q := Σ α : A.Eqv p.1 q.1, ExtFun.Eqv p.2 (ExtFun.comp q.2 (tr B α))
  refl p :=
    ⟨A.refl p.1,
      fun b ↦ X.symm (p.2.mapEqv (trRefl B p.1 b))⟩
  symm {_ q} h :=
    ⟨A.symm h.1,
      fun b' ↦
        X.trans
          (q.2.mapEqv ((B.obj q.1).symm (trCompSymm B h.1 b')))
          (X.symm (h.2 ((tr B (A.symm h.1)).toFun b')))⟩
  trans {_ _ r} h₁ h₂ :=
    ⟨A.trans h₁.1 h₂.1,
      fun b ↦
        X.trans
          (h₁.2 b)
          (X.trans
            (h₂.2 ((tr B h₁.1).toFun b))
            (r.2.mapEqv ((B.obj r.1).symm (trTrans B h₁.1 h₂.1 b))))⟩

/-- Action `P_B f : P_B X ⇒ P_B Y` of the polynomial functor on an extensional map `f : X ⇒ Y`. -/
@[expose]
def polyMap {A : TypeSetoid.{u}} (B : SetoidFam A) {X Y : TypeSetoid.{u}} (f : ExtFun X Y) :
    ExtFun (polySetoid B X) (polySetoid B Y) where
  toFun p := ⟨p.1, ExtFun.comp f p.2⟩
  mapEqv h := ⟨h.1, fun b ↦ f.mapEqv (h.2 b)⟩

@[simp, grind =]
theorem polyMap_apply_fst {A : TypeSetoid.{u}} (B : SetoidFam A) {X Y : TypeSetoid.{u}}
    (f : ExtFun X Y) (p : (polySetoid B X).Carrier) :
    ((polyMap B f).toFun p).1 = p.1 :=
  rfl

@[simp, grind =]
theorem polyMap_apply_snd {A : TypeSetoid.{u}} (B : SetoidFam A) {X Y : TypeSetoid.{u}}
    (f : ExtFun X Y) (p : (polySetoid B X).Carrier) :
    ((polyMap B f).toFun p).2 = ExtFun.comp f p.2 :=
  rfl

/-- The polynomial e-endofunctor `P_B : Std → Std` associated to a setoid family `B : Fam(A)`. -/
@[expose]
def polyFunctor {A : TypeSetoid.{u}} (B : SetoidFam A) :
    EFunctor TypeSetoid.stdECat.{u} TypeSetoid.stdECat.{u} where
  obj := polySetoid B
  map {_ Y} :=
    { toFun := polyMap B
      mapEqv := fun {_ f'} hf p ↦
        ⟨A.refl p.1,
          fun b ↦
            Y.trans
              (hf (p.2.toFun b))
              (f'.mapEqv (p.2.mapEqv ((B.obj p.1).symm (trRefl B p.1 b))))⟩ }
  mapId X p :=
    ⟨A.refl p.1, fun b ↦ X.symm (p.2.mapEqv (trRefl B p.1 b))⟩
  mapComp {_ _ Z} g f p :=
    ⟨A.refl p.1,
      fun b ↦ Z.symm (g.mapEqv (f.mapEqv (p.2.mapEqv (trRefl B p.1 b))))⟩

@[simp, grind =]
theorem polyFunctor_obj {A : TypeSetoid.{u}} (B : SetoidFam A) (X : TypeSetoid.{u}) :
    (polyFunctor B).obj X = polySetoid B X :=
  rfl

@[simp, grind =]
theorem polyFunctor_map {A : TypeSetoid.{u}} (B : SetoidFam A) {X Y : TypeSetoid.{u}}
    (f : ExtFun X Y) :
    (polyFunctor B).map.toFun f = polyMap B f :=
  rfl

end Polynomial

end SetoidFam

namespace EFunctor

/-- An endofunctor `F : Std → Std` is polynomial when it is naturally isomorphic to `P_B` for
some setoid `A : Std` and setoid family `B : Fam(A)`. -/
structure IsPolynomial (F : EFunctor TypeSetoid.stdECat.{u} TypeSetoid.stdECat.{u}) where
  /-- Base setoid `A` of node constructors. -/
  base : TypeSetoid.{u}
  /-- Branching setoid family `B : Fam(A)`. -/
  family : SetoidFam base
  /-- Natural isomorphism `F ≅ P_B`. -/
  iso : ENatIso F (SetoidFam.polyFunctor family)

/-- An algebra `(C, str)` for an e-endofunctor `F : Std → Std`. -/
structure Algebra (F : EFunctor TypeSetoid.stdECat.{u} TypeSetoid.stdECat.{u}) where
  /-- Underlying carrier setoid `C : Std`. -/
  carrier : TypeSetoid.{u}
  /-- Algebra structure map `a_C : F C ⇒ C`. -/
  str : ExtFun (F.obj carrier) carrier

namespace Algebra

section Basic

variable {F : EFunctor TypeSetoid.stdECat.{u} TypeSetoid.stdECat.{u}}

/-- An algebra morphism `h : (X, s_X) → (Y, t_Y)` for `F : Std → Std`, consisting of an extensional
map `hom : X ⇒ Y` together with a commutativity witness `hom ∘ s_X ≈ t_Y ∘ F(hom)`. -/
structure Hom (X Y : Algebra F) where
  /-- Underlying extensional map `h : X ⇒ Y`. -/
  hom : ExtFun X.carrier Y.carrier
  /-- Commutativity witness `h ∘ s_X ≈ t_Y ∘ F(h)`. -/
  comm : ExtFun.Eqv (ExtFun.comp hom X.str) (ExtFun.comp Y.str (F.map.toFun hom))

/-- Setoid of algebra morphisms `Alg_F(X, Y)` with carrier `Hom X Y` and equality inherited from
`X.carrier ⇒ Y.carrier`. -/
@[expose]
def homSetoid (X Y : Algebra F) : TypeSetoid.{u} where
  Carrier := Hom X Y
  Eqv h h' := ExtFun.Eqv h.hom h'.hom
  refl h := ExtFun.eqvRefl h.hom
  symm e := ExtFun.eqvSymm e
  trans e₁ e₂ := ExtFun.eqvTrans e₁ e₂

/-- Identity algebra morphism on `X`. -/
@[expose]
def idHom (X : Algebra F) : Hom X X where
  hom := ExtFun.id X.carrier
  comm p :=
    X.carrier.symm (X.str.mapEqv (F.mapId X.carrier p))

/-- Composition of algebra morphisms `g ∘ f`. -/
@[expose]
def compHom {X Y Z : Algebra F} (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  hom := ExtFun.comp g.hom f.hom
  comm p :=
    Z.carrier.trans
      (g.hom.mapEqv (f.comm p))
      (Z.carrier.trans
        (g.comm ((F.map.toFun f.hom).toFun p))
        (Z.str.mapEqv ((F.obj Z.carrier).symm (F.mapComp g.hom f.hom p))))

/-- The e-category of algebras for `F : Std → Std`. -/
@[expose]
def eCat (F : EFunctor TypeSetoid.stdECat.{u} TypeSetoid.stdECat.{u}) :
    ECategory.{u, u + 1} where
  Obj := Algebra F
  Hom := homSetoid
  id := idHom
  compFun {X Y Z} :=
    { toFun := fun (g : Hom Y Z) ↦
        ({ toFun := fun (f : Hom X Y) ↦ compHom g f
           mapEqv := fun hf ↦ ExtFun.compCongr (ExtFun.eqvRefl g.hom) hf } :
          ExtFun (homSetoid X Y) (homSetoid X Z))
      mapEqv := fun hg (f : Hom X Y) ↦ ExtFun.compCongr hg (ExtFun.eqvRefl f.hom) }
  idComp f := ExtFun.idComp f.hom
  compId f := ExtFun.compId f.hom
  compAssoc k g f := ExtFun.compAssoc k.hom g.hom f.hom

/-- An `F`-algebra `W` is initial if for every `F`-algebra `C` there exists an algebra morphism
`h : W → C` unique up to setoid equivalence. -/
@[expose]
def IsInitial (W : Algebra F) : Type (u + 1) :=
  ∀ C : Algebra F, Σ h : Hom W C, ∀ h' : Hom W C, (homSetoid W C).Eqv h h'

/-- Lambek's lemma in `Std`: the structure map `W.str : F W ⇒ W` of an initial `F`-algebra `W`
is an isomorphism of setoids. -/
def IsInitial.strIso {W : Algebra F} (hInit : IsInitial W) :
    ExtFun.Iso (F.obj W.carrier) W.carrier :=
  let FW : Algebra F := ⟨F.obj W.carrier, F.map.toFun W.str⟩
  let u : Hom W FW := (hInit FW).1
  let suHom : Hom W W :=
    { hom := ExtFun.comp W.str u.hom
      comm := fun p ↦
        W.carrier.trans
          (W.str.mapEqv (u.comm p))
          (W.str.mapEqv ((F.obj W.carrier).symm (F.mapComp W.str u.hom p))) }
  have hsu : ExtFun.Eqv suHom.hom (ExtFun.id W.carrier) :=
    ExtFun.eqvTrans ((hInit W).2 suHom |> ExtFun.eqvSymm) ((hInit W).2 (idHom W))
  have hus : ExtFun.Eqv (ExtFun.comp u.hom W.str) (ExtFun.id (F.obj W.carrier)) := fun p ↦
    (F.obj W.carrier).trans
      (u.comm p)
      ((F.obj W.carrier).trans
        ((F.obj W.carrier).symm (F.mapComp W.str u.hom p))
        ((F.obj W.carrier).trans
          ((F.map.mapEqv hsu) p)
          (F.mapId W.carrier p)))
  { hom := W.str
    inv := u.hom
    invCompHom := hus
    homCompInv := hsu }

end Basic

section Transfer

variable {F G : EFunctor TypeSetoid.stdECat.{u} TypeSetoid.stdECat.{u}}

/-- Pullback of a `G`-algebra along a natural transformation `η : F ⇒ G`. -/
@[expose]
def pullbackNatTrans (η : ENatTrans F G) (C : Algebra G) : Algebra F where
  carrier := C.carrier
  str := ExtFun.comp C.str (η.app C.carrier)

/-- Transport an initial `F`-algebra along a natural isomorphism `e : F ≅ G` to obtain an initial
`G`-algebra on the same carrier. -/
def IsInitial.ofNatIso {W : Algebra F} (hInit : IsInitial W) (e : ENatIso F G) :
    IsInitial (pullbackNatTrans e.inv W) := fun C ↦
  let C' : Algebra F := pullbackNatTrans e.hom C
  let u : Hom W C' := (hInit C').1
  let hu := (hInit C').2
  let hG : Hom (pullbackNatTrans e.inv W) C :=
    { hom := u.hom
      comm := fun p ↦
        C.carrier.trans
          (u.comm ((e.inv.app W.carrier).toFun p))
          (C.str.mapEqv
            ((G.obj C.carrier).trans
              ((G.obj C.carrier).symm (e.hom.naturality u.hom ((e.inv.app W.carrier).toFun p)))
              ((G.map.toFun u.hom).mapEqv (e.homInvId W.carrier p)))) }
  ⟨hG, fun h' ↦
    let hF' : Hom W C' :=
      { hom := h'.hom
        comm := fun q ↦
          C.carrier.trans
            (C.carrier.symm
              (h'.hom.mapEqv (W.str.mapEqv (e.invHomId W.carrier q))))
            (C.carrier.trans
              (h'.comm ((e.hom.app W.carrier).toFun q))
              (C.str.mapEqv (e.hom.naturality h'.hom q))) }
    hu hF'⟩

end Transfer

end Algebra

/-- Any polynomial endofunctor `G : Std → Std` inherits an initial algebra as soon as its
underlying `P_B` has an initial algebra. -/
def IsPolynomial.initialAlgebraOfPoly
    {G : EFunctor TypeSetoid.stdECat.{u} TypeSetoid.stdECat.{u}} (hPoly : IsPolynomial G)
    (W : Algebra (SetoidFam.polyFunctor hPoly.family)) (hInit : Algebra.IsInitial W) :
    Σ W_G : Algebra G, Algebra.IsInitial W_G :=
  ⟨Algebra.pullbackNatTrans hPoly.iso.hom W,
    Algebra.IsInitial.ofNatIso hInit hPoly.iso.symm⟩

end EFunctor

end PaperLib
