module

public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.CategoryTheory.Monoidal.SemigroupObj
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Points

/-!
# Functorial Rational Points, Galois Actions, Translations, and Monoid Promotion

Functorial $R$-valued points (`PaperLib.AlgebraicGeometry.Scheme.RatPoint`) of a scheme
$f : S \to \mathrm{Spec}(F)$ over a commutative ring $F$:
1. Canonical equivalences with `Scheme.Hom.ValuedPoint`, `Scheme.Hom.RationalPoint`, slice
   morphisms in `Over (Spec (.of F))`, induced
   `Semigroup`/`CommSemigroup`/`Monoid`/`CommMonoid`/`Group`/`CommGroup` instances, and
   `TauCeti.GroupScheme.algebraPointsFunctor`.
2. Covariant functoriality in the $F$-scheme (`RatPoint.map`, `RatPoint.mapMulHom`) and the
   $F$-algebra (`RatPoint.baseChange`, `RatPoint.baseChangeHom`, `RatPoint.baseChangeMonoidHom`),
   field-extension injectivity, Galois actions, and base-change/pairing universal properties.
3. Left/right translation morphisms (`RatPoint.mulLeft`, `RatPoint.mulRight`), unit translation
   automorphisms (`RatPoint.mulLeftIso`, `RatPoint.mulRightIso`), `MonObj` promotion
   (`RatPoint.toMonObj`), Nullstellensatz closed-point bijections (`RatPoint.equivClosedPoint`),
   and `[Nontrivial]` positive and separation witnesses on $\mathrm{Spec}(\mathbb{Z} \times
   \mathbb{Z})$ over $\mathbb{Z}$.

## Main definitions

- `PaperLib.AlgebraicGeometry.Scheme.RatPoint`, `PaperLib.AlgebraicGeometry.Scheme.RatPoint.hom`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mk`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.equivValuedPoint`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.equivRationalPoint`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.equivOverHom`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulEquivOverHom`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.instCommGroup`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulEquivAlgebraPointsFunctor`: functorial
  $R$-valued points, bridges to slice morphisms and algebra-points functors, and induced
  algebraic structures.
- `PaperLib.AlgebraicGeometry.Scheme.RatPoint.map`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.baseChange`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.baseChangeHom`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.baseChangeMonoidHom`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mapMulHom`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.galoisMulAut`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.galoisActionHom`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.pullbackEquiv`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.pullbackMulEquiv`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.baseChangePullback`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.pairRatPoint`: scheme and algebra functoriality,
  Galois representations, and fiber-product universal properties.
- `PaperLib.AlgebraicGeometry.Scheme.RatPoint.toOverUnitHom`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulLeft`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulRight`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulLeftIso`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulRightIso`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.toMonObj`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.equivClosedPoint`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.fstSpecProdInt`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.sndSpecProdInt`: translation endomorphisms and
  automorphisms, monoid-object promotion, closed-point bijections, and separation witnesses.

## Main results

- `PaperLib.AlgebraicGeometry.Scheme.RatPoint.baseChange_injective_of_field`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.baseChange_galois_ofId`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.galoisMulAut_baseChange_ofId`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.galoisActionHom_baseChange_ofId`: field-extension
  injectivity and Galois invariance of $F$-rational points.
- `PaperLib.AlgebraicGeometry.Scheme.RatPoint.hom_comp_mulLeft`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.hom_comp_mulRight`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulLeft_comp_mulLeft`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulRight_comp_mulRight`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulLeft_comp_mulRight`: composition and
  commutation laws for left and right translations.
- `PaperLib.AlgebraicGeometry.Scheme.RatPoint.isCommMonObj_toMonObj`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.one_eq_of_toMonObj`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.eq_of_mulLeft_eq_id_of_mulRight_eq_id`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.isIso_mulLeft_of_isUnit`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.isIso_mulRight_of_isUnit`: monoid promotion,
  Eckmann--Hilton uniqueness of rational identities, and unit-translation automorphisms.
- `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulLeft_apply_equivClosedPoint`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulRight_apply_equivClosedPoint`: compatibility of
  translations with the Nullstellensatz closed-point bijection over algebraically closed fields.
- `PaperLib.AlgebraicGeometry.Scheme.RatPoint.nontrivial_spec_prod_int`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mul_ne_mul_comm_rightZero_spec_prod_int`,
  `PaperLib.AlgebraicGeometry.Scheme.RatPoint.mulRight_ne_id_rightZero_spec_prod_int`: positive
  `[Nontrivial]` and non-commutativity/sharpness witnesses on $\mathrm{Spec}(\mathbb{Z} \times
  \mathbb{Z})$.

## References

- U. Görtz and T. Wedhorn, *Algebraic Geometry I: Schemes*, Springer, 2020,
  DOI `10.1007/978-3-658-30733-2`, ISBN `978-3-658-30733-2`.
- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. I: Le langage des schémas*,
  Springer, 1971, ISBN `978-3-540-05113-8`.
- R. Hartshorne, *Algebraic Geometry*, Springer, 1977, DOI `10.1007/978-1-4757-3849-0`,
  ISBN `0-387-90244-9`.
- J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, 2017, DOI `10.1017/9781316711736`, ISBN `978-1-107-16748-3`.
- W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer, 1979,
  DOI `10.1007/978-1-4612-6217-6`, ISBN `978-0-387-90421-4`.
-/

public section

namespace PaperLib.AlgebraicGeometry.Scheme

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open PaperLib.CategoryTheory

universe u

attribute [local instance] _root_.CategoryTheory.Over.cartesianMonoidalCategory
  _root_.CategoryTheory.Over.braidedCategory
open scoped PaperLib.CategoryTheory.SemigroupObj _root_.CategoryTheory.MonObj

/-! ### Core Carrier, Canonical Bridges, and Algebraic Structures -/

/-- For a scheme `f : S ⟶ Spec (.of F)` over a commutative ring `F` and a commutative `F`-algebra
`R`, `Scheme.RatPoint f R` is the type of `R`-valued points of `S` over `F`, namely scheme
morphisms `p : Spec (.of R) ⟶ S` commuting with the structure morphisms to `Spec (.of F)`. -/
@[expose]
def RatPoint {F : Type u} [CommRing F] {S : _root_.AlgebraicGeometry.Scheme.{u}}
    (f : S ⟶ Spec (.of F)) (R : Type u) [CommRing R] [Algebra F R] : Type u :=
  {p : Spec (.of R) ⟶ S // p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F R))}

lemma ratPoint_def {F : Type u} [CommRing F] {S : _root_.AlgebraicGeometry.Scheme.{u}}
    (f : S ⟶ Spec (.of F)) (R : Type u) [CommRing R] [Algebra F R] : RatPoint f R =
      {p : Spec (.of R) ⟶ S // p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F R))} := rfl

namespace RatPoint

section AlgebraCarrier

variable {F : Type u} [CommRing F] {S : _root_.AlgebraicGeometry.Scheme.{u}}
  {f : S ⟶ Spec (.of F)} {R : Type u} [CommRing R] [Algebra F R]

/-- The underlying scheme morphism `Spec (.of R) ⟶ S` of an `R`-valued point. -/
@[expose] def hom (p : RatPoint f R) : Spec (.of R) ⟶ S := p.1

lemma hom_def (p : RatPoint f R) : p.hom = p.1 := rfl

@[reassoc (attr := simp), grind =]
lemma hom_comp (p : RatPoint f R) : p.hom ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F R)) := p.2

@[ext] lemma ext {p q : RatPoint f R} (h : p.hom = q.hom) : p = q := Subtype.ext h

/-- Construct an `R`-valued point of `f : S ⟶ Spec (.of F)` from a morphism over `Spec (.of F)`. -/
@[expose] def mk (p : Spec (.of R) ⟶ S)
    (hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F R))) : RatPoint f R := ⟨p, hp⟩

lemma mk_def (p : Spec (.of R) ⟶ S)
    (hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F R))) : mk p hp = ⟨p, hp⟩ := rfl

@[simp, grind =] lemma mk_hom (p : Spec (.of R) ⟶ S)
    (hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F R))) : (mk p hp).hom = p := rfl

@[simp, grind =] lemma eta (p : RatPoint f R) : mk p.hom p.hom_comp = p := rfl

variable (f R) in
/-- Canonical equivalence between `RatPoint f R` and relative valued points
`f.ValuedPoint (Spec.map (CommRingCat.ofHom (algebraMap F R)))`. -/
@[expose] noncomputable def equivValuedPoint :
    RatPoint f R ≃ f.ValuedPoint (Spec.map (CommRingCat.ofHom (algebraMap F R))) :=
  ⟨fun p ↦ Hom.ValuedPoint.mk p.hom p.hom_comp, fun q ↦ mk q.hom q.comp_eq,
    fun _ ↦ ext rfl, fun _ ↦ Hom.ValuedPoint.ext rfl⟩

@[simp, grind =] lemma equivValuedPoint_apply_hom (p : RatPoint f R) :
    (equivValuedPoint f R p).hom = p.hom := rfl

@[simp, grind =] lemma equivValuedPoint_symm_apply_hom
    (q : f.ValuedPoint (Spec.map (CommRingCat.ofHom (algebraMap F R)))) :
    ((equivValuedPoint f R).symm q).hom = q.hom := rfl

variable (f R) in
lemma equivValuedPoint_def : equivValuedPoint f R =
    ⟨fun p ↦ Hom.ValuedPoint.mk p.hom p.hom_comp, fun q ↦ mk q.hom q.comp_eq,
      (equivValuedPoint f R).left_inv, (equivValuedPoint f R).right_inv⟩ := rfl

variable (f R) in
/-- Canonical equivalence between `RatPoint f R` and morphisms in `Over (Spec (.of F))`. -/
@[expose] noncomputable def equivOverHom :
    RatPoint f R ≃ (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F R))) ⟶ Over.mk f) :=
  ⟨fun p ↦ Over.homMk p.hom p.hom_comp, fun m ↦ mk m.left m.w,
    fun _ ↦ ext rfl, fun _ ↦ Over.OverMorphism.ext rfl⟩

lemma equivOverHom_apply (p : RatPoint f R) :
    equivOverHom f R p = Over.homMk p.hom p.hom_comp := rfl

lemma equivOverHom_symm_apply
    (m : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F R))) ⟶ Over.mk f) :
    (equivOverHom f R).symm m = mk m.left m.w := rfl

@[simp, grind =] lemma equivOverHom_apply_left (p : RatPoint f R) :
    (equivOverHom f R p).left = p.hom := rfl

@[simp, grind =] lemma equivOverHom_symm_apply_hom
    (m : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F R))) ⟶ Over.mk f) :
    ((equivOverHom f R).symm m).hom = m.left := rfl

variable (f R) in
lemma equivOverHom_def : equivOverHom f R = ⟨fun p ↦ Over.homMk p.hom p.hom_comp,
    fun m ↦ mk m.left m.w, (equivOverHom f R).left_inv, (equivOverHom f R).right_inv⟩ := rfl

/-- When `Over.mk f` is a semigroup object, `RatPoint f R` inherits a `Semigroup` structure via
convolution in `Over (Spec (.of F))`. -/
noncomputable instance instSemigroup [SemigroupObj (Over.mk f)] :
    Semigroup (RatPoint f R) where
  mul p q := (equivOverHom f R).symm (equivOverHom f R p * equivOverHom f R q)
  mul_assoc p q r := by
    apply (equivOverHom f R).injective
    have h (a b : RatPoint f R) :
        equivOverHom f R ((equivOverHom f R).symm (equivOverHom f R a * equivOverHom f R b)) =
          equivOverHom f R a * equivOverHom f R b := (equivOverHom f R).apply_symm_apply _
    exact ((h _ r).trans (congrArg (· * _) (h p q))).trans
      ((_root_.mul_assoc _ _ _).trans ((congrArg (_ * ·) (h q r).symm).trans (h p _).symm))

@[simp, grind =] lemma equivOverHom_mul [SemigroupObj (Over.mk f)] (p q : RatPoint f R) :
    equivOverHom f R (p * q) = equivOverHom f R p * equivOverHom f R q :=
  (equivOverHom f R).apply_symm_apply _

variable (f R) in
/-- Canonical `MulEquiv` between `RatPoint f R` and morphisms in `Over (Spec (.of F))` when
`Over.mk f` is a semigroup object. -/
@[expose] noncomputable def mulEquivOverHom [SemigroupObj (Over.mk f)] :
    RatPoint f R ≃* (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F R))) ⟶ Over.mk f) :=
  ⟨equivOverHom f R, equivOverHom_mul⟩

@[simp, grind =] lemma mulEquivOverHom_apply [SemigroupObj (Over.mk f)] (p : RatPoint f R) :
    mulEquivOverHom f R p = equivOverHom f R p := rfl

@[simp, grind =] lemma mulEquivOverHom_symm_apply [SemigroupObj (Over.mk f)]
    (m : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F R))) ⟶ Over.mk f) :
    (mulEquivOverHom f R).symm m = (equivOverHom f R).symm m := rfl

@[simp, grind =] lemma equivOverHom_symm_mul [SemigroupObj (Over.mk f)]
    (m n : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F R))) ⟶ Over.mk f) :
    (equivOverHom f R).symm (m * n) = (equivOverHom f R).symm m * (equivOverHom f R).symm n :=
  (mulEquivOverHom f R).symm.map_mul m n

variable (f R) in
lemma mulEquivOverHom_def [SemigroupObj (Over.mk f)] :
    mulEquivOverHom f R = ⟨equivOverHom f R, equivOverHom_mul⟩ := rfl

@[simp, grind =] lemma mul_hom [SemigroupObj (Over.mk f)] (p q : RatPoint f R) :
    (p * q).hom = pullback.lift p.hom q.hom (p.hom_comp.trans q.hom_comp.symm) ≫
      (SemigroupObj.mul (X := Over.mk f)).left := rfl

@[simp, grind =] lemma equivOverHom_ppow [SemigroupObj (Over.mk f)]
    (p : RatPoint f R) (n : ℕ+) :
    equivOverHom f R (Semigroup.ppow p n) = Semigroup.ppow (equivOverHom f R p) n :=
  Semigroup.map_ppow (mulEquivOverHom f R).toMulHom p n

/-- When `Over.mk f` is a commutative semigroup object, `RatPoint f R` is a `CommSemigroup`. -/
noncomputable instance instCommSemigroup [SemigroupObj (Over.mk f)]
    [IsCommSemigroupObj (Over.mk f)] : CommSemigroup (RatPoint f R) where
  mul_comm p q := (equivOverHom f R).injective (by simp only [equivOverHom_mul, mul_comm])

/-- When `Over.mk f` is a monoid object, `RatPoint f R` inherits a `Monoid` structure. -/
noncomputable instance instMonoid [MonObj (Over.mk f)] : Monoid (RatPoint f R) where
  one := (equivOverHom f R).symm 1
  one_mul p := (equivOverHom f R).injective <| (equivOverHom_mul _ _).trans <|
    (congrArg (· * equivOverHom f R p) ((equivOverHom f R).apply_symm_apply 1)).trans (one_mul _)
  mul_one p := (equivOverHom f R).injective <| (equivOverHom_mul _ _).trans <|
    (congrArg (equivOverHom f R p * ·) ((equivOverHom f R).apply_symm_apply 1)).trans (mul_one _)

@[simp, grind =] lemma equivOverHom_one [MonObj (Over.mk f)] :
    equivOverHom f R (1 : RatPoint f R) = 1 := (equivOverHom f R).apply_symm_apply 1

@[simp, grind =] lemma equivOverHom_symm_one [MonObj (Over.mk f)] :
    (equivOverHom f R).symm 1 = (1 : RatPoint f R) := rfl

@[simp, grind =] lemma one_hom [MonObj (Over.mk f)] : (1 : RatPoint f R).hom =
    Spec.map (CommRingCat.ofHom (algebraMap F R)) ≫ (MonObj.one (X := Over.mk f)).left := rfl

/-- When `Over.mk f` is a commutative monoid object, `RatPoint f R` is a `CommMonoid`. -/
noncomputable instance instCommMonoid [MonObj (Over.mk f)] [IsCommMonObj (Over.mk f)] :
    CommMonoid (RatPoint f R) where mul_comm := instCommSemigroup.mul_comm

/-- When `Over.mk f` is a group object, `RatPoint f R` inherits a `Group` structure. -/
noncomputable instance instGroup [GrpObj (Over.mk f)] : Group (RatPoint f R) where
  inv p := (equivOverHom f R).symm (equivOverHom f R p)⁻¹
  inv_mul_cancel p := (equivOverHom f R).injective <| (equivOverHom_mul _ _).trans <|
    ((congrArg (· * equivOverHom f R p) ((equivOverHom f R).apply_symm_apply _)).trans
      (inv_mul_cancel _)).trans equivOverHom_one.symm

@[simp, grind =] lemma equivOverHom_inv [GrpObj (Over.mk f)] (p : RatPoint f R) :
    equivOverHom f R p⁻¹ = (equivOverHom f R p)⁻¹ := (equivOverHom f R).apply_symm_apply _

@[simp, grind =] lemma equivOverHom_symm_inv [GrpObj (Over.mk f)]
    (m : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F R))) ⟶ Over.mk f) :
    (equivOverHom f R).symm m⁻¹ = ((equivOverHom f R).symm m)⁻¹ :=
  (mulEquivOverHom f R).symm.map_inv m

@[simp, grind =] lemma inv_hom [GrpObj (Over.mk f)] (p : RatPoint f R) :
    p⁻¹.hom = p.hom ≫ (GrpObj.inv (X := Over.mk f)).left := rfl

/-- When `Over.mk f` is a commutative group object, `RatPoint f R` is a `CommGroup`. -/
noncomputable instance instCommGroup [GrpObj (Over.mk f)] [IsCommMonObj (Over.mk f)] :
    CommGroup (RatPoint f R) where
  mul_comm := instCommSemigroup.mul_comm

variable (f R) in
/-- When `Over.mk f` is a group object in `Over (Spec (.of F))`, `RatPoint f R` is canonically
multiplicatively isomorphic to `(TauCeti.GroupScheme.algebraPointsFunctor F (Grp.mk (Over.mk f)))`
evaluated at `CommAlgCat.of F R`. -/
@[expose] noncomputable def mulEquivAlgebraPointsFunctor [GrpObj (Over.mk f)] :
    RatPoint f R ≃*
      ((TauCeti.GroupScheme.algebraPointsFunctor F (Grp.mk (Over.mk f))).obj
        (CommAlgCat.of F R)) :=
  ⟨⟨fun p ↦ Over.homMk p.hom p.hom_comp, fun m ↦ mk m.left m.w,
    fun _ ↦ ext rfl, fun _ ↦ Over.OverMorphism.ext rfl⟩,
    fun p q ↦ Over.OverMorphism.ext (mul_hom p q)⟩

/- Note: `TauCeti.GroupScheme.algebraPointsFunctor` is a reducible `abbrev` for a functor
composition, so `dsimp` simplifies its `.obj` application and prevents `@[simp]` (`simpNF`) on
the next two lemmas. -/
@[grind =] lemma mulEquivAlgebraPointsFunctor_apply_left [GrpObj (Over.mk f)]
    (p : RatPoint f R) : (mulEquivAlgebraPointsFunctor f R p).left = p.hom := rfl

@[grind =] lemma mulEquivAlgebraPointsFunctor_symm_apply_hom [GrpObj (Over.mk f)]
    (m : ((TauCeti.GroupScheme.algebraPointsFunctor F (Grp.mk (Over.mk f))).obj
      (CommAlgCat.of F R))) :
    ((mulEquivAlgebraPointsFunctor f R).symm m).hom = m.left := rfl

variable (f R) in
lemma mulEquivAlgebraPointsFunctor_def [GrpObj (Over.mk f)] : mulEquivAlgebraPointsFunctor f R =
    ⟨(mulEquivAlgebraPointsFunctor f R).toEquiv,
      (mulEquivAlgebraPointsFunctor f R).map_mul'⟩ := rfl

end AlgebraCarrier

section FieldRationalPointBridge

variable {F : Type u} [CommRing F] {S : Scheme.{u}} (f : S ⟶ Spec (.of F))
  (L : Type u) [Field L] [Algebra F L]

/-- Canonical equivalence between `RatPoint f L` and `f.RationalPoint L` for a field `L` over
`F`. -/
@[expose] noncomputable def equivRationalPoint : RatPoint f L ≃ f.RationalPoint L :=
  ⟨fun p ↦ Hom.RationalPoint.mk p.hom p.hom_comp, fun q ↦ mk q.hom q.comp_eq,
    fun _ ↦ ext rfl, fun _ ↦ Hom.RationalPoint.ext rfl⟩

@[simp, grind =] lemma equivRationalPoint_apply_hom (p : RatPoint f L) :
    (equivRationalPoint f L p).hom = p.hom := rfl

@[simp, grind =] lemma equivRationalPoint_symm_apply_hom (q : f.RationalPoint L) :
    ((equivRationalPoint f L).symm q).hom = q.hom := rfl

lemma equivRationalPoint_def : equivRationalPoint f L =
    ⟨fun p ↦ Hom.RationalPoint.mk p.hom p.hom_comp, fun q ↦ mk q.hom q.comp_eq,
      (equivRationalPoint f L).left_inv, (equivRationalPoint f L).right_inv⟩ := rfl

end FieldRationalPointBridge

/-! ### Functoriality, Scalar Extension, Galois Action, Pullbacks, and Pairing -/

section MapAndBaseChange

variable {F : Type u} [CommRing F] {S X Y Z : Scheme.{u}} {f : S ⟶ Spec (.of F)}
  {fX : X ⟶ Spec (.of F)} {fY : Y ⟶ Spec (.of F)} {fZ : Z ⟶ Spec (.of F)}
  {R : Type u} [CommRing R] [Algebra F R]

/-- Covariant pushforward of an `R`-valued point `p : RatPoint fX R` along an `F`-scheme morphism
`g : X ⟶ Y` satisfying `g ≫ fY = fX`. -/
@[expose] noncomputable def map (p : RatPoint fX R) (g : X ⟶ Y) (hg : g ≫ fY = fX) :
    RatPoint fY R :=
  mk (p.hom ≫ g) (by rw [Category.assoc, hg, p.hom_comp])

lemma map_def (p : RatPoint fX R) (g : X ⟶ Y) (hg : g ≫ fY = fX) :
    p.map g hg = mk (p.hom ≫ g) (by rw [Category.assoc, hg, p.hom_comp]) := rfl

@[simp, grind =] lemma map_hom (p : RatPoint fX R) (g : X ⟶ Y) (hg : g ≫ fY = fX) :
    (p.map g hg).hom = p.hom ≫ g := rfl

@[simp, grind =] lemma map_id (p : RatPoint fX R) : p.map (𝟙 X) (Category.id_comp fX) = p :=
  ext (Category.comp_id p.hom)

@[simp, grind =] lemma map_comp (p : RatPoint fX R) (g : X ⟶ Y) (hg : g ≫ fY = fX)
    (h : Y ⟶ Z) (hh : h ≫ fZ = fY) :
    (p.map g hg).map h hh = p.map (g ≫ h) (by rw [Category.assoc, hh, hg]) :=
  ext (Category.assoc p.hom g h)

/-- Functorial extension of scalars on `RatPoint` along an `F`-algebra homomorphism
`φ : R →ₐ[F] R'`. -/
@[expose] noncomputable def baseChange {R' : Type u} [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (p : RatPoint f R) : RatPoint f R' :=
  mk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ p.hom) (by
    rw [Category.assoc, p.hom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact φ.comp_algebraMap)

lemma baseChange_def {R' : Type u} [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (p : RatPoint f R) : baseChange φ p =
      mk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ p.hom) (baseChange φ p).hom_comp := rfl

@[simp, grind =] lemma baseChange_hom {R' : Type u} [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (p : RatPoint f R) : (baseChange φ p).hom = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ p.hom :=
  rfl

@[simp, grind =] lemma baseChange_id (p : RatPoint f R) : baseChange (AlgHom.id F R) p = p := by
  apply ext; have hid : (AlgHom.id F R).toRingHom = RingHom.id R := rfl
  rw [baseChange_hom, hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

@[simp, grind =] lemma baseChange_comp {R' R'' : Type u} [CommRing R'] [Algebra F R']
    [CommRing R''] [Algebra F R''] (ψ : R' →ₐ[F] R'') (φ : R →ₐ[F] R') (p : RatPoint f R) :
    baseChange (ψ.comp φ) p = baseChange ψ (baseChange φ p) := by
  apply ext; have hcomp : (ψ.comp φ).toRingHom = ψ.toRingHom.comp φ.toRingHom := rfl
  rw [baseChange_hom, baseChange_hom, baseChange_hom, hcomp, CommRingCat.ofHom_comp,
    Spec.map_comp, Category.assoc]

@[simp, grind =] lemma baseChange_map {R' : Type u} [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (p : RatPoint fX R) (g : X ⟶ Y) (hg : g ≫ fY = fX) :
    baseChange φ (p.map g hg) = (baseChange φ p).map g hg := by ext; simp

/-- Functorial `MulHom` on `RatPoint` induced by `φ : R →ₐ[F] R'` when `Over.mk f` is a semigroup
object. -/
@[expose, simps] noncomputable def baseChangeHom [SemigroupObj (Over.mk f)]
    {R' : Type u} [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R') :
    RatPoint f R →ₙ* RatPoint f R' where
  toFun := baseChange φ
  map_mul' p q := by
    let gOver : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F R'))) ⟶
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F R))) :=
      Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom))
        (by dsimp; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact φ.comp_algebraMap)
    apply (equivOverHom f R').injective
    have hcomp : ∀ r : RatPoint f R,
        equivOverHom f R' (baseChange φ r) = gOver ≫ equivOverHom f R r :=
      fun _ ↦ Over.OverMorphism.ext rfl
    rw [hcomp (p * q), equivOverHom_mul, equivOverHom_mul, hcomp p, hcomp q, SemigroupObj.comp_mul]

lemma baseChangeHom_def [SemigroupObj (Over.mk f)]
    {R' : Type u} [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R') :
    baseChangeHom (f := f) φ = ⟨baseChange φ, (baseChangeHom (f := f) φ).map_mul'⟩ := rfl

@[simp, grind =] lemma baseChangeHom_id [SemigroupObj (Over.mk f)] :
    baseChangeHom (f := f) (AlgHom.id F R) = MulHom.id (RatPoint f R) := by ext p; simp

@[simp, grind =] lemma baseChangeHom_comp [SemigroupObj (Over.mk f)]
    {R' R'' : Type u} [CommRing R'] [Algebra F R'] [CommRing R''] [Algebra F R'']
    (ψ : R' →ₐ[F] R'') (φ : R →ₐ[F] R') : baseChangeHom (f := f) (ψ.comp φ) =
      (baseChangeHom (f := f) ψ).comp (baseChangeHom (f := f) φ) := by ext p; simp

@[simp, grind =] lemma baseChange_mul [SemigroupObj (Over.mk f)] {R' : Type u} [CommRing R']
    [Algebra F R'] (φ : R →ₐ[F] R') (p q : RatPoint f R) :
    baseChange φ (p * q) = baseChange φ p * baseChange φ q :=
  (baseChangeHom (f := f) φ).map_mul p q

@[simp, grind =] lemma baseChange_one [MonObj (Over.mk f)] {R' : Type u} [CommRing R']
    [Algebra F R'] (φ : R →ₐ[F] R') : baseChange φ (1 : RatPoint f R) = 1 := by
  apply ext
  rw [baseChange_hom, one_hom, one_hom, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3; exact φ.comp_algebraMap

/-- Functorial `MonoidHom` on `RatPoint` induced by `φ : R →ₐ[F] R'` when `Over.mk f` is a monoid
object. -/
@[expose] noncomputable def baseChangeMonoidHom [MonObj (Over.mk f)] {R' : Type u} [CommRing R']
    [Algebra F R'] (φ : R →ₐ[F] R') : RatPoint f R →* RatPoint f R' :=
  ⟨⟨baseChange φ, baseChange_one φ⟩, (baseChangeHom (f := f) φ).map_mul'⟩

@[simp, grind =] lemma baseChangeMonoidHom_apply [MonObj (Over.mk f)] {R' : Type u} [CommRing R']
    [Algebra F R'] (φ : R →ₐ[F] R') (p : RatPoint f R) :
    baseChangeMonoidHom (f := f) φ p = baseChange φ p := rfl

lemma baseChangeMonoidHom_def [MonObj (Over.mk f)] {R' : Type u} [CommRing R'] [Algebra F R']
    (φ : R →ₐ[F] R') : baseChangeMonoidHom (f := f) φ =
      ⟨⟨baseChange φ, baseChange_one φ⟩, (baseChangeHom (f := f) φ).map_mul'⟩ := rfl

@[simp, grind =] lemma baseChangeMonoidHom_id [MonObj (Over.mk f)] :
    baseChangeMonoidHom (f := f) (AlgHom.id F R) = MonoidHom.id (RatPoint f R) := by ext p; simp

@[simp, grind =] lemma baseChangeMonoidHom_comp [MonObj (Over.mk f)] {R' R'' : Type u}
    [CommRing R'] [CommRing R''] [Algebra F R'] [Algebra F R'']
    (ψ : R' →ₐ[F] R'') (φ : R →ₐ[F] R') : baseChangeMonoidHom (f := f) (ψ.comp φ) =
      (baseChangeMonoidHom (f := f) ψ).comp (baseChangeMonoidHom (f := f) φ) := by ext p; simp

variable (R) in
/-- Covariant pushforward of `R`-valued points as a `MulHom` along a morphism of semigroup objects
`h : Over.mk f ⟶ Over.mk f'`. -/
@[expose] noncomputable def mapMulHom {S' : Scheme.{u}} {f' : S' ⟶ Spec (.of F)}
    [SemigroupObj (Over.mk f)] [SemigroupObj (Over.mk f')]
    (h : Over.mk f ⟶ Over.mk f') [IsSemigroupHom h] : RatPoint f R →ₙ* RatPoint f' R where
  toFun p := p.map h.left (Over.w h)
  map_mul' p q := by
    apply (equivOverHom f' R).injective
    have hcomp : ∀ r : RatPoint f R,
        equivOverHom f' R (r.map h.left (Over.w h)) = equivOverHom f R r ≫ h :=
      fun _ ↦ Over.OverMorphism.ext rfl
    rw [hcomp (p * q), equivOverHom_mul, equivOverHom_mul, hcomp p, hcomp q, SemigroupObj.mul_comp]

@[simp, grind =] lemma mapMulHom_apply {S' : Scheme.{u}} {f' : S' ⟶ Spec (.of F)}
    [SemigroupObj (Over.mk f)] [SemigroupObj (Over.mk f')]
    (h : Over.mk f ⟶ Over.mk f') [IsSemigroupHom h] (p : RatPoint f R) :
    mapMulHom R h p = p.map h.left (Over.w h) := rfl

@[grind =] lemma mapMulHom_hom {S' : Scheme.{u}} {f' : S' ⟶ Spec (.of F)}
    [SemigroupObj (Over.mk f)] [SemigroupObj (Over.mk f')]
    (h : Over.mk f ⟶ Over.mk f') [IsSemigroupHom h] (p : RatPoint f R) :
    (mapMulHom R h p).hom = p.hom ≫ h.left := rfl

variable (R) in
lemma mapMulHom_def {S' : Scheme.{u}} {f' : S' ⟶ Spec (.of F)}
    [SemigroupObj (Over.mk f)] [SemigroupObj (Over.mk f')]
    (h : Over.mk f ⟶ Over.mk f') [IsSemigroupHom h] :
    mapMulHom R h = ⟨(mapMulHom R h).toFun, (mapMulHom R h).map_mul'⟩ := rfl

@[simp, grind =] lemma mapMulHom_id [SemigroupObj (Over.mk f)] :
    mapMulHom R (𝟙 (Over.mk f)) = MulHom.id (RatPoint f R) := by ext p; simp

@[simp, grind =] lemma mapMulHom_comp {S' S'' : Scheme.{u}} {f' : S' ⟶ Spec (.of F)}
    {f'' : S'' ⟶ Spec (.of F)} [SemigroupObj (Over.mk f)] [SemigroupObj (Over.mk f')]
    [SemigroupObj (Over.mk f'')] (h₁ : Over.mk f ⟶ Over.mk f') (h₂ : Over.mk f' ⟶ Over.mk f'')
    [IsSemigroupHom h₁] [IsSemigroupHom h₂] :
    mapMulHom R (h₁ ≫ h₂) = (mapMulHom R h₂).comp (mapMulHom R h₁) := by ext p; simp

end MapAndBaseChange

section FieldInjectivityAndGalois

/-- For any field extension `K / F` and any `F`-scheme `f : S ⟶ Spec (.of F)`, scalar extension
`RatPoint f F → RatPoint f K` along `Algebra.ofId F K` is injective. -/
theorem baseChange_injective_of_field {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S : Scheme.{u}} (f : S ⟶ Spec (.of F)) :
    Function.Injective (baseChange (f := f) (Algebra.ofId F K)) := by
  intro p q hpq; apply ext
  let g : Spec (.of K) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F K))
  have hg : Epi g := Flat.epi_of_flat_of_surjective g
  have hofId : (Algebra.ofId F K).toRingHom = algebraMap F K := rfl
  exact (cancel_epi g).mp (by simpa only [baseChange_hom, hofId] using congrArg hom hpq)

/-- For any commutative `F`-algebra `K` and any `F`-scheme `f : S ⟶ Spec (.of F)`, every
`F`-algebra automorphism `σ : K ≃ₐ[F] K` fixes every point in the image of
`RatPoint f F → RatPoint f K` (without requiring a semigroup structure on `Over.mk f`). -/
@[simp, grind =] theorem baseChange_galois_ofId {F K : Type u} [CommRing F] [CommRing K]
    [Algebra F K] {S : Scheme.{u}} {f : S ⟶ Spec (.of F)} (σ : K ≃ₐ[F] K) (p : RatPoint f F) :
    baseChange σ.toAlgHom (baseChange (Algebra.ofId F K) p) =
      baseChange (Algebra.ofId F K) p := by
  have hσ : σ.toAlgHom.comp (Algebra.ofId F K) = Algebra.ofId F K := AlgHom.ext σ.commutes
  rw [← baseChange_comp, hσ]

variable {F K : Type u} [CommRing F] [CommRing K] [Algebra F K]
  {S : Scheme.{u}} {f : S ⟶ Spec (.of F)} [SemigroupObj (Over.mk f)]

/-- Action of an `F`-algebra automorphism `σ : K ≃ₐ[F] K` on `RatPoint f K` as a `MulAut`. -/
@[expose] noncomputable def galoisMulAut (σ : K ≃ₐ[F] K) : MulAut (RatPoint f K) where
  toFun := baseChangeHom (f := f) σ.toAlgHom
  invFun := baseChangeHom (f := f) σ.symm.toAlgHom
  left_inv p := by simp only [baseChangeHom_apply, ← baseChange_comp, AlgEquiv.symm_comp,
    baseChange_id]
  right_inv p := by simp only [baseChangeHom_apply, ← baseChange_comp, AlgEquiv.comp_symm,
    baseChange_id]
  map_mul' := (baseChangeHom (f := f) σ.toAlgHom).map_mul'

@[simp, grind =] lemma galoisMulAut_apply (σ : K ≃ₐ[F] K) (p : RatPoint f K) :
    galoisMulAut (f := f) σ p = baseChange σ.toAlgHom p := rfl

@[simp, grind =] lemma galoisMulAut_symm_apply (σ : K ≃ₐ[F] K) (p : RatPoint f K) :
    (galoisMulAut (f := f) σ).symm p = baseChange σ.symm.toAlgHom p := rfl

lemma galoisMulAut_def (σ : K ≃ₐ[F] K) : galoisMulAut (f := f) σ =
    ⟨(galoisMulAut (f := f) σ).toEquiv, (baseChangeHom (f := f) σ.toAlgHom).map_mul'⟩ := rfl

variable (K) in
/-- Covariant group homomorphism `(K ≃ₐ[F] K) →* MulAut (RatPoint f K)` via `σ ↦ galoisMulAut σ`. -/
@[expose, simps] noncomputable def galoisActionHom : (K ≃ₐ[F] K) →* MulAut (RatPoint f K) where
  toFun σ := galoisMulAut (f := f) σ
  map_one' := by
    ext p : 1; have h1 : (1 : K ≃ₐ[F] K).toAlgHom = AlgHom.id F K := rfl
    simp only [galoisMulAut_apply, h1, baseChange_id, MulAut.one_apply]
  map_mul' σ τ := by
    ext p : 1; have hmul : (σ * τ).toAlgHom = σ.toAlgHom.comp τ.toAlgHom := rfl
    simp only [galoisMulAut_apply, hmul, baseChange_comp, MulAut.mul_apply]

variable (K) in
lemma galoisActionHom_def : galoisActionHom (f := f) K =
    ⟨⟨fun σ ↦ galoisMulAut (f := f) σ, (galoisActionHom (f := f) K).map_one'⟩,
      (galoisActionHom (f := f) K).map_mul'⟩ := rfl

/-- For a semigroup scheme `[SemigroupObj (Over.mk f)]`, every `F`-algebra automorphism
`σ : K ≃ₐ[F] K` fixes every point in the image of `RatPoint f F → RatPoint f K` under
`galoisMulAut`. -/
@[grind =] theorem galoisMulAut_baseChange_ofId (σ : K ≃ₐ[F] K) (p : RatPoint f F) :
    galoisMulAut (f := f) σ (baseChange (Algebra.ofId F K) p) = baseChange (Algebra.ofId F K) p :=
  baseChange_galois_ofId σ p

/-- For a semigroup scheme `[SemigroupObj (Over.mk f)]`, under `galoisActionHom`, every
`F`-algebra automorphism `σ : K ≃ₐ[F] K` fixes the image of `F`-rational points in
`RatPoint f K`. -/
@[grind =] theorem galoisActionHom_baseChange_ofId (σ : K ≃ₐ[F] K) (p : RatPoint f F) :
    galoisActionHom (f := f) K σ (baseChange (Algebra.ofId F K) p) =
      baseChange (Algebra.ofId F K) p := galoisMulAut_baseChange_ofId σ p

end FieldInjectivityAndGalois

section Pullbacks

variable {F K R : Type u} [CommRing F] [CommRing K] [CommRing R]
  [Algebra F K] [Algebra K R] [Algebra F R] [IsScalarTower F K R]
  {S : Scheme.{u}} (f : S ⟶ Spec (.of F))

/-- Universal property of base change on rational points: for a scalar tower `IsScalarTower F K R`,
`R`-valued points of `S ×_{Spec F} Spec K` over `K` correspond canonically to `R`-valued points of
`S` over `F`. -/
@[expose] noncomputable def pullbackEquiv :
    RatPoint (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) R ≃ RatPoint f R where
  toFun p := mk (p.hom ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, p.hom_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq F K R])
  invFun q := mk (pullback.lift q.hom (Spec.map (CommRingCat.ofHom (algebraMap K R))) (by
    rw [q.hom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq F K R])) (pullback.lift_snd _ _ _)
  left_inv p := ext <| pullback.hom_ext (by simp) (by simp)
  right_inv q := ext (by simp)

@[simp, grind =] lemma pullbackEquiv_hom
    (p : RatPoint (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) R) :
    (pullbackEquiv (F := F) (K := K) (R := R) f p).hom =
      p.hom ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap F K))) := rfl

@[reassoc (attr := simp), grind =] lemma pullbackEquiv_symm_hom_fst (q : RatPoint f R) :
    ((pullbackEquiv (F := F) (K := K) (R := R) f).symm q).hom ≫
        pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap F K))) = q.hom :=
  pullback.lift_fst _ _ _

lemma pullbackEquiv_def : pullbackEquiv (F := F) (K := K) (R := R) f =
    ⟨(pullbackEquiv (F := F) (K := K) (R := R) f).toFun,
      (pullbackEquiv (F := F) (K := K) (R := R) f).invFun,
      (pullbackEquiv (F := F) (K := K) (R := R) f).left_inv,
      (pullbackEquiv (F := F) (K := K) (R := R) f).right_inv⟩ := rfl

/-- Semigroup isomorphism between `R`-valued points of `S ×_{Spec F} Spec K` over `K` and
`R`-valued points of `S` over `F` when `Over.mk f` is a semigroup object. -/
@[expose] noncomputable def pullbackMulEquiv [SemigroupObj (Over.mk f)] :
    RatPoint (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) R ≃*
      RatPoint f R where
  toEquiv := pullbackEquiv (F := F) (K := K) (R := R) f
  map_mul' p q := ext <| by
    rw [Equiv.toFun_as_coe, pullbackEquiv_hom, mul_hom, mul_hom, Category.assoc,
      Over.semigroupObjMkPullbackSnd_mul_left_fst, ← Category.assoc]
    congr 1; exact pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        pullbackEquiv_hom])
      (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
        pullbackEquiv_hom])

@[simp, grind =] lemma pullbackMulEquiv_apply [SemigroupObj (Over.mk f)]
    (p : RatPoint (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) R) :
    pullbackMulEquiv (F := F) (K := K) (R := R) f p =
      pullbackEquiv (F := F) (K := K) (R := R) f p := rfl

@[simp, grind =] lemma pullbackMulEquiv_symm_apply [SemigroupObj (Over.mk f)] (q : RatPoint f R) :
    (pullbackMulEquiv (F := F) (K := K) (R := R) f).symm q =
      (pullbackEquiv (F := F) (K := K) (R := R) f).symm q := rfl

@[simp, grind =] lemma pullbackEquiv_mul [SemigroupObj (Over.mk f)]
    (p q : RatPoint (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) R) :
    pullbackEquiv (F := F) (K := K) (R := R) f (p * q) =
      pullbackEquiv (F := F) (K := K) (R := R) f p *
        pullbackEquiv (F := F) (K := K) (R := R) f q :=
  (pullbackMulEquiv (F := F) (K := K) (R := R) f).map_mul p q

@[simp, grind =] lemma pullbackEquiv_symm_mul [SemigroupObj (Over.mk f)]
    (q₁ q₂ : RatPoint f R) :
    (pullbackEquiv (F := F) (K := K) (R := R) f).symm (q₁ * q₂) =
      (pullbackEquiv (F := F) (K := K) (R := R) f).symm q₁ *
        (pullbackEquiv (F := F) (K := K) (R := R) f).symm q₂ :=
  (pullbackMulEquiv (F := F) (K := K) (R := R) f).symm.map_mul q₁ q₂

lemma pullbackMulEquiv_def [SemigroupObj (Over.mk f)] :
    pullbackMulEquiv (F := F) (K := K) (R := R) f =
      ⟨pullbackEquiv (F := F) (K := K) (R := R) f,
        (pullbackMulEquiv (F := F) (K := K) (R := R) f).map_mul'⟩ := rfl

/-- Under `Over.monObjMkPullbackSnd`, the base-change equivalence `pullbackEquiv f` preserves the
neutral element `1`. -/
lemma pullbackEquiv_one [MonObj (Over.mk f)] :
    let : MonObj (Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K))))) :=
      Over.monObjMkPullbackSnd
    pullbackEquiv (F := F) (K := K) (R := R) f 1 = (1 : RatPoint f R) := by
  let : MonObj (Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K))))) :=
    Over.monObjMkPullbackSnd
  exact MulEquiv.map_one (pullbackMulEquiv (F := F) (K := K) (R := R) f)

end Pullbacks

section BaseChangePullbackAndPairing

variable {F : Type u} [CommRing F] (K : Type u) [CommRing K] [Algebra F K]
  {X Y : Scheme.{u}} {f : X ⟶ Spec (.of F)} {f' : Y ⟶ Spec (.of F)}

/-- Base change of an `F`-rational point `q : RatPoint f F` to a `K`-valued point of the
base-changed scheme `X ×_{Spec F} Spec K` over `Spec K`. -/
@[expose] noncomputable def baseChangePullback (q : RatPoint f F) :
    RatPoint (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) K :=
  (pullbackEquiv (F := F) (K := K) (R := K) f).symm (baseChange (Algebra.ofId F K) q)

lemma baseChangePullback_def (q : RatPoint f F) : baseChangePullback K q =
    (pullbackEquiv (F := F) (K := K) (R := K) f).symm (baseChange (Algebra.ofId F K) q) := rfl

@[reassoc (attr := simp), grind =] lemma baseChangePullback_hom_fst (q : RatPoint f F) :
    (baseChangePullback K q).hom ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap F K))) =
      Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ q.hom := by
  rw [baseChangePullback_def, pullbackEquiv_symm_hom_fst, baseChange_hom]; rfl

@[simp, grind =] lemma pullbackEquiv_baseChangePullback (q : RatPoint f F) :
    pullbackEquiv (F := F) (K := K) (R := K) f (baseChangePullback K q) =
      baseChange (Algebra.ofId F K) q :=
  (pullbackEquiv (F := F) (K := K) (R := K) f).apply_symm_apply _

@[simp, grind =] lemma baseChangePullback_mul [SemigroupObj (Over.mk f)] (q₁ q₂ : RatPoint f F) :
    baseChangePullback K (q₁ * q₂) = baseChangePullback K q₁ * baseChangePullback K q₂ := by
  rw [baseChangePullback_def, baseChange_mul, pullbackEquiv_symm_mul, ← baseChangePullback_def,
    ← baseChangePullback_def]

@[simp, grind =] lemma baseChangePullback_ppow [SemigroupObj (Over.mk f)]
    (q : RatPoint f F) (n : ℕ+) :
    baseChangePullback K (Semigroup.ppow q n) =
      Semigroup.ppow (baseChangePullback K q) n := by
  induction n using PNat.recOn with
  | one => rw [Semigroup.ppow_one, Semigroup.ppow_one]
  | succ k ih =>
    rw [Semigroup.ppow_succ, baseChangePullback_mul, ih, Semigroup.ppow_succ]

/-- Pair two `R`-valued points `q₁ : RatPoint f R` and `q₂ : RatPoint f' R` into an `R`-valued
point of the fiber product `X ×_{Spec F} Y`. -/
@[expose] noncomputable def pairRatPoint {R : Type u} [CommRing R] [Algebra F R]
    (q₁ : RatPoint f R) (q₂ : RatPoint f' R) : RatPoint (pullback.fst f f' ≫ f) R :=
  mk (pullback.lift q₁.hom q₂.hom (q₁.hom_comp.trans q₂.hom_comp.symm))
    (by rw [pullback.lift_fst_assoc, q₁.hom_comp])

lemma pairRatPoint_def {R : Type u} [CommRing R] [Algebra F R]
    (q₁ : RatPoint f R) (q₂ : RatPoint f' R) :
    pairRatPoint q₁ q₂ = mk (pullback.lift q₁.hom q₂.hom (q₁.hom_comp.trans q₂.hom_comp.symm))
      (pairRatPoint q₁ q₂).hom_comp := rfl

@[reassoc (attr := simp), grind =] lemma pairRatPoint_hom_fst {R : Type u} [CommRing R]
    [Algebra F R] (q₁ : RatPoint f R) (q₂ : RatPoint f' R) :
    (pairRatPoint q₁ q₂).hom ≫ pullback.fst f f' = q₁.hom := pullback.lift_fst _ _ _

@[reassoc (attr := simp), grind =] lemma pairRatPoint_hom_snd {R : Type u} [CommRing R]
    [Algebra F R] (q₁ : RatPoint f R) (q₂ : RatPoint f' R) :
    (pairRatPoint q₁ q₂).hom ≫ pullback.snd f f' = q₂.hom := pullback.lift_snd _ _ _

end BaseChangePullbackAndPairing

/-! ### Translations, Monoid Promotion, and Nullstellensatz Closed-Point Bijection -/

section TranslationsAndPromotion

variable {F : Type u} [CommRing F] {S : Scheme.{u}} {f : S ⟶ Spec (.of F)}

/-- Morphism `𝟙_ (Over (Spec (.of F))) ⟶ Over.mk f` induced by an `F`-rational point `x`. -/
@[expose] noncomputable def toOverUnitHom (x : RatPoint f F) :
    𝟙_ (Over (Spec (.of F))) ⟶ Over.mk f :=
  Over.homMk (U := Over.mk (𝟙 (Spec (.of F)))) (V := Over.mk f) x.hom (x.hom_comp.trans (by
    have h : algebraMap F F = RingHom.id F := rfl
    rw [h, CommRingCat.ofHom_id, Spec.map_id]; rfl))

lemma toOverUnitHom_def (x : RatPoint f F) : toOverUnitHom x =
    Over.homMk (U := Over.mk (𝟙 (Spec (.of F)))) (V := Over.mk f) x.hom (toOverUnitHom x).w := rfl

@[simp, grind =] lemma toOverUnitHom_left (x : RatPoint f F) : (toOverUnitHom x).left = x.hom := rfl

section SemigroupTranslations

variable [SemigroupObj (Over.mk f)]

@[simp, grind =] lemma toOverUnitHom_mul (x y : RatPoint f F) :
    toOverUnitHom (x * y) = toOverUnitHom x * toOverUnitHom y := by
  ext; rw [toOverUnitHom_left, mul_hom, Hom.semigroup_mul_def, Over.comp_left, Over.lift_left]
  exact congrArg (· ≫ _) (Limits.pullback.hom_ext (by simp) (by simp))

/-- Left translation morphism $\lambda_x : S \to S$ over $F$ in `Over (Spec (.of F))`. -/
@[expose] noncomputable def mulLeftOver (x : RatPoint f F) : Over.mk f ⟶ Over.mk f :=
  (toUnit (Over.mk f) ≫ toOverUnitHom x) * 𝟙 (Over.mk f)

/-- Right translation morphism $\rho_x : S \to S$ over $F$ in `Over (Spec (.of F))`. -/
@[expose] noncomputable def mulRightOver (x : RatPoint f F) : Over.mk f ⟶ Over.mk f :=
  𝟙 (Over.mk f) * (toUnit (Over.mk f) ≫ toOverUnitHom x)

lemma mulLeftOver_def (x : RatPoint f F) :
    mulLeftOver x = (toUnit (Over.mk f) ≫ toOverUnitHom x) * 𝟙 (Over.mk f) := rfl

lemma mulRightOver_def (x : RatPoint f F) :
    mulRightOver x = 𝟙 (Over.mk f) * (toUnit (Over.mk f) ≫ toOverUnitHom x) := rfl

/-- Underlying scheme endomorphism $\lambda_x : S \to S$ of left translation by `x`. -/
@[expose] noncomputable def mulLeft (x : RatPoint f F) : S ⟶ S := (mulLeftOver x).left

/-- Underlying scheme endomorphism $\rho_x : S \to S$ of right translation by `x`. -/
@[expose] noncomputable def mulRight (x : RatPoint f F) : S ⟶ S := (mulRightOver x).left

lemma mulLeft_def (x : RatPoint f F) : mulLeft x = (mulLeftOver x).left := rfl

lemma mulRight_def (x : RatPoint f F) : mulRight x = (mulRightOver x).left := rfl

@[simp, grind =] lemma mulLeftOver_left (x : RatPoint f F) : (mulLeftOver x).left = mulLeft x := rfl

@[simp, grind =] lemma mulRightOver_left (x : RatPoint f F) :
    (mulRightOver x).left = mulRight x := rfl

@[reassoc (attr := simp), grind =] lemma mulLeft_comp_base (x : RatPoint f F) :
    mulLeft x ≫ f = f := Over.w (mulLeftOver x)

@[reassoc (attr := simp), grind =] lemma mulRight_comp_base (x : RatPoint f F) :
    mulRight x ≫ f = f := Over.w (mulRightOver x)

/-- Left translation `mulLeft x` acts on `R`-valued points by
`(baseChange (Algebra.ofId F R) x) * y`. -/
@[simp, grind =] theorem hom_comp_mulLeft {R : Type u} [CommRing R] [Algebra F R]
    (x : RatPoint f F) (y : RatPoint f R) :
    mk (y.hom ≫ mulLeft x) (by rw [Category.assoc, mulLeft_comp_base, y.hom_comp]) =
      baseChange (Algebra.ofId F R) x * y := by
  apply (equivOverHom f R).injective
  have lhs_eq : equivOverHom f R (mk (y.hom ≫ mulLeft x)
      (by rw [Category.assoc, mulLeft_comp_base, y.hom_comp])) =
      equivOverHom f R y ≫ mulLeftOver x := Over.OverMorphism.ext rfl
  rw [lhs_eq, equivOverHom_mul, mulLeftOver_def, SemigroupObj.comp_mul, Category.comp_id,
    ← Category.assoc, toUnit_unique (equivOverHom f R y ≫ toUnit (Over.mk f))
      (toUnit (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F R)))))]
  congr 1

/-- Right translation `mulRight x` acts on `R`-valued points by
`y * (baseChange (Algebra.ofId F R) x)`. -/
@[simp, grind =] theorem hom_comp_mulRight {R : Type u} [CommRing R] [Algebra F R]
    (x : RatPoint f F) (y : RatPoint f R) :
    mk (y.hom ≫ mulRight x) (by rw [Category.assoc, mulRight_comp_base, y.hom_comp]) =
      y * baseChange (Algebra.ofId F R) x := by
  apply (equivOverHom f R).injective
  have lhs_eq : equivOverHom f R (mk (y.hom ≫ mulRight x)
      (by rw [Category.assoc, mulRight_comp_base, y.hom_comp])) =
      equivOverHom f R y ≫ mulRightOver x := Over.OverMorphism.ext rfl
  rw [lhs_eq, equivOverHom_mul, mulRightOver_def, SemigroupObj.comp_mul, Category.comp_id,
    ← Category.assoc, toUnit_unique (equivOverHom f R y ≫ toUnit (Over.mk f))
      (toUnit (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F R)))))]
  congr 1

/-- Pushing an `R`-valued point `y` forward along left translation `x.mulLeft` yields
`baseChange (Algebra.ofId F R) x * y`. -/
@[simp, grind =] theorem map_mulLeft {R : Type u} [CommRing R] [Algebra F R]
    (x : RatPoint f F) (y : RatPoint f R) :
    y.map x.mulLeft x.mulLeft_comp_base = baseChange (Algebra.ofId F R) x * y :=
  hom_comp_mulLeft x y

/-- Pushing an `R`-valued point `y` forward along right translation `x.mulRight` yields
`y * baseChange (Algebra.ofId F R) x`. -/
@[simp, grind =] theorem map_mulRight {R : Type u} [CommRing R] [Algebra F R]
    (x : RatPoint f F) (y : RatPoint f R) :
    y.map x.mulRight x.mulRight_comp_base = y * baseChange (Algebra.ofId F R) x :=
  hom_comp_mulRight x y

/-- Underlying morphism of `x * y` in `RatPoint f F` via left translation `x.mulLeft`. -/
theorem mul_hom_eq_comp_mulLeft (x y : RatPoint f F) : (x * y).hom = y.hom ≫ x.mulLeft := by
  have h := congrArg hom (hom_comp_mulLeft (R := F) x y)
  have hId : Algebra.ofId F F = AlgHom.id F F := rfl
  rw [mk_hom, hId, baseChange_id] at h; exact h.symm

/-- Underlying morphism of `x * y` in `RatPoint f F` via right translation `y.mulRight`. -/
theorem mul_hom_eq_comp_mulRight (x y : RatPoint f F) : (x * y).hom = x.hom ≫ y.mulRight := by
  have h := congrArg hom (hom_comp_mulRight (R := F) y x)
  have hId : Algebra.ofId F F = AlgHom.id F F := rfl
  rw [mk_hom, hId, baseChange_id] at h; exact h.symm

/-- Associativity of left translations: `mulLeft y ≫ mulLeft x = mulLeft (x * y)`. -/
@[reassoc (attr := simp), grind =] theorem mulLeft_comp_mulLeft (x y : RatPoint f F) :
    mulLeft y ≫ mulLeft x = mulLeft (x * y) := by
  have hOver : mulLeftOver y ≫ mulLeftOver x = mulLeftOver (x * y) := by
    rw [mulLeftOver_def, mulLeftOver_def, mulLeftOver_def, SemigroupObj.comp_mul, Category.comp_id,
      ← Category.assoc, toUnit_unique (_ ≫ toUnit (Over.mk f)) (toUnit (Over.mk f)),
      ← _root_.mul_assoc, ← SemigroupObj.comp_mul (toUnit (Over.mk f)), toOverUnitHom_mul]
  exact congrArg Over.Hom.left hOver

/-- Associativity of right translations: `mulRight x ≫ mulRight y = mulRight (x * y)`. -/
@[reassoc (attr := simp), grind =] theorem mulRight_comp_mulRight (x y : RatPoint f F) :
    mulRight x ≫ mulRight y = mulRight (x * y) := by
  have hOver : mulRightOver x ≫ mulRightOver y = mulRightOver (x * y) := by
    rw [mulRightOver_def, mulRightOver_def, mulRightOver_def, SemigroupObj.comp_mul,
      Category.comp_id, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit (Over.mk f)) (toUnit (Over.mk f)),
      _root_.mul_assoc, ← SemigroupObj.comp_mul (toUnit (Over.mk f)), toOverUnitHom_mul]
  exact congrArg Over.Hom.left hOver

/-- Left and right translations commute: `mulLeft x ≫ mulRight y = mulRight y ≫ mulLeft x`. -/
@[reassoc] theorem mulLeft_comp_mulRight (x y : RatPoint f F) :
    mulLeft x ≫ mulRight y = mulRight y ≫ mulLeft x := by
  have hOver : mulLeftOver x ≫ mulRightOver y = mulRightOver y ≫ mulLeftOver x := by
    rw [mulLeftOver_def, mulRightOver_def, SemigroupObj.comp_mul, Category.comp_id,
      ← Category.assoc, toUnit_unique (_ ≫ toUnit (Over.mk f)) (toUnit (Over.mk f)),
      SemigroupObj.comp_mul, Category.comp_id, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit (Over.mk f)) (toUnit (Over.mk f)), _root_.mul_assoc]
  exact congrArg Over.Hom.left hOver

/-- If left translation by `e : RatPoint f F` is the identity on `S`, then `e.toOverUnitHom`
satisfies the categorical left-unit law `e.toOverUnitHom ▷ Over.mk f ≫ mul = (λ_ _).hom`. -/
lemma toOverUnitHom_one_mul (e : RatPoint f F) (hl : e.mulLeft = 𝟙 S) :
    e.toOverUnitHom ▷ Over.mk f ≫ SemigroupObj.mul = (λ_ (Over.mk f)).hom := by
  rw [SemigroupObj.one_mul_iff_toUnit_comp_mul_id]; exact Over.OverMorphism.ext hl

/-- If right translation by `e : RatPoint f F` is the identity on `S`, then `e.toOverUnitHom`
satisfies the categorical right-unit law `Over.mk f ◁ e.toOverUnitHom ≫ mul = (ρ_ _).hom`. -/
lemma toOverUnitHom_mul_one (e : RatPoint f F) (hr : e.mulRight = 𝟙 S) :
    Over.mk f ◁ e.toOverUnitHom ≫ SemigroupObj.mul = (ρ_ (Over.mk f)).hom := by
  rw [SemigroupObj.mul_one_iff_id_mul_toUnit_comp]; exact Over.OverMorphism.ext hr

/-- Promote `Over.mk f` to a `MonObj` from an `F`-rational point `e` whose left and right
translations are the identity on `S`. -/
@[expose, instance_reducible] noncomputable def toMonObj (e : RatPoint f F)
    (hl : e.mulLeft = 𝟙 S) (hr : e.mulRight = 𝟙 S) : MonObj (Over.mk f) :=
  SemigroupObj.toMonObj (Over.mk f) e.toOverUnitHom
    (toOverUnitHom_one_mul e hl) (toOverUnitHom_mul_one e hr)

lemma toMonObj_one (e : RatPoint f F) (hl : e.mulLeft = 𝟙 S) (hr : e.mulRight = 𝟙 S) :
    (e.toMonObj hl hr).one = e.toOverUnitHom := rfl

lemma toMonObj_mul (e : RatPoint f F) (hl : e.mulLeft = 𝟙 S) (hr : e.mulRight = 𝟙 S) :
    (e.toMonObj hl hr).mul = SemigroupObj.mul := rfl

lemma toMonObj_def (e : RatPoint f F) (hl : e.mulLeft = 𝟙 S) (hr : e.mulRight = 𝟙 S) :
    e.toMonObj hl hr = ⟨e.toOverUnitHom, SemigroupObj.mul, (e.toMonObj hl hr).one_mul,
      (e.toMonObj hl hr).mul_one, SemigroupObj.mul_assoc (Over.mk f)⟩ := rfl

/-- Promoting a commutative semigroup scheme via `RatPoint.toMonObj` yields a commutative monoid
object (`IsCommMonObj`) in `Over (Spec (.of F))`. -/
theorem isCommMonObj_toMonObj [IsCommSemigroupObj (Over.mk f)] (e : RatPoint f F)
    (hl : e.mulLeft = 𝟙 S) (hr : e.mulRight = 𝟙 S) :
    @IsCommMonObj _ _ _ _ (Over.mk f) (e.toMonObj hl hr) :=
  SemigroupObj.isCommMonObj_toMonObj e.toOverUnitHom
    (toOverUnitHom_one_mul e hl) (toOverUnitHom_mul_one e hr)

/-- Under `e.toMonObj hl hr`, the neutral element `1` of `RatPoint f F` is `e`. -/
theorem one_eq_of_toMonObj (e : RatPoint f F) (hl : e.mulLeft = 𝟙 S) (hr : e.mulRight = 𝟙 S) :
    let : MonObj (Over.mk f) := e.toMonObj hl hr
    (1 : RatPoint f F) = e := by
  let : MonObj (Over.mk f) := e.toMonObj hl hr
  apply ext
  have hrng : algebraMap F F = RingHom.id F := rfl
  rw [one_hom, hrng, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  rfl

/-- Uniqueness of rational points with identity translations: if `e₁.mulLeft = 𝟙 S` and
`e₂.mulRight = 𝟙 S`, then `e₁ = e₂`. -/
theorem eq_of_mulLeft_eq_id_of_mulRight_eq_id {e₁ e₂ : RatPoint f F}
    (hl : e₁.mulLeft = 𝟙 S) (hr : e₂.mulRight = 𝟙 S) : e₁ = e₂ := by
  ext; exact congrArg Over.Hom.left
    (SemigroupObj.one_unique (toOverUnitHom_one_mul e₁ hl) (toOverUnitHom_mul_one e₂ hr))

/-- If `e : RatPoint f F` has trivial right translation (`e.mulRight = 𝟙 S`), then `w * e = w`. -/
theorem ratPoint_mul_eq_left_of_mulRight_eq_id {e : RatPoint f F} (he : e.mulRight = 𝟙 S)
    (w : RatPoint f F) : w * e = w :=
  ext (by rw [mul_hom_eq_comp_mulRight, he, Category.comp_id])

/-- If `e : RatPoint f F` has trivial left translation (`e.mulLeft = 𝟙 S`), then `e * w = w`. -/
theorem ratPoint_mul_eq_right_of_mulLeft_eq_id {e : RatPoint f F} (he : e.mulLeft = 𝟙 S)
    (w : RatPoint f F) : e * w = w :=
  ext (by rw [mul_hom_eq_comp_mulLeft, he, Category.comp_id])

end SemigroupTranslations

section MonoidTranslations

variable [MonObj (Over.mk f)]

/-- The slice morphism `toOverUnitHom 1` induced by the neutral element `1 : RatPoint f F` equals
the internal monoid-object unit `MonObj.one`. -/
@[simp, grind =] lemma toOverUnitHom_one :
    toOverUnitHom (1 : RatPoint f F) = MonObj.one (X := Over.mk f) := by
  ext; have hr : algebraMap F F = RingHom.id F := rfl
  rw [toOverUnitHom_left, one_hom, hr, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- Left translation by the neutral element `1` of a monoid scheme is the identity morphism. -/
@[simp, grind =] theorem mulLeft_one : mulLeft (1 : RatPoint f F) = 𝟙 S := by
  have hOver : mulLeftOver (1 : RatPoint f F) = 𝟙 (Over.mk f) := by
    rw [mulLeftOver_def, toOverUnitHom_one]; exact _root_.one_mul (𝟙 (Over.mk f))
  exact congrArg Over.Hom.left hOver

/-- Right translation by the neutral element `1` of a monoid scheme is the identity morphism. -/
@[simp, grind =] theorem mulRight_one : mulRight (1 : RatPoint f F) = 𝟙 S := by
  have hOver : mulRightOver (1 : RatPoint f F) = 𝟙 (Over.mk f) := by
    rw [mulRightOver_def, toOverUnitHom_one]; exact _root_.mul_one (𝟙 (Over.mk f))
  exact congrArg Over.Hom.left hOver

/-- Left translation by a unit `u : (RatPoint f F)ˣ` as a scheme automorphism `S ≅ S`. -/
@[expose] noncomputable def mulLeftIso (u : (RatPoint f F)ˣ) : S ≅ S :=
  ⟨mulLeft (u : RatPoint f F), mulLeft (↑u⁻¹ : RatPoint f F),
    by rw [mulLeft_comp_mulLeft, Units.inv_mul, mulLeft_one],
    by rw [mulLeft_comp_mulLeft, Units.mul_inv, mulLeft_one]⟩

@[simp, grind =] lemma mulLeftIso_hom (u : (RatPoint f F)ˣ) :
    (mulLeftIso u).hom = mulLeft (u : RatPoint f F) := rfl

@[simp, grind =] lemma mulLeftIso_inv (u : (RatPoint f F)ˣ) :
    (mulLeftIso u).inv = mulLeft (↑u⁻¹ : RatPoint f F) := rfl

lemma mulLeftIso_def (u : (RatPoint f F)ˣ) : mulLeftIso u = ⟨mulLeft (u : RatPoint f F),
    mulLeft (↑u⁻¹ : RatPoint f F), (mulLeftIso u).hom_inv_id, (mulLeftIso u).inv_hom_id⟩ := rfl

/-- Right translation by a unit `u : (RatPoint f F)ˣ` as a scheme automorphism `S ≅ S`. -/
@[expose] noncomputable def mulRightIso (u : (RatPoint f F)ˣ) : S ≅ S :=
  ⟨mulRight (u : RatPoint f F), mulRight (↑u⁻¹ : RatPoint f F),
    by rw [mulRight_comp_mulRight, Units.mul_inv, mulRight_one],
    by rw [mulRight_comp_mulRight, Units.inv_mul, mulRight_one]⟩

@[simp, grind =] lemma mulRightIso_hom (u : (RatPoint f F)ˣ) :
    (mulRightIso u).hom = mulRight (u : RatPoint f F) := rfl

@[simp, grind =] lemma mulRightIso_inv (u : (RatPoint f F)ˣ) :
    (mulRightIso u).inv = mulRight (↑u⁻¹ : RatPoint f F) := rfl

lemma mulRightIso_def (u : (RatPoint f F)ˣ) : mulRightIso u = ⟨mulRight (u : RatPoint f F),
    mulRight (↑u⁻¹ : RatPoint f F), (mulRightIso u).hom_inv_id, (mulRightIso u).inv_hom_id⟩ := rfl

/-- Left translation by any two-sided unit `u` in `RatPoint f F` is a scheme isomorphism. -/
theorem isIso_mulLeft_of_isUnit {u : RatPoint f F} (hu : IsUnit u) : IsIso u.mulLeft := by
  rcases hu with ⟨u₀, rfl⟩; exact (mulLeftIso u₀).isIso_hom

/-- Right translation by any two-sided unit `u` in `RatPoint f F` is a scheme isomorphism. -/
theorem isIso_mulRight_of_isUnit {u : RatPoint f F} (hu : IsUnit u) : IsIso u.mulRight := by
  rcases hu with ⟨u₀, rfl⟩; exact (mulRightIso u₀).isIso_hom

end MonoidTranslations

end TranslationsAndPromotion

section AlgClosedClosedPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {S : _root_.AlgebraicGeometry.Scheme.{u}}
  (f : S ⟶ Spec (.of k)) [LocallyOfFiniteType f]

/-- Over an algebraically closed field `k`, `RatPoint f k` of a locally of finite type `k`-scheme
`f : S ⟶ Spec (.of k)` is in canonical bijection with `closedPoints S`. -/
@[expose] noncomputable def equivClosedPoint : RatPoint f k ≃ closedPoints S :=
  have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
    have hring : algebraMap k k = RingHom.id k := rfl
    rw [hring, CommRingCat.ofHom_id, Spec.map_id]
  { toFun p := pointEquivClosedPoint f ⟨p.hom, p.hom_comp.trans hid⟩
    invFun x :=
      let q := (pointEquivClosedPoint f).symm x
      mk q.1 (q.2.trans hid.symm)
    left_inv p := ext <| (mk_hom _ _).trans <| congrArg Subtype.val <|
      (pointEquivClosedPoint f).symm_apply_apply ⟨p.hom, p.hom_comp.trans hid⟩
    right_inv x := (pointEquivClosedPoint f).apply_symm_apply x }

@[simp, grind =] lemma equivClosedPoint_apply_coe (p : RatPoint f k) :
    ((equivClosedPoint f p : closedPoints S) : S) = p.hom (IsLocalRing.closedPoint k) := rfl

@[simp, grind =] lemma equivClosedPoint_symm_apply (x : closedPoints S) (a : Spec (.of k)) :
    ((equivClosedPoint f).symm x).hom a = x.1 :=
  pointOfClosedPoint_apply f x.1 x.2 a

lemma equivClosedPoint_def : equivClosedPoint f =
    ⟨(equivClosedPoint f).toFun, (equivClosedPoint f).invFun,
      (equivClosedPoint f).left_inv, (equivClosedPoint f).right_inv⟩ := rfl

/-- Over an algebraically closed field `k`, `mulLeft x` sends the closed point corresponding to `y`
to the closed point corresponding to `x * y`. -/
@[grind =] theorem mulLeft_apply_equivClosedPoint [SemigroupObj (Over.mk f)]
    (x y : RatPoint f k) : x.mulLeft (equivClosedPoint f y).1 = (equivClosedPoint f (x * y)).1 := by
  let pt : Spec (.of k) := IsLocalRing.closedPoint k
  exact (_root_.AlgebraicGeometry.Scheme.Hom.comp_apply y.hom x.mulLeft pt).symm.trans
    (congrArg (fun h : Spec (.of k) ⟶ S ↦ h pt) (mul_hom_eq_comp_mulLeft x y).symm)

/-- Over an algebraically closed field `k`, `mulRight x` sends the closed point corresponding to
`y` to the closed point corresponding to `y * x`. -/
@[grind =] theorem mulRight_apply_equivClosedPoint [SemigroupObj (Over.mk f)]
    (x y : RatPoint f k) : x.mulRight (equivClosedPoint f y).1 = (equivClosedPoint f (y * x)).1 :=
  by
  let pt : Spec (.of k) := IsLocalRing.closedPoint k
  exact (_root_.AlgebraicGeometry.Scheme.Hom.comp_apply y.hom x.mulRight pt).symm.trans
    (congrArg (fun h : Spec (.of k) ⟶ S ↦ h pt) (mul_hom_eq_comp_mulRight y x).symm)

end AlgClosedClosedPoints

/-! ### Positive `[Nontrivial]` and Separation Witnesses on `Spec (ℤ × ℤ)` -/

section NontrivialWitnesses

/-- The first coordinate `ℤ`-valued point of `Spec (.of (ℤ × ℤ))` over `ℤ`, induced by
`RingHom.fst ℤ ℤ`. -/
@[expose] noncomputable def fstSpecProdInt :
    RatPoint (Spec.map (CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ)))) ℤ :=
  mk (Spec.map (CommRingCat.ofHom (RingHom.fst ℤ ℤ))) (by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2)

@[simp, grind =] lemma fstSpecProdInt_hom :
    fstSpecProdInt.hom = Spec.map (CommRingCat.ofHom (RingHom.fst ℤ ℤ)) := rfl

lemma fstSpecProdInt_def :
    fstSpecProdInt = mk (Spec.map (CommRingCat.ofHom (RingHom.fst ℤ ℤ)))
      fstSpecProdInt.hom_comp := rfl

/-- The second coordinate `ℤ`-valued point of `Spec (.of (ℤ × ℤ))` over `ℤ`, induced by
`RingHom.snd ℤ ℤ`. -/
@[expose] noncomputable def sndSpecProdInt :
    RatPoint (Spec.map (CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ)))) ℤ :=
  mk (Spec.map (CommRingCat.ofHom (RingHom.snd ℤ ℤ))) (by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2)

@[simp, grind =] lemma sndSpecProdInt_hom :
    sndSpecProdInt.hom = Spec.map (CommRingCat.ofHom (RingHom.snd ℤ ℤ)) := rfl

lemma sndSpecProdInt_def :
    sndSpecProdInt = mk (Spec.map (CommRingCat.ofHom (RingHom.snd ℤ ℤ)))
      sndSpecProdInt.hom_comp := rfl

/-- The two coordinate `ℤ`-valued points of `Spec (.of (ℤ × ℤ))` over `ℤ` are distinct. -/
theorem fstSpecProdInt_ne_sndSpecProdInt : fstSpecProdInt ≠ sndSpecProdInt := by
  intro h
  have hring : CommRingCat.ofHom (RingHom.fst ℤ ℤ) = CommRingCat.ofHom (RingHom.snd ℤ ℤ) :=
    Spec.map_injective (congrArg hom h)
  have hval : (1 : ℤ) = 0 :=
    congrArg (fun φ : CommRingCat.of (ℤ × ℤ) ⟶ CommRingCat.of ℤ ↦ φ.hom (1, 0)) hring
  exact one_ne_zero hval

/-- Positive `[Nontrivial]` witness: `Spec (.of (ℤ × ℤ))` over `ℤ` admits at least two distinct
`ℤ`-valued points. -/
theorem nontrivial_spec_prod_int :
    Nontrivial (RatPoint (Spec.map (CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ)))) ℤ) :=
  ⟨⟨fstSpecProdInt, sndSpecProdInt, fstSpecProdInt_ne_sndSpecProdInt⟩⟩

/-- Negative/separation witness: under `SemigroupObj.rightZero`, the convolution `Semigroup`
structure `RatPoint.instSemigroup` on `Spec (.of (ℤ × ℤ))` over `ℤ` is non-commutative. -/
theorem mul_ne_mul_comm_rightZero_spec_prod_int :
    let f := Spec.map (CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ)))
    let : SemigroupObj (Over.mk f) := SemigroupObj.rightZero (Over.mk f)
    fstSpecProdInt * sndSpecProdInt ≠ sndSpecProdInt * fstSpecProdInt := by
  intro f inst
  have hmul (p q : RatPoint f ℤ) : p * q = q :=
    (equivOverHom f ℤ).injective (by
      rw [equivOverHom_mul, Hom.semigroup_mul_def, SemigroupObj.rightZero_mul, lift_snd])
  rw [hmul, hmul]
  exact fstSpecProdInt_ne_sndSpecProdInt.symm

/-- Sharpness witness for `RatPoint.toMonObj`: under `SemigroupObj.rightZero` on
`Spec (.of (ℤ × ℤ))` over `ℤ`, right translation `fstSpecProdInt.mulRight` is not the identity
morphism on `Spec (.of (ℤ × ℤ))`. -/
theorem mulRight_ne_id_rightZero_spec_prod_int :
    let f := Spec.map (CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ)))
    let : SemigroupObj (Over.mk f) := SemigroupObj.rightZero (Over.mk f)
    fstSpecProdInt.mulRight ≠ 𝟙 (Spec (.of (ℤ × ℤ))) := by
  intro f inst h
  have h1 : sndSpecProdInt * fstSpecProdInt = sndSpecProdInt :=
    ratPoint_mul_eq_left_of_mulRight_eq_id h sndSpecProdInt
  have h2 : sndSpecProdInt * fstSpecProdInt = fstSpecProdInt :=
    (equivOverHom f ℤ).injective (by
      rw [equivOverHom_mul, Hom.semigroup_mul_def, SemigroupObj.rightZero_mul, lift_snd])
  exact fstSpecProdInt_ne_sndSpecProdInt (h2.symm.trans h1)

end NontrivialWitnesses

end RatPoint

end PaperLib.AlgebraicGeometry.Scheme
