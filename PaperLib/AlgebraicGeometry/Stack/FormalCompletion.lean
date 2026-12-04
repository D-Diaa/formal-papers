module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# De Rham Prestacks, Nil-Isomorphisms, and Formal Completions

For a commutative ring `R`, its reduced quotient `R_red := R ⧸ nilradical R` is the universal
reduced commutative ring receiving a homomorphism from `R`. Passing to `R ↦ R_red` defines an
idempotent endofunctor `reducedQuotientFunctor : CommRingCat.{u} ⥤ CommRingCat.{u}` with canonical
quotient natural transformation `reducedQuotientProj : 𝟭 CommRingCat ⟶ reducedQuotientFunctor`
that is an isomorphism on `R` if and only if `R` is reduced.

Precomposition with `reducedQuotientFunctor` defines the de Rham functor
`X ↦ X_dR := reducedQuotientFunctor ⋙ X` on ring prestacks `X : CommRingCat.{u} ⥤ Type v` and
groupoid stacks `X : CommRingCat.{u} ⥤ Grpd.{v, w}`, equipped with the unit
`deRhamUnit X : X ⟶ X_dR` and idempotence isomorphism `(X_dR)_dR ≅ X_dR`. For a morphism
`f : Y ⟶ Z`, its formal completion `formalCompletion f` is the explicit fiber product
`Y_dR ×_{Z_dR} Z` of `deRhamMap f` and `deRhamUnit Z`. A morphism `f` is a nil-isomorphism
(`IsNilIsomorphism f`) when `deRhamMap f` is an isomorphism—equivalently, when `f.app R` is
bijective for every reduced commutative ring `R`. Every lift `Y ⟶ formalCompletion f` is a
nil-isomorphism, `formalCompletion f ≅ Z` whenever `f` is a nil-isomorphism, and formal
completion is invariant under precomposition by nil-isomorphisms.

## Main declarations

* `AlgebraicGeometry.reducedQuotientFunctor`, `AlgebraicGeometry.reducedQuotientProj`,
  `AlgebraicGeometry.instIsReducedReducedQuotient`,
  `AlgebraicGeometry.isIso_reducedQuotientProj_iff`, `AlgebraicGeometry.reducedQuotientIdemIso`.
* `AlgebraicGeometry.deRhamPrestack`, `AlgebraicGeometry.deRhamMap`,
  `AlgebraicGeometry.deRhamFunctor`, `AlgebraicGeometry.deRhamUnit`,
  `AlgebraicGeometry.deRhamUnit_naturality`, `AlgebraicGeometry.deRhamIdemIso`,
  `AlgebraicGeometry.deRhamGrpdStack`, `AlgebraicGeometry.deRhamGrpdMap`,
  `AlgebraicGeometry.deRhamGrpdUnit`, `AlgebraicGeometry.deRhamGrpdIdemIso`.
* `AlgebraicGeometry.FiberPair`, `AlgebraicGeometry.prestackFiberProduct`,
  `AlgebraicGeometry.prestackFiberProductFst`, `AlgebraicGeometry.prestackFiberProductSnd`,
  `AlgebraicGeometry.prestackFiberProduct_comm`, `AlgebraicGeometry.prestackFiberProductMap`,
  `AlgebraicGeometry.isPullback_prestackFiberProduct`,
  `AlgebraicGeometry.deRhamPrestackFiberProductIso`.
* `AlgebraicGeometry.formalCompletion`, `AlgebraicGeometry.formalCompletionFst`,
  `AlgebraicGeometry.formalCompletionSnd`, `AlgebraicGeometry.formalCompletionLift`,
  `AlgebraicGeometry.formalCompletionSquareMap`, `AlgebraicGeometry.formalCompletionMapLeft`,
  `AlgebraicGeometry.formalCompletionFiberProductIso`,
  `AlgebraicGeometry.formalCompletionFiberProductCommIso`.
* `AlgebraicGeometry.IsNilIsomorphism`, `AlgebraicGeometry.isNilIsomorphism_iff`,
  `AlgebraicGeometry.isNilIsomorphism_iff_bijective_of_isReduced`,
  `AlgebraicGeometry.isNilIsomorphism_of_isIso`, `AlgebraicGeometry.isNilIsomorphism_comp`,
  `AlgebraicGeometry.isNilIsomorphism_formalCompletionLift`,
  `AlgebraicGeometry.formalCompletionIsoOfNilIso`,
  `AlgebraicGeometry.formalCompletionCongrOfNilIso`.
* `AlgebraicGeometry.pointPrestack`, `AlgebraicGeometry.affineLinePrestack`,
  `AlgebraicGeometry.firstOrderDisk`, `AlgebraicGeometry.zeroSectionDisk`,
  `AlgebraicGeometry.infinitesimalJetPrestack`, `AlgebraicGeometry.zeroSectionJet`,
  `AlgebraicGeometry.infinitesimalJetUnitIso`, `AlgebraicGeometry.isIso_zeroSectionJet_iff`,
  `AlgebraicGeometry.formalCompletionZeroSectionJetIso`,
  `AlgebraicGeometry.exists_isNilIsomorphism_not_isIso`,
  `AlgebraicGeometry.exists_not_isNilIsomorphism`.
-/

@[expose] public section

open CategoryTheory Functor Limits

universe u v w

namespace AlgebraicGeometry

/-! ### 1. The reduced quotient functor on `CommRingCat` -/

section ReducedQuotient

/-- Any ring homomorphism maps the nilradical of its source into the nilradical of its target. -/
lemma nilradical_le_comap {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    nilradical R ≤ (nilradical S).comap φ.hom :=
  fun _ hx ↦ mem_nilradical.mpr ((mem_nilradical.mp hx).map φ.hom)

/-- The endofunctor on `CommRingCat.{u}` sending each commutative ring `R` to its reduced quotient
`R ⧸ nilradical R` and each homomorphism `φ : R ⟶ S` to the induced map on reduced quotients. -/
def reducedQuotientFunctor : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj R := CommRingCat.of (R ⧸ nilradical R)
  map {R S} φ :=
    CommRingCat.ofHom (Ideal.quotientMap (nilradical S) φ.hom (nilradical_le_comap φ))
  map_id R := by apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; ext x; simp
  map_comp {R S T} φ ψ := by
    apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; ext x; simp

/-- Unfolds `reducedQuotientFunctor.obj R` as `CommRingCat.of (R ⧸ nilradical R)`. -/
lemma reducedQuotientFunctor_obj_def (R : CommRingCat.{u}) :
    reducedQuotientFunctor.obj R = CommRingCat.of (R ⧸ nilradical R) := rfl

/-- The underlying type of `reducedQuotientFunctor.obj R` is `R ⧸ nilradical R`. -/
lemma reducedQuotientFunctor_obj_carrier (R : CommRingCat.{u}) :
    (reducedQuotientFunctor.obj R : Type u) = (R ⧸ nilradical R) := rfl

/-- Action of `reducedQuotientFunctor.map φ` on a coset `Ideal.Quotient.mk (nilradical R) x`. -/
@[simp, grind =]
lemma reducedQuotientFunctor_map_mk {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : R) :
    reducedQuotientFunctor.map φ (Ideal.Quotient.mk (nilradical R) x) =
      Ideal.Quotient.mk (nilradical S) (φ x) :=
  Ideal.quotientMap_mk (H := nilradical_le_comap φ)

/-- The canonical quotient natural transformation `R ⟶ R ⧸ nilradical R` from the identity
functor on `CommRingCat.{u}` to `reducedQuotientFunctor`. -/
def reducedQuotientProj : 𝟭 CommRingCat.{u} ⟶ reducedQuotientFunctor where
  app R := CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R))
  naturality {R S} φ := by
    apply CommRingCat.hom_ext; ext x; exact (reducedQuotientFunctor_map_mk φ x).symm

/-- Unfolds `reducedQuotientProj.app R` as the quotient map `R ⟶ R ⧸ nilradical R`. -/
lemma reducedQuotientProj_app_def (R : CommRingCat.{u}) :
    reducedQuotientProj.app R = CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R)) := rfl

/-- Pointwise action of `reducedQuotientProj.app R` as `Ideal.Quotient.mk (nilradical R)`. -/
lemma reducedQuotientProj_app_apply (R : CommRingCat.{u}) (x : R) :
    reducedQuotientProj.app R x = Ideal.Quotient.mk (nilradical R) x := rfl

/-- The canonical quotient map `reducedQuotientProj.app R` is surjective. -/
lemma reducedQuotientProj_surjective (R : CommRingCat.{u}) :
    Function.Surjective (reducedQuotientProj.app R) := Ideal.Quotient.mk_surjective

/-- The reduced quotient `R ⧸ nilradical R` is always a reduced commutative ring. -/
instance instIsReducedReducedQuotient (R : CommRingCat.{u}) :
    IsReduced (reducedQuotientFunctor.obj R) :=
  (Ideal.isRadical_iff_quotient_reduced (nilradical R)).mp (Ideal.radical_isRadical _)

/-- The canonical quotient map `R ⟶ R ⧸ nilradical R` is an isomorphism in `CommRingCat.{u}` if
and only if `R` is reduced. -/
@[simp, grind =]
theorem isIso_reducedQuotientProj_iff (R : CommRingCat.{u}) :
    IsIso (reducedQuotientProj.app R) ↔ IsReduced R := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro hbij
    refine ⟨fun x hx ↦ hbij.1 ?_⟩
    rw [map_zero, reducedQuotientProj_app_apply]
    exact (Ideal.Quotient.eq_zero_iff_mem (I := nilradical R)).mpr (mem_nilradical.mpr hx)
  · intro hred
    refine ⟨fun x y hxy ↦ ?_, reducedQuotientProj_surjective R⟩
    have hxy' : Ideal.Quotient.mk (nilradical R) x = Ideal.Quotient.mk (nilradical R) y := hxy
    exact sub_eq_zero.mp (hred.eq_zero _ (mem_nilradical.mp (Ideal.Quotient.eq.mp hxy')))

/-- If `R` is reduced, then `reducedQuotientProj.app R : R ⟶ R ⧸ nilradical R` is an
isomorphism. -/
theorem isIso_reducedQuotientProj_of_isReduced (R : CommRingCat.{u}) [IsReduced R] :
    IsIso (reducedQuotientProj.app R) := (isIso_reducedQuotientProj_iff R).mpr inferInstance

/-- Explicit ring equivalence `(R ⧸ nilradical R) ⧸ nilradical (R ⧸ nilradical R) ≃+*
R ⧸ nilradical R` witnessing idempotence of the reduced quotient on each ring. -/
def reducedQuotientIdemRingEquiv (R : CommRingCat.{u}) :
    reducedQuotientFunctor.obj (reducedQuotientFunctor.obj R) ≃+*
      reducedQuotientFunctor.obj R :=
  (Ideal.quotEquivOfEq (nilradical_eq_zero (reducedQuotientFunctor.obj R))).trans
    (RingEquiv.quotientBot _)

/-- Canonical natural isomorphism witnessing idempotence
`reducedQuotientFunctor ⋙ reducedQuotientFunctor ≅ reducedQuotientFunctor`. -/
def reducedQuotientIdemIso :
    reducedQuotientFunctor.{u} ⋙ reducedQuotientFunctor.{u} ≅ reducedQuotientFunctor.{u} :=
  NatIso.ofComponents (fun R ↦ (reducedQuotientIdemRingEquiv R).toCommRingCatIso) (fun {R S} φ ↦ by
    apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; apply Ideal.Quotient.ringHom_ext
    ext x; exact reducedQuotientFunctor_map_mk φ x)

/-- The inverse of `reducedQuotientIdemIso` at `R` is the quotient map on `R_red`. -/
@[simp, grind =]
lemma reducedQuotientIdemIso_inv_app (R : CommRingCat.{u}) :
    reducedQuotientIdemIso.inv.app R = reducedQuotientProj.app (reducedQuotientFunctor.obj R) := by
  apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; ext x; rfl

/-- The forward map of `reducedQuotientIdemIso` sends the coset of `x` back to `x`. -/
lemma reducedQuotientIdemIso_hom_apply_mk (R : CommRingCat.{u})
    (x : reducedQuotientFunctor.obj R) :
    reducedQuotientIdemIso.hom.app R
      (Ideal.Quotient.mk (nilradical (reducedQuotientFunctor.obj R)) x) = x := rfl

/-- Composing `reducedQuotientProj` with `reducedQuotientIdemIso.hom` yields the identity. -/
@[simp, grind =]
lemma reducedQuotientProj_comp_idemIso_hom (R : CommRingCat.{u}) :
    reducedQuotientProj.app (reducedQuotientFunctor.obj R) ≫
      reducedQuotientIdemIso.hom.app R = 𝟙 (reducedQuotientFunctor.obj R) := by
  rw [← reducedQuotientIdemIso_inv_app]; exact reducedQuotientIdemIso.inv_hom_id_app R

/-- Composing `reducedQuotientIdemIso.hom` with `reducedQuotientProj` yields the identity. -/
@[simp, grind =]
lemma reducedQuotientIdemIso_hom_comp_proj (R : CommRingCat.{u}) :
    reducedQuotientIdemIso.hom.app R ≫
      reducedQuotientProj.app (reducedQuotientFunctor.obj R) =
      𝟙 (reducedQuotientFunctor.obj (reducedQuotientFunctor.obj R)) := by
  rw [← reducedQuotientIdemIso_inv_app]; exact reducedQuotientIdemIso.hom_inv_id_app R

end ReducedQuotient

/-! ### 2. The de Rham functor on ring prestacks and groupoid stacks -/

section DeRham

variable {X Y Z : CommRingCat.{u} ⥤ Type v}

/-- The de Rham prestack `X_dR` of a ring prestack `X : CommRingCat.{u} ⥤ Type v`, given by
`X_dR(R) = X(R ⧸ nilradical R)`. -/
def deRhamPrestack (X : CommRingCat.{u} ⥤ Type v) : CommRingCat.{u} ⥤ Type v :=
  reducedQuotientFunctor.{u} ⋙ X

/-- Unfolds `deRhamPrestack X` as `reducedQuotientFunctor ⋙ X`. -/
lemma deRhamPrestack_def (X : CommRingCat.{u} ⥤ Type v) :
    deRhamPrestack X = reducedQuotientFunctor.{u} ⋙ X := rfl

/-- Evaluates `deRhamPrestack X` on a commutative ring `R`. -/
@[simp, grind =]
lemma deRhamPrestack_obj (X : CommRingCat.{u} ⥤ Type v) (R : CommRingCat.{u}) :
    (deRhamPrestack X).obj R = X.obj (reducedQuotientFunctor.obj R) := rfl

/-- Evaluates `deRhamPrestack X` on a ring homomorphism `φ`. -/
@[simp, grind =]
lemma deRhamPrestack_map (X : CommRingCat.{u} ⥤ Type v) {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    (deRhamPrestack X).map φ = X.map (reducedQuotientFunctor.map φ) := rfl

/-- The functorial action `f_dR : X_dR ⟶ Y_dR` of the de Rham construction on a morphism of ring
prestacks `f : X ⟶ Y`. -/
def deRhamMap (f : X ⟶ Y) : deRhamPrestack X ⟶ deRhamPrestack Y :=
  whiskerLeft reducedQuotientFunctor.{u} f

/-- Unfolds `deRhamMap f` as left whiskering by `reducedQuotientFunctor`. -/
lemma deRhamMap_def (f : X ⟶ Y) : deRhamMap f = whiskerLeft reducedQuotientFunctor.{u} f := rfl

/-- Component of `deRhamMap f` at a commutative ring `R`. -/
@[simp, grind =]
lemma deRhamMap_app (f : X ⟶ Y) (R : CommRingCat.{u}) :
    (deRhamMap f).app R = f.app (reducedQuotientFunctor.obj R) := rfl

/-- `deRhamMap` sends the identity morphism on `X` to the identity on `deRhamPrestack X`. -/
@[simp, grind =]
lemma deRhamMap_id (X : CommRingCat.{u} ⥤ Type v) : deRhamMap (𝟙 X) = 𝟙 (deRhamPrestack X) := rfl

/-- `deRhamMap` preserves composition of morphisms of ring prestacks. -/
@[simp, grind =]
lemma deRhamMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) : deRhamMap (f ≫ g) = deRhamMap f ≫ deRhamMap g := rfl

/-- The de Rham endofunctor `(CommRingCat.{u} ⥤ Type v) ⥤ (CommRingCat.{u} ⥤ Type v)`. -/
def deRhamFunctor : (CommRingCat.{u} ⥤ Type v) ⥤ (CommRingCat.{u} ⥤ Type v) where
  obj := deRhamPrestack
  map := deRhamMap
  map_id := deRhamMap_id
  map_comp := deRhamMap_comp

/-- Object action of `deRhamFunctor` agrees with `deRhamPrestack`. -/
@[simp, grind =]
lemma deRhamFunctor_obj (X : CommRingCat.{u} ⥤ Type v) :
    deRhamFunctor.obj X = deRhamPrestack X := rfl

/-- Morphism action of `deRhamFunctor` agrees with `deRhamMap`. -/
@[simp, grind =]
lemma deRhamFunctor_map (f : X ⟶ Y) : deRhamFunctor.map f = deRhamMap f := rfl

/-- The canonical unit morphism `X ⟶ X_dR` induced by `R ⟶ R ⧸ nilradical R`. -/
def deRhamUnit (X : CommRingCat.{u} ⥤ Type v) : X ⟶ deRhamPrestack X :=
  whiskerRight reducedQuotientProj.{u} X

/-- Unfolds `deRhamUnit X` as right whiskering of `reducedQuotientProj` by `X`. -/
lemma deRhamUnit_def (X : CommRingCat.{u} ⥤ Type v) :
    deRhamUnit X = whiskerRight reducedQuotientProj.{u} X := rfl

/-- Component of `deRhamUnit X` at a commutative ring `R`. -/
@[simp, grind =]
lemma deRhamUnit_app (X : CommRingCat.{u} ⥤ Type v) (R : CommRingCat.{u}) :
    (deRhamUnit X).app R = X.map (reducedQuotientProj.app R) := rfl

/-- Naturality of the de Rham unit `X ⟶ X_dR` with respect to morphisms of ring prestacks. -/
@[reassoc (attr := simp, grind =)]
theorem deRhamUnit_naturality (f : X ⟶ Y) : f ≫ deRhamUnit Y = deRhamUnit X ≫ deRhamMap f := by
  apply NatTrans.ext; funext R; exact (f.naturality (reducedQuotientProj.app R)).symm

/-- The canonical idempotence isomorphism `(X_dR)_dR ≅ X_dR` induced by
`reducedQuotientIdemIso`. -/
def deRhamIdemIso (X : CommRingCat.{u} ⥤ Type v) :
    deRhamPrestack (deRhamPrestack X) ≅ deRhamPrestack X :=
  isoWhiskerRight reducedQuotientIdemIso.{u} X

/-- Unfolds `deRhamIdemIso X` as right whiskering of `reducedQuotientIdemIso` by `X`. -/
lemma deRhamIdemIso_def (X : CommRingCat.{u} ⥤ Type v) :
    deRhamIdemIso X = isoWhiskerRight reducedQuotientIdemIso.{u} X := rfl

/-- Forward component of `deRhamIdemIso X` at a commutative ring `R`. -/
@[simp, grind =]
lemma deRhamIdemIso_hom_app (X : CommRingCat.{u} ⥤ Type v) (R : CommRingCat.{u}) :
    (deRhamIdemIso X).hom.app R = X.map (reducedQuotientIdemIso.hom.app R) := rfl

/-- Inverse component of `deRhamIdemIso X` at `R` agrees with `deRhamUnit (deRhamPrestack X)`. -/
lemma deRhamIdemIso_inv_app (X : CommRingCat.{u} ⥤ Type v) (R : CommRingCat.{u}) :
    (deRhamIdemIso X).inv.app R = (deRhamUnit (deRhamPrestack X)).app R := by
  change X.map (reducedQuotientIdemIso.inv.app R) =
    X.map (reducedQuotientFunctor.map (reducedQuotientProj.app R))
  rw [reducedQuotientIdemIso_inv_app]
  congr 1; apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; ext x
  exact (reducedQuotientFunctor_map_mk (reducedQuotientProj.app R) x).symm

/-- The inverse of `deRhamIdemIso X` equals `deRhamUnit (deRhamPrestack X)`. -/
@[simp, grind =]
lemma deRhamIdemIso_inv (X : CommRingCat.{u} ⥤ Type v) :
    (deRhamIdemIso X).inv = deRhamUnit (deRhamPrestack X) := by
  apply NatTrans.ext; funext R; exact deRhamIdemIso_inv_app X R

/-- Coincidence `deRhamUnit (deRhamPrestack X) = deRhamMap (deRhamUnit X)` of the two units. -/
@[grind =]
lemma deRhamUnit_deRhamPrestack_eq_deRhamMap (X : CommRingCat.{u} ⥤ Type v) :
    deRhamUnit (deRhamPrestack X) = deRhamMap (deRhamUnit X) := by
  apply NatTrans.ext; funext R
  change X.map (reducedQuotientFunctor.map (reducedQuotientProj.app R)) =
    X.map (reducedQuotientProj.app (reducedQuotientFunctor.obj R))
  congr 1; apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; ext r
  exact reducedQuotientFunctor_map_mk (reducedQuotientProj.app R) r

/-- The de Rham stack `X_dR` of a groupoid-valued stack `X : CommRingCat.{u} ⥤ Grpd.{v, w}`. -/
def deRhamGrpdStack (X : CommRingCat.{u} ⥤ Grpd.{v, w}) : CommRingCat.{u} ⥤ Grpd.{v, w} :=
  reducedQuotientFunctor.{u} ⋙ X

/-- Unfolds `deRhamGrpdStack X` as `reducedQuotientFunctor ⋙ X`. -/
lemma deRhamGrpdStack_def (X : CommRingCat.{u} ⥤ Grpd.{v, w}) :
    deRhamGrpdStack X = reducedQuotientFunctor.{u} ⋙ X := rfl

/-- Evaluates `deRhamGrpdStack X` on a commutative ring `R`. -/
@[simp, grind =]
lemma deRhamGrpdStack_obj (X : CommRingCat.{u} ⥤ Grpd.{v, w}) (R : CommRingCat.{u}) :
    (deRhamGrpdStack X).obj R = X.obj (reducedQuotientFunctor.obj R) := rfl

/-- Evaluates `deRhamGrpdStack X` on a ring homomorphism `φ`. -/
@[simp, grind =]
lemma deRhamGrpdStack_map (X : CommRingCat.{u} ⥤ Grpd.{v, w}) {R S : CommRingCat.{u}}
    (φ : R ⟶ S) : (deRhamGrpdStack X).map φ = X.map (reducedQuotientFunctor.map φ) := rfl

/-- Functorial action of the de Rham construction on morphisms of groupoid-valued stacks. -/
def deRhamGrpdMap {G H : CommRingCat.{u} ⥤ Grpd.{v, w}} (f : G ⟶ H) :
    deRhamGrpdStack G ⟶ deRhamGrpdStack H :=
  whiskerLeft reducedQuotientFunctor.{u} f

/-- Unfolds `deRhamGrpdMap f` as left whiskering by `reducedQuotientFunctor`. -/
lemma deRhamGrpdMap_def {G H : CommRingCat.{u} ⥤ Grpd.{v, w}} (f : G ⟶ H) :
    deRhamGrpdMap f = whiskerLeft reducedQuotientFunctor.{u} f := rfl

/-- Component of `deRhamGrpdMap f` at a commutative ring `R`. -/
@[simp, grind =]
lemma deRhamGrpdMap_app {G H : CommRingCat.{u} ⥤ Grpd.{v, w}} (f : G ⟶ H) (R : CommRingCat.{u}) :
    (deRhamGrpdMap f).app R = f.app (reducedQuotientFunctor.obj R) := rfl

/-- The canonical unit morphism `X ⟶ X_dR` for a groupoid-valued stack
`X : CommRingCat.{u} ⥤ Grpd.{v, w}`. -/
def deRhamGrpdUnit (X : CommRingCat.{u} ⥤ Grpd.{v, w}) : X ⟶ deRhamGrpdStack X :=
  whiskerRight reducedQuotientProj.{u} X

/-- Unfolds `deRhamGrpdUnit X` as right whiskering of `reducedQuotientProj` by `X`. -/
lemma deRhamGrpdUnit_def (X : CommRingCat.{u} ⥤ Grpd.{v, w}) :
    deRhamGrpdUnit X = whiskerRight reducedQuotientProj.{u} X := rfl

/-- Component of `deRhamGrpdUnit X` at a commutative ring `R`. -/
@[simp, grind =]
lemma deRhamGrpdUnit_app (X : CommRingCat.{u} ⥤ Grpd.{v, w}) (R : CommRingCat.{u}) :
    (deRhamGrpdUnit X).app R = X.map (reducedQuotientProj.app R) := rfl

/-- Naturality of `deRhamGrpdUnit` with respect to morphisms of groupoid-valued stacks. -/
@[reassoc (attr := simp, grind =)]
theorem deRhamGrpdUnit_naturality {G H : CommRingCat.{u} ⥤ Grpd.{v, w}} (f : G ⟶ H) :
    f ≫ deRhamGrpdUnit H = deRhamGrpdUnit G ≫ deRhamGrpdMap f := by
  apply NatTrans.ext; funext R; exact (f.naturality (reducedQuotientProj.app R)).symm

/-- The canonical idempotence isomorphism `(X_dR)_dR ≅ X_dR` for a groupoid-valued stack `X`. -/
def deRhamGrpdIdemIso (X : CommRingCat.{u} ⥤ Grpd.{v, w}) :
    deRhamGrpdStack (deRhamGrpdStack X) ≅ deRhamGrpdStack X :=
  isoWhiskerRight reducedQuotientIdemIso.{u} X

/-- Unfolds `deRhamGrpdIdemIso X` as right whiskering of `reducedQuotientIdemIso` by `X`. -/
lemma deRhamGrpdIdemIso_def (X : CommRingCat.{u} ⥤ Grpd.{v, w}) :
    deRhamGrpdIdemIso X = isoWhiskerRight reducedQuotientIdemIso.{u} X := rfl

/-- Forward component of `deRhamGrpdIdemIso X` at a commutative ring `R`. -/
@[simp, grind =]
lemma deRhamGrpdIdemIso_hom_app (X : CommRingCat.{u} ⥤ Grpd.{v, w}) (R : CommRingCat.{u}) :
    (deRhamGrpdIdemIso X).hom.app R = X.map (reducedQuotientIdemIso.hom.app R) := rfl

/-- Inverse component of `deRhamGrpdIdemIso X` at `R` agrees with
`deRhamGrpdUnit (deRhamGrpdStack X)`. -/
lemma deRhamGrpdIdemIso_inv_app (X : CommRingCat.{u} ⥤ Grpd.{v, w}) (R : CommRingCat.{u}) :
    (deRhamGrpdIdemIso X).inv.app R = (deRhamGrpdUnit (deRhamGrpdStack X)).app R := by
  change X.map (reducedQuotientIdemIso.inv.app R) =
    X.map (reducedQuotientFunctor.map (reducedQuotientProj.app R))
  rw [reducedQuotientIdemIso_inv_app]
  congr 1; apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; ext x
  exact (reducedQuotientFunctor_map_mk (reducedQuotientProj.app R) x).symm

/-- The inverse of `deRhamGrpdIdemIso X` equals `deRhamGrpdUnit (deRhamGrpdStack X)`. -/
@[simp, grind =]
lemma deRhamGrpdIdemIso_inv (X : CommRingCat.{u} ⥤ Grpd.{v, w}) :
    (deRhamGrpdIdemIso X).inv = deRhamGrpdUnit (deRhamGrpdStack X) := by
  apply NatTrans.ext; funext R; exact deRhamGrpdIdemIso_inv_app X R

/-- Coincidence `deRhamGrpdUnit (deRhamGrpdStack X) = deRhamGrpdMap (deRhamGrpdUnit X)` of the
two groupoid de Rham units. -/
@[grind =]
lemma deRhamGrpdUnit_deRhamGrpdStack_eq_deRhamGrpdMap (X : CommRingCat.{u} ⥤ Grpd.{v, w}) :
    deRhamGrpdUnit (deRhamGrpdStack X) = deRhamGrpdMap (deRhamGrpdUnit X) := by
  apply NatTrans.ext; funext R
  change X.map (reducedQuotientFunctor.map (reducedQuotientProj.app R)) =
    X.map (reducedQuotientProj.app (reducedQuotientFunctor.obj R))
  congr 1; apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; ext r
  exact reducedQuotientFunctor_map_mk (reducedQuotientProj.app R) r

end DeRham

/-! ### 3. Explicit fiber products and formal completion of ring prestacks -/

section FiberProduct

/-- An element of the set-theoretic fiber product `A ×_S B` of two functions `f : A → S` and
`g : B → S`. -/
@[ext]
structure FiberPair {A B S : Type*} (f : A → S) (g : B → S) where
  /-- The first coordinate in `A`. -/
  fst : A
  /-- The second coordinate in `B`. -/
  snd : B
  /-- Compatibility of the two coordinates in `S`. -/
  comm : f fst = g snd

namespace FiberPair

section MapCongr

variable {A B S A' B' S' : Type*} {f : A → S} {g : B → S} {f' : A' → S'} {g' : B' → S'}

/-- Functorial map between fiber products induced by a commuting morphism of cospans. -/
@[simps]
def map (α : A → A') (β : B → B') (γ : S → S')
    (hα : ∀ a, f' (α a) = γ (f a)) (hβ : ∀ b, g' (β b) = γ (g b))
    (p : FiberPair f g) : FiberPair f' g' :=
  ⟨α p.fst, β p.snd, by rw [hα, p.comm, ← hβ]⟩

/-- Equivalence of fiber products induced by equivalences of the cospan vertices intertwining the
structure maps. -/
@[simps]
def equivCongr (eA : A ≃ A') (eB : B ≃ B') (eS : S ≃ S')
    (hA : ∀ a, f' (eA a) = eS (f a)) (hB : ∀ b, g' (eB b) = eS (g b)) :
    FiberPair f g ≃ FiberPair f' g' where
  toFun := map eA eB eS hA hB
  invFun := map eA.symm eB.symm eS.symm
    (fun a' ↦ eS.injective (by rw [← hA, eA.apply_symm_apply, eS.apply_symm_apply]))
    (fun b' ↦ eS.injective (by rw [← hB, eB.apply_symm_apply, eS.apply_symm_apply]))
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

end MapCongr

/-- Symmetry equivalence `FiberPair f g ≃ FiberPair g f` swapping the two coordinates. -/
@[simps]
def symm {A B S : Type*} {f : A → S} {g : B → S} : FiberPair f g ≃ FiberPair g f where
  toFun p := ⟨p.snd, p.fst, p.comm.symm⟩
  invFun q := ⟨q.snd, q.fst, q.comm.symm⟩
  left_inv p := by cases p; rfl
  right_inv q := by cases q; rfl

end FiberPair

section PrestackFiber

variable {W X Y Z X' Y' Z' : CommRingCat.{u} ⥤ Type v}

/-- The explicit pointwise fiber product `X ×_Z Y` of two morphisms of ring prestacks `f : X ⟶ Z`
and `g : Y ⟶ Z`. -/
def prestackFiberProduct (f : X ⟶ Z) (g : Y ⟶ Z) : CommRingCat.{u} ⥤ Type v where
  obj R := FiberPair (f.app R) (g.app R)
  map {R S} φ := ↾fun p ↦ ⟨X.map φ p.fst, Y.map φ p.snd, by
    have hf := types_congr_hom (f.naturality φ) p.fst
    have hg := types_congr_hom (g.naturality φ) p.snd
    simp only [types_comp_apply] at hf hg; rw [hf, hg, p.comm]⟩
  map_id R := by
    ext p
    · exact types_congr_hom (X.map_id R) p.fst
    · exact types_congr_hom (Y.map_id R) p.snd
  map_comp {R S T} φ ψ := by
    ext p
    · exact types_congr_hom (X.map_comp φ ψ) p.fst
    · exact types_congr_hom (Y.map_comp φ ψ) p.snd

/-- Unfolds `(prestackFiberProduct f g).obj R` as `FiberPair (f.app R) (g.app R)`. -/
lemma prestackFiberProduct_obj_def (f : X ⟶ Z) (g : Y ⟶ Z) (R : CommRingCat.{u}) :
    (prestackFiberProduct f g).obj R = FiberPair (f.app R) (g.app R) := rfl

/-- First coordinate of the functorial action of `prestackFiberProduct f g`. -/
@[simp, grind =]
lemma prestackFiberProduct_map_fst (f : X ⟶ Z) (g : Y ⟶ Z) {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (p : (prestackFiberProduct f g).obj R) :
    ((prestackFiberProduct f g).map φ p).fst = X.map φ p.fst := rfl

/-- Second coordinate of the functorial action of `prestackFiberProduct f g`. -/
@[simp, grind =]
lemma prestackFiberProduct_map_snd (f : X ⟶ Z) (g : Y ⟶ Z) {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (p : (prestackFiberProduct f g).obj R) :
    ((prestackFiberProduct f g).map φ p).snd = Y.map φ p.snd := rfl

/-- The first projection `X ×_Z Y ⟶ X` of the explicit fiber product of ring prestacks. -/
def prestackFiberProductFst (f : X ⟶ Z) (g : Y ⟶ Z) : prestackFiberProduct f g ⟶ X where
  app _ := ↾fun p ↦ p.fst
  naturality _ _ _ := by ext; rfl

/-- Pointwise formula for the first projection `prestackFiberProductFst f g`. -/
@[simp, grind =]
lemma prestackFiberProductFst_app (f : X ⟶ Z) (g : Y ⟶ Z) (R : CommRingCat.{u})
    (p : (prestackFiberProduct f g).obj R) : (prestackFiberProductFst f g).app R p = p.fst := rfl

/-- The second projection `X ×_Z Y ⟶ Y` of the explicit fiber product of ring prestacks. -/
def prestackFiberProductSnd (f : X ⟶ Z) (g : Y ⟶ Z) : prestackFiberProduct f g ⟶ Y where
  app _ := ↾fun p ↦ p.snd
  naturality _ _ _ := by ext; rfl

/-- Pointwise formula for the second projection `prestackFiberProductSnd f g`. -/
@[simp, grind =]
lemma prestackFiberProductSnd_app (f : X ⟶ Z) (g : Y ⟶ Z) (R : CommRingCat.{u})
    (p : (prestackFiberProduct f g).obj R) : (prestackFiberProductSnd f g).app R p = p.snd := rfl

/-- Commutativity of the explicit fiber product square `X ×_Z Y ⟶ X ⟶ Z` and
`X ×_Z Y ⟶ Y ⟶ Z`. -/
@[reassoc (attr := simp, grind =)]
theorem prestackFiberProduct_comm (f : X ⟶ Z) (g : Y ⟶ Z) :
    prestackFiberProductFst f g ≫ f = prestackFiberProductSnd f g ≫ g := by
  ext R p; exact p.comm

/-- Universal pairing morphism `W ⟶ X ×_Z Y` from a compatible pair `h : W ⟶ X` and `k : W ⟶ Y`
satisfying `h ≫ f = k ≫ g`. -/
def prestackFiberProductLift {f : X ⟶ Z} {g : Y ⟶ Z} (h : W ⟶ X) (k : W ⟶ Y)
    (w : h ≫ f = k ≫ g) : W ⟶ prestackFiberProduct f g where
  app R := ↾fun x ↦ ⟨h.app R x, k.app R x, types_congr_hom (congrArg (fun τ ↦ τ.app R) w) x⟩
  naturality {R S} φ := by
    ext x
    exact FiberPair.ext (types_congr_hom (h.naturality φ) x) (types_congr_hom (k.naturality φ) x)

/-- First coordinate of the universal lift `prestackFiberProductLift h k w`. -/
@[simp, grind =]
lemma prestackFiberProductLift_app_fst {f : X ⟶ Z} {g : Y ⟶ Z} (h : W ⟶ X) (k : W ⟶ Y)
    (w : h ≫ f = k ≫ g) (R : CommRingCat.{u}) (x : W.obj R) :
    ((prestackFiberProductLift h k w).app R x).fst = h.app R x := rfl

/-- Second coordinate of the universal lift `prestackFiberProductLift h k w`. -/
@[simp, grind =]
lemma prestackFiberProductLift_app_snd {f : X ⟶ Z} {g : Y ⟶ Z} (h : W ⟶ X) (k : W ⟶ Y)
    (w : h ≫ f = k ≫ g) (R : CommRingCat.{u}) (x : W.obj R) :
    ((prestackFiberProductLift h k w).app R x).snd = k.app R x := rfl

/-- Composing `prestackFiberProductLift h k w` with the first projection yields `h`. -/
@[reassoc (attr := simp, grind =)]
lemma prestackFiberProductLift_fst {f : X ⟶ Z} {g : Y ⟶ Z} (h : W ⟶ X) (k : W ⟶ Y)
    (w : h ≫ f = k ≫ g) : prestackFiberProductLift h k w ≫ prestackFiberProductFst f g = h := rfl

/-- Composing `prestackFiberProductLift h k w` with the second projection yields `k`. -/
@[reassoc (attr := simp, grind =)]
lemma prestackFiberProductLift_snd {f : X ⟶ Z} {g : Y ⟶ Z} (h : W ⟶ X) (k : W ⟶ Y)
    (w : h ≫ f = k ≫ g) : prestackFiberProductLift h k w ≫ prestackFiberProductSnd f g = k := rfl

/-- Functorial morphism `X ×_Z Y ⟶ X' ×_{Z'} Y'` induced by a morphism of cospans. -/
def prestackFiberProductMap {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') (hα : α ≫ f' = f ≫ γ) (hβ : β ≫ g' = g ≫ γ) :
    prestackFiberProduct f g ⟶ prestackFiberProduct f' g' :=
  prestackFiberProductLift (prestackFiberProductFst f g ≫ α) (prestackFiberProductSnd f g ≫ β)
    (by rw [Category.assoc, hα, prestackFiberProduct_comm_assoc, ← hβ, Category.assoc])

/-- First-projection compatibility for `prestackFiberProductMap α β γ hα hβ`. -/
@[reassoc (attr := simp, grind =)]
lemma prestackFiberProductMap_fst {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') (hα : α ≫ f' = f ≫ γ) (hβ : β ≫ g' = g ≫ γ) :
    prestackFiberProductMap α β γ hα hβ ≫ prestackFiberProductFst f' g' =
      prestackFiberProductFst f g ≫ α := rfl

/-- Second-projection compatibility for `prestackFiberProductMap α β γ hα hβ`. -/
@[reassoc (attr := simp, grind =)]
lemma prestackFiberProductMap_snd {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') (hα : α ≫ f' = f ≫ γ) (hβ : β ≫ g' = g ≫ γ) :
    prestackFiberProductMap α β γ hα hβ ≫ prestackFiberProductSnd f' g' =
      prestackFiberProductSnd f g ≫ β := rfl

/-- The explicit fiber product `prestackFiberProduct f g` forms a categorical pullback square in
`CommRingCat.{u} ⥤ Type v`. -/
theorem isPullback_prestackFiberProduct (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (prestackFiberProductFst f g) (prestackFiberProductSnd f g) f g := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ (prestackFiberProduct_comm f g)) ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ prestackFiberProductLift s.fst s.snd s.condition)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun s m hm₁ hm₂ ↦ ?_)
  ext R x
  exact FiberPair.ext (types_congr_hom (congrArg (fun τ ↦ τ.app R) hm₁) x)
    (types_congr_hom (congrArg (fun τ ↦ τ.app R) hm₂) x)

/-- The formal completion `Z^∧_Y` of a morphism of ring prestacks `f : Y ⟶ Z`, defined as the
explicit fiber product `Y_dR ×_{Z_dR} Z` along `deRhamMap f` and `deRhamUnit Z`. -/
def formalCompletion (f : Y ⟶ Z) : CommRingCat.{u} ⥤ Type v :=
  prestackFiberProduct (deRhamMap f) (deRhamUnit Z)

/-- Unfolds `formalCompletion f` as `prestackFiberProduct (deRhamMap f) (deRhamUnit Z)`. -/
lemma formalCompletion_def (f : Y ⟶ Z) :
    formalCompletion f = prestackFiberProduct (deRhamMap f) (deRhamUnit Z) := rfl

/-- First projection `formalCompletion f ⟶ deRhamPrestack Y`. -/
def formalCompletionFst (f : Y ⟶ Z) : formalCompletion f ⟶ deRhamPrestack Y :=
  prestackFiberProductFst (deRhamMap f) (deRhamUnit Z)

/-- Unfolds `formalCompletionFst f` as the first fiber-product projection. -/
lemma formalCompletionFst_def (f : Y ⟶ Z) :
    formalCompletionFst f = prestackFiberProductFst (deRhamMap f) (deRhamUnit Z) := rfl

/-- Second projection `formalCompletion f ⟶ Z`. -/
def formalCompletionSnd (f : Y ⟶ Z) : formalCompletion f ⟶ Z :=
  prestackFiberProductSnd (deRhamMap f) (deRhamUnit Z)

/-- Unfolds `formalCompletionSnd f` as the second fiber-product projection. -/
lemma formalCompletionSnd_def (f : Y ⟶ Z) :
    formalCompletionSnd f = prestackFiberProductSnd (deRhamMap f) (deRhamUnit Z) := rfl

/-- Pointwise formula for the first projection `formalCompletionFst f`. -/
@[grind =]
lemma formalCompletionFst_app (f : Y ⟶ Z) (R : CommRingCat.{u})
    (p : (formalCompletion f).obj R) : (formalCompletionFst f).app R p = p.fst := rfl

/-- Pointwise formula for the second projection `formalCompletionSnd f`. -/
@[simp, grind =]
lemma formalCompletionSnd_app (f : Y ⟶ Z) (R : CommRingCat.{u})
    (p : (formalCompletion f).obj R) : (formalCompletionSnd f).app R p = p.snd := rfl

/-- Commutativity of the formal completion pullback square for `f : Y ⟶ Z`. -/
@[reassoc (attr := simp, grind =)]
theorem formalCompletion_comm (f : Y ⟶ Z) :
    formalCompletionFst f ≫ deRhamMap f = formalCompletionSnd f ≫ deRhamUnit Z :=
  prestackFiberProduct_comm (deRhamMap f) (deRhamUnit Z)

/-- The formal completion square `formalCompletion f = Y_dR ×_{Z_dR} Z` is a pullback square. -/
theorem isPullback_formalCompletion (f : Y ⟶ Z) :
    IsPullback (formalCompletionFst f) (formalCompletionSnd f) (deRhamMap f) (deRhamUnit Z) :=
  isPullback_prestackFiberProduct (deRhamMap f) (deRhamUnit Z)

/-- The canonical lift `Y ⟶ formalCompletion f` induced by `deRhamUnit Y : Y ⟶ Y_dR` and
`f : Y ⟶ Z`. -/
def formalCompletionLift (f : Y ⟶ Z) : Y ⟶ formalCompletion f :=
  prestackFiberProductLift (deRhamUnit Y) f (deRhamUnit_naturality f).symm

/-- Unfolds `formalCompletionLift f` as a `prestackFiberProductLift`. -/
lemma formalCompletionLift_def (f : Y ⟶ Z) :
    formalCompletionLift f =
      prestackFiberProductLift (deRhamUnit Y) f (deRhamUnit_naturality f).symm := rfl

/-- Composing `formalCompletionLift f` with `formalCompletionFst f` yields `deRhamUnit Y`. -/
@[reassoc (attr := simp, grind =)]
theorem formalCompletionLift_fst (f : Y ⟶ Z) :
    formalCompletionLift f ≫ formalCompletionFst f = deRhamUnit Y := rfl

/-- Composing `formalCompletionLift f` with `formalCompletionSnd f` yields `f`. -/
@[reassoc (attr := simp, grind =)]
theorem formalCompletionLift_snd (f : Y ⟶ Z) :
    formalCompletionLift f ≫ formalCompletionSnd f = f := rfl

/-- Functorial morphism `formalCompletion f ⟶ formalCompletion f'` induced by a commuting square
`α ≫ f' = f ≫ β`. -/
def formalCompletionSquareMap {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (α : Y ⟶ Y') (β : Z ⟶ Z')
    (h : α ≫ f' = f ≫ β) : formalCompletion f ⟶ formalCompletion f' :=
  prestackFiberProductMap (deRhamMap α) β (deRhamMap β)
    (by rw [← deRhamMap_comp, h, deRhamMap_comp]) (deRhamUnit_naturality β)

/-- First-projection compatibility for `formalCompletionSquareMap α β h`. -/
@[reassoc (attr := simp, grind =)]
lemma formalCompletionSquareMap_fst {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (α : Y ⟶ Y') (β : Z ⟶ Z')
    (h : α ≫ f' = f ≫ β) :
    formalCompletionSquareMap α β h ≫ formalCompletionFst f' =
      formalCompletionFst f ≫ deRhamMap α := rfl

/-- Second-projection compatibility for `formalCompletionSquareMap α β h`. -/
@[reassoc (attr := simp, grind =)]
lemma formalCompletionSquareMap_snd {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (α : Y ⟶ Y') (β : Z ⟶ Z')
    (h : α ≫ f' = f ≫ β) :
    formalCompletionSquareMap α β h ≫ formalCompletionSnd f' = formalCompletionSnd f ≫ β := rfl

/-- Canonical morphism `formalCompletion (q ≫ f) ⟶ formalCompletion f` induced by precomposing
with `q : W ⟶ Y`. -/
def formalCompletionMapLeft (q : W ⟶ Y) (f : Y ⟶ Z) :
    formalCompletion (q ≫ f) ⟶ formalCompletion f :=
  formalCompletionSquareMap q (𝟙 Z) (by simp)

/-- Unfolds `formalCompletionMapLeft q f` as `formalCompletionSquareMap q (𝟙 Z) _`. -/
lemma formalCompletionMapLeft_def (q : W ⟶ Y) (f : Y ⟶ Z) :
    formalCompletionMapLeft q f = formalCompletionSquareMap q (𝟙 Z) (by simp) := rfl

/-- First-projection compatibility for `formalCompletionMapLeft q f`. -/
@[reassoc (attr := simp, grind =)]
lemma formalCompletionMapLeft_fst (q : W ⟶ Y) (f : Y ⟶ Z) :
    formalCompletionMapLeft q f ≫ formalCompletionFst f =
      formalCompletionFst (q ≫ f) ≫ deRhamMap q := rfl

/-- Second-projection compatibility for `formalCompletionMapLeft q f`. -/
@[reassoc (attr := simp, grind =)]
lemma formalCompletionMapLeft_snd (q : W ⟶ Y) (f : Y ⟶ Z) :
    formalCompletionMapLeft q f ≫ formalCompletionSnd f = formalCompletionSnd (q ≫ f) := by
  simp [formalCompletionMapLeft]

/-- Compatibility isomorphism identifying `formalCompletion f` with the explicit fiber product
`prestackFiberProduct (deRhamMap f) (deRhamUnit Z)`. -/
def formalCompletionFiberProductIso (f : Y ⟶ Z) :
    formalCompletion f ≅ prestackFiberProduct (deRhamMap f) (deRhamUnit Z) := Iso.refl _

/-- The forward morphism of `formalCompletionFiberProductIso f` is the identity. -/
@[simp, grind =]
lemma formalCompletionFiberProductIso_hom (f : Y ⟶ Z) :
    (formalCompletionFiberProductIso f).hom = 𝟙 (formalCompletion f) := rfl

/-- The inverse morphism of `formalCompletionFiberProductIso f` is the identity. -/
@[simp, grind =]
lemma formalCompletionFiberProductIso_inv (f : Y ⟶ Z) :
    (formalCompletionFiberProductIso f).inv = 𝟙 (formalCompletion f) := rfl

/-- The de Rham prestack functor commutes with explicit fiber products of ring prestacks:
`(X₁ ×_{X₀} X₂)_dR ≅ (X₁)_dR ×_{(X₀)_dR} (X₂)_dR`. -/
def deRhamPrestackFiberProductIso {X₀ X₁ X₂ : CommRingCat.{u} ⥤ Type v}
    (p₁ : X₁ ⟶ X₀) (p₂ : X₂ ⟶ X₀) :
    deRhamPrestack (prestackFiberProduct p₁ p₂) ≅
      prestackFiberProduct (deRhamMap p₁) (deRhamMap p₂) where
  hom := prestackFiberProductLift
    (deRhamMap (prestackFiberProductFst p₁ p₂))
    (deRhamMap (prestackFiberProductSnd p₁ p₂))
    (by rw [← deRhamMap_comp, ← deRhamMap_comp, prestackFiberProduct_comm])
  inv := { app R := ↾fun p ↦ ⟨p.fst, p.snd, p.comm⟩, naturality _ _ _ := by ext; rfl }
  hom_inv_id := by ext R p; exact FiberPair.ext rfl rfl
  inv_hom_id := by ext R p; exact FiberPair.ext rfl rfl

/-- First-projection compatibility for the forward map of `deRhamPrestackFiberProductIso`. -/
@[reassoc (attr := simp, grind =)]
lemma deRhamPrestackFiberProductIso_hom_fst {X₀ X₁ X₂ : CommRingCat.{u} ⥤ Type v}
    (p₁ : X₁ ⟶ X₀) (p₂ : X₂ ⟶ X₀) :
    (deRhamPrestackFiberProductIso p₁ p₂).hom ≫
        prestackFiberProductFst (deRhamMap p₁) (deRhamMap p₂) =
      deRhamMap (prestackFiberProductFst p₁ p₂) := rfl

/-- Second-projection compatibility for the forward map of `deRhamPrestackFiberProductIso`. -/
@[reassoc (attr := simp, grind =)]
lemma deRhamPrestackFiberProductIso_hom_snd {X₀ X₁ X₂ : CommRingCat.{u} ⥤ Type v}
    (p₁ : X₁ ⟶ X₀) (p₂ : X₂ ⟶ X₀) :
    (deRhamPrestackFiberProductIso p₁ p₂).hom ≫
        prestackFiberProductSnd (deRhamMap p₁) (deRhamMap p₂) =
      deRhamMap (prestackFiberProductSnd p₁ p₂) := rfl

/-- First-projection compatibility for the inverse map of `deRhamPrestackFiberProductIso`. -/
@[reassoc (attr := simp, grind =)]
lemma deRhamPrestackFiberProductIso_inv_fst {X₀ X₁ X₂ : CommRingCat.{u} ⥤ Type v}
    (p₁ : X₁ ⟶ X₀) (p₂ : X₂ ⟶ X₀) :
    (deRhamPrestackFiberProductIso p₁ p₂).inv ≫
        deRhamMap (prestackFiberProductFst p₁ p₂) =
      prestackFiberProductFst (deRhamMap p₁) (deRhamMap p₂) := rfl

/-- Second-projection compatibility for the inverse map of `deRhamPrestackFiberProductIso`. -/
@[reassoc (attr := simp, grind =)]
lemma deRhamPrestackFiberProductIso_inv_snd {X₀ X₁ X₂ : CommRingCat.{u} ⥤ Type v}
    (p₁ : X₁ ⟶ X₀) (p₂ : X₂ ⟶ X₀) :
    (deRhamPrestackFiberProductIso p₁ p₂).inv ≫
        deRhamMap (prestackFiberProductSnd p₁ p₂) =
      prestackFiberProductSnd (deRhamMap p₁) (deRhamMap p₂) := rfl

/-- Formal completion commutes with fiber products of morphisms of ring prestacks: given a cospan
of commuting squares `(Y₁ ⟶ Z₁) ⟶ (Y₀ ⟶ Z₀) ⟵ (Y₂ ⟶ Z₂)`, the formal completion of
`Y₁ ×_{Y₀} Y₂ ⟶ Z₁ ×_{Z₀} Z₂` is canonically isomorphic to
`formalCompletion f₁ ×_{formalCompletion f₀} formalCompletion f₂`. -/
def formalCompletionFiberProductCommIso
    {Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : CommRingCat.{u} ⥤ Type v}
    {f₀ : Y₀ ⟶ Z₀} {f₁ : Y₁ ⟶ Z₁} {f₂ : Y₂ ⟶ Z₂}
    (p₁ : Y₁ ⟶ Y₀) (q₁ : Z₁ ⟶ Z₀) (h₁ : p₁ ≫ f₀ = f₁ ≫ q₁)
    (p₂ : Y₂ ⟶ Y₀) (q₂ : Z₂ ⟶ Z₀) (h₂ : p₂ ≫ f₀ = f₂ ≫ q₂) :
    formalCompletion (prestackFiberProductMap f₁ f₂ f₀ h₁.symm h₂.symm) ≅
      prestackFiberProduct (formalCompletionSquareMap p₁ q₁ h₁)
        (formalCompletionSquareMap p₂ q₂ h₂) where
  hom := prestackFiberProductLift
    (formalCompletionSquareMap (prestackFiberProductFst p₁ p₂) (prestackFiberProductFst q₁ q₂)
      (prestackFiberProductMap_fst f₁ f₂ f₀ h₁.symm h₂.symm).symm)
    (formalCompletionSquareMap (prestackFiberProductSnd p₁ p₂) (prestackFiberProductSnd q₁ q₂)
      (prestackFiberProductMap_snd f₁ f₂ f₀ h₁.symm h₂.symm).symm)
    (by
      apply (isPullback_formalCompletion f₀).hom_ext
      · simp only [Category.assoc, formalCompletionSquareMap_fst,
          formalCompletionSquareMap_fst_assoc, ← deRhamMap_comp, prestackFiberProduct_comm]
      · simp only [Category.assoc, formalCompletionSquareMap_snd,
          formalCompletionSquareMap_snd_assoc, prestackFiberProduct_comm])
  inv := prestackFiberProductLift
    (prestackFiberProductLift
      (prestackFiberProductFst _ _ ≫ formalCompletionFst f₁)
      (prestackFiberProductSnd _ _ ≫ formalCompletionFst f₂)
      (by
        have hc := prestackFiberProduct_comm (formalCompletionSquareMap p₁ q₁ h₁)
          (formalCompletionSquareMap p₂ q₂ h₂)
        have hc1 := congrArg (· ≫ formalCompletionFst f₀) hc
        simpa only [Category.assoc, formalCompletionSquareMap_fst] using hc1) ≫
      (deRhamPrestackFiberProductIso p₁ p₂).inv)
    (prestackFiberProductLift
      (prestackFiberProductFst _ _ ≫ formalCompletionSnd f₁)
      (prestackFiberProductSnd _ _ ≫ formalCompletionSnd f₂)
      (by
        have hc := prestackFiberProduct_comm (formalCompletionSquareMap p₁ q₁ h₁)
          (formalCompletionSquareMap p₂ q₂ h₂)
        have hc2 := congrArg (· ≫ formalCompletionSnd f₀) hc
        simpa only [Category.assoc, formalCompletionSquareMap_snd] using hc2))
    (by
      ext R x
      exact FiberPair.ext (x.fst).comm (x.snd).comm)
  hom_inv_id := by
    ext R x
    exact FiberPair.ext (FiberPair.ext rfl rfl) (FiberPair.ext rfl rfl)
  inv_hom_id := by
    ext R x
    exact FiberPair.ext (FiberPair.ext rfl rfl) (FiberPair.ext rfl rfl)

/-- First-projection compatibility for the forward map of
`formalCompletionFiberProductCommIso`. -/
@[reassoc (attr := simp, grind =)]
lemma formalCompletionFiberProductCommIso_hom_fst
    {Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : CommRingCat.{u} ⥤ Type v}
    {f₀ : Y₀ ⟶ Z₀} {f₁ : Y₁ ⟶ Z₁} {f₂ : Y₂ ⟶ Z₂}
    (p₁ : Y₁ ⟶ Y₀) (q₁ : Z₁ ⟶ Z₀) (h₁ : p₁ ≫ f₀ = f₁ ≫ q₁)
    (p₂ : Y₂ ⟶ Y₀) (q₂ : Z₂ ⟶ Z₀) (h₂ : p₂ ≫ f₀ = f₂ ≫ q₂) :
    (formalCompletionFiberProductCommIso p₁ q₁ h₁ p₂ q₂ h₂).hom ≫
        prestackFiberProductFst (formalCompletionSquareMap p₁ q₁ h₁)
          (formalCompletionSquareMap p₂ q₂ h₂) =
      formalCompletionSquareMap (prestackFiberProductFst p₁ p₂) (prestackFiberProductFst q₁ q₂)
        (prestackFiberProductMap_fst f₁ f₂ f₀ h₁.symm h₂.symm).symm := rfl

/-- Second-projection compatibility for the forward map of
`formalCompletionFiberProductCommIso`. -/
@[reassoc (attr := simp, grind =)]
lemma formalCompletionFiberProductCommIso_hom_snd
    {Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : CommRingCat.{u} ⥤ Type v}
    {f₀ : Y₀ ⟶ Z₀} {f₁ : Y₁ ⟶ Z₁} {f₂ : Y₂ ⟶ Z₂}
    (p₁ : Y₁ ⟶ Y₀) (q₁ : Z₁ ⟶ Z₀) (h₁ : p₁ ≫ f₀ = f₁ ≫ q₁)
    (p₂ : Y₂ ⟶ Y₀) (q₂ : Z₂ ⟶ Z₀) (h₂ : p₂ ≫ f₀ = f₂ ≫ q₂) :
    (formalCompletionFiberProductCommIso p₁ q₁ h₁ p₂ q₂ h₂).hom ≫
        prestackFiberProductSnd (formalCompletionSquareMap p₁ q₁ h₁)
          (formalCompletionSquareMap p₂ q₂ h₂) =
      formalCompletionSquareMap (prestackFiberProductSnd p₁ p₂) (prestackFiberProductSnd q₁ q₂)
        (prestackFiberProductMap_snd f₁ f₂ f₀ h₁.symm h₂.symm).symm := rfl

/-- Compatibility of the inverse of `formalCompletionFiberProductCommIso` with the projection to
`(Y₁)_dR`. -/
@[reassoc (attr := simp, grind =)]
lemma formalCompletionFiberProductCommIso_inv_fst_fst
    {Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : CommRingCat.{u} ⥤ Type v}
    {f₀ : Y₀ ⟶ Z₀} {f₁ : Y₁ ⟶ Z₁} {f₂ : Y₂ ⟶ Z₂}
    (p₁ : Y₁ ⟶ Y₀) (q₁ : Z₁ ⟶ Z₀) (h₁ : p₁ ≫ f₀ = f₁ ≫ q₁)
    (p₂ : Y₂ ⟶ Y₀) (q₂ : Z₂ ⟶ Z₀) (h₂ : p₂ ≫ f₀ = f₂ ≫ q₂) :
    (formalCompletionFiberProductCommIso p₁ q₁ h₁ p₂ q₂ h₂).inv ≫
        formalCompletionFst (prestackFiberProductMap f₁ f₂ f₀ h₁.symm h₂.symm) ≫
        deRhamMap (prestackFiberProductFst p₁ p₂) =
      prestackFiberProductFst (formalCompletionSquareMap p₁ q₁ h₁)
        (formalCompletionSquareMap p₂ q₂ h₂) ≫ formalCompletionFst f₁ := rfl

/-- Compatibility of the inverse of `formalCompletionFiberProductCommIso` with the second
projection to `(Y₂)_dR`. -/
@[reassoc (attr := simp, grind =)]
lemma formalCompletionFiberProductCommIso_inv_fst_snd
    {Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : CommRingCat.{u} ⥤ Type v}
    {f₀ : Y₀ ⟶ Z₀} {f₁ : Y₁ ⟶ Z₁} {f₂ : Y₂ ⟶ Z₂}
    (p₁ : Y₁ ⟶ Y₀) (q₁ : Z₁ ⟶ Z₀) (h₁ : p₁ ≫ f₀ = f₁ ≫ q₁)
    (p₂ : Y₂ ⟶ Y₀) (q₂ : Z₂ ⟶ Z₀) (h₂ : p₂ ≫ f₀ = f₂ ≫ q₂) :
    (formalCompletionFiberProductCommIso p₁ q₁ h₁ p₂ q₂ h₂).inv ≫
        formalCompletionFst (prestackFiberProductMap f₁ f₂ f₀ h₁.symm h₂.symm) ≫
        deRhamMap (prestackFiberProductSnd p₁ p₂) =
      prestackFiberProductSnd (formalCompletionSquareMap p₁ q₁ h₁)
        (formalCompletionSquareMap p₂ q₂ h₂) ≫ formalCompletionFst f₂ := rfl

/-- Compatibility of the inverse of `formalCompletionFiberProductCommIso` with the projection to
`Z₁`. -/
@[reassoc (attr := simp, grind =)]
lemma formalCompletionFiberProductCommIso_inv_snd_fst
    {Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : CommRingCat.{u} ⥤ Type v}
    {f₀ : Y₀ ⟶ Z₀} {f₁ : Y₁ ⟶ Z₁} {f₂ : Y₂ ⟶ Z₂}
    (p₁ : Y₁ ⟶ Y₀) (q₁ : Z₁ ⟶ Z₀) (h₁ : p₁ ≫ f₀ = f₁ ≫ q₁)
    (p₂ : Y₂ ⟶ Y₀) (q₂ : Z₂ ⟶ Z₀) (h₂ : p₂ ≫ f₀ = f₂ ≫ q₂) :
    (formalCompletionFiberProductCommIso p₁ q₁ h₁ p₂ q₂ h₂).inv ≫
        formalCompletionSnd (prestackFiberProductMap f₁ f₂ f₀ h₁.symm h₂.symm) ≫
        prestackFiberProductFst q₁ q₂ =
      prestackFiberProductFst (formalCompletionSquareMap p₁ q₁ h₁)
        (formalCompletionSquareMap p₂ q₂ h₂) ≫ formalCompletionSnd f₁ := rfl

/-- Compatibility of the inverse of `formalCompletionFiberProductCommIso` with the projection to
`Z₂`. -/
@[reassoc (attr := simp, grind =)]
lemma formalCompletionFiberProductCommIso_inv_snd_snd
    {Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : CommRingCat.{u} ⥤ Type v}
    {f₀ : Y₀ ⟶ Z₀} {f₁ : Y₁ ⟶ Z₁} {f₂ : Y₂ ⟶ Z₂}
    (p₁ : Y₁ ⟶ Y₀) (q₁ : Z₁ ⟶ Z₀) (h₁ : p₁ ≫ f₀ = f₁ ≫ q₁)
    (p₂ : Y₂ ⟶ Y₀) (q₂ : Z₂ ⟶ Z₀) (h₂ : p₂ ≫ f₀ = f₂ ≫ q₂) :
    (formalCompletionFiberProductCommIso p₁ q₁ h₁ p₂ q₂ h₂).inv ≫
        formalCompletionSnd (prestackFiberProductMap f₁ f₂ f₀ h₁.symm h₂.symm) ≫
        prestackFiberProductSnd q₁ q₂ =
      prestackFiberProductSnd (formalCompletionSquareMap p₁ q₁ h₁)
        (formalCompletionSquareMap p₂ q₂ h₂) ≫ formalCompletionSnd f₂ := rfl

end PrestackFiber

end FiberProduct

/-! ### 4. Nil-isomorphisms and formal completion collapse -/

section NilIsomorphism

variable {W Y Z : CommRingCat.{u} ⥤ Type v}

/-- A morphism of ring prestacks `f : Y ⟶ Z` is a nil-isomorphism if the induced morphism
`deRhamMap f : Y_dR ⟶ Z_dR` is an isomorphism. -/
class IsNilIsomorphism (f : Y ⟶ Z) : Prop where
  /-- The de Rham map `deRhamMap f` is an isomorphism. -/
  isIso_deRhamMap : IsIso (deRhamMap f)

attribute [instance] IsNilIsomorphism.isIso_deRhamMap

/-- A morphism `f` is a nil-isomorphism iff `deRhamMap f` is an isomorphism. -/
@[simp, grind =]
theorem isNilIsomorphism_iff (f : Y ⟶ Z) : IsNilIsomorphism f ↔ IsIso (deRhamMap f) :=
  ⟨fun h ↦ h.isIso_deRhamMap, fun h ↦ ⟨h⟩⟩

/-- A morphism of ring prestacks `f : Y ⟶ Z` is a nil-isomorphism if and only if `f.app R` is
bijective for every reduced commutative ring `R`. -/
theorem isNilIsomorphism_iff_bijective_of_isReduced (f : Y ⟶ Z) :
    IsNilIsomorphism f ↔ ∀ (R : CommRingCat.{u}) [IsReduced R], Function.Bijective (f.app R) := by
  rw [isNilIsomorphism_iff, NatTrans.isIso_iff_isIso_app]
  constructor
  · intro h R _
    have : IsIso (reducedQuotientProj.app R) := isIso_reducedQuotientProj_of_isReduced R
    have hR : IsIso ((deRhamMap f).app R) := h R
    have hnat : f.app R ≫ Z.map (reducedQuotientProj.app R) =
        Y.map (reducedQuotientProj.app R) ≫ (deRhamMap f).app R :=
      (f.naturality (reducedQuotientProj.app R)).symm
    have : IsIso (f.app R ≫ Z.map (reducedQuotientProj.app R)) := by
      rw [hnat]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hR
    have hf : IsIso (f.app R) :=
      IsIso.of_isIso_comp_right (f.app R) (Z.map (reducedQuotientProj.app R))
    exact (isIso_iff_bijective (f.app R)).mp hf
  · intro h R
    exact (isIso_iff_bijective (f.app (reducedQuotientFunctor.obj R))).mpr
      (h (reducedQuotientFunctor.obj R))

/-- Every isomorphism of ring prestacks is a nil-isomorphism. -/
theorem isNilIsomorphism_of_isIso (f : Y ⟶ Z) [IsIso f] : IsNilIsomorphism f := by
  rw [isNilIsomorphism_iff]; change IsIso (deRhamFunctor.map f); infer_instance

/-- Nil-isomorphisms are closed under composition. -/
theorem isNilIsomorphism_comp (f : W ⟶ Y) (g : Y ⟶ Z) [IsNilIsomorphism f] [IsNilIsomorphism g] :
    IsNilIsomorphism (f ≫ g) := by
  rw [isNilIsomorphism_iff, deRhamMap_comp]; infer_instance

/-- The canonical lift `Y ⟶ formalCompletion f` is always a nil-isomorphism. -/
theorem isNilIsomorphism_formalCompletionLift (f : Y ⟶ Z) :
    IsNilIsomorphism (formalCompletionLift f) := by
  rw [isNilIsomorphism_iff_bijective_of_isReduced]
  intro R _
  have : IsIso (reducedQuotientProj.app R) := isIso_reducedQuotientProj_of_isReduced R
  have hY : Function.Bijective ((deRhamUnit Y).app R) :=
    (isIso_iff_bijective (Y.map (reducedQuotientProj.app R))).mp inferInstance
  have hZ : Function.Bijective ((deRhamUnit Z).app R) :=
    (isIso_iff_bijective (Z.map (reducedQuotientProj.app R))).mp inferInstance
  refine ⟨fun y₁ y₂ h ↦ hY.1 (congrArg FiberPair.fst h), fun p ↦ ?_⟩
  obtain ⟨y, hy⟩ := hY.2 p.fst
  refine ⟨y, FiberPair.ext hy (hZ.1 ?_)⟩
  have hnat := types_congr_hom (f.naturality (reducedQuotientProj.app R)) y
  simp only [types_comp_apply] at hnat
  change (deRhamUnit Z).app R (f.app R y) = (deRhamUnit Z).app R p.snd
  rw [← p.comm, ← hy]; exact hnat.symm

/-- When `f : Y ⟶ Z` is a nil-isomorphism, the second projection `formalCompletion f ⟶ Z` is an
isomorphism `formalCompletion f ≅ Z`. -/
noncomputable def formalCompletionIsoOfNilIso {f : Y ⟶ Z} (hf : IsNilIsomorphism f) :
    formalCompletion f ≅ Z := by
  have : IsIso (deRhamMap f) := hf.isIso_deRhamMap
  have : IsIso (formalCompletionSnd f) := (isPullback_formalCompletion f).isIso_snd_of_isIso
  exact asIso (formalCompletionSnd f)

/-- The forward morphism of `formalCompletionIsoOfNilIso hf` is `formalCompletionSnd f`. -/
@[simp, grind =]
lemma formalCompletionIsoOfNilIso_hom {f : Y ⟶ Z} (hf : IsNilIsomorphism f) :
    (formalCompletionIsoOfNilIso hf).hom = formalCompletionSnd f := rfl

/-- Composing `f` with `(formalCompletionIsoOfNilIso hf).inv` yields `formalCompletionLift f`. -/
@[reassoc (attr := simp, grind =)]
lemma comp_formalCompletionIsoOfNilIso_inv {f : Y ⟶ Z} (hf : IsNilIsomorphism f) :
    f ≫ (formalCompletionIsoOfNilIso hf).inv = formalCompletionLift f := by
  rw [Iso.comp_inv_eq, formalCompletionIsoOfNilIso_hom, formalCompletionLift_snd]

/-- Precomposing `f : Y ⟶ Z` with a nil-isomorphism `q : W ⟶ Y` induces a canonical isomorphism
`formalCompletion (q ≫ f) ≅ formalCompletion f`. -/
noncomputable def formalCompletionCongrOfNilIso {q : W ⟶ Y} (hq : IsNilIsomorphism q)
    (f : Y ⟶ Z) : formalCompletion (q ≫ f) ≅ formalCompletion f := by
  have : IsIso (deRhamMap q) := hq.isIso_deRhamMap
  have hinv_comm :
      (formalCompletionFst f ≫ inv (deRhamMap q)) ≫ deRhamMap (q ≫ f) =
        formalCompletionSnd f ≫ deRhamUnit Z := by
    rw [deRhamMap_comp, Category.assoc, IsIso.inv_hom_id_assoc, formalCompletion_comm]
  let invHom : formalCompletion f ⟶ formalCompletion (q ≫ f) :=
    prestackFiberProductLift (formalCompletionFst f ≫ inv (deRhamMap q))
      (formalCompletionSnd f) hinv_comm
  have hinv_fst : invHom ≫ formalCompletionFst (q ≫ f) =
      formalCompletionFst f ≫ inv (deRhamMap q) := rfl
  have hinv_snd : invHom ≫ formalCompletionSnd (q ≫ f) = formalCompletionSnd f := rfl
  refine ⟨formalCompletionMapLeft q f, invHom, ?_, ?_⟩
  · apply (isPullback_formalCompletion (q ≫ f)).hom_ext
    · rw [Category.assoc, hinv_fst, formalCompletionMapLeft_fst_assoc,
        IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hinv_snd, formalCompletionMapLeft_snd, Category.id_comp]
  · apply (isPullback_formalCompletion f).hom_ext
    · rw [Category.assoc, formalCompletionMapLeft_fst, ← Category.assoc, hinv_fst,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, formalCompletionMapLeft_snd, hinv_snd, Category.id_comp]

/-- Forward morphism of `formalCompletionCongrOfNilIso hq f` is `formalCompletionMapLeft q f`. -/
@[simp, grind =]
lemma formalCompletionCongrOfNilIso_hom {q : W ⟶ Y} (hq : IsNilIsomorphism q) (f : Y ⟶ Z) :
    (formalCompletionCongrOfNilIso hq f).hom = formalCompletionMapLeft q f := rfl

end NilIsomorphism

/-! ### 5. Concrete infinitesimal prestacks and separation witnesses -/

section ConcretePrestacks

/-- The terminal (point) ring prestack `R ↦ PUnit`. -/
def pointPrestack : CommRingCat.{u} ⥤ Type v where
  obj _ := PUnit
  map _ := ↾fun _ ↦ PUnit.unit

/-- Unfolds `pointPrestack.obj R` as `PUnit`. -/
lemma pointPrestack_obj_def (R : CommRingCat.{u}) :
    pointPrestack.{u, v}.obj R = PUnit.{v + 1} := rfl

/-- The morphism action of `pointPrestack` is constant at `PUnit.unit`. -/
@[simp, grind =]
lemma pointPrestack_map {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : pointPrestack.{u, v}.obj R) :
    pointPrestack.{u, v}.map φ x = PUnit.unit := rfl

/-- The affine line ring prestack `𝔸¹ : R ↦ R`. -/
def affineLinePrestack : CommRingCat.{u} ⥤ Type u where
  obj R := R
  map φ := ↾fun x ↦ φ x

/-- Unfolds `affineLinePrestack.obj R` as `R`. -/
lemma affineLinePrestack_obj_def (R : CommRingCat.{u}) : affineLinePrestack.{u}.obj R = R := rfl

/-- The morphism action of `affineLinePrestack` on `φ : R ⟶ S` is evaluation of `φ`. -/
@[simp, grind =]
lemma affineLinePrestack_map {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : R) :
    affineLinePrestack.{u}.map φ x = φ x := rfl

/-- The first-order infinitesimal disk `𝔻₁ : R ↦ {x : R // x ^ 2 = 0}`. -/
def firstOrderDisk : CommRingCat.{u} ⥤ Type u where
  obj R := {x : R // x ^ 2 = 0}
  map {R S} φ := ↾fun x ↦ ⟨φ x.1, by rw [← map_pow, x.2, map_zero]⟩
  map_id R := by ext x; rfl
  map_comp {R S T} φ ψ := by ext x; rfl

/-- Unfolds `firstOrderDisk.obj R` as `{x : R // x ^ 2 = 0}`. -/
lemma firstOrderDisk_obj_def (R : CommRingCat.{u}) :
    firstOrderDisk.{u}.obj R = {x : R // x ^ 2 = 0} := rfl

/-- Underlying value of `firstOrderDisk.map φ x` is `φ x.1`. -/
@[simp, grind =]
lemma firstOrderDisk_map_val {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : firstOrderDisk.{u}.obj R) :
    (firstOrderDisk.{u}.map φ x).1 = φ x.1 := rfl

/-- The zero section `pointPrestack ⟶ firstOrderDisk` picking `0 ∈ {x : R // x ^ 2 = 0}`. -/
def zeroSectionDisk : pointPrestack.{u, u} ⟶ firstOrderDisk.{u} where
  app R := ↾fun _ ↦ ⟨0, zero_pow two_ne_zero⟩
  naturality {R S} φ := by ext _; exact Subtype.ext (map_zero φ.hom).symm

/-- Underlying value of `zeroSectionDisk.app R x` is `0`. -/
@[simp, grind =]
lemma zeroSectionDisk_app_val (R : CommRingCat.{u}) (x : pointPrestack.{u, u}.obj R) :
    (zeroSectionDisk.{u}.app R x).1 = (0 : R) := rfl

/-- The `ι`-indexed first-order infinitesimal jet prestack
`R ↦ {v : ι → R // ∀ j, v j ^ 2 = 0}`. -/
def infinitesimalJetPrestack (ι : Type u) : CommRingCat.{u} ⥤ Type u where
  obj R := {v : ι → R // ∀ j, v j ^ 2 = 0}
  map {R S} φ := ↾fun v ↦ ⟨fun j ↦ φ (v.1 j), fun j ↦ by rw [← map_pow, v.2 j, map_zero]⟩
  map_id R := by ext v; rfl
  map_comp {R S T} φ ψ := by ext v; rfl

/-- Unfolds `(infinitesimalJetPrestack ι).obj R` as `{v : ι → R // ∀ j, v j ^ 2 = 0}`. -/
lemma infinitesimalJetPrestack_obj_def (ι : Type u) (R : CommRingCat.{u}) :
    (infinitesimalJetPrestack ι).obj R = {v : ι → R // ∀ j, v j ^ 2 = 0} := rfl

/-- Coordinate `j` of `(infinitesimalJetPrestack ι).map φ v` is `φ (v.1 j)`. -/
@[simp, grind =]
lemma infinitesimalJetPrestack_map_val (ι : Type u) {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (v : (infinitesimalJetPrestack ι).obj R) (j : ι) :
    ((infinitesimalJetPrestack ι).map φ v).1 j = φ (v.1 j) := rfl

/-- The zero section `pointPrestack ⟶ infinitesimalJetPrestack ι` picking the zero family. -/
def zeroSectionJet (ι : Type u) : pointPrestack.{u, u} ⟶ infinitesimalJetPrestack ι where
  app R := ↾fun _ ↦ ⟨fun _ ↦ 0, fun _ ↦ zero_pow two_ne_zero⟩
  naturality {R S} φ := by ext _; exact Subtype.ext (funext fun _ ↦ (map_zero φ.hom).symm)

/-- Coordinate `j` of `(zeroSectionJet ι).app R x` is `0`. -/
@[simp, grind =]
lemma zeroSectionJet_app_val (ι : Type u) (R : CommRingCat.{u})
    (x : pointPrestack.{u, u}.obj R) (j : ι) :
    ((zeroSectionJet ι).app R x).1 j = (0 : R) := rfl

/-- Identification of the `PUnit`-indexed infinitesimal jet prestack with `firstOrderDisk`. -/
def infinitesimalJetUnitIso : infinitesimalJetPrestack PUnit.{u + 1} ≅ firstOrderDisk.{u} :=
  NatIso.ofComponents
    (fun R ↦
      { hom := ↾fun v ↦ ⟨v.1 PUnit.unit, v.2 PUnit.unit⟩
        inv := ↾fun x ↦ ⟨fun _ ↦ x.1, fun _ ↦ x.2⟩
        hom_inv_id := by ext v; exact Subtype.ext (funext fun ⟨⟩ ↦ rfl)
        inv_hom_id := by ext x; exact Subtype.ext rfl })
    (fun {R S} φ ↦ by ext v; exact Subtype.ext rfl)

/-- Forward map of `infinitesimalJetUnitIso` evaluates a `PUnit`-indexed family at `PUnit.unit`. -/
@[simp, grind =]
lemma infinitesimalJetUnitIso_hom_val (R : CommRingCat.{u})
    (v : (infinitesimalJetPrestack PUnit.{u + 1}).obj R) :
    (infinitesimalJetUnitIso.hom.app R v).1 = v.1 PUnit.unit := rfl

/-- Inverse map of `infinitesimalJetUnitIso` duplicates `x.1` at every index `j`. -/
@[simp, grind =]
lemma infinitesimalJetUnitIso_inv_val (R : CommRingCat.{u})
    (x : firstOrderDisk.{u}.obj R) (j : PUnit.{u + 1}) :
    (infinitesimalJetUnitIso.inv.app R x).1 j = x.1 := rfl

/-- The element `DualNumber.eps` is nonzero in `DualNumber (ULift.{u} ℤ)`. -/
private lemma dualNumber_zero_ne_eps : (0 : DualNumber (ULift.{u} ℤ)) ≠ DualNumber.eps := by
  intro h
  have hsnd := congrArg TrivSqZeroExt.snd h
  simp only [TrivSqZeroExt.snd_zero, DualNumber.snd_eps] at hsnd
  exact zero_ne_one (congrArg ULift.down hsnd)

/-- The zero section `pointPrestack ⟶ firstOrderDisk` is a nil-isomorphism. -/
theorem isNilIsomorphism_zeroSectionDisk : IsNilIsomorphism zeroSectionDisk.{u} := by
  rw [isNilIsomorphism_iff_bijective_of_isReduced]
  intro R _
  exact ⟨fun a b _ ↦ Subsingleton.elim (α := PUnit) a b,
    fun x ↦ ⟨PUnit.unit, Subtype.ext (eq_zero_of_pow_eq_zero x.2).symm⟩⟩

/-- The zero section `pointPrestack ⟶ firstOrderDisk` is not an isomorphism, witnessed on the
dual numbers `DualNumber (ULift.{u} ℤ)`. -/
theorem not_isIso_zeroSectionDisk : ¬ IsIso zeroSectionDisk.{u} := by
  intro h
  have hbij :=
    (isIso_iff_bijective (zeroSectionDisk.{u}.app (CommRingCat.of (DualNumber (ULift.{u} ℤ))))).mp
      ((NatTrans.isIso_iff_isIso_app zeroSectionDisk.{u}).mp h
        (CommRingCat.of (DualNumber (ULift.{u} ℤ))))
  obtain ⟨_, hu⟩ := hbij.2 ⟨DualNumber.eps, DualNumber.eps_pow_two⟩
  exact dualNumber_zero_ne_eps (congrArg Subtype.val hu)

/-- The zero section `pointPrestack ⟶ infinitesimalJetPrestack ι` is a nil-isomorphism for every
index type `ι`. -/
theorem isNilIsomorphism_zeroSectionJet (ι : Type u) : IsNilIsomorphism (zeroSectionJet ι) := by
  rw [isNilIsomorphism_iff_bijective_of_isReduced]
  intro R _
  exact ⟨fun a b _ ↦ Subsingleton.elim (α := PUnit) a b,
    fun v ↦ ⟨PUnit.unit, Subtype.ext (funext fun j ↦ (eq_zero_of_pow_eq_zero (v.2 j)).symm)⟩⟩

/-- Whenever `ι` is nonempty, the zero section `pointPrestack ⟶ infinitesimalJetPrestack ι` is not
an isomorphism, witnessed by `DualNumber (ULift.{u} ℤ)`. -/
theorem not_isIso_zeroSectionJet (ι : Type u) [Nonempty ι] : ¬ IsIso (zeroSectionJet ι) := by
  intro h
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hbij :=
    (isIso_iff_bijective ((zeroSectionJet ι).app (CommRingCat.of (DualNumber (ULift.{u} ℤ))))).mp
      ((NatTrans.isIso_iff_isIso_app (zeroSectionJet ι)).mp h
        (CommRingCat.of (DualNumber (ULift.{u} ℤ))))
  obtain ⟨_, hu⟩ := hbij.2 ⟨fun _ ↦ DualNumber.eps, fun _ ↦ DualNumber.eps_pow_two⟩
  exact dualNumber_zero_ne_eps (congrFun (congrArg Subtype.val hu) j₀)

/-- The zero section `pointPrestack ⟶ infinitesimalJetPrestack ι` is an isomorphism if and only if
the index type `ι` is empty. -/
@[simp, grind =]
theorem isIso_zeroSectionJet_iff (ι : Type u) : IsIso (zeroSectionJet ι) ↔ IsEmpty ι := by
  constructor
  · intro h; by_contra hne; rw [not_isEmpty_iff] at hne; exact not_isIso_zeroSectionJet ι h
  · intro h; rw [NatTrans.isIso_iff_isIso_app]; intro R; rw [isIso_iff_bijective]
    exact ⟨fun a b _ ↦ Subsingleton.elim (α := PUnit) a b,
      fun v ↦ ⟨PUnit.unit, Subtype.ext (funext fun j ↦ (h.false j).elim)⟩⟩

/-- The formal completion of the zero section `pointPrestack ⟶ infinitesimalJetPrestack ι` recovers
`infinitesimalJetPrestack ι`. -/
noncomputable def formalCompletionZeroSectionJetIso (ι : Type u) :
    formalCompletion (zeroSectionJet ι) ≅ infinitesimalJetPrestack ι :=
  formalCompletionIsoOfNilIso (isNilIsomorphism_zeroSectionJet ι)

/-- Forward morphism of `formalCompletionZeroSectionJetIso ι` is `formalCompletionSnd`. -/
@[simp, grind =]
lemma formalCompletionZeroSectionJetIso_hom (ι : Type u) :
    (formalCompletionZeroSectionJetIso ι).hom = formalCompletionSnd (zeroSectionJet ι) := rfl

/-- Separation witness: there exist ring prestacks and a nil-isomorphism between them that is not
an isomorphism. -/
theorem exists_isNilIsomorphism_not_isIso :
    ∃ (Y Z : CommRingCat.{u} ⥤ Type u) (f : Y ⟶ Z), IsNilIsomorphism f ∧ ¬ IsIso f :=
  ⟨pointPrestack.{u, u}, firstOrderDisk.{u}, zeroSectionDisk.{u},
    isNilIsomorphism_zeroSectionDisk, not_isIso_zeroSectionDisk⟩

/-- The zero section `pointPrestack ⟶ affineLinePrestack`. -/
private def zeroSectionAffineLine : pointPrestack.{u, u} ⟶ affineLinePrestack.{u} where
  app R := ↾fun _ ↦ (0 : R)
  naturality {R S} φ := by ext _; exact (map_zero φ.hom).symm

/-- Separation witness: not every morphism of ring prestacks is a nil-isomorphism, witnessed by
the zero section `pointPrestack ⟶ affineLinePrestack` over the reduced ring `ULift.{u} ℤ`. -/
theorem exists_not_isNilIsomorphism :
    ∃ (Y Z : CommRingCat.{u} ⥤ Type u) (f : Y ⟶ Z), ¬ IsNilIsomorphism f := by
  refine ⟨pointPrestack.{u, u}, affineLinePrestack.{u}, zeroSectionAffineLine.{u}, ?_⟩
  rw [isNilIsomorphism_iff_bijective_of_isReduced]
  intro h
  have : IsReduced (CommRingCat.of (ULift.{u} ℤ)) :=
    ⟨fun x ⟨n, hn⟩ ↦ ULift.ext (eq_zero_of_pow_eq_zero (by simpa using congrArg ULift.down hn))⟩
  obtain ⟨_, hu⟩ := (h (CommRingCat.of (ULift.{u} ℤ))).2 (ULift.up (1 : ℤ))
  exact zero_ne_one (congrArg ULift.down hu)

end ConcretePrestacks

end AlgebraicGeometry
