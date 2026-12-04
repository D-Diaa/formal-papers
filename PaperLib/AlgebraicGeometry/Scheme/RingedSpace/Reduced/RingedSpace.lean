module

public import PaperLib.AlgebraicGeometry.Scheme.RingedSpace.Reduced.Basic

import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Topology.Sheaves.Sheafify
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent

/-!
# The Reduced Structure Sheaf and Reduction Functor on `RingedSpace`

This module constructs the sheafified reduced structure sheaf
`PaperLib.AlgebraicGeometry.RingedSpace.reducedSheaf`, the underlying reduced ringed space
`PaperLib.AlgebraicGeometry.RingedSpace.reduced` ($X_{\mathrm{red}}$), the canonical reduction
morphism `PaperLib.AlgebraicGeometry.RingedSpace.toReduced` ($r_X : X_{\mathrm{red}} \to X$), its
stalk isomorphism and sectionwise kernel, the universal factorization property, and the idempotent
reduction endofunctor `PaperLib.AlgebraicGeometry.RingedSpace.reductionFunctor`.

## Main definitions

* `PaperLib.AlgebraicGeometry.RingedSpace.reducedSheaf`: the sheafified reduced structure sheaf
  $\mathcal{O}_{X, \mathrm{red}}$.
* `PaperLib.AlgebraicGeometry.RingedSpace.reduced`: the reduced ringed space $X_{\mathrm{red}}$.
* `PaperLib.AlgebraicGeometry.RingedSpace.toReduced`: the canonical reduction morphism
  $r_X : X_{\mathrm{red}} \to X$.
* `PaperLib.AlgebraicGeometry.RingedSpace.reducedStalkIso`: the canonical stalk isomorphism
  `(reduced X).presheaf.stalk x ≅ X.presheaf.stalk x ⧸ nilradical (X.presheaf.stalk x)`.
* `PaperLib.AlgebraicGeometry.RingedSpace.descendToReducedPresheaf`,
  `PaperLib.AlgebraicGeometry.RingedSpace.liftToReduced`,
  `PaperLib.AlgebraicGeometry.RingedSpace.toReducedHomEquiv`: universal factorization from reduced
  ringed spaces into $X_{\mathrm{red}}$.
* `PaperLib.AlgebraicGeometry.RingedSpace.reducedMap`,
  `PaperLib.AlgebraicGeometry.RingedSpace.reductionFunctor`: functorial action and reduction
  endofunctor on `RingedSpace`.

## Main results

* `PaperLib.AlgebraicGeometry.RingedSpace.instIsReducedReduced`,
  `PaperLib.AlgebraicGeometry.RingedSpace.toReduced_stalkMap_surjective`,
  `PaperLib.AlgebraicGeometry.RingedSpace.ker_toReduced_stalkMap`,
  `PaperLib.AlgebraicGeometry.RingedSpace.isLocalHom_toReduced_stalkMap`,
  `PaperLib.AlgebraicGeometry.RingedSpace.ker_toReduced_c_app`,
  `PaperLib.AlgebraicGeometry.RingedSpace.instMonoToReduced`: reducedness of $X_{\mathrm{red}}$,
  surjectivity, locality, stalk and section kernels, and monomorphism property of $r_X$.
* `PaperLib.AlgebraicGeometry.RingedSpace.existsUnique_comp_toReduced`,
  `PaperLib.AlgebraicGeometry.RingedSpace.isIso_toReduced_iff`,
  `PaperLib.AlgebraicGeometry.RingedSpace.isIso_reduced_toReduced`: universal property, isomorphism
  criterion, and idempotence of reduction.

## References

* J.-P. Serre, *Faisceaux algébriques cohérents*, Ann. of Math. (2) **61** (1955), 197–278.
  DOI: 10.2307/1969915.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977.
  DOI: 10.1007/978-1-4757-3849-0.
* D. Eisenbud and J. Harris, *The Geometry of Schemes*, Graduate Texts in Mathematics **197**,
  Springer, 2000. DOI: 10.1007/b97680.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002.
  DOI: 10.1093/oso/9780198502845.001.0001.
-/

public section

universe u

open CategoryTheory TopologicalSpace Opposite TopCat AlgebraicGeometry

namespace PaperLib

/-! ### The Reduced Structure Sheaf and Reduction Functor on `RingedSpace` -/

namespace AlgebraicGeometry

namespace RingedSpace

section Reduction

variable (X : _root_.AlgebraicGeometry.RingedSpace.{u, u})

/-- The reduced structure sheaf $\mathcal{O}_{X, \mathrm{red}}$ of a ringed space `X`, defined as
the sheafification of `PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf` in `CommRingCat`. -/
@[expose]
noncomputable def reducedSheaf : _root_.TopCat.Sheaf CommRingCat.{u} X.carrier :=
  (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}).obj
    (PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf)

/-- Explicit sheafification formula for `reducedSheaf X`. -/
theorem reducedSheaf_def :
    reducedSheaf X =
      (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}).obj
        (PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf) :=
  rfl

/-- The underlying reduced ringed space $X_{\mathrm{red}} = (X, \mathcal{O}_{X, \mathrm{red}})$ of
a ringed space `X`. -/
@[expose, implicit_reducible]
noncomputable def reduced : _root_.AlgebraicGeometry.RingedSpace.{u, u} where
  carrier := X.carrier
  presheaf := (reducedSheaf X).obj
  IsSheaf := (reducedSheaf X).property

/-- Explicit structure formula for `reduced X` on `RingedSpace`. -/
theorem reduced_def :
    reduced X =
      { carrier := X.carrier
        presheaf := (reducedSheaf X).obj
        IsSheaf := (reducedSheaf X).property } :=
  rfl

/-- The underlying topological space of `reduced X` equals `X.carrier`. -/
@[simp]
theorem reduced_carrier : (reduced X).carrier = X.carrier :=
  rfl

/-- The structure sheaf of `reduced X` equals `reducedSheaf X`. -/
@[simp]
theorem reduced_sheaf : (reduced X).sheaf = reducedSheaf X :=
  rfl

/-- The structure presheaf of `reduced X` equals `(reducedSheaf X).obj`. -/
@[simp]
theorem reduced_presheaf : (reduced X).presheaf = (reducedSheaf X).obj :=
  rfl

/-- The canonical reduction morphism $r_X : X_{\mathrm{red}} \to X$ of ringed spaces with identity
underlying continuous map and sheaf map given by `toReducedPresheaf` followed by sheafification. -/
@[expose, implicit_reducible]
noncomputable def toReduced : reduced X ⟶ X :=
  InducedCategory.homMk
    ({ base := 𝟙 X.carrier
       c := PaperLib.TopCat.Presheaf.toReducedPresheaf X.presheaf ≫
         CategoryTheory.toSheafify (Opens.grothendieckTopology X.carrier)
           (PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf) } :
      (reduced X).toPresheafedSpace ⟶ X.toPresheafedSpace)

/-- Explicit formula for the canonical morphism `toReduced X` on `RingedSpace`. -/
theorem toReduced_def :
    toReduced X =
      InducedCategory.homMk
        ({ base := 𝟙 X.carrier
           c := PaperLib.TopCat.Presheaf.toReducedPresheaf X.presheaf ≫
             CategoryTheory.toSheafify (Opens.grothendieckTopology X.carrier)
               (PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf) } :
          (reduced X).toPresheafedSpace ⟶ X.toPresheafedSpace) := by
  rfl

/-- The underlying continuous map of `toReduced X` is the identity on `X.carrier`. -/
@[simp]
theorem toReduced_base : (toReduced X).hom.base = 𝟙 X.carrier := by
  rfl

/-- The presheaf component of `toReduced X` is `toReducedPresheaf` followed by `toSheafify`. -/
@[simp]
theorem toReduced_c :
    (toReduced X).hom.c =
      PaperLib.TopCat.Presheaf.toReducedPresheaf X.presheaf ≫
        CategoryTheory.toSheafify (Opens.grothendieckTopology X.carrier)
          (PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf) := by
  rfl

/-- The canonical isomorphism between the stalk of $X_{\mathrm{red}}$ at `x` and
$\mathcal{O}_{X, x} / \sqrt{0_{\mathcal{O}_{X, x}}}$. -/
noncomputable def reducedStalkIso (x : X) :
    (reduced X).presheaf.stalk x ≅
      CommRingCat.of (X.presheaf.stalk x ⧸ nilradical (X.presheaf.stalk x)) :=
  have : IsIso ((_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X.carrier)
        (PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf))) := by
    exact _root_.TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat.{u}
      (PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf)
  (asIso ((_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X.carrier)
      (PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf)))).symm ≪≫
    PaperLib.TopCat.Presheaf.reducedPresheafStalkIso X.presheaf x

/-- The stalk isomorphism `reducedStalkIso X x` intertwines the stalk map of `toReduced X` with the
canonical quotient projection modulo `nilradical (X.presheaf.stalk x)`. -/
@[reassoc (attr := simp)]
theorem toReduced_stalkMap_reducedStalkIso_hom (x : X) :
    (toReduced X).hom.stalkMap x ≫ (reducedStalkIso X x).hom =
      CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (X.presheaf.stalk x))) := by
  let S : X.carrier.Presheaf CommRingCat.{u} := (reduced X).presheaf
  let P : X.carrier.Presheaf CommRingCat.{u} := PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf
  let η : P ⟶ S := CategoryTheory.toSheafify (Opens.grothendieckTopology X.carrier) P
  let q : X.presheaf ⟶ P := PaperLib.TopCat.Presheaf.toReducedPresheaf X.presheaf
  have hη : IsIso ((_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map η) :=
    _root_.TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat.{u} P
  let φη : P.stalk x ⟶ S.stalk x := (_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map η
  have hφη : IsIso φη := hη
  let φq : X.presheaf.stalk x ⟶ P.stalk x :=
    (_root_.TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map q
  let ψ : X.presheaf.stalk x ⟶ S.stalk x := (toReduced X).hom.stalkMap x
  let π : X.presheaf.stalk x ⟶
      CommRingCat.of (X.presheaf.stalk x ⧸ nilradical (X.presheaf.stalk x)) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (X.presheaf.stalk x)))
  change ψ ≫ (inv φη ≫ (PaperLib.TopCat.Presheaf.reducedPresheafStalkIso X.presheaf x).hom) = π
  apply _root_.TopCat.Presheaf.stalk_hom_ext X.presheaf
  intro U (hxU : x ∈ U)
  have h1 : X.presheaf.germ U x hxU ≫ ψ = q.app (op U) ≫ η.app (op U) ≫ S.germ U x hxU :=
    PresheafedSpace.stalkMap_germ (toReduced X).hom U (x : reduced X) hxU
  have h2 : η.app (op U) ≫ S.germ U x hxU = P.germ U x hxU ≫ φη :=
    (_root_.TopCat.Presheaf.stalkFunctor_map_germ U x hxU η).symm
  have h3 : q.app (op U) ≫ P.germ U x hxU = X.presheaf.germ U x hxU ≫ φq :=
    (_root_.TopCat.Presheaf.stalkFunctor_map_germ U x hxU q).symm
  have h4 : X.presheaf.germ U x hxU ≫ ψ = X.presheaf.germ U x hxU ≫ φq ≫ φη := by
    rw [h1, h2, ← Category.assoc (q.app (op U)), h3, Category.assoc]
  rw [← Category.assoc, h4]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  exact congrArg (X.presheaf.germ U x hxU ≫ ·)
    (PaperLib.TopCat.Presheaf.stalkFunctor_map_toReducedPresheaf_reducedPresheafStalkIso_hom
      X.presheaf x)

/-- Inverse of `reducedStalkIso X x` composed with the nilradical quotient map. -/
@[reassoc (attr := simp)]
theorem quot_mk_reducedStalkIso_inv (x : X) :
    CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (X.presheaf.stalk x))) ≫
      (reducedStalkIso X x).inv = (toReduced X).hom.stalkMap x := by
  let ψ : X.presheaf.stalk x ⟶ (reduced X).presheaf.stalk x := (toReduced X).hom.stalkMap x
  let π : X.presheaf.stalk x ⟶
      CommRingCat.of (X.presheaf.stalk x ⧸ nilradical (X.presheaf.stalk x)) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (nilradical (X.presheaf.stalk x)))
  change π ≫ (reducedStalkIso X x).inv = ψ
  rw [Iso.comp_inv_eq]
  exact (toReduced_stalkMap_reducedStalkIso_hom X x).symm

/-- For every ringed space `X`, its reduction `reduced X` is a reduced ringed space. -/
instance instIsReducedReduced : IsReduced (reduced X) := by
  refine isReduced_of_isReduced_stalk (reduced X) fun (x : X) ↦ ?_
  let e := (reducedStalkIso X x).commRingCatIsoToRingEquiv
  exact isReduced_of_injective e.toRingHom e.injective

/-- For every point `x : X`, the stalk homomorphism of `toReduced X` at `x` is surjective. -/
theorem toReduced_stalkMap_surjective (x : X) :
    Function.Surjective ((toReduced X).hom.stalkMap x) := by
  intro g
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective
    (I := nilradical (X.presheaf.stalk x)) ((reducedStalkIso X x).hom g)
  refine ⟨s, ?_⟩
  apply (reducedStalkIso X x).commRingCatIsoToRingEquiv.injective
  change (((toReduced X).hom.stalkMap x ≫ (reducedStalkIso X x).hom) s) =
    (reducedStalkIso X x).hom g
  rw [toReduced_stalkMap_reducedStalkIso_hom]
  exact hs

/-- For every point `x : X`, the kernel of the stalk homomorphism of `toReduced X` at `x` equals
the nilradical of `X.presheaf.stalk x`. -/
theorem ker_toReduced_stalkMap (x : X) :
    RingHom.ker ((toReduced X).hom.stalkMap x).hom = nilradical (X.presheaf.stalk x) := by
  let ψ : X.presheaf.stalk x ⟶ (reduced X).presheaf.stalk x := (toReduced X).hom.stalkMap x
  change RingHom.ker ψ.hom = nilradical (X.presheaf.stalk x)
  ext g
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  have hcomp : Ideal.Quotient.mk (nilradical (X.presheaf.stalk x)) g =
      (reducedStalkIso X x).commRingCatIsoToRingEquiv (ψ.hom g) := by
    have hhom := congrArg CommRingCat.Hom.hom (toReduced_stalkMap_reducedStalkIso_hom X x)
    exact (DFunLike.congr_fun hhom g).symm
  rw [hcomp]
  exact ((reducedStalkIso X x).commRingCatIsoToRingEquiv.map_eq_zero_iff).symm

/-- For every point `x : X`, the stalk homomorphism of `toReduced X` at `x` is a local ring
homomorphism (reflects units). -/
instance isLocalHom_toReduced_stalkMap (x : X) :
    IsLocalHom ((toReduced X).hom.stalkMap x).hom :=
  (RingHom.isLocalHom_iff_ker_le_jacobson (toReduced_stalkMap_surjective X x)).mpr <|
    (ker_toReduced_stalkMap X x).le.trans (nilradical_le_jacobson _)

/-- Over every open subset `U` of `X`, the kernel of the section map `(r_X)_U^\sharp` equals the
locally nilpotent ideal `locallyNilpotentIdeal X U`. -/
theorem ker_toReduced_c_app (U : Opens X) :
    RingHom.ker ((toReduced X).hom.c.app (op U)).hom = locallyNilpotentIdeal X U := by
  let S : X.carrier.Presheaf CommRingCat.{u} := (reduced X).presheaf
  let φU : X.presheaf.obj (op U) ⟶ S.obj (op U) := (toReduced X).hom.c.app (op U)
  change RingHom.ker φU.hom = locallyNilpotentIdeal X U
  ext s
  rw [RingHom.mem_ker, mem_locallyNilpotentIdeal_iff]
  constructor
  · intro hs x hx
    let ψ : X.presheaf.stalk x ⟶ S.stalk x := (toReduced X).hom.stalkMap x
    have hker_eq : RingHom.ker ψ.hom = nilradical (X.presheaf.stalk x) :=
      ker_toReduced_stalkMap X x
    have h0 : S.germ U x hx (φU.hom s) = 0 := by
      rw [hs, map_zero]
    have hst : ψ.hom (X.presheaf.germ U x hx s) = 0 :=
      (PresheafedSpace.stalkMap_germ_apply (toReduced X).hom U (x : reduced X) hx s).trans h0
    have hker : X.presheaf.germ U x hx s ∈ RingHom.ker ψ.hom := hst
    rw [hker_eq, mem_nilradical] at hker
    exact hker
  · intro hs
    refine _root_.TopCat.Presheaf.section_ext (reducedSheaf X) U (φU.hom s) 0 fun x hx ↦ ?_
    let ψ : X.presheaf.stalk x ⟶ S.stalk x := (toReduced X).hom.stalkMap x
    have hker_eq : RingHom.ker ψ.hom = nilradical (X.presheaf.stalk x) :=
      ker_toReduced_stalkMap X x
    change S.germ U x hx (φU.hom s) = S.germ U x hx 0
    rw [map_zero]
    have hgerm : S.germ U x hx (φU.hom s) = ψ.hom (X.presheaf.germ U x hx s) :=
      (PresheafedSpace.stalkMap_germ_apply (toReduced X).hom U (x : reduced X) hx s).symm
    rw [hgerm]
    have hmem : X.presheaf.germ U x hx s ∈ RingHom.ker ψ.hom := by
      rw [hker_eq, mem_nilradical]
      exact hs x hx
    exact hmem

/-- The canonical morphism `toReduced X : reduced X ⟶ X` is a monomorphism in `RingedSpace`. -/
instance instMonoToReduced : Mono (toReduced X) :=
  SheafedSpace.mono_of_base_injective_of_stalk_epi (toReduced X)
    Function.injective_id
    (fun x ↦ ConcreteCategory.epi_of_surjective _ (toReduced_stalkMap_surjective X x))

/-- The descended presheaf morphism induced by `f : Y ⟶ X` from a reduced ringed space `Y`. -/
noncomputable def descendToReducedPresheaf
    {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} [IsReduced Y] (f : Y ⟶ X) :
    PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf ⟶ f.hom.base _* Y.presheaf where
  app U := CommRingCat.ofHom (Ideal.Quotient.lift (nilradical (X.presheaf.obj U))
    (f.hom.c.app U).hom (fun s hs ↦ by
      have hred : _root_.IsReduced (Y.presheaf.obj (op ((Opens.map f.hom.base).obj U.unop))) :=
        inferInstance
      have hnil : IsNilpotent (f.hom.c.app U s) := (mem_nilradical.mp hs).map (f.hom.c.app U).hom
      exact hred.eq_zero _ hnil))
  naturality {U V} i := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext s
    change (X.presheaf.map i ≫ f.hom.c.app V) s =
      (f.hom.c.app U ≫ (f.hom.base _* Y.presheaf).map i) s
    rw [f.hom.c.naturality]

/-- Composing `toReducedPresheaf` with `descendToReducedPresheaf` recovers `f.hom.c`. -/
@[reassoc (attr := simp)]
theorem toReducedPresheaf_descendToReducedPresheaf
    {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} [IsReduced Y] (f : Y ⟶ X) :
    PaperLib.TopCat.Presheaf.toReducedPresheaf X.presheaf ≫ descendToReducedPresheaf X f =
      f.hom.c := by
  ext U s
  simp [descendToReducedPresheaf]

/-- Universal factorization on ringed spaces: any morphism `f : Y ⟶ X` from a reduced ringed space
`Y` lifts to a morphism `Y ⟶ reduced X`. -/
noncomputable def liftToReduced {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} [IsReduced Y]
    (f : Y ⟶ X) :
    Y ⟶ reduced X :=
  InducedCategory.homMk
    ({ base := f.hom.base
       c := CategoryTheory.sheafifyLift (Opens.grothendieckTopology X.carrier)
         (descendToReducedPresheaf X f)
         (_root_.TopCat.Sheaf.pushforward_sheaf_of_sheaf f.hom.base Y.IsSheaf) } :
      Y.toPresheafedSpace ⟶ (reduced X).toPresheafedSpace)

/-- The underlying continuous map of `liftToReduced X f` equals `f.hom.base`. -/
@[simp]
theorem liftToReduced_base {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} [IsReduced Y]
    (f : Y ⟶ X) :
    (liftToReduced X f).hom.base = f.hom.base := by
  rfl

/-- Composing `liftToReduced X f` with `toReduced X` recovers `f`. -/
@[reassoc (attr := simp)]
theorem liftToReduced_toReduced {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} [IsReduced Y]
    (f : Y ⟶ X) :
    liftToReduced X f ≫ toReduced X = f := by
  have hbase : (liftToReduced X f ≫ toReduced X).hom.base = f.hom.base :=
    Category.comp_id (f.hom.base : Y.carrier ⟶ X.carrier)
  have hc : (liftToReduced X f ≫ toReduced X).hom.c = f.hom.c := by
    change (PaperLib.TopCat.Presheaf.toReducedPresheaf X.presheaf ≫
        CategoryTheory.toSheafify (Opens.grothendieckTopology X.carrier)
          (PaperLib.TopCat.Presheaf.reducedPresheaf X.presheaf)) ≫
        CategoryTheory.sheafifyLift (Opens.grothendieckTopology X.carrier)
          (descendToReducedPresheaf X f)
          (_root_.TopCat.Sheaf.pushforward_sheaf_of_sheaf f.hom.base Y.IsSheaf) = f.hom.c
    rw [Category.assoc, CategoryTheory.toSheafify_sheafifyLift,
      toReducedPresheaf_descendToReducedPresheaf]
  exact InducedCategory.hom_ext (PresheafedSpace.hext _ _ hbase (heq_of_eq hc))

/-- Uniqueness of the lift of a morphism from a reduced ringed space `Y` into `reduced X`. -/
theorem eq_liftToReduced {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} [IsReduced Y]
    {f : Y ⟶ X} {g : Y ⟶ reduced X}
    (hg : g ≫ toReduced X = f) : g = liftToReduced X f := by
  rw [← cancel_mono (toReduced X), hg, liftToReduced_toReduced]

/-- Lifting `g ≫ toReduced X` recovers `g` in `RingedSpace`. -/
@[simp]
theorem liftToReduced_comp_toReduced {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}}
    [IsReduced Y] (g : Y ⟶ reduced X) :
    liftToReduced X (g ≫ toReduced X) = g :=
  (eq_liftToReduced X rfl).symm

/-- Universal property of `toReduced X`: every morphism `f : Y ⟶ X` from a reduced ringed space
`Y` factors uniquely through `toReduced X`. -/
theorem existsUnique_comp_toReduced {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}}
    [IsReduced Y] (f : Y ⟶ X) :
    ∃! g : Y ⟶ reduced X, g ≫ toReduced X = f :=
  ⟨liftToReduced X f, liftToReduced_toReduced X f, fun _ ↦ eq_liftToReduced X⟩

/-- Postcomposition with `toReduced X` defines an equivalence `(Y ⟶ reduced X) ≃ (Y ⟶ X)` for
every reduced ringed space `Y`. -/
noncomputable def toReducedHomEquiv (Y : _root_.AlgebraicGeometry.RingedSpace.{u, u})
    [IsReduced Y] :
    (Y ⟶ reduced X) ≃ (Y ⟶ X) where
  toFun g := g ≫ toReduced X
  invFun f := liftToReduced X f
  left_inv g := liftToReduced_comp_toReduced X g
  right_inv f := liftToReduced_toReduced X f

/-- Forward evaluation of `toReducedHomEquiv` is postcomposition with `toReduced X`. -/
@[simp]
theorem toReducedHomEquiv_apply {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} [IsReduced Y]
    (g : Y ⟶ reduced X) :
    toReducedHomEquiv X Y g = g ≫ toReduced X := by
  rfl

/-- Inverse evaluation of `toReducedHomEquiv` is `liftToReduced X`. -/
@[simp]
theorem toReducedHomEquiv_symm_apply {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}}
    [IsReduced Y] (f : Y ⟶ X) :
    (toReducedHomEquiv X Y).symm f = liftToReduced X f := by
  rfl

/-- If `X` is a reduced ringed space, then `toReduced X : reduced X ⟶ X` is an isomorphism. -/
instance instIsIsoToReducedOfIsReduced [IsReduced X] : IsIso (toReduced X) :=
  ⟨⟨liftToReduced X (𝟙 X),
    by rw [← cancel_mono (toReduced X), Category.assoc, liftToReduced_toReduced,
      Category.comp_id, Category.id_comp],
    liftToReduced_toReduced X (𝟙 X)⟩⟩

/-- The canonical morphism `toReduced X : reduced X ⟶ X` is an isomorphism if and only if `X` is
reduced. -/
theorem isIso_toReduced_iff : IsIso (toReduced X) ↔ IsReduced X := by
  refine ⟨fun h ↦ ?_, fun h ↦
    have : IsReduced X := h
    inferInstance⟩
  exact isReduced_of_isOpenImmersion (inv (toReduced X))

/-- Reduction is idempotent up to canonical isomorphism: `toReduced (reduced X)` is an
isomorphism. -/
theorem isIso_reduced_toReduced : IsIso (toReduced (reduced X)) :=
  inferInstance

variable {X} in
/-- The morphism `reduced Y ⟶ reduced X` induced by a morphism `f : Y ⟶ X` of ringed spaces. -/
noncomputable def reducedMap {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} (f : Y ⟶ X) :
    reduced Y ⟶ reduced X :=
  liftToReduced X (toReduced Y ≫ f)

variable {X} in
/-- Naturality of `toReduced` with respect to `reducedMap`. -/
@[reassoc (attr := simp)]
theorem reducedMap_toReduced {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} (f : Y ⟶ X) :
    reducedMap f ≫ toReduced X = toReduced Y ≫ f :=
  liftToReduced_toReduced X (toReduced Y ≫ f)

variable {X} in
/-- Uniqueness of `reducedMap f` as the morphism intertwining `toReduced Y` and `toReduced X`. -/
theorem eq_reducedMap {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} {f : Y ⟶ X}
    {g : reduced Y ⟶ reduced X}
    (hg : g ≫ toReduced X = toReduced Y ≫ f) : g = reducedMap f :=
  eq_liftToReduced X hg

/-- The induced morphism `reducedMap` preserves identity morphisms. -/
@[simp]
theorem reducedMap_id : reducedMap (𝟙 X) = 𝟙 (reduced X) :=
  (eq_reducedMap (by rw [Category.id_comp, Category.comp_id])).symm

variable {X} in
/-- The induced morphism `reducedMap` respects composition in `RingedSpace`. -/
@[simp]
theorem reducedMap_comp {Y Z : _root_.AlgebraicGeometry.RingedSpace.{u, u}}
    (f : Z ⟶ Y) (g : Y ⟶ X) :
    reducedMap (f ≫ g) = reducedMap f ≫ reducedMap g :=
  (eq_reducedMap (by rw [Category.assoc, reducedMap_toReduced,
    reducedMap_toReduced_assoc])).symm

/-- The reduction endofunctor $X \mapsto X_{\mathrm{red}}$ on the category of ringed spaces. -/
@[expose]
noncomputable def reductionFunctor :
    _root_.AlgebraicGeometry.RingedSpace.{u, u} ⥤ _root_.AlgebraicGeometry.RingedSpace.{u, u} where
  obj X := reduced X
  map f := reducedMap f
  map_id X := reducedMap_id X
  map_comp f g := reducedMap_comp f g

/-- Object action of `reductionFunctor`. -/
@[simp]
theorem reductionFunctor_obj : reductionFunctor.obj X = reduced X :=
  rfl

variable {X} in
/-- Morphism action of `PaperLib.AlgebraicGeometry.RingedSpace.reductionFunctor`. -/
@[simp]
theorem reductionFunctor_map {Y : _root_.AlgebraicGeometry.RingedSpace.{u, u}} (f : Y ⟶ X) :
    reductionFunctor.map f = reducedMap f :=
  rfl

end Reduction

end RingedSpace

end AlgebraicGeometry

end PaperLib
