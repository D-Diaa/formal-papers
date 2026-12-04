module

public import PaperLib.AlgebraicGeometry.Scheme.RingedSpace.Reduced.RingedSpace
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField

import Mathlib.RingTheory.Int.Basic

/-!
# Reduced Locally Ringed Spaces, Residue Evaluations, Reduction Functor, and Scheme Bridges

This module lifts the theory of reducedness and the reduction functor $X \mapsto X_{\mathrm{red}}$
from `RingedSpace` to `LocallyRingedSpace`, studies residue-field evaluation criteria and their
sharpness on non-field local stalks, proves compatibility bridges with
`AlgebraicGeometry.IsReduced` on `Scheme`, and provides `[Nontrivial]` positive and negative
witnesses.

## Main definitions

* `PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsReduced`: reducedness on locally ringed spaces.
* `PaperLib.AlgebraicGeometry.LocallyRingedSpace.reduced`: the reduced locally ringed space
  $X_{\mathrm{red}}$.
* `PaperLib.AlgebraicGeometry.LocallyRingedSpace.toReduced`: the canonical reduction morphism
  $r_X : X_{\mathrm{red}} \to X$ in `LocallyRingedSpace`.
* `PaperLib.AlgebraicGeometry.LocallyRingedSpace.liftToReduced`,
  `PaperLib.AlgebraicGeometry.LocallyRingedSpace.toReducedHomEquiv`: universal factorization
  through $X_{\mathrm{red}}$ in `LocallyRingedSpace`.
* `PaperLib.AlgebraicGeometry.LocallyRingedSpace.reducedMap`,
  `PaperLib.AlgebraicGeometry.LocallyRingedSpace.reductionFunctor`,
  `PaperLib.AlgebraicGeometry.LocallyRingedSpace.reductionFunctorCompForgetIso`: functorial action,
  reduction endofunctor, and compatibility isomorphism with `forgetToSheafedSpace`.

## Main results

* In `PaperLib.AlgebraicGeometry.LocallyRingedSpace`:
  * `isReduced_iff_stalk`, `isReduced_of_isOpenImmersion`, `isReduced_iff_of_openCover`: stalkwise,
    open-immersion, and open-cover characterizations of reduced locally ringed spaces.
  * `isReduced_of_isField_stalk`, `eq_zero_iff_forall_evaluation_eq_zero_of_isField_stalk`,
    `exists_ne_zero_forall_Γevaluation_eq_zero_of_unique`: residue-field evaluation injectivity on
    field-stalk spaces and sharpness witness $\mathbb{Z}_{(2)}$.
  * `isLocalHom_liftToReduced_stalkMap`, `existsUnique_comp_toReduced`, `isIso_toReduced_iff`:
    stalk-locality upgrade, universal factorization, and isomorphism criterion on
    `LocallyRingedSpace`.
* `PaperLib.AlgebraicGeometry.Scheme.isReduced_iff_toRingedSpace`,
  `PaperLib.AlgebraicGeometry.Scheme.isReduced_iff_toLocallyRingedSpace`: scheme compatibility
  bridges.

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

/-! ### Reduced Locally Ringed Spaces, Residue Evaluations, and Scheme Bridges -/

namespace AlgebraicGeometry

namespace LocallyRingedSpace

section CriteriaAndResidues

variable (X : _root_.AlgebraicGeometry.LocallyRingedSpace.{u})

/-- A locally ringed space `X` is reduced if its underlying ringed space is reduced. -/
abbrev IsReduced (X : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}) : Prop :=
  RingedSpace.IsReduced X.toRingedSpace

/-- Sectionwise characterization of `PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsReduced`. -/
theorem isReduced_iff :
    IsReduced X ↔ ∀ U : Opens X, _root_.IsReduced (X.presheaf.obj (op U)) :=
  RingedSpace.isReduced_iff X.toRingedSpace

/-- Equivalence between `LocallyRingedSpace.IsReduced` and `RingedSpace.IsReduced`. -/
theorem isReduced_iff_toRingedSpace : IsReduced X ↔ RingedSpace.IsReduced X.toRingedSpace :=
  Iff.rfl

/-- A locally ringed space is reduced if and only if all of its stalks are reduced. -/
theorem isReduced_iff_stalk :
    IsReduced X ↔ ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) :=
  RingedSpace.isReduced_iff_stalk X.toRingedSpace

variable {X} in
/-- Reducedness descends along open immersions of locally ringed spaces. -/
theorem isReduced_of_isOpenImmersion {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}}
    (f : X ⟶ Y) [_root_.AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion f]
    [IsReduced Y] : IsReduced X :=
  RingedSpace.isReduced_of_isOpenImmersion f.toShHom

/-- Open restrictions of a reduced locally ringed space are reduced. -/
instance isReduced_restrict [IsReduced X] {U : _root_.TopCat.{u}} {f : U ⟶ X.toTopCat}
    (hf : Topology.IsOpenEmbedding f) : IsReduced (X.restrict hf) :=
  inferInstanceAs (RingedSpace.IsReduced (X.toRingedSpace.restrict hf))

/-- A locally ringed space `X` is reduced if and only if its restriction to each member of an open
cover `⨆ i, U i = ⊤` is reduced. -/
theorem isReduced_iff_of_openCover {ι : Type*} (U : ι → Opens X) (hU : ⨆ i, U i = ⊤) :
    IsReduced X ↔ ∀ i, IsReduced (X.restrict (U i).isOpenEmbedding) :=
  RingedSpace.isReduced_iff_of_openCover X.toRingedSpace U hU

/-- If every stalk of a locally ringed space `X` is a field, then `X` is reduced. -/
theorem isReduced_of_isField_stalk (h : ∀ x : X, IsField (X.presheaf.stalk x)) : IsReduced X := by
  rw [isReduced_iff_stalk]
  intro x
  let _ : Field (X.presheaf.stalk x) := (h x).toField
  infer_instance

/-- If every stalk of a locally ringed space `X` is a field, then a section `s` over `U` vanishes
if and only if its residue-field evaluation `X.evaluation x s` vanishes at every point `x : U`. -/
theorem eq_zero_iff_forall_evaluation_eq_zero_of_isField_stalk
    (h : ∀ x : X, IsField (X.presheaf.stalk x)) {U : Opens X} (s : X.presheaf.obj (op U)) :
    s = 0 ↔ ∀ x : U, X.evaluation x s = 0 := by
  refine ⟨fun hs x ↦ by rw [hs, map_zero], fun hev ↦ ?_⟩
  refine _root_.TopCat.Presheaf.section_ext X.sheaf U s 0 fun x hx ↦ ?_
  change X.presheaf.germ U x hx s = X.presheaf.germ U x hx 0
  rw [map_zero]
  have hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.mp (h x)
  have hev0 : IsLocalRing.residue (X.presheaf.stalk x) (X.presheaf.germ U x hx s) = 0 :=
    hev ⟨x, hx⟩
  rw [IsLocalRing.residue_eq_zero_iff, hmax, Ideal.mem_bot] at hev0
  exact hev0

/-- On any single-point locally ringed space `X` whose stalk at the unique point has a nonzero
maximal ideal and whose global-section germ map `Γgerm` is bijective, there exists a nonzero
global section whose residue-field evaluation vanishes at every point. -/
theorem exists_ne_zero_forall_Γevaluation_eq_zero_of_unique [hU : Unique X]
    (hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk (default : X)) ≠ ⊥)
    (hgerm : Function.Bijective (X.presheaf.Γgerm (default : X))) :
    ∃ s : X.presheaf.obj (op ⊤), s ≠ 0 ∧ ∀ x : X, X.Γevaluation x s = 0 := by
  let pt : X := default
  have hex : ∃ m ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk pt), m ≠ 0 := by
    by_contra! hall
    exact hmax (eq_bot_iff.mpr fun m hm ↦ Ideal.mem_bot.mpr (hall m hm))
  obtain ⟨m, hm_mem, hm_ne⟩ := hex
  obtain ⟨s, hs⟩ := hgerm.2 m
  refine ⟨s, ?_, fun x ↦ ?_⟩
  · intro hs0
    apply hm_ne
    rw [← hs, hs0, map_zero]
  · obtain rfl : x = pt := hU.uniq x
    change IsLocalRing.residue (X.presheaf.stalk pt) (X.presheaf.Γgerm pt s) = 0
    rw [hs, IsLocalRing.residue_eq_zero_iff]
    exact hm_mem

/-- The ideal $(2) \subseteq \mathbb{Z}$ is prime. -/
local instance instIsPrimeSpanTwoInt : (Ideal.span {(2 : ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)

/-- The localization $\mathbb{Z}_{(2)}$ of $\mathbb{Z}$ at the prime ideal $(2)$ has a nonzero
maximal ideal, witnessing a reduced local ring that is not a field. -/
theorem maximalIdeal_localizationAtPrime_two_ne_bot :
    IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ≠ ⊥ := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  intro hbot
  have h2mem : algebraMap ℤ (Localization.AtPrime P) 2 ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsLocalization.AtPrime.isUnit_to_map_iff _ P]
    exact fun h ↦ h (Ideal.subset_span rfl)
  rw [hbot, Ideal.mem_bot] at h2mem
  have hinj : Function.Injective (algebraMap ℤ (Localization.AtPrime P)) :=
    IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  have h2eq : (2 : ℤ) = 0 := hinj (h2mem.trans (map_zero _).symm)
  omega

/-- The localization $\mathbb{Z}_{(2)}$ of $\mathbb{Z}$ at the prime ideal $(2)$ is reduced. -/
theorem isReduced_localizationAtPrime_two :
    _root_.IsReduced (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  inferInstance

end CriteriaAndResidues

/-! ### Reduction and Universal Property on `LocallyRingedSpace` -/

section Reduction

variable (X : _root_.AlgebraicGeometry.LocallyRingedSpace.{u})

/-- The reduced locally ringed space $X_{\mathrm{red}}$ associated to a locally ringed space `X`. -/
@[expose]
noncomputable def reduced : _root_.AlgebraicGeometry.LocallyRingedSpace.{u} where
  toSheafedSpace := RingedSpace.reduced X.toRingedSpace
  isLocalRing x := by
    have : Nontrivial (X.presheaf.stalk x ⧸ nilradical (X.presheaf.stalk x)) :=
      Ideal.Quotient.nontrivial_iff.mpr fun h ↦
        not_isNilpotent_one (mem_nilradical.mp (h ▸ Submodule.mem_top))
    have : IsLocalRing (X.presheaf.stalk x ⧸ nilradical (X.presheaf.stalk x)) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (nilradical (X.presheaf.stalk x)))
        Ideal.Quotient.mk_surjective
    exact (RingedSpace.reducedStalkIso X.toRingedSpace x).symm.commRingCatIsoToRingEquiv.isLocalRing

/-- Explicit structure formula for `reduced X` on `LocallyRingedSpace`. -/
theorem reduced_def :
    reduced X =
      { toSheafedSpace := RingedSpace.reduced X.toRingedSpace
        isLocalRing := (reduced X).isLocalRing } :=
  rfl

/-- The underlying ringed space of `reduced X` is `RingedSpace.reduced X.toRingedSpace`. -/
@[simp]
theorem reduced_toRingedSpace : (reduced X).toRingedSpace = RingedSpace.reduced X.toRingedSpace :=
  rfl

/-- The underlying topological space of `reduced X` equals `X.toTopCat`. -/
@[simp]
theorem reduced_toTopCat : (reduced X).toTopCat = X.toTopCat :=
  rfl

/-- For every locally ringed space `X`, `reduced X` is a reduced locally ringed space. -/
instance instIsReducedReduced : IsReduced (reduced X) :=
  inferInstanceAs (RingedSpace.IsReduced (RingedSpace.reduced X.toRingedSpace))

/-- The canonical reduction morphism $r_X : X_{\mathrm{red}} \to X$ of locally ringed spaces. -/
@[expose]
noncomputable def toReduced : reduced X ⟶ X where
  toHom := (RingedSpace.toReduced X.toRingedSpace).hom
  prop x := RingedSpace.isLocalHom_toReduced_stalkMap X.toRingedSpace x

/-- Explicit formula for `toReduced X` on `LocallyRingedSpace`. -/
theorem toReduced_def :
    toReduced X =
      { toHom := (RingedSpace.toReduced X.toRingedSpace).hom
        prop := fun x ↦ RingedSpace.isLocalHom_toReduced_stalkMap X.toRingedSpace x } :=
  rfl

/-- Forgetting locality sends `toReduced X` to `RingedSpace.toReduced X.toRingedSpace`. -/
@[simp]
theorem toReduced_toShHom : (toReduced X).toShHom = RingedSpace.toReduced X.toRingedSpace :=
  rfl

/-- The underlying continuous map of `toReduced X` is the identity on `X.toTopCat`. -/
@[simp]
theorem toReduced_base : (toReduced X).base = 𝟙 X.toTopCat :=
  RingedSpace.toReduced_base X.toRingedSpace

/-- The stalk map of `toReduced X` agrees with that of `RingedSpace.toReduced X.toRingedSpace`. -/
@[simp]
theorem toReduced_stalkMap (x : reduced X) :
    (toReduced X).stalkMap x = (RingedSpace.toReduced X.toRingedSpace).hom.stalkMap x :=
  rfl

/-- The canonical morphism `toReduced X : reduced X ⟶ X` is a monomorphism in
`LocallyRingedSpace`. -/
instance instMonoToReduced : Mono (toReduced X) :=
  _root_.AlgebraicGeometry.LocallyRingedSpace.forgetToSheafedSpace.mono_of_mono_map
    (inferInstanceAs (Mono (RingedSpace.toReduced X.toRingedSpace)))

/-- For any morphism `f : Y ⟶ X` from a reduced locally ringed space `Y`, the stalk homomorphism at
every point `y : Y` of the underlying ringed-space universal lift
`RingedSpace.liftToReduced X.toRingedSpace f.toShHom` is a local ring homomorphism. -/
theorem isLocalHom_liftToReduced_stalkMap {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}}
    [IsReduced Y] (f : Y ⟶ X) (y : Y) :
    IsLocalHom ((RingedSpace.liftToReduced X.toRingedSpace f.toShHom).hom.stalkMap y).hom := by
  let g : Y.toRingedSpace ⟶ RingedSpace.reduced X.toRingedSpace :=
    RingedSpace.liftToReduced X.toRingedSpace f.toShHom
  let r : RingedSpace.reduced X.toRingedSpace ⟶ X.toRingedSpace :=
    RingedSpace.toReduced X.toRingedSpace
  have hg : g ≫ r = f.toShHom := RingedSpace.liftToReduced_toReduced X.toRingedSpace f.toShHom
  have hgh : g.hom ≫ r.hom = f.toHom := congrArg InducedCategory.Hom.hom hg
  have hloc : IsLocalHom ((g.hom ≫ r.hom).stalkMap y).hom := hgh.symm ▸ f.prop y
  rw [PresheafedSpace.stalkMap.comp] at hloc
  have hsurj : Function.Surjective (r.hom.stalkMap (g.hom.base y)).hom :=
    RingedSpace.toReduced_stalkMap_surjective X.toRingedSpace (g.hom.base y)
  refine ⟨fun b hb ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hsurj b
  have hua : IsUnit a := hloc.map_nonunit a hb
  exact (r.hom.stalkMap (g.hom.base y)).hom.isUnit_map hua

/-- Universal factorization on locally ringed spaces: any morphism `f : Y ⟶ X` from a reduced
locally ringed space `Y` lifts to a morphism `Y ⟶ reduced X` of locally ringed spaces.

Unlike `PaperLib.AlgebraicGeometry.RingedSpace.liftToReduced`, which produces a morphism in the
ambient category `RingedSpace` (with no stalk-locality constraint),
`PaperLib.AlgebraicGeometry.LocallyRingedSpace.liftToReduced` upgrades the canonical ringed-space
lift `RingedSpace.liftToReduced X.toRingedSpace f.toShHom` to a morphism in the non-full
subcategory `LocallyRingedSpace` by attaching `isLocalHom_liftToReduced_stalkMap`. -/
noncomputable def liftToReduced {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} [IsReduced Y]
    (f : Y ⟶ X) :
    Y ⟶ reduced X where
  toHom := (RingedSpace.liftToReduced X.toRingedSpace f.toShHom).hom
  prop y := isLocalHom_liftToReduced_stalkMap X f y

/-- Explicit formula for `liftToReduced X f` on `LocallyRingedSpace`, exhibiting its underlying
sheafed-space morphism as `RingedSpace.liftToReduced X.toRingedSpace f.toShHom`. -/
theorem liftToReduced_def {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} [IsReduced Y]
    (f : Y ⟶ X) :
    liftToReduced X f =
      { toHom := (RingedSpace.liftToReduced X.toRingedSpace f.toShHom).hom
        prop := fun y ↦ isLocalHom_liftToReduced_stalkMap X f y } := by
  rfl

/-- Forgetting locality commutes with `liftToReduced`. -/
@[simp]
theorem liftToReduced_toShHom {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} [IsReduced Y]
    (f : Y ⟶ X) :
    (liftToReduced X f).toShHom = RingedSpace.liftToReduced X.toRingedSpace f.toShHom := by
  rfl

/-- The underlying continuous map of `liftToReduced X f` equals `f.base`. -/
@[simp]
theorem liftToReduced_base {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} [IsReduced Y]
    (f : Y ⟶ X) :
    (liftToReduced X f).base = f.base :=
  RingedSpace.liftToReduced_base X.toRingedSpace f.toShHom

/-- Composing `liftToReduced X f` with `toReduced X` recovers `f` in `LocallyRingedSpace`. -/
@[reassoc (attr := simp)]
theorem liftToReduced_toReduced {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} [IsReduced Y]
    (f : Y ⟶ X) :
    liftToReduced X f ≫ toReduced X = f := by
  apply _root_.AlgebraicGeometry.LocallyRingedSpace.forgetToSheafedSpace.map_injective
  exact RingedSpace.liftToReduced_toReduced X.toRingedSpace f.toShHom

/-- Uniqueness of the lift of a morphism from a reduced locally ringed space `Y` into
`reduced X`. -/
theorem eq_liftToReduced {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} [IsReduced Y]
    {f : Y ⟶ X} {g : Y ⟶ reduced X} (hg : g ≫ toReduced X = f) : g = liftToReduced X f := by
  rw [← cancel_mono (toReduced X), hg, liftToReduced_toReduced]

/-- Lifting `g ≫ toReduced X` recovers `g` in `LocallyRingedSpace`. -/
@[simp]
theorem liftToReduced_comp_toReduced {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}}
    [IsReduced Y] (g : Y ⟶ reduced X) :
    liftToReduced X (g ≫ toReduced X) = g :=
  (eq_liftToReduced X rfl).symm

/-- Universal property of `toReduced X` in `LocallyRingedSpace`: every morphism `f : Y ⟶ X` from a
reduced locally ringed space `Y` factors uniquely through `toReduced X`. -/
theorem existsUnique_comp_toReduced {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}}
    [IsReduced Y] (f : Y ⟶ X) :
    ∃! g : Y ⟶ reduced X, g ≫ toReduced X = f :=
  ⟨liftToReduced X f, liftToReduced_toReduced X f, fun _ ↦ eq_liftToReduced X⟩

/-- Postcomposition with `toReduced X` defines an equivalence `(Y ⟶ reduced X) ≃ (Y ⟶ X)` in
`LocallyRingedSpace` for every reduced locally ringed space `Y`. -/
noncomputable def toReducedHomEquiv (Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u})
    [IsReduced Y] :
    (Y ⟶ reduced X) ≃ (Y ⟶ X) where
  toFun g := g ≫ toReduced X
  invFun f := liftToReduced X f
  left_inv g := liftToReduced_comp_toReduced X g
  right_inv f := liftToReduced_toReduced X f

/-- Forward evaluation of `LocallyRingedSpace.toReducedHomEquiv`. -/
@[simp]
theorem toReducedHomEquiv_apply {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} [IsReduced Y]
    (g : Y ⟶ reduced X) :
    toReducedHomEquiv X Y g = g ≫ toReduced X := by
  rfl

/-- Inverse evaluation of `LocallyRingedSpace.toReducedHomEquiv`. -/
@[simp]
theorem toReducedHomEquiv_symm_apply {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}}
    [IsReduced Y] (f : Y ⟶ X) :
    (toReducedHomEquiv X Y).symm f = liftToReduced X f := by
  rfl

/-- Forgetting locality intertwines `LocallyRingedSpace.toReducedHomEquiv` with
`RingedSpace.toReducedHomEquiv`. -/
theorem toReducedHomEquiv_toShHom {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}}
    [IsReduced Y] (g : Y ⟶ reduced X) :
    (toReducedHomEquiv X Y g).toShHom =
      RingedSpace.toReducedHomEquiv X.toRingedSpace Y.toRingedSpace g.toShHom := by
  rw [toReducedHomEquiv_apply]
  exact (RingedSpace.toReducedHomEquiv_apply X.toRingedSpace
    (g.toShHom : Y.toRingedSpace ⟶ RingedSpace.reduced X.toRingedSpace)).symm

/-- Forgetting locality intertwines the inverse of `LocallyRingedSpace.toReducedHomEquiv` with the
inverse of `RingedSpace.toReducedHomEquiv`. -/
theorem toReducedHomEquiv_symm_toShHom {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}}
    [IsReduced Y] (f : Y ⟶ X) :
    ((toReducedHomEquiv X Y).symm f).toShHom =
      (RingedSpace.toReducedHomEquiv X.toRingedSpace Y.toRingedSpace).symm f.toShHom := by
  simp [toReducedHomEquiv_symm_apply, RingedSpace.toReducedHomEquiv_symm_apply]

/-- If `X` is a reduced locally ringed space, then `toReduced X : reduced X ⟶ X` is an
isomorphism. -/
instance instIsIsoToReducedOfIsReduced [IsReduced X] : IsIso (toReduced X) :=
  ⟨⟨liftToReduced X (𝟙 X),
    by rw [← cancel_mono (toReduced X), Category.assoc, liftToReduced_toReduced,
      Category.comp_id, Category.id_comp],
    liftToReduced_toReduced X (𝟙 X)⟩⟩

/-- The canonical morphism `toReduced X : reduced X ⟶ X` in `LocallyRingedSpace` is an isomorphism
if and only if `X` is reduced. -/
theorem isIso_toReduced_iff : IsIso (toReduced X) ↔ IsReduced X := by
  refine ⟨fun h ↦ ?_, fun h ↦
    have : IsReduced X := h
    inferInstance⟩
  have hsh : IsIso (RingedSpace.toReduced X.toRingedSpace) :=
    _root_.AlgebraicGeometry.LocallyRingedSpace.forgetToSheafedSpace.map_isIso (toReduced X)
  exact (RingedSpace.isIso_toReduced_iff X.toRingedSpace).mp hsh

/-- Reduction is idempotent on locally ringed spaces: `toReduced (reduced X)` is an
isomorphism. -/
theorem isIso_reduced_toReduced : IsIso (toReduced (reduced X)) :=
  inferInstance

variable {X} in
/-- The morphism `reduced Y ⟶ reduced X` induced by a morphism `f : Y ⟶ X` of locally ringed
spaces. -/
noncomputable def reducedMap {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    reduced Y ⟶ reduced X :=
  liftToReduced X (toReduced Y ≫ f)

variable {X} in
/-- Naturality of `toReduced` with respect to `reducedMap` in `LocallyRingedSpace`. -/
@[reassoc (attr := simp)]
theorem reducedMap_toReduced {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    reducedMap f ≫ toReduced X = toReduced Y ≫ f :=
  liftToReduced_toReduced X (toReduced Y ≫ f)

variable {X} in
/-- Forgetting locality commutes with `reducedMap`. -/
@[simp]
theorem reducedMap_toShHom {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    (reducedMap f).toShHom = RingedSpace.reducedMap f.toShHom := by
  apply RingedSpace.eq_reducedMap
  change (reducedMap f ≫ toReduced X).toShHom = (toReduced Y ≫ f).toShHom
  rw [reducedMap_toReduced]

variable {X} in
/-- Uniqueness of `reducedMap f` in `LocallyRingedSpace`. -/
theorem eq_reducedMap {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} {f : Y ⟶ X}
    {g : reduced Y ⟶ reduced X}
    (hg : g ≫ toReduced X = toReduced Y ≫ f) : g = reducedMap f :=
  eq_liftToReduced X hg

/-- The induced morphism `reducedMap` preserves identity morphisms. -/
@[simp]
theorem reducedMap_id : reducedMap (𝟙 X) = 𝟙 (reduced X) :=
  (eq_reducedMap (by rw [Category.id_comp, Category.comp_id])).symm

variable {X} in
/-- The induced morphism `reducedMap` respects composition in `LocallyRingedSpace`. -/
@[simp]
theorem reducedMap_comp {Y Z : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}}
    (f : Z ⟶ Y) (g : Y ⟶ X) :
    reducedMap (f ≫ g) = reducedMap f ≫ reducedMap g :=
  (eq_reducedMap (by rw [Category.assoc, reducedMap_toReduced,
    reducedMap_toReduced_assoc])).symm

/-- The reduction endofunctor $X \mapsto X_{\mathrm{red}}$ on the category of locally ringed
spaces. -/
@[expose]
noncomputable def reductionFunctor :
    _root_.AlgebraicGeometry.LocallyRingedSpace.{u} ⥤
      _root_.AlgebraicGeometry.LocallyRingedSpace.{u} where
  obj X := reduced X
  map f := reducedMap f
  map_id X := reducedMap_id X
  map_comp f g := reducedMap_comp f g

/-- Object action of `reductionFunctor`. -/
@[simp]
theorem reductionFunctor_obj : reductionFunctor.obj X = reduced X :=
  rfl

variable {X} in
/-- Morphism action of `PaperLib.AlgebraicGeometry.LocallyRingedSpace.reductionFunctor`. -/
@[simp]
theorem reductionFunctor_map {Y : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    reductionFunctor.map f = reducedMap f :=
  rfl

/-- The reduction endofunctor on `LocallyRingedSpace` commutes up to canonical natural isomorphism
with the forgetful functor `LocallyRingedSpace.forgetToSheafedSpace` to `RingedSpace`. -/
noncomputable def reductionFunctorCompForgetIso :
    reductionFunctor.{u} ⋙ _root_.AlgebraicGeometry.LocallyRingedSpace.forgetToSheafedSpace ≅
      _root_.AlgebraicGeometry.LocallyRingedSpace.forgetToSheafedSpace ⋙
        RingedSpace.reductionFunctor.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    change (reducedMap _).toShHom ≫ 𝟙 _ = 𝟙 _ ≫ RingedSpace.reducedMap _
    simp)

end Reduction

end LocallyRingedSpace

/-! ### Scheme Compatibility Bridges and Non-Vacuity Witnesses -/

namespace Scheme

/-- A scheme `S` is reduced as a scheme (`AlgebraicGeometry.IsReduced S`) if and only if its
underlying ringed space `S.toRingedSpace` is reduced. -/
@[grind =]
theorem isReduced_iff_toRingedSpace {S : _root_.AlgebraicGeometry.Scheme.{u}} :
    _root_.AlgebraicGeometry.IsReduced S ↔ RingedSpace.IsReduced S.toRingedSpace :=
  ⟨fun h ↦ ⟨h.component_reduced⟩, fun h ↦ ⟨h.component_reduced⟩⟩

/-- A scheme `S` is reduced as a scheme (`AlgebraicGeometry.IsReduced S`) if and only if its
underlying locally ringed space `S.toLocallyRingedSpace` is reduced. -/
@[grind =]
theorem isReduced_iff_toLocallyRingedSpace {S : _root_.AlgebraicGeometry.Scheme.{u}} :
    _root_.AlgebraicGeometry.IsReduced S ↔ LocallyRingedSpace.IsReduced S.toLocallyRingedSpace :=
  isReduced_iff_toRingedSpace

/-- The underlying ringed space of a reduced scheme is reduced. -/
instance instToRingedSpaceIsReduced (S : _root_.AlgebraicGeometry.Scheme.{u})
    [_root_.AlgebraicGeometry.IsReduced S] :
    RingedSpace.IsReduced S.toRingedSpace :=
  isReduced_iff_toRingedSpace.mp inferInstance

end Scheme

namespace LocallyRingedSpace

/-- There exists a `[Nontrivial]` reduced locally ringed space in every universe `u`, witnessed by
`Spec (ULift.{u} ℤ)`. -/
theorem exists_nontrivial_isReduced :
    ∃ X : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}, Nontrivial X ∧ IsReduced X := by
  have hred : _root_.IsReduced (ULift.{u} ℤ) :=
    isReduced_of_injective (ULift.ringEquiv (R := ℤ)).toRingHom (ULift.ringEquiv (R := ℤ)).injective
  have : _root_.AlgebraicGeometry.IsReduced (Spec (.of (ULift.{u} ℤ))) :=
    (affine_isReduced_iff (CommRingCat.of (ULift.{u} ℤ))).mpr hred
  refine ⟨(Spec (.of (ULift.{u} ℤ))).toLocallyRingedSpace, ?_, inferInstance⟩
  let f : ULift.{u} ℤ →+* ℤ := (ULift.ringEquiv (R := ℤ)).toRingHom
  let p0 : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  let p2 : PrimeSpectrum ℤ := ⟨Ideal.span {(2 : ℤ)}, instIsPrimeSpanTwoInt⟩
  let q0 : PrimeSpectrum (ULift.{u} ℤ) := PrimeSpectrum.comap f p0
  let q2 : PrimeSpectrum (ULift.{u} ℤ) := PrimeSpectrum.comap f p2
  refine ⟨⟨q0, q2, fun h ↦ ?_⟩⟩
  have h2 : ULift.up (2 : ℤ) ∈ q2.asIdeal := by
    change (2 : ℤ) ∈ Ideal.span {(2 : ℤ)}
    exact Ideal.subset_span rfl
  have h0 : ULift.up (2 : ℤ) ∈ q0.asIdeal := h ▸ h2
  change (2 : ℤ) ∈ (⊥ : Ideal ℤ) at h0
  rw [Ideal.mem_bot] at h0
  omega

/-- There exists a `[Nontrivial]` non-reduced locally ringed space in every universe `u`, witnessed
by `Spec (ULift.{u} (ℤ × ZMod 4))`. -/
theorem exists_nontrivial_not_isReduced :
    ∃ X : _root_.AlgebraicGeometry.LocallyRingedSpace.{u}, Nontrivial X ∧ ¬ IsReduced X := by
  refine ⟨(Spec (.of (ULift.{u} (ℤ × ZMod 4)))).toLocallyRingedSpace, ?_, ?_⟩
  · let f : ULift.{u} (ℤ × ZMod 4) →+* ℤ :=
      (RingHom.fst ℤ (ZMod 4)).comp (ULift.ringEquiv (R := ℤ × ZMod 4)).toRingHom
    let p0 : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
    let p2 : PrimeSpectrum ℤ := ⟨Ideal.span {(2 : ℤ)}, instIsPrimeSpanTwoInt⟩
    let q0 : PrimeSpectrum (ULift.{u} (ℤ × ZMod 4)) := PrimeSpectrum.comap f p0
    let q2 : PrimeSpectrum (ULift.{u} (ℤ × ZMod 4)) := PrimeSpectrum.comap f p2
    refine ⟨⟨q0, q2, fun h ↦ ?_⟩⟩
    have h2 : ULift.up ((2 : ℤ), (0 : ZMod 4)) ∈ q2.asIdeal := by
      change (2 : ℤ) ∈ Ideal.span {(2 : ℤ)}
      exact Ideal.subset_span rfl
    have h0 : ULift.up ((2 : ℤ), (0 : ZMod 4)) ∈ q0.asIdeal := h ▸ h2
    change (2 : ℤ) ∈ (⊥ : Ideal ℤ) at h0
    rw [Ideal.mem_bot] at h0
    omega
  · rw [← Scheme.isReduced_iff_toLocallyRingedSpace, affine_isReduced_iff]
    intro hred
    have hnil : IsNilpotent (ULift.up ((0 : ℤ), (2 : ZMod 4)) : ULift.{u} (ℤ × ZMod 4)) :=
      ⟨2, congrArg ULift.up (by decide)⟩
    have h0 : (ULift.up ((0 : ℤ), (2 : ZMod 4)) : ULift.{u} (ℤ × ZMod 4)) = 0 := hred.eq_zero _ hnil
    have h2 : (2 : ZMod 4) = 0 := congrArg (fun x ↦ x.down.2) h0
    revert h2
    decide

end LocallyRingedSpace

namespace RingedSpace

/-- There exists a `[Nontrivial]` reduced ringed space in every universe `u`, witnessed by the
underlying ringed space of `Spec (ULift.{u} ℤ)`. -/
theorem exists_nontrivial_isReduced :
    ∃ X : _root_.AlgebraicGeometry.RingedSpace.{u, u}, Nontrivial X ∧ IsReduced X := by
  obtain ⟨X, hnt, hred⟩ := LocallyRingedSpace.exists_nontrivial_isReduced.{u}
  exact ⟨X.toRingedSpace, hnt, hred⟩

/-- There exists a `[Nontrivial]` non-reduced ringed space in every universe `u`, witnessed by the
underlying ringed space of `Spec (ULift.{u} (ℤ × ZMod 4))`. -/
theorem exists_nontrivial_not_isReduced :
    ∃ X : _root_.AlgebraicGeometry.RingedSpace.{u, u}, Nontrivial X ∧ ¬ IsReduced X := by
  obtain ⟨X, hnt, hnot⟩ := LocallyRingedSpace.exists_nontrivial_not_isReduced.{u}
  exact ⟨X.toRingedSpace, hnt, hnot⟩

end RingedSpace

end AlgebraicGeometry

end PaperLib
