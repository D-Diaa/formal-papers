module

public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.AffineFunctions
public import TauCeti.AlgebraicGeometry.RelativeSpec.MorphismProperties

import PaperLib.AlgebraicGeometry.GoodQueryLocally.ZariskiLocal
import Mathlib.Data.Nat.Prime.Int
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.RelativeSpec.Equivalence
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Chartwise Transfer and Morphism Properties of Relative Spectra

For a scheme `X` and quasi-coherent commutative `𝒪_X`-algebras `A` and `B`, every
Zariski-target-local property of scheme morphisms transfers chartwise across the affine open
subsets `U ⊆ X` for both the structure projection `A.relativeSpecToBase : Spec_X(A) ⟶ X` and the
contravariantly induced morphism `CommMon.relativeSpecMap f : Spec_X(B) ⟶ Spec_X(A)` associated
to an algebra morphism `f : A ⟶ B`:

1. **Cartesianness of Relative-Spectrum Chart Squares (`PaperLib.CategoryTheory.CommMon`)**:
   For each affine open `U ⊆ X`, the commutative square relating `Spec(f_U)` and
   `CommMon.relativeSpecMap f` via the open-immersion charts `B.relativeSpecCover.f U` and
   `A.relativeSpecCover.f U` is a Cartesian pullback square (`isPullback_relativeSpecMap`),
   yielding Zariski-target-local chartwise transfer for `CommMon.relativeSpecMap f`
   (`relativeSpecMap_iff`, `relativeSpecMap_iff_forall_isAffineOpen`) alongside the public
   base-projection transfer criteria (`relativeSpecToBase_iff`,
   `relativeSpecToBase_iff_forall_isAffineOpen`).
2. **Algebraic Criteria for Structure Projections (`PaperLib.CategoryTheory.CommMon`)**:
   Exact `iff` characterizations of flatness (`relativeSpec_flat_iff`), topological surjectivity
   (`relativeSpec_surjective_iff`), faithful flatness (`relativeSpec_flat_and_surjective_iff`),
   smoothness (`relativeSpec_smooth_iff`), formal unramifiedness
   (`relativeSpec_formallyUnramified_iff`), unramifiedness (`relativeSpec_unramified_iff`),
   surjectivity on stalks (`relativeSpec_surjectiveOnStalks_iff`), properness via Chevalley's
   finite-equal-proper-affine theorem (`relativeSpec_isProper_iff_isFinite`,
   `relativeSpec_isProper_iff`), and scheme isomorphisms (`relativeSpec_isIso_iff`) for
   `A.relativeSpecToBase`.
3. **Algebraic Criteria for Induced Morphisms (`PaperLib.CategoryTheory.CommMon`)**:
   Automatic affineness (`isAffineHom_relativeSpecMap`), quasi-compactness, and separatedness of
   `CommMon.relativeSpecMap f`; equivalence of closed immersions with sectionwise surjectivity over
   affine opens and with `𝒪_X`-module epimorphisms (`relativeSpecMap_isClosedImmersion_iff`,
   `relativeSpecMap_isClosedImmersion_iff_epi`); chartwise `iff` criteria for flatness, topological
   surjectivity, faithful flatness, smoothness, étaleness, formal unramifiedness, unramifiedness,
   stalkwise surjectivity, finiteness, properness, integrality, local finite type, and local finite
   presentation; and equivalence of scheme isomorphisms with algebra isomorphisms and sectionwise
   bijectivity (`relativeSpecMap_isIso_iff_isIso`, `relativeSpecMap_isIso_iff`).
4. **Separating Witnesses on Affine Bases (`PaperLib.AlgebraicGeometry`)**:
   Quasi-coherent commutative algebras over the nontrivial base `Spec ℤ` and the nonempty base
   `Spec ℚ` associated to `ℤ[T]`, `ℚ`, and `ℚ[T]/(T^2)` (`intPolynomialRelativeSpecAlgebra`,
   `ratOverIntRelativeSpecAlgebra`, `ratDualNumberRelativeSpecAlgebra`) separating smoothness,
   faithful flatness, formal unramifiedness, finiteness/properness, topological surjectivity, local
   finite type, étaleness, and closed immersions on `relativeSpecToBase`, together with the
   evaluation-at-zero morphism `intPolynomialEvalZeroHom` over `Spec ℤ` separating closed
   immersions / module epimorphisms from isomorphisms on `CommMon.relativeSpecMap`.

## Main declarations

* `PaperLib.CategoryTheory.CommMon.isPullback_relativeSpecMap`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_iff_forall_isAffineOpen`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecToBase_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecToBase_iff_forall_isAffineOpen`.
* `PaperLib.CategoryTheory.CommMon.relativeSpec_flat_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpec_surjective_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpec_flat_and_surjective_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpec_smooth_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpec_formallyUnramified_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpec_unramified_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpec_surjectiveOnStalks_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpec_isProper_iff_isFinite`,
  `PaperLib.CategoryTheory.CommMon.relativeSpec_isProper_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpec_isIso_iff`.
* `PaperLib.CategoryTheory.CommMon.isAffineHom_relativeSpecMap`,
  `PaperLib.CategoryTheory.CommMon.quasiCompact_relativeSpecMap`,
  `PaperLib.CategoryTheory.CommMon.isSeparated_relativeSpecMap`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_isClosedImmersion_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_isClosedImmersion_iff_epi`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_flat_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_surjective_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_flat_and_surjective_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_smooth_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_etale_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_formallyUnramified_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_unramified_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_surjectiveOnStalks_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_finite_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_isProper_iff_isFinite`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_isProper_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_integral_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_finiteType_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_finitePresentation_iff`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_isIso_iff_isIso`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecMap_isIso_iff`.
* `PaperLib.AlgebraicGeometry.intPolynomialRelativeSpecAlgebra`,
  `PaperLib.AlgebraicGeometry.intPolynomialRelativeSpecAlgebra_spec`,
  `PaperLib.AlgebraicGeometry.ratOverIntRelativeSpecAlgebra`,
  `PaperLib.AlgebraicGeometry.ratOverIntRelativeSpecAlgebra_spec`,
  `PaperLib.AlgebraicGeometry.ratDualNumberRelativeSpecAlgebra`,
  `PaperLib.AlgebraicGeometry.ratDualNumberRelativeSpecAlgebra_spec`,
  `PaperLib.AlgebraicGeometry.intPolynomialEvalZeroHom`,
  `PaperLib.AlgebraicGeometry.intPolynomialEvalZeroHom_spec`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Scheme.AffineZariskiSite

namespace PaperLib.CategoryTheory.CommMon

universe u

noncomputable section

/-! ### Cartesianness of relative-spectrum chart squares and local-on-target criteria -/

section ChartPullback

variable {X : Scheme.{u}}

section Base

variable (A : CommMon X.Modules) [A.X.IsQuasicoherent]

/-- Any Zariski-target-local property of scheme morphisms holds for the structure morphism
`A.relativeSpecToBase` of a quasi-coherent commutative `𝒪ₓ`-algebra `A` if and only if it holds
for `Spec` of the algebra structure map `Γ(X, U) ⟶ Γ(A.X, U)` over every affine open `U` of `X`
in the small affine Zariski site. -/
theorem relativeSpecToBase_iff (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] :
    P A.relativeSpecToBase ↔
      ∀ U : X.AffineZariskiSite,
        P (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) Γ(A.X, U.1)))) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _ (iSup_affineOpens_eq_top X)]
  refine ⟨fun H U ↦ ?_, fun H U ↦ ?_⟩
  · have h := A.isPullback_relativeSpecCover U
    have h' := isPullback_morphismRestrict A.relativeSpecToBase U.1
    have hU := H ⟨U.1, U.2⟩
    rw [← P.cancel_left_of_respectsIso (h.isoIsPullback _ _ h').hom,
      h.isoIsPullback_hom_fst _ _ h', P.cancel_right_of_respectsIso,
      _root_.CategoryTheory.CommMon.toSectionsPresheaf_app] at hU
    exact hU
  · have h := A.isPullback_relativeSpecCover ⟨U.1, U.2⟩
    have h' := isPullback_morphismRestrict A.relativeSpecToBase U.1
    rw [← P.cancel_left_of_respectsIso (h.isoIsPullback _ _ h').hom,
      h.isoIsPullback_hom_fst _ _ h', P.cancel_right_of_respectsIso,
      _root_.CategoryTheory.CommMon.toSectionsPresheaf_app]
    exact H ⟨U.1, U.2⟩

/-- Unbundled affine-open variant of `PaperLib.CategoryTheory.CommMon.relativeSpecToBase_iff`: a
Zariski-target-local morphism property holds for `A.relativeSpecToBase` if and only if it holds
for `Spec` of `algebraMap Γ(X, U) Γ(A.X, U)` on every open `U : X.Opens` satisfying
`IsAffineOpen U`. -/
theorem relativeSpecToBase_iff_forall_isAffineOpen (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] :
    P A.relativeSpecToBase ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        P (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) Γ(A.X, U)))) := by
  rw [relativeSpecToBase_iff A P]
  exact ⟨fun h U hU ↦ h ⟨U, hU⟩, fun h U ↦ h U.1 U.2⟩

end Base

section Map

variable {A B : CommMon X.Modules} [A.X.IsQuasicoherent] [B.X.IsQuasicoherent]

/-- Over every affine open `U` of `X`, the commutative chart square relating
`Spec.map (CommMon.sectionsAlgHom f U.1)` and `CommMon.relativeSpecMap f` via the open-immersion
charts `B.relativeSpecCover.f U` and `A.relativeSpecCover.f U` is a Cartesian pullback square in
the category of schemes. -/
theorem isPullback_relativeSpecMap (f : A ⟶ B) (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (CommRingCat.ofHom
      (_root_.CategoryTheory.CommMon.sectionsAlgHom f U.1).toRingHom))
      (B.relativeSpecCover.f U) (A.relativeSpecCover.f U)
      (_root_.CategoryTheory.CommMon.relativeSpecMap f) := by
  let fU : CommRingCat.of Γ(A.X, U.1) ⟶ CommRingCat.of Γ(B.X, U.1) :=
    CommRingCat.ofHom (_root_.CategoryTheory.CommMon.sectionsAlgHom f U.1).toRingHom
  let aU : CommRingCat.of Γ(X, U.1) ⟶ CommRingCat.of Γ(A.X, U.1) :=
    A.toSectionsPresheaf.app (op U.1)
  let bU : CommRingCat.of Γ(X, U.1) ⟶ CommRingCat.of Γ(B.X, U.1) :=
    B.toSectionsPresheaf.app (op U.1)
  have hab : aU ≫ fU = bU := by
    have h := NatTrans.congr_app
      (_root_.CategoryTheory.CommMon.toSectionsPresheaf_comp_sectionsPresheafMap f) (op U.1)
    rwa [NatTrans.comp_app, _root_.CategoryTheory.CommMon.sectionsPresheafMap_app] at h
  have hcomp : Spec.map fU ≫ (Spec.map aU ≫ U.2.isoSpec.inv) =
      Spec.map bU ≫ U.2.isoSpec.inv :=
    (Spec.map_comp_assoc aU fU U.2.isoSpec.inv).symm.trans
      (congrArg (fun k ↦ Spec.map k ≫ U.2.isoSpec.inv) hab)
  have hp : IsPullback (Spec.map fU ≫ (Spec.map aU ≫ U.2.isoSpec.inv))
      (B.relativeSpecCover.f U) U.1.ι
      (_root_.CategoryTheory.CommMon.relativeSpecMap f ≫ A.relativeSpecToBase) := by
    rw [hcomp, _root_.CategoryTheory.CommMon.relativeSpecMap_relativeSpecToBase]
    exact B.isPullback_relativeSpecCover U
  exact IsPullback.of_right hp
    (_root_.CategoryTheory.CommMon.relativeSpecCover_f_relativeSpecMap f U).symm
    (A.isPullback_relativeSpecCover U)

/-- Any Zariski-target-local property of scheme morphisms holds for `CommMon.relativeSpecMap f` if
and only if it holds for `Spec` of the section ring homomorphism `CommMon.sectionsAlgHom f U.1`
over every affine open `U` in `X.AffineZariskiSite`. -/
theorem relativeSpecMap_iff (f : A ⟶ B) (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] :
    P (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ U : X.AffineZariskiSite,
        P (Spec.map (CommRingCat.ofHom
          (_root_.CategoryTheory.CommMon.sectionsAlgHom f U.1).toRingHom)) := by
  refine ⟨fun H U ↦ MorphismProperty.IsLocalAtTarget.of_isPullback A.relativeSpecCover U
    (isPullback_relativeSpecMap f U).flip H,
    fun H ↦ MorphismProperty.IsLocalAtTarget.of_zeroHypercover A.relativeSpecCover fun U ↦ ?_⟩
  have h := (isPullback_relativeSpecMap f U).flip
  exact h.isoPullback_inv_snd ▸ (P.cancel_left_of_respectsIso h.isoPullback.inv _).mpr (H U)

/-- Unbundled affine-open variant of `PaperLib.CategoryTheory.CommMon.relativeSpecMap_iff`: a
Zariski-target-local property holds for `CommMon.relativeSpecMap f` if and only if it holds for
`Spec` of `CommMon.sectionsAlgHom f U` on every open `U : X.Opens` satisfying
`IsAffineOpen U`. -/
theorem relativeSpecMap_iff_forall_isAffineOpen (f : A ⟶ B) (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] :
    P (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        P (Spec.map (CommRingCat.ofHom
          (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom)) := by
  rw [relativeSpecMap_iff f P]
  exact ⟨fun h U hU ↦ h ⟨U, hU⟩, fun h U ↦ h U.1 U.2⟩

end Map

end ChartPullback

/-! ### Algebraic criteria for structure projections of relative spectra -/

section BaseProperties

variable {X : Scheme.{u}} (A : CommMon X.Modules) [A.X.IsQuasicoherent]

/-- The structure projection `A.relativeSpecToBase` is flat if and only if `Γ(A.X, U)` is a flat
`Γ(X, U)`-module for every affine open `U` of `X`. -/
theorem relativeSpec_flat_iff :
    Flat A.relativeSpecToBase ↔
      ∀ (U : X.Opens), IsAffineOpen U → Module.Flat Γ(X, U) Γ(A.X, U) := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.Flat)
  rw [relativeSpecToBase_iff_forall_isAffineOpen A @Flat]
  simp_rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]

/-- The structure projection `A.relativeSpecToBase` is surjective on underlying points if and only
if the prime-spectrum map `PrimeSpectrum.comap (algebraMap Γ(X, U) Γ(A.X, U))` is surjective for
every affine open `U` of `X`. -/
theorem relativeSpec_surjective_iff :
    Surjective A.relativeSpecToBase ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        Function.Surjective (PrimeSpectrum.comap (algebraMap Γ(X, U) Γ(A.X, U))) := by
  rw [relativeSpecToBase_iff_forall_isAffineOpen A @Surjective]
  refine forall₂_congr fun U _ ↦ ?_
  rw [surjective_iff, funext (Spec.map_apply _), CommRingCat.hom_ofHom]
  exact Iff.rfl

/-- The structure projection `A.relativeSpecToBase` is both flat and surjective if and only if
`Γ(A.X, U)` is a faithfully flat `Γ(X, U)`-module for every affine open `U` of `X`. -/
theorem relativeSpec_flat_and_surjective_iff :
    Flat A.relativeSpecToBase ∧ Surjective A.relativeSpecToBase ↔
      ∀ (U : X.Opens), IsAffineOpen U → Module.FaithfullyFlat Γ(X, U) Γ(A.X, U) := by
  rw [relativeSpec_flat_iff A, relativeSpec_surjective_iff A]
  refine ⟨fun ⟨hfl, hsurj⟩ U hU ↦ ?_, fun H ↦ ⟨fun U hU ↦ ?_, fun U hU ↦ ?_⟩⟩
  · have : Module.Flat Γ(X, U) Γ(A.X, U) := hfl U hU
    exact Module.FaithfullyFlat.of_comap_surjective (hsurj U hU)
  · exact (H U hU).toFlat
  · exact (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
      (RingHom.faithfullyFlat_algebraMap_iff.mpr (H U hU))).2

/-- The structure projection `A.relativeSpecToBase` is smooth if and only if `Γ(A.X, U)` is a
smooth `Γ(X, U)`-algebra for every affine open `U` of `X`. -/
theorem relativeSpec_smooth_iff :
    Smooth A.relativeSpecToBase ↔
      ∀ (U : X.Opens), IsAffineOpen U → Algebra.Smooth Γ(X, U) Γ(A.X, U) := by
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.Smooth)
  rw [relativeSpecToBase_iff_forall_isAffineOpen A @Smooth]
  simp_rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]

/-- The structure projection `A.relativeSpecToBase` is formally unramified if and only if
`Γ(A.X, U)` is a formally unramified `Γ(X, U)`-algebra for every affine open `U` of `X`. -/
theorem relativeSpec_formallyUnramified_iff :
    FormallyUnramified A.relativeSpecToBase ↔
      ∀ (U : X.Opens), IsAffineOpen U → Algebra.FormallyUnramified Γ(X, U) Γ(A.X, U) := by
  have : IsZariskiLocalAtTarget @FormallyUnramified.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.FormallyUnramified)
  rw [relativeSpecToBase_iff_forall_isAffineOpen A @FormallyUnramified]
  simp_rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom,
    RingHom.formallyUnramified_algebraMap]

/-- The structure projection `A.relativeSpecToBase` is unramified (locally of finite type and
formally unramified) if and only if `Γ(A.X, U)` is an unramified `Γ(X, U)`-algebra for every
affine open `U` of `X`. -/
theorem relativeSpec_unramified_iff :
    TauCeti.AlgebraicGeometry.Unramified A.relativeSpecToBase ↔
      ∀ (U : X.Opens), IsAffineOpen U → Algebra.Unramified Γ(X, U) Γ(A.X, U) := by
  rw [TauCeti.AlgebraicGeometry.unramified_iff, A.relativeSpec_finiteType_iff,
    relativeSpec_formallyUnramified_iff A]
  exact ⟨fun ⟨hft, hfu⟩ U hU ↦ ⟨hfu U hU, hft U hU⟩,
    fun H ↦ ⟨fun U hU ↦ (H U hU).finiteType, fun U hU ↦ (H U hU).formallyUnramified⟩⟩

/-- The structure projection `A.relativeSpecToBase` is surjective on stalks if and only if the
algebra structure map `algebraMap Γ(X, U) Γ(A.X, U)` is surjective on prime localizations for
every affine open `U` of `X`. -/
theorem relativeSpec_surjectiveOnStalks_iff :
    SurjectiveOnStalks A.relativeSpecToBase ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        RingHom.SurjectiveOnStalks (algebraMap Γ(X, U) Γ(A.X, U)) := by
  rw [relativeSpecToBase_iff_forall_isAffineOpen A @SurjectiveOnStalks]
  simp_rw [SurjectiveOnStalks.Spec_iff, CommRingCat.hom_ofHom]

/-- Because `A.relativeSpecToBase` is automatically an affine morphism, Chevalley's characterization
identifies properness of `A.relativeSpecToBase` with finiteness. -/
theorem relativeSpec_isProper_iff_isFinite :
    IsProper A.relativeSpecToBase ↔ IsFinite A.relativeSpecToBase := by
  rw [IsFinite.iff_isProper_and_isAffineHom, and_iff_left (by infer_instance)]

/-- The structure projection `A.relativeSpecToBase` is proper if and only if `Γ(A.X, U)` is a
finite `Γ(X, U)`-module for every affine open `U` of `X`. -/
theorem relativeSpec_isProper_iff :
    IsProper A.relativeSpecToBase ↔
      ∀ (U : X.Opens), IsAffineOpen U → Module.Finite Γ(X, U) Γ(A.X, U) := by
  rw [relativeSpec_isProper_iff_isFinite A, A.relativeSpec_finite_iff]

/-- The structure projection `A.relativeSpecToBase` is an isomorphism of schemes if and only if
the algebra structure map `algebraMap Γ(X, U) Γ(A.X, U)` is bijective for every affine open `U` of
`X`. -/
theorem relativeSpec_isIso_iff :
    IsIso A.relativeSpecToBase ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        Function.Bijective (algebraMap Γ(X, U) Γ(A.X, U)) := by
  change MorphismProperty.isomorphisms Scheme A.relativeSpecToBase ↔ _
  rw [relativeSpecToBase_iff_forall_isAffineOpen A (MorphismProperty.isomorphisms Scheme)]
  simp_rw [MorphismProperty.isomorphisms.iff, isIso_SpecMap_iff, CommRingCat.hom_ofHom]

end BaseProperties

/-! ### Algebraic criteria for induced morphisms between relative spectra -/

section MapProperties

variable {X : Scheme.{u}} {A B : CommMon X.Modules}
  [A.X.IsQuasicoherent] [B.X.IsQuasicoherent] (f : A ⟶ B)

/-- Every morphism `CommMon.relativeSpecMap f` between relative spectra over `X` is automatically
an affine morphism of schemes. -/
scoped instance isAffineHom_relativeSpecMap :
    IsAffineHom (_root_.CategoryTheory.CommMon.relativeSpecMap f) := by
  have : IsAffineHom (_root_.CategoryTheory.CommMon.relativeSpecMap f ≫ A.relativeSpecToBase) := by
    rw [_root_.CategoryTheory.CommMon.relativeSpecMap_relativeSpecToBase]
    infer_instance
  exact IsAffineHom.of_comp (_root_.CategoryTheory.CommMon.relativeSpecMap f) A.relativeSpecToBase

/-- Every morphism `CommMon.relativeSpecMap f` between relative spectra over `X` is automatically
quasi-compact. -/
theorem quasiCompact_relativeSpecMap :
    QuasiCompact (_root_.CategoryTheory.CommMon.relativeSpecMap f) :=
  inferInstance

/-- Every morphism `CommMon.relativeSpecMap f` between relative spectra over `X` is automatically
separated. -/
theorem isSeparated_relativeSpecMap :
    IsSeparated (_root_.CategoryTheory.CommMon.relativeSpecMap f) :=
  inferInstance

/-- The induced morphism `CommMon.relativeSpecMap f` is a closed immersion if and only if the
section homomorphism `CommMon.sectionsAlgHom f U` is surjective for every affine open `U` of `X`. -/
theorem relativeSpecMap_isClosedImmersion_iff :
    IsClosedImmersion (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        Function.Surjective (_root_.CategoryTheory.CommMon.sectionsAlgHom f U) := by
  rw [relativeSpecMap_iff_forall_isAffineOpen f @IsClosedImmersion]
  refine forall₂_congr fun U _ ↦ ?_
  rw [IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd
    RingHom.surjective_respectsIso
    (CommRingCat.ofHom (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom),
    CommRingCat.hom_ofHom]
  rfl

/-- The induced morphism `CommMon.relativeSpecMap f` is a closed immersion if and only if the
underlying morphism `f.hom.hom : A.X ⟶ B.X` is an epimorphism in the category `X.Modules` of
`𝒪ₓ`-modules. -/
theorem relativeSpecMap_isClosedImmersion_iff_epi :
    IsClosedImmersion (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔ Epi f.hom.hom := by
  rw [relativeSpecMap_isClosedImmersion_iff]
  refine ⟨fun h ↦ Scheme.Modules.Hom.epi_of_surjective_on_affineOpens f.hom.hom fun U hU y ↦ ?_,
    fun h U hU y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h U hU y
    exact ⟨x, (_root_.CategoryTheory.CommMon.sectionsAlgHom_apply f U x).symm.trans hx⟩
  · have : A.toMon.X.IsQuasicoherent := inferInstanceAs A.X.IsQuasicoherent
    have : B.toMon.X.IsQuasicoherent := inferInstanceAs B.X.IsQuasicoherent
    obtain ⟨x, hx⟩ := Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen f.hom.hom U hU y
    exact ⟨x, (_root_.CategoryTheory.CommMon.sectionsAlgHom_apply f U x).trans hx⟩

/-- The induced morphism `CommMon.relativeSpecMap f` is flat if and only if the ring homomorphism
`(CommMon.sectionsAlgHom f U).toRingHom` is flat for every affine open `U` of `X`. -/
theorem relativeSpecMap_flat_iff :
    Flat (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.Flat := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.Flat)
  rw [relativeSpecMap_iff_forall_isAffineOpen f @Flat]
  simp_rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom]

/-- The induced morphism `CommMon.relativeSpecMap f` is surjective on underlying points if and
only if `PrimeSpectrum.comap (CommMon.sectionsAlgHom f U).toRingHom` is surjective for every
affine open `U` of `X`. -/
theorem relativeSpecMap_surjective_iff :
    Surjective (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        Function.Surjective
          (PrimeSpectrum.comap (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom) := by
  rw [relativeSpecMap_iff_forall_isAffineOpen f @Surjective]
  refine forall₂_congr fun U _ ↦ ?_
  rw [surjective_iff, funext (Spec.map_apply _), CommRingCat.hom_ofHom]
  exact Iff.rfl

/-- The induced morphism `CommMon.relativeSpecMap f` is both flat and surjective if and only if
`(CommMon.sectionsAlgHom f U).toRingHom` is faithfully flat for every affine open `U` of `X`. -/
theorem relativeSpecMap_flat_and_surjective_iff :
    Flat (_root_.CategoryTheory.CommMon.relativeSpecMap f) ∧
        Surjective (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.FaithfullyFlat := by
  rw [relativeSpecMap_flat_iff, relativeSpecMap_surjective_iff]
  refine ⟨fun ⟨hfl, hsurj⟩ U hU ↦
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hfl U hU, hsurj U hU⟩,
    fun H ↦ ⟨fun U hU ↦ (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (H U hU)).1,
      fun U hU ↦ (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (H U hU)).2⟩⟩

/-- The induced morphism `CommMon.relativeSpecMap f` is smooth if and only if the ring homomorphism
`(CommMon.sectionsAlgHom f U).toRingHom` is smooth for every affine open `U` of `X`. -/
theorem relativeSpecMap_smooth_iff :
    Smooth (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.Smooth := by
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.Smooth)
  rw [relativeSpecMap_iff_forall_isAffineOpen f @Smooth]
  simp_rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom]

/-- The induced morphism `CommMon.relativeSpecMap f` is étale if and only if the ring homomorphism
`(CommMon.sectionsAlgHom f U).toRingHom` is étale for every affine open `U` of `X`. -/
theorem relativeSpecMap_etale_iff :
    Etale (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.Etale := by
  have : IsZariskiLocalAtTarget @Etale.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.Etale)
  rw [relativeSpecMap_iff_forall_isAffineOpen f @Etale]
  simp_rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom]

/-- The induced morphism `CommMon.relativeSpecMap f` is formally unramified if and only if the ring
homomorphism `(CommMon.sectionsAlgHom f U).toRingHom` is formally unramified for every affine open
`U` of `X`. -/
theorem relativeSpecMap_formallyUnramified_iff :
    FormallyUnramified (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.FormallyUnramified := by
  have : IsZariskiLocalAtTarget @FormallyUnramified.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.FormallyUnramified)
  rw [relativeSpecMap_iff_forall_isAffineOpen f @FormallyUnramified]
  simp_rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom]

/-- The induced morphism `CommMon.relativeSpecMap f` is unramified (locally of finite type and
formally unramified) if and only if `(CommMon.sectionsAlgHom f U).toRingHom` is of finite type and
formally unramified for every affine open `U` of `X`. -/
theorem relativeSpecMap_unramified_iff :
    TauCeti.AlgebraicGeometry.Unramified (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.FiniteType ∧
          (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.FormallyUnramified := by
  have : IsZariskiLocalAtTarget @TauCeti.AlgebraicGeometry.Unramified.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
      (Q := fun φ ↦ φ.FiniteType ∧ φ.FormallyUnramified)
  rw [relativeSpecMap_iff_forall_isAffineOpen f @TauCeti.AlgebraicGeometry.Unramified]
  simp_rw [HasRingHomProperty.Spec_iff (P := @TauCeti.AlgebraicGeometry.Unramified),
    CommRingCat.hom_ofHom]

/-- The induced morphism `CommMon.relativeSpecMap f` is surjective on stalks if and only if
`(CommMon.sectionsAlgHom f U).toRingHom` is surjective on prime localizations for every affine open
`U` of `X`. -/
theorem relativeSpecMap_surjectiveOnStalks_iff :
    SurjectiveOnStalks (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        RingHom.SurjectiveOnStalks
          (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom := by
  rw [relativeSpecMap_iff_forall_isAffineOpen f @SurjectiveOnStalks]
  simp_rw [SurjectiveOnStalks.Spec_iff, CommRingCat.hom_ofHom]

/-- The induced morphism `CommMon.relativeSpecMap f` is finite if and only if the ring homomorphism
`(CommMon.sectionsAlgHom f U).toRingHom` is finite for every affine open `U` of `X`. -/
theorem relativeSpecMap_finite_iff :
    IsFinite (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.Finite := by
  observe hasFiniteAffineProperty : HasAffineProperty @IsFinite.{u}
    (fun Y _ g _ ↦ IsAffine Y ∧ RingHom.Finite (g.appTop).hom)
  have : IsZariskiLocalAtTarget @IsFinite.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ hasFiniteAffineProperty
  rw [relativeSpecMap_iff_forall_isAffineOpen f @IsFinite]
  simp_rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom]

/-- Because `CommMon.relativeSpecMap f` is affine, it is proper if and only if it is finite. -/
theorem relativeSpecMap_isProper_iff_isFinite :
    IsProper (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      IsFinite (_root_.CategoryTheory.CommMon.relativeSpecMap f) := by
  rw [IsFinite.iff_isProper_and_isAffineHom, and_iff_left (by infer_instance)]

/-- The induced morphism `CommMon.relativeSpecMap f` is proper if and only if
`(CommMon.sectionsAlgHom f U).toRingHom` is finite for every affine open `U` of `X`. -/
theorem relativeSpecMap_isProper_iff :
    IsProper (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.Finite := by
  rw [relativeSpecMap_isProper_iff_isFinite, relativeSpecMap_finite_iff]

/-- The induced morphism `CommMon.relativeSpecMap f` is integral if and only if the ring
homomorphism `(CommMon.sectionsAlgHom f U).toRingHom` is integral for every affine open `U` of
`X`. -/
theorem relativeSpecMap_integral_iff :
    IsIntegralHom (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.IsIntegral := by
  have : IsZariskiLocalAtTarget @IsIntegralHom.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ IsIntegralHom.hasAffineProperty
  rw [relativeSpecMap_iff_forall_isAffineOpen f @IsIntegralHom]
  simp_rw [IsIntegralHom.SpecMap_iff, CommRingCat.hom_ofHom]

/-- The induced morphism `CommMon.relativeSpecMap f` is locally of finite type if and only if the
ring homomorphism `(CommMon.sectionsAlgHom f U).toRingHom` is of finite type for every affine open
`U` of `X`. -/
theorem relativeSpecMap_finiteType_iff :
    LocallyOfFiniteType (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.FiniteType := by
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.FiniteType)
  rw [relativeSpecMap_iff_forall_isAffineOpen f @LocallyOfFiniteType]
  simp_rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom]

/-- The induced morphism `CommMon.relativeSpecMap f` is locally of finite presentation if and only
if the ring homomorphism `(CommMon.sectionsAlgHom f U).toRingHom` is finitely presented for every
affine open `U` of `X`. -/
theorem relativeSpecMap_finitePresentation_iff :
    LocallyOfFinitePresentation (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        (_root_.CategoryTheory.CommMon.sectionsAlgHom f U).toRingHom.FinitePresentation := by
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.FinitePresentation)
  rw [relativeSpecMap_iff_forall_isAffineOpen f @LocallyOfFinitePresentation]
  simp_rw [LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom]

/-- The induced morphism `CommMon.relativeSpecMap f` is an isomorphism of schemes if and only if
the section homomorphism `CommMon.sectionsAlgHom f U` is bijective for every affine open `U` of
`X`. -/
theorem relativeSpecMap_isIso_iff :
    IsIso (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        Function.Bijective (_root_.CategoryTheory.CommMon.sectionsAlgHom f U) := by
  change MorphismProperty.isomorphisms Scheme
    (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔ _
  rw [relativeSpecMap_iff_forall_isAffineOpen f (MorphismProperty.isomorphisms Scheme)]
  simp_rw [MorphismProperty.isomorphisms.iff, isIso_SpecMap_iff, CommRingCat.hom_ofHom]
  rfl

/-- The induced morphism `CommMon.relativeSpecMap f` is an isomorphism of schemes if and only if
`f : A ⟶ B` is an isomorphism in `CommMon X.Modules`. -/
@[grind =]
theorem relativeSpecMap_isIso_iff_isIso :
    IsIso (_root_.CategoryTheory.CommMon.relativeSpecMap f) ↔ IsIso f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let A' : TauCeti.AlgebraicGeometry.QuasicoherentAlgebra X := ⟨A, inferInstance⟩
    let B' : TauCeti.AlgebraicGeometry.QuasicoherentAlgebra X := ⟨B, inferInstance⟩
    let f' : A' ⟶ B' := ObjectProperty.homMk f
    let e : B.relativeSpec ≅ A.relativeSpec :=
      asIso (_root_.CategoryTheory.CommMon.relativeSpecMap f)
    let e_over : (TauCeti.AlgebraicGeometry.relativeSpec X).obj (op B') ≅
        (TauCeti.AlgebraicGeometry.relativeSpec X).obj (op A') :=
      MorphismProperty.Over.isoMk e
        (_root_.CategoryTheory.CommMon.relativeSpecMap_relativeSpecToBase f)
    have heq : (TauCeti.AlgebraicGeometry.relativeSpec X).map f'.op = e_over.hom :=
      MorphismProperty.Over.Hom.ext rfl
    have hf' : IsIso ((TauCeti.AlgebraicGeometry.relativeSpec X).map f'.op) := by
      rw [heq]
      infer_instance
    have hf_op : IsIso f'.op :=
      isIso_of_reflects_iso f'.op (TauCeti.AlgebraicGeometry.relativeSpec X)
    have hf_sub : IsIso f' := isIso_of_op f'
    exact inferInstanceAs (IsIso ((ObjectProperty.ι _).map f'))
  · refine ⟨⟨_root_.CategoryTheory.CommMon.relativeSpecMap (inv f), ?_, ?_⟩⟩
    · rw [← _root_.CategoryTheory.CommMon.relativeSpecMap_comp, IsIso.inv_hom_id,
        _root_.CategoryTheory.CommMon.relativeSpecMap_id]
    · rw [← _root_.CategoryTheory.CommMon.relativeSpecMap_comp, IsIso.hom_inv_id,
        _root_.CategoryTheory.CommMon.relativeSpecMap_id]

end MapProperties

end

end PaperLib.CategoryTheory.CommMon

namespace PaperLib.AlgebraicGeometry

open Polynomial

noncomputable section

/-! ### Separating witnesses over nontrivial affine bases -/

private lemma pushforwardStructureAlgebra_relativeSpecToBase_iff
    {R B : CommRingCat.{0}} (φ : R ⟶ B)
    (P : MorphismProperty Scheme.{0}) [P.RespectsIso] :
    P (Spec.map φ).pushforwardStructureAlgebra.relativeSpecToBase ↔ P (Spec.map φ) := by
  rw [← (Spec.map φ).relativeSpecFunctionsToScheme_comp, P.cancel_left_of_respectsIso]

/-- The quasi-coherent commutative `𝒪_X`-algebra on `X = Spec ℤ` associated to the polynomial
algebra `ℤ[X]` via pushforward along `Spec ℤ[X] ⟶ Spec ℤ`. -/
@[expose]
def intPolynomialRelativeSpecAlgebra : CommMon (Spec (.of ℤ)).Modules :=
  (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[X]))).pushforwardStructureAlgebra

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.intPolynomialRelativeSpecAlgebra`. -/
lemma intPolynomialRelativeSpecAlgebra_def :
    intPolynomialRelativeSpecAlgebra =
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[X]))).pushforwardStructureAlgebra :=
  rfl

/-- The underlying `𝒪_{Spec ℤ}`-module of `intPolynomialRelativeSpecAlgebra`. -/
@[simp, grind =]
lemma intPolynomialRelativeSpecAlgebra_X :
    intPolynomialRelativeSpecAlgebra.X =
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[X]))).pushforwardStructureAlgebra.X := by
  rfl

/-- The polynomial algebra over `Spec ℤ` is quasi-coherent. -/
instance isQuasicoherent_intPolynomialRelativeSpecAlgebra :
    intPolynomialRelativeSpecAlgebra.X.IsQuasicoherent :=
  inferInstanceAs
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[X]))).pushforwardStructureAlgebra.X.IsQuasicoherent

/-- Over `Spec ℤ`, the relative spectrum of `intPolynomialRelativeSpecAlgebra` (`ℤ[T]`) has a
structure projection that is smooth, flat, and surjective (hence faithfully flat), yet neither
finite (nor proper) nor formally unramified (nor unramified or étale). -/
theorem intPolynomialRelativeSpecAlgebra_spec :
    Smooth intPolynomialRelativeSpecAlgebra.relativeSpecToBase ∧
      Flat intPolynomialRelativeSpecAlgebra.relativeSpecToBase ∧
      Surjective intPolynomialRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ IsFinite intPolynomialRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ IsProper intPolynomialRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ FormallyUnramified intPolynomialRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ TauCeti.AlgebraicGeometry.Unramified
          intPolynomialRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ Etale intPolynomialRelativeSpecAlgebra.relativeSpecToBase := by
  let φ : CommRingCat.of ℤ ⟶ CommRingCat.of ℤ[X] := CommRingCat.ofHom (algebraMap ℤ ℤ[X])
  have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@FormallyUnramified : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hsm : Smooth intPolynomialRelativeSpecAlgebra.relativeSpecToBase := by
    refine (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @Smooth).mpr ?_
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap]
    have : Algebra.IsStandardSmooth ℤ ℤ[X] :=
      Algebra.IsStandardSmooth.of_algEquiv (MvPolynomial.uniqueAlgEquiv.{0, 0} ℤ PUnit)
    infer_instance
  have hfl : Flat intPolynomialRelativeSpecAlgebra.relativeSpecToBase := by
    refine (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @Flat).mpr ?_
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  have hsurj : Surjective intPolynomialRelativeSpecAlgebra.relativeSpecToBase := by
    refine (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @Surjective).mpr ?_
    rw [surjective_iff, funext (Spec.map_apply φ), CommRingCat.hom_ofHom]
    intro p
    refine ⟨PrimeSpectrum.comap (Polynomial.evalRingHom 0) p, ?_⟩
    apply PrimeSpectrum.ext
    ext x
    change Polynomial.evalRingHom 0 (algebraMap ℤ ℤ[X] x) ∈ p.asIdeal ↔ x ∈ p.asIdeal
    simp
  have hnfin : ¬ IsFinite intPolynomialRelativeSpecAlgebra.relativeSpecToBase := by
    intro hfin
    have hfin' : IsFinite (Spec.map φ) :=
      (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @IsFinite).mp hfin
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap] at hfin'
    exact Polynomial.not_finite hfin'
  have hnprop : ¬ IsProper intPolynomialRelativeSpecAlgebra.relativeSpecToBase := by
    rwa [PaperLib.CategoryTheory.CommMon.relativeSpec_isProper_iff_isFinite
      intPolynomialRelativeSpecAlgebra]
  have hnfu : ¬ FormallyUnramified intPolynomialRelativeSpecAlgebra.relativeSpecToBase := by
    intro hfu
    have hfu' : FormallyUnramified (Spec.map φ) :=
      (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @FormallyUnramified).mp hfu
    rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom,
      RingHom.formallyUnramified_algebraMap] at hfu'
    have hsub : Subsingleton Ω[ℤ[X]⁄ℤ] := hfu'.subsingleton_kaehlerDifferential
    exact zero_ne_one ((KaehlerDifferential.polynomialEquiv ℤ).symm.injective
      (hsub.elim ((KaehlerDifferential.polynomialEquiv ℤ).symm 0)
        ((KaehlerDifferential.polynomialEquiv ℤ).symm 1)))
  have hnunr : ¬ TauCeti.AlgebraicGeometry.Unramified
      intPolynomialRelativeSpecAlgebra.relativeSpecToBase :=
    fun h ↦ hnfu h.toFormallyUnramified
  have hnet : ¬ Etale intPolynomialRelativeSpecAlgebra.relativeSpecToBase :=
    fun _ ↦ hnfu inferInstance
  exact ⟨hsm, hfl, hsurj, hnfin, hnprop, hnfu, hnunr, hnet⟩

/-- The quasi-coherent commutative `𝒪_X`-algebra on `X = Spec ℤ` associated to the localization
`ℚ` of `ℤ` via pushforward along `Spec ℚ ⟶ Spec ℤ`. -/
@[expose]
def ratOverIntRelativeSpecAlgebra : CommMon (Spec (.of ℤ)).Modules :=
  (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))).pushforwardStructureAlgebra

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.ratOverIntRelativeSpecAlgebra`. -/
lemma ratOverIntRelativeSpecAlgebra_def :
    ratOverIntRelativeSpecAlgebra =
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))).pushforwardStructureAlgebra :=
  rfl

/-- The underlying `𝒪_{Spec ℤ}`-module of `ratOverIntRelativeSpecAlgebra`. -/
@[simp, grind =]
lemma ratOverIntRelativeSpecAlgebra_X :
    ratOverIntRelativeSpecAlgebra.X =
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))).pushforwardStructureAlgebra.X := by
  rfl

/-- The rational-numbers algebra over `Spec ℤ` is quasi-coherent. -/
instance isQuasicoherent_ratOverIntRelativeSpecAlgebra :
    ratOverIntRelativeSpecAlgebra.X.IsQuasicoherent :=
  inferInstanceAs
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))).pushforwardStructureAlgebra.X.IsQuasicoherent

private lemma not_finiteType_int_rat : ¬ Algebra.FiniteType ℤ ℚ := by
  intro hft
  obtain ⟨s, hs⟩ := hft.out
  let d : ℕ := ∏ q ∈ s, q.den
  have hd_pos : 0 < d := Finset.prod_pos fun q _ ↦ q.den_pos
  have hmem (x : ℚ) (hx : x ∈ Algebra.adjoin ℤ (s : Set ℚ)) :
      ∃ k : ℕ, ∃ z : ℤ, x * (d : ℚ) ^ k = z := by
    induction hx using Algebra.adjoin_induction with
    | mem q hq =>
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x : ℚ ↦ x.den) hq
      have hd_eq : (d : ℚ) = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
      refine ⟨1, q.num * m, ?_⟩
      rw [pow_one, hd_eq, ← mul_assoc, Rat.mul_den_eq_num]
      push_cast
      rfl
    | algebraMap r => exact ⟨0, r, by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨kx, zx, hx⟩ := hx
      obtain ⟨ky, zy, hy⟩ := hy
      refine ⟨kx + ky, zx * (d : ℤ) ^ ky + zy * (d : ℤ) ^ kx, ?_⟩
      push_cast
      rw [pow_add]
      linear_combination hx * (d : ℚ) ^ ky + hy * (d : ℚ) ^ kx
    | mul x y _ _ hx hy =>
      obtain ⟨kx, zx, hx⟩ := hx
      obtain ⟨ky, zy, hy⟩ := hy
      refine ⟨kx + ky, zx * zy, ?_⟩
      rw [pow_add, Int.cast_mul]
      linear_combination hx * (y * (d : ℚ) ^ ky) + (zx : ℚ) * hy
  let p : ℕ := Nat.minFac (d + 1)
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  obtain ⟨k, z, hkz⟩ := hmem (p : ℚ)⁻¹ (by rw [hs]; trivial)
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmul : ((d ^ k : ℕ) : ℚ) = (p : ℚ) * (z : ℚ) := by
    push_cast
    rw [← hkz, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]
  have hdvd : p ∣ d ^ k := Int.ofNat_dvd.mp ⟨z, by exact_mod_cast hmul⟩
  exact hp.ne_one (Nat.dvd_one.mp
    ((Nat.dvd_add_right (hp.dvd_of_dvd_pow hdvd)).mp (Nat.minFac_dvd (d + 1))))

/-- Over `Spec ℤ`, the relative spectrum of `ratOverIntRelativeSpecAlgebra` (`ℚ`) has a structure
projection that is flat and formally unramified, yet neither surjective nor locally of finite type
(and hence neither unramified, étale, nor smooth). -/
theorem ratOverIntRelativeSpecAlgebra_spec :
    Flat ratOverIntRelativeSpecAlgebra.relativeSpecToBase ∧
      FormallyUnramified ratOverIntRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ Surjective ratOverIntRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ LocallyOfFiniteType ratOverIntRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ TauCeti.AlgebraicGeometry.Unramified ratOverIntRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ Etale ratOverIntRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ Smooth ratOverIntRelativeSpecAlgebra.relativeSpecToBase := by
  let φ : CommRingCat.of ℤ ⟶ CommRingCat.of ℚ := CommRingCat.ofHom (algebraMap ℤ ℚ)
  have : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@FormallyUnramified : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@LocallyOfFiniteType : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hfl : Flat ratOverIntRelativeSpecAlgebra.relativeSpecToBase := by
    refine (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @Flat).mpr ?_
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hfu : FormallyUnramified ratOverIntRelativeSpecAlgebra.relativeSpecToBase := by
    refine (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @FormallyUnramified).mpr ?_
    rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom,
      RingHom.formallyUnramified_algebraMap]
    exact Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors ℤ)
  have hnsurj : ¬ Surjective ratOverIntRelativeSpecAlgebra.relativeSpecToBase := by
    intro hsurj
    have h : Surjective (Spec.map φ) :=
      (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @Surjective).mp hsurj
    rw [surjective_iff, funext (Spec.map_apply φ), CommRingCat.hom_ofHom] at h
    have hp : Ideal.IsPrime (Ideal.span {(2 : ℤ)}) :=
      (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
    obtain ⟨q : PrimeSpectrum ℚ, hq⟩ := h ⟨Ideal.span {(2 : ℤ)}, hp⟩
    have hqp : q.asIdeal.IsPrime := q.isPrime
    have hq0 : q.asIdeal = ⊥ := Ideal.eq_bot_of_prime q.asIdeal
    have hmem : (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ ℚ) q.asIdeal := by
      change (2 : ℤ) ∈ (PrimeSpectrum.comap (algebraMap ℤ ℚ) q).asIdeal
      rw [hq]
      exact Ideal.mem_span_singleton_self 2
    rw [hq0, Ideal.mem_comap, Ideal.mem_bot] at hmem
    norm_num at hmem
  have hnft : ¬ LocallyOfFiniteType ratOverIntRelativeSpecAlgebra.relativeSpecToBase := by
    intro hft
    have hft' : LocallyOfFiniteType (Spec.map φ) :=
      (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @LocallyOfFiniteType).mp hft
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      RingHom.finiteType_algebraMap] at hft'
    exact not_finiteType_int_rat hft'
  have hnunr : ¬ TauCeti.AlgebraicGeometry.Unramified
      ratOverIntRelativeSpecAlgebra.relativeSpecToBase :=
    fun h ↦ hnft h.toLocallyOfFiniteType
  have hnet : ¬ Etale ratOverIntRelativeSpecAlgebra.relativeSpecToBase :=
    fun _ ↦ hnft inferInstance
  have hnsm : ¬ Smooth ratOverIntRelativeSpecAlgebra.relativeSpecToBase :=
    fun _ ↦ hnft inferInstance
  exact ⟨hfl, hfu, hnsurj, hnft, hnunr, hnet, hnsm⟩

/-- The quasi-coherent commutative `𝒪_X`-algebra on `X = Spec ℚ` associated to the dual-number
quotient `ℚ[X] ⧸ Ideal.span {X ^ 2}` via pushforward along its affine spectrum projection. -/
@[expose]
def ratDualNumberRelativeSpecAlgebra : CommMon (Spec (.of ℚ)).Modules :=
  (Spec.map (CommRingCat.ofHom
    (algebraMap ℚ (ℚ[X] ⧸ Ideal.span ({X ^ 2} : Set ℚ[X]))))).pushforwardStructureAlgebra

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.ratDualNumberRelativeSpecAlgebra`. -/
lemma ratDualNumberRelativeSpecAlgebra_def :
    ratDualNumberRelativeSpecAlgebra =
      (Spec.map (CommRingCat.ofHom
        (algebraMap ℚ (ℚ[X] ⧸ Ideal.span ({X ^ 2} : Set ℚ[X]))))).pushforwardStructureAlgebra :=
  rfl

/-- The underlying `𝒪_{Spec ℚ}`-module of `ratDualNumberRelativeSpecAlgebra`. -/
@[simp, grind =]
lemma ratDualNumberRelativeSpecAlgebra_X :
    ratDualNumberRelativeSpecAlgebra.X =
      (Spec.map (CommRingCat.ofHom
        (algebraMap ℚ
          (ℚ[X] ⧸ Ideal.span ({X ^ 2} : Set ℚ[X]))))).pushforwardStructureAlgebra.X := by
  rfl

/-- The dual-number algebra over `Spec ℚ` is quasi-coherent. -/
instance isQuasicoherent_ratDualNumberRelativeSpecAlgebra :
    ratDualNumberRelativeSpecAlgebra.X.IsQuasicoherent :=
  inferInstanceAs (Spec.map (CommRingCat.ofHom
    (algebraMap ℚ (ℚ[X] ⧸
      Ideal.span ({X ^ 2} : Set ℚ[X]))))).pushforwardStructureAlgebra.X.IsQuasicoherent

private lemma not_isReduced_ratDualNumber :
    ¬ _root_.IsReduced (ℚ[X] ⧸ Ideal.span ({X ^ 2} : Set ℚ[X])) := by
  intro hred
  let t : ℚ[X] ⧸ Ideal.span ({X ^ 2} : Set ℚ[X]) :=
    Ideal.Quotient.mk (Ideal.span ({X ^ 2} : Set ℚ[X])) X
  have ht2 : t ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have ht0 : t = 0 := hred.eq_zero t ⟨2, ht2⟩
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ht0
  have hdeg := Polynomial.natDegree_le_of_dvd ht0 X_ne_zero
  simp at hdeg

/-- Over the nonempty base `Spec ℚ`, the relative spectrum of `ratDualNumberRelativeSpecAlgebra`
(`ℚ[T]/(T^2)`) has a structure projection that is finite (hence proper), flat, and surjective
(hence faithfully flat), yet neither formally unramified (hence neither unramified, étale, nor a
closed immersion) nor smooth (since `ℚ[T]/(T^2)` is non-reduced over the field `ℚ`). -/
theorem ratDualNumberRelativeSpecAlgebra_spec :
    IsFinite ratDualNumberRelativeSpecAlgebra.relativeSpecToBase ∧
      IsProper ratDualNumberRelativeSpecAlgebra.relativeSpecToBase ∧
      Flat ratDualNumberRelativeSpecAlgebra.relativeSpecToBase ∧
      Surjective ratDualNumberRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ FormallyUnramified ratDualNumberRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ TauCeti.AlgebraicGeometry.Unramified
          ratDualNumberRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ Etale ratDualNumberRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ Smooth ratDualNumberRelativeSpecAlgebra.relativeSpecToBase ∧
      ¬ IsClosedImmersion ratDualNumberRelativeSpecAlgebra.relativeSpecToBase := by
  let D := ℚ[X] ⧸ Ideal.span ({X ^ 2} : Set ℚ[X])
  let φ : CommRingCat.of ℚ ⟶ CommRingCat.of D := CommRingCat.ofHom (algebraMap ℚ D)
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@FormallyUnramified : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hfin : IsFinite ratDualNumberRelativeSpecAlgebra.relativeSpecToBase := by
    refine (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @IsFinite).mpr ?_
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    exact (monic_X_pow 2).finite_quotient
  have hprop : IsProper ratDualNumberRelativeSpecAlgebra.relativeSpecToBase :=
    (PaperLib.CategoryTheory.CommMon.relativeSpec_isProper_iff_isFinite
      ratDualNumberRelativeSpecAlgebra).mpr hfin
  have hfl : Flat ratDualNumberRelativeSpecAlgebra.relativeSpecToBase := by
    refine (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @Flat).mpr ?_
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  have hsurj : Surjective ratDualNumberRelativeSpecAlgebra.relativeSpecToBase := by
    refine (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @Surjective).mpr ?_
    rw [surjective_iff, funext (Spec.map_apply φ), CommRingCat.hom_ofHom]
    have : Nontrivial D := by
      refine Ideal.Quotient.nontrivial_iff.mpr fun h ↦ ?_
      have h1 : (1 : ℚ[X]) ∈ Ideal.span ({X ^ 2} : Set ℚ[X]) := h ▸ Submodule.mem_top
      rw [Ideal.mem_span_singleton] at h1
      have hdeg := Polynomial.natDegree_le_of_dvd h1 one_ne_zero
      simp at hdeg
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat
  have hnfu : ¬ FormallyUnramified ratDualNumberRelativeSpecAlgebra.relativeSpecToBase := by
    intro hfu
    have h : FormallyUnramified (Spec.map φ) :=
      (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @FormallyUnramified).mp hfu
    rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom,
      RingHom.formallyUnramified_algebraMap] at h
    exact not_isReduced_ratDualNumber (Algebra.FormallyUnramified.isReduced_of_field ℚ D)
  have hnunr : ¬ TauCeti.AlgebraicGeometry.Unramified
      ratDualNumberRelativeSpecAlgebra.relativeSpecToBase :=
    fun h ↦ hnfu h.toFormallyUnramified
  have hnet : ¬ Etale ratDualNumberRelativeSpecAlgebra.relativeSpecToBase :=
    fun _ ↦ hnfu inferInstance
  have hnsm : ¬ Smooth ratDualNumberRelativeSpecAlgebra.relativeSpecToBase := by
    intro hsm
    have hsm' : Smooth (Spec.map φ) :=
      (pushforwardStructureAlgebra_relativeSpecToBase_iff φ @Smooth).mp hsm
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap] at hsm'
    exact not_isReduced_ratDualNumber (@TauCeti.isReduced_of_smooth ℚ D _ _ _ _ hsm')
  have hncl : ¬ IsClosedImmersion ratDualNumberRelativeSpecAlgebra.relativeSpecToBase :=
    fun _ ↦ hnfu inferInstance
  exact ⟨hfin, hprop, hfl, hsurj, hnfu, hnunr, hnet, hnsm, hncl⟩

/-- The algebra morphism `intPolynomialRelativeSpecAlgebra ⟶ (𝟙 (Spec ℤ))_* 𝒪_{Spec ℤ}` induced
by the zero section `Spec (eval_0) : Spec ℤ ⟶ Spec (ℤ[X])`. -/
@[expose]
def intPolynomialEvalZeroHom :
    intPolynomialRelativeSpecAlgebra ⟶
      Scheme.Hom.pushforwardStructureAlgebra (𝟙 (Spec (.of ℤ))) :=
  Scheme.Hom.pushforwardStructureAlgebraMap
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ))))
    (by
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext n
      exact Polynomial.eval_C)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.intPolynomialEvalZeroHom`. -/
lemma intPolynomialEvalZeroHom_def :
    intPolynomialEvalZeroHom =
      Scheme.Hom.pushforwardStructureAlgebraMap
        (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ))))
        (by
          rw [← Spec.map_comp, ← Spec.map_id]
          congr 1
          ext n
          exact Polynomial.eval_C) :=
  rfl

/-- Over the nontrivial base scheme `Spec ℤ`, `intPolynomialEvalZeroHom` witnesses that a morphism
of quasi-coherent commutative `𝒪_X`-algebras can induce a closed immersion on relative spectra
(equivalently, be an `𝒪_X`-module epimorphism) without being an isomorphism. -/
theorem intPolynomialEvalZeroHom_spec :
    Nontrivial (Spec (.of ℤ)) ∧
      IsClosedImmersion (CommMon.relativeSpecMap intPolynomialEvalZeroHom) ∧
      Epi intPolynomialEvalZeroHom.hom.hom ∧
      ¬ IsIso (CommMon.relativeSpecMap intPolynomialEvalZeroHom) ∧
      ¬ IsIso intPolynomialEvalZeroHom := by
  let p : Spec (.of ℤ[X]) ⟶ Spec (.of ℤ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[X]))
  have : IsAffineHom p := by dsimp only [p]; infer_instance
  let s : Spec (.of ℤ) ⟶ Spec (.of ℤ[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)))
  have hs : s ≫ p = 𝟙 (Spec (.of ℤ)) := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext n
    exact Polynomial.eval_C
  let e₀ := Scheme.Hom.relativeSpecFunctionsIso (𝟙 (Spec (.of ℤ)))
  let e₁ := p.relativeSpecFunctionsIso
  have hnat : CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap s hs) ≫ e₁.hom =
      e₀.hom ≫ s := by
    simpa only [e₀, e₁, Scheme.Hom.relativeSpecFunctionsIso_hom] using
      Scheme.Hom.relativeSpecFunctionsToScheme_naturality s hs
  have hmap_eq : CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap s hs) =
      e₀.hom ≫ s ≫ e₁.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hnat
  have hs_eq : s = e₀.inv ≫
      CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap s hs) ≫ e₁.hom := by
    rw [hnat, Iso.inv_hom_id_assoc]
  have : IsClosedImmersion s := by
    have : IsClosedImmersion (s ≫ p) := hs.symm ▸ inferInstance
    exact IsClosedImmersion.of_comp s p
  have hcl : IsClosedImmersion (CommMon.relativeSpecMap intPolynomialEvalZeroHom) := by
    change IsClosedImmersion
      (CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap s hs))
    rw [hmap_eq]
    infer_instance
  have hepi : Epi intPolynomialEvalZeroHom.hom.hom :=
    (PaperLib.CategoryTheory.CommMon.relativeSpecMap_isClosedImmersion_iff_epi
      intPolynomialEvalZeroHom).mp hcl
  have hniso_map : ¬ IsIso (CommMon.relativeSpecMap intPolynomialEvalZeroHom) := by
    intro h
    have : IsIso (CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap s hs)) := h
    have hs_iso : IsIso s := by
      rw [hs_eq]
      infer_instance
    have hbij : Function.Bijective (Polynomial.evalRingHom (0 : ℤ)) := by
      simpa [s, CommRingCat.hom_ofHom] using isIso_SpecMap_iff.mp hs_iso
    have hx0 : (Polynomial.X : ℤ[X]) = 0 := hbij.1 (by simp)
    exact Polynomial.X_ne_zero hx0
  have hniso : ¬ IsIso intPolynomialEvalZeroHom :=
    fun h ↦ hniso_map
      ((PaperLib.CategoryTheory.CommMon.relativeSpecMap_isIso_iff_isIso
        intPolynomialEvalZeroHom).mpr h)
  exact ⟨nontrivial_spec_int, hcl, hepi, hniso_map, hniso⟩

end

end PaperLib.AlgebraicGeometry
