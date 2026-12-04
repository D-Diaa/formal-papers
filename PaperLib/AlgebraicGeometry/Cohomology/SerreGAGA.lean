module

public import PaperLib.AlgebraicGeometry.AnalyticSpace.AnalyticSpaces
public import PaperLib.AlgebraicGeometry.Analytification.HolomorphicSpace
public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.Meta.Megatheorem
public import TauCeti.Geometry.Manifold.Instances.Projectivization

import PaperLib.AlgebraicGeometry.Analytification.HolomorphicRigidity
import PaperLib.AlgebraicGeometry.Analytification.Projective
import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
import PaperLib.AlgebraicGeometry.Variety.AffineProper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-!
# Serre's GAGA Theorem for Projective Schemes over the Complex Numbers

This module develops coherent sheaves of `𝒪_Z`-modules on arbitrary locally ringed spaces,
defines the canonical complex analytification predicate
`PaperLib.AlgebraicGeometry.IsComplexAnalytification` and coherent-sheaf analytification functor
`PaperLib.AlgebraicGeometry.analytifyCoherentSheaf`, proves canonical uniqueness up to unique
isomorphism for universal complex analytifications, proves base cases under standard Lean axioms
and a sharp non-properness counterexample on the affine line `𝔸¹_ℂ`, states Serre's GAGA theorem
(Serre 1956, *Ann. Inst. Fourier* 6, 1–42; SGA 1, Exp. XII) as a canonical `megatheorem` pillar
`PaperLib.AlgebraicGeometry.serre_gaga`—including `IsComplexAnalytic` and the full SGA 1 Exp. XII
universal property over all complex analytic spaces—and derives its standard
`@[megatheorem_corollary]` consequences for global sections, cohomology vanishing, full
faithfulness, essential surjectivity (algebraization of analytic coherent sheaves), compact
Hausdorff topology, and complex analytic space structure.

Sections 1–3 use only standard Lean axioms and appear strictly before the `megatheorem`
declaration.

## Main declarations

* `PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent`,
  `PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent`,
  `PaperLib.AlgebraicGeometry.LocallyRingedSpace.CoherentSheaf`,
  `PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent`: coherent sheaves of modules and
  Oka-coherence on arbitrary locally ringed spaces, with isomorphism invariance, zero-object
  coherence, and exact equivalence with `Scheme.Modules.IsCoherent` on schemes
  (`PaperLib.AlgebraicGeometry.Scheme.Modules.isCoherent_iff_lrs`,
  `PaperLib.AlgebraicGeometry.Scheme.isOkaCoherent_iff_lrs`).
* `PaperLib.AlgebraicGeometry.IsComplexAnalytification`,
  `PaperLib.AlgebraicGeometry.analytifyCoherentSheaf`,
  `PaperLib.AlgebraicGeometry.existsUnique_iso_of_isComplexAnalytic_universal`: complex
  analytification predicate, induced coherent-sheaf analytification functor, and canonical
  uniqueness up to unique isomorphism for complex analytic spaces satisfying the universal
  analytification property.
* `PaperLib.AlgebraicGeometry.isComplexAnalytification_spec_complex`,
  `PaperLib.AlgebraicGeometry.bijective_cohomologyComparison_spec_complex`,
  `PaperLib.AlgebraicGeometry.isEquivalence_analytifyCoherentSheaf_spec_complex`,
  `PaperLib.AlgebraicGeometry.isComplexAnalytic_and_universal_spec_complex`: proved in Lean with
  standard axioms, full GAGA and complex-analytic universal property for the point `Spec ℂ`.
* `PaperLib.AlgebraicGeometry.projectiveSpaceCohomologyZeroLinearEquiv`,
  `PaperLib.AlgebraicGeometry.projectiveSpaceHolomorphicGlobalSectionsRingEquiv`,
  `PaperLib.AlgebraicGeometry.projectiveSpaceGagaCohomologyZeroAddEquiv`: proved in Lean with
  standard axioms, degree-`0` structure-sheaf GAGA comparison on complex projective space `ℙⁿ_ℂ`.
* `PaperLib.AlgebraicGeometry.affineLine_gaga_sharpness_counterexample`,
  `PaperLib.AlgebraicGeometry.not_isComplexAnalytification_affineLine_zariski`: sharpness
  counterexamples under standard Lean axioms showing that the projective/proper hypothesis and
  analytic topology are indispensable.
* `PaperLib.AlgebraicGeometry.serre_gaga`: canonical `megatheorem` pillar for Serre's GAGA theorem
  on projective schemes over `ℂ` (cohomology comparison, coherent-sheaf equivalence, complex
  analytic space structure, and full `ComplexAnalyticSpace` universal property).
* `PaperLib.AlgebraicGeometry.serre_gaga_cohomology_bijective_and_vanishing_iff`,
  `PaperLib.AlgebraicGeometry.serre_gaga_globalSections_bijective`,
  `PaperLib.AlgebraicGeometry.serre_gaga_fullyFaithful_and_essSurj`,
  `PaperLib.AlgebraicGeometry.serre_gaga_hom_bijective_and_isIso_iff`,
  `PaperLib.AlgebraicGeometry.serre_gaga_exists_algebraization`,
  `PaperLib.AlgebraicGeometry.serre_gaga_compact_t2`,
  `PaperLib.AlgebraicGeometry.serre_gaga_isComplexAnalytic_and_universal`: standard
  `@[megatheorem_corollary]` consequences.

## References

* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier **6** (1956),
  1–42. DOI: `10.5802/aif.59`.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Math.
  **224**, Springer, 1971, Exposé XII. DOI: `10.1007/bfb0058656`.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977.
  DOI: `10.1007/978-1-4757-3849-0`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace ZeroObject
open AlgebraicGeometry
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry

universe u

/-! ### 1. Coherent Sheaves on Locally Ringed Spaces and Complex Analytification -/

section LocallyRingedSpaceCoherent

namespace LocallyRingedSpace

namespace Modules

/-- A sheaf of `𝒪_Z`-modules `M` on a locally ringed space `Z` is *coherent* (Serre 1955, FAC §12;
Stacks Project, Tag 01BV) if `M` is of finite type and for every open subset `U ⊆ Z`, every finite
index type `I : Type u`, and every `𝒪_Z|_U`-module morphism `φ : 𝒪_Z|_U^⊕I ⟶ M.over U`, the kernel
`Limits.kernel φ` is of finite type on the slice site over `U`. -/
class IsCoherent {Z : LocallyRingedSpace.{u}}
    (M : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf) : Prop extends M.IsFiniteType where
  /-- Every morphism from a finite free `𝒪_Z|_U`-module into `M.over U` has finite-type kernel. -/
  isFiniteType_kernel :
    ∀ (U : Opens Z.toSheafedSpace) (I : Type u) [Finite I]
      (φ : SheafOfModules.free (R := Z.toSheafedSpace.ringCatSheaf.over U) I ⟶ M.over U),
      (Limits.kernel φ).IsFiniteType

/-- Explicit characterization of `PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent`.
-/
theorem isCoherent_iff {Z : LocallyRingedSpace.{u}}
    (M : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf) :
    IsCoherent M ↔
      M.IsFiniteType ∧
        ∀ (U : Opens Z.toSheafedSpace) (I : Type u) [Finite I]
          (φ : SheafOfModules.free (R := Z.toSheafedSpace.ringCatSheaf.over U) I ⟶ M.over U),
          (Limits.kernel φ).IsFiniteType :=
  ⟨fun h ↦ ⟨h.toIsFiniteType, fun U I _ φ ↦ h.isFiniteType_kernel U I φ⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsFiniteType := h₁, isFiniteType_kernel := fun U I _ φ ↦ h₂ U I φ }⟩

/-- Coherence as an `ObjectProperty` on `SheafOfModules Z.toSheafedSpace.ringCatSheaf`. -/
@[expose]
def isCoherent (Z : LocallyRingedSpace.{u}) :
    ObjectProperty (SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf) :=
  fun M ↦ IsCoherent M

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.isCoherent`. -/
theorem isCoherent_def (Z : LocallyRingedSpace.{u}) :
    isCoherent Z = fun M : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf ↦ IsCoherent M :=
  rfl

/-- Membership in the object property `LocallyRingedSpace.Modules.isCoherent Z` is equivalent to
the typeclass `LocallyRingedSpace.Modules.IsCoherent`. -/
@[simp, grind =]
theorem isCoherent_apply {Z : LocallyRingedSpace.{u}}
    (M : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf) :
    isCoherent Z M ↔ IsCoherent M :=
  Iff.rfl

/-- Coherence of `𝒪_Z`-modules on a locally ringed space is preserved along isomorphisms. -/
theorem IsCoherent.of_iso {Z : LocallyRingedSpace.{u}}
    {M N : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf} (e : M ≅ N)
    [hM : IsCoherent M] : IsCoherent N where
  toIsFiniteType := SheafOfModules.IsFiniteType.of_iso (R := Z.toSheafedSpace.ringCatSheaf) e
  isFiniteType_kernel U I _ φ := by
    let R_U := Z.toSheafedSpace.ringCatSheaf.over U
    let eU : M.over U ≅ N.over U := (SheafOfModules.pushforward (𝟙 R_U)).mapIso e
    have : (Limits.kernel (φ ≫ eU.inv)).IsFiniteType := hM.isFiniteType_kernel U I (φ ≫ eU.inv)
    exact SheafOfModules.IsFiniteType.of_iso (R := R_U)
      (M := Limits.kernel (φ ≫ eU.inv)) (N := Limits.kernel φ) (kernelCompMono φ eU.inv)

/-- Isomorphic `𝒪_Z`-modules on a locally ringed space are simultaneously coherent. -/
theorem isCoherent_iff_of_iso {Z : LocallyRingedSpace.{u}}
    {M N : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf} (e : M ≅ N) :
    IsCoherent M ↔ IsCoherent N :=
  ⟨fun _ ↦ IsCoherent.of_iso e, fun _ ↦ IsCoherent.of_iso e.symm⟩

/-- `LocallyRingedSpace.Modules.isCoherent Z` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsCoherent (Z : LocallyRingedSpace.{u}) :
    (isCoherent Z).IsClosedUnderIsomorphisms where
  of_iso e hM := @IsCoherent.of_iso Z _ _ e hM

private lemma isFiniteType_of_isZero {Z : LocallyRingedSpace.{u}}
    {M : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf} (hM : IsZero M) : M.IsFiniteType := by
  let F := SheafOfModules.free (R := Z.toSheafedSpace.ringCatSheaf) PEmpty.{u + 1}
  have hInit : Limits.IsInitial F :=
    Limits.IsInitial.ofUniqueHom (fun N ↦ (SheafOfModules.freeHomEquiv N).symm PEmpty.elim)
      fun N f ↦ (SheafOfModules.freeHomEquiv N).injective (funext fun i ↦ i.elim)
  let e : F ≅ M := hInit.uniqueUpToIso hM.isInitial
  have : F.IsFinitePresentation :=
    inferInstanceAs
      (SheafOfModules.free (R := Z.toSheafedSpace.ringCatSheaf) PEmpty.{u + 1}).IsFinitePresentation
  have : F.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
  exact SheafOfModules.IsFiniteType.of_iso (R := Z.toSheafedSpace.ringCatSheaf) e

private lemma isFiniteType_free_over {Z : LocallyRingedSpace.{u}}
    (U : Opens Z.toSheafedSpace) (I : Type u) [Finite I] :
    (SheafOfModules.free (R := Z.toSheafedSpace.ringCatSheaf.over U) I).IsFiniteType := by
  let F := SheafOfModules.free (R := Z.toSheafedSpace.ringCatSheaf.over U) I
  have : F.IsFinitePresentation :=
    inferInstanceAs
      (SheafOfModules.free (R := Z.toSheafedSpace.ringCatSheaf.over U) I).IsFinitePresentation
  exact SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F

/-- Every zero `𝒪_Z`-module on a locally ringed space `Z` is coherent. -/
theorem IsCoherent.of_isZero {Z : LocallyRingedSpace.{u}}
    {M : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf} (hM : IsZero M) : IsCoherent M where
  toIsFiniteType := isFiniteType_of_isZero hM
  isFiniteType_kernel U I _ φ := by
    let R_U := Z.toSheafedSpace.ringCatSheaf.over U
    have hZeroU : IsZero (M.over U) := (SheafOfModules.pushforward (𝟙 R_U)).map_isZero hM
    have hφ : φ = 0 := hZeroU.eq_of_tgt φ 0
    have : (SheafOfModules.free (R := R_U) I).IsFiniteType := isFiniteType_free_over U I
    let eK : Limits.kernel φ ≅ SheafOfModules.free (R := R_U) I :=
      eqToIso (by rw [hφ]) ≪≫ kernelZeroIsoSource
    exact SheafOfModules.IsFiniteType.of_iso (R := R_U) eK.symm

/-- The zero `𝒪_Z`-module is coherent on every locally ringed space `Z`. -/
instance instIsCoherentZero (Z : LocallyRingedSpace.{u}) :
    IsCoherent (Z := Z) (0 : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf) :=
  IsCoherent.of_isZero (isZero_zero _)

/-- `LocallyRingedSpace.Modules.isCoherent Z` contains a zero object. -/
instance instContainsZeroIsCoherent (Z : LocallyRingedSpace.{u}) :
    (isCoherent Z).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, instIsCoherentZero Z⟩

end Modules

/-- The full subcategory `Coh(Z)` of coherent `𝒪_Z`-modules on a locally ringed space `Z`. -/
abbrev CoherentSheaf (Z : LocallyRingedSpace.{u}) : Type _ :=
  (Modules.isCoherent Z).FullSubcategory

/-- Every object of `LocallyRingedSpace.CoherentSheaf Z` has a coherent underlying `𝒪_Z`-module. -/
instance CoherentSheaf.instIsCoherentObj {Z : LocallyRingedSpace.{u}} (F : CoherentSheaf Z) :
    Modules.IsCoherent F.obj :=
  F.property

/-- A locally ringed space `Z` is *Oka-coherent* if its structure sheaf
`SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf` is a coherent `𝒪_Z`-module. -/
class IsOkaCoherent (Z : LocallyRingedSpace.{u}) : Prop where
  /-- The structure sheaf `𝒪_Z` is coherent. -/
  isCoherent_unit : Modules.IsCoherent (Z := Z) (SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf)

/-- Definitional characterization of `LocallyRingedSpace.IsOkaCoherent`. -/
theorem isOkaCoherent_def (Z : LocallyRingedSpace.{u}) :
    IsOkaCoherent Z ↔
      Modules.IsCoherent (Z := Z) (SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf) :=
  ⟨fun h ↦ h.isCoherent_unit, fun h ↦ ⟨h⟩⟩

/-- A locally ringed space `Z` is Oka-coherent if and only if its structure sheaf
`SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf` is coherent. -/
@[grind =]
theorem isOkaCoherent_iff (Z : LocallyRingedSpace.{u}) :
    IsOkaCoherent Z ↔
      Modules.IsCoherent (Z := Z) (SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf) :=
  isOkaCoherent_def Z

/-- On an Oka-coherent locally ringed space `Z`, the structure sheaf `𝒪_Z` is coherent. -/
instance instIsCoherentUnitOfIsOkaCoherent (Z : LocallyRingedSpace.{u}) [hZ : IsOkaCoherent Z] :
    Modules.IsCoherent (Z := Z) (SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf) :=
  hZ.isCoherent_unit

end LocallyRingedSpace

private lemma isFiniteType_overEquiv_functor {X : Scheme.{u}} (U : X.Opens)
    (M : SheafOfModules.{u} (X.ringCatSheaf.over U)) [hM : M.IsFiniteType] :
    ((_root_.AlgebraicGeometry.Scheme.Modules.overEquiv U).functor.obj M).IsFiniteType := by
  let G := U.overEquivalence.inverse
  have hcont (V : Opens {x : X // x ∈ U}) : (Over.post (X := V) G).IsContinuous
      ((Opens.grothendieckTopology {x : X // x ∈ U}).over V)
      (((Opens.grothendieckTopology X).over U).over (G.obj V)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous G _ _).overPost V)
  let ψ := (U.overPullbackSheafEquivOver.app X.ringCatSheaf).inv
  have hψ : IsIso ψ := by dsimp [ψ]; infer_instance
  exact SheafOfModules.isFiniteType_pushforward_of_isLeftAdjoint (G := G) (φ := ψ)
    (U.sheafOfModulesEquivOverUnit X.ringCatSheaf) (hφ := hψ) (hG := hcont) (M := M) (hM := hM)

/-- **Exact agreement of scheme and locally-ringed-space coherence**: for every scheme `X` and
every `𝒪_X`-module `M : X.Modules`, `M` is coherent in the scheme sense
(`Scheme.Modules.IsCoherent`) if and only if `M` is coherent in the locally-ringed-space sense
(`LocallyRingedSpace.Modules.IsCoherent`). -/
theorem Scheme.Modules.isCoherent_iff_lrs {X : Scheme.{u}} (M : X.Modules) :
    M.IsCoherent ↔ LocallyRingedSpace.Modules.IsCoherent (Z := X.toLocallyRingedSpace) M := by
  constructor
  · intro hM
    refine { toIsFiniteType := hM.toIsFiniteType, isFiniteType_kernel := fun U₀ I _ φ ↦ ?_ }
    let U : X.Opens := U₀
    let E := _root_.AlgebraicGeometry.Scheme.Modules.overEquiv U
    let eFree : E.functor.obj (SheafOfModules.free (R := X.ringCatSheaf.over U) I) ≅
        SheafOfModules.free (R := U.toScheme.ringCatSheaf) I :=
      _root_.AlgebraicGeometry.Scheme.Modules.overEquivFunctorObjFreeIso U I
    let eTarget : E.functor.obj (M.over U) ≅ M.restrict U.ι :=
      (_root_.AlgebraicGeometry.Scheme.Modules.overFunctorEquiv U).app M
    let ψ : (SheafOfModules.free (R := U.toScheme.ringCatSheaf) I : U.toScheme.Modules) ⟶
        M.restrict U.ι :=
      eFree.inv ≫ E.functor.map φ ≫ eTarget.hom
    have : (Limits.kernel (C := U.toScheme.Modules) ψ).IsFiniteType :=
      hM.isFiniteType_kernel U.ι I ψ
    let eK : E.functor.obj (Limits.kernel φ) ≅ Limits.kernel (C := U.toScheme.Modules) ψ :=
      PreservesKernel.iso E.functor φ ≪≫
        kernel.mapIso (E.functor.map φ) ψ eFree eTarget (Iso.hom_inv_id_assoc _ _).symm
    have : (E.functor.obj (Limits.kernel φ)).IsFiniteType :=
      SheafOfModules.IsFiniteType.of_iso (R := U.toScheme.ringCatSheaf) eK.symm
    have : ((E.functor ⋙ E.inverse).obj (Limits.kernel φ)).IsFiniteType :=
      TauCeti.AlgebraicGeometry.isFiniteType_overEquiv_inverse U (E.functor.obj (Limits.kernel φ))
    exact SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf.over U)
      (E.unitIso.app (Limits.kernel φ)).symm
  · intro hM
    refine { toIsFiniteType := hM.toIsFiniteType, isFiniteType_kernel := fun {U} j _ I _ φ ↦ ?_ }
    let V : X.Opens := j.opensRange
    let f : V.toScheme ⟶ U := j.isoOpensRange.inv
    let R : U.Modules ⥤ V.toScheme.Modules :=
      _root_.AlgebraicGeometry.Scheme.Modules.restrictFunctor f
    let FI : U.Modules := SheafOfModules.free (R := U.ringCatSheaf) I
    let FVI : V.toScheme.Modules := SheafOfModules.free (R := V.toScheme.ringCatSheaf) I
    let φU : FI ⟶ M.restrict j := φ
    let eFreeR : R.obj FI ≅ FVI := _root_.AlgebraicGeometry.Scheme.Modules.restrictFreeIso f I
    let eTargetR : R.obj (M.restrict j) ≅ M.restrict V.ι :=
      ((_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorComp f j).app M).symm ≪≫
        (_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorCongr
          j.isoOpensRange_inv_comp).app M
    let φV : FVI ⟶ M.restrict V.ι := eFreeR.inv ≫ R.map φU ≫ eTargetR.hom
    let E := _root_.AlgebraicGeometry.Scheme.Modules.overEquiv V
    let eFreeE : E.functor.obj (SheafOfModules.free (R := X.ringCatSheaf.over V) I) ≅ FVI :=
      _root_.AlgebraicGeometry.Scheme.Modules.overEquivFunctorObjFreeIso V I
    let eTargetE : E.functor.obj (M.over V) ≅ M.restrict V.ι :=
      (_root_.AlgebraicGeometry.Scheme.Modules.overFunctorEquiv V).app M
    let ψ : SheafOfModules.free (R := X.ringCatSheaf.over V) I ⟶ M.over V :=
      E.fullyFaithfulFunctor.preimage (eFreeE.hom ≫ φV ≫ eTargetE.inv)
    have hMapψ : E.functor.map ψ = eFreeE.hom ≫ φV ≫ eTargetE.inv :=
      E.fullyFaithfulFunctor.map_preimage _
    have : (Limits.kernel ψ).IsFiniteType := hM.isFiniteType_kernel V I ψ
    have : (E.functor.obj (Limits.kernel ψ)).IsFiniteType :=
      isFiniteType_overEquiv_functor V (Limits.kernel ψ)
    let eKV : E.functor.obj (Limits.kernel ψ) ≅ Limits.kernel (C := V.toScheme.Modules) φV :=
      PreservesKernel.iso E.functor ψ ≪≫
        kernel.mapIso (E.functor.map ψ) φV eFreeE eTargetE (by simp [hMapψ])
    let eKR : R.obj (Limits.kernel (C := U.Modules) φU) ≅
        Limits.kernel (C := V.toScheme.Modules) φV :=
      PreservesKernel.iso R φU ≪≫
        kernel.mapIso (R.map φU) φV eFreeR eTargetR (by simp [φV])
    have : (R.obj (Limits.kernel (C := U.Modules) φU)).IsFiniteType :=
      SheafOfModules.IsFiniteType.of_iso (R := V.toScheme.ringCatSheaf) (eKV ≪≫ eKR.symm)
    have : ((_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctor j.isoOpensRange.inv ⋙
        _root_.AlgebraicGeometry.Scheme.Modules.restrictFunctor j.isoOpensRange.hom).obj
        (Limits.kernel (C := U.Modules) φU)).IsFiniteType :=
      inferInstanceAs
        (((Limits.kernel (C := U.Modules) φU).restrict f).restrict j.isoOpensRange.hom).IsFiniteType
    exact SheafOfModules.IsFiniteType.of_iso (R := U.ringCatSheaf)
      ((_root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorInvCompHomIso j.isoOpensRange).app
        (Limits.kernel (C := U.Modules) φU))

/-- A scheme `X` is Oka-coherent as a scheme if and only if `X.toLocallyRingedSpace` is
Oka-coherent as a locally ringed space. -/
theorem Scheme.isOkaCoherent_iff_lrs (X : Scheme.{u}) :
    X.IsOkaCoherent ↔ LocallyRingedSpace.IsOkaCoherent X.toLocallyRingedSpace := by
  rw [_root_.AlgebraicGeometry.Scheme.isOkaCoherent_iff, LocallyRingedSpace.isOkaCoherent_iff]
  exact Scheme.Modules.isCoherent_iff_lrs (𝟙_ X.Modules)

end LocallyRingedSpaceCoherent

section ComplexAnalytificationDef

/-- Under standard Lean axioms, predicate asserting that a locally ringed space `Z` equipped with
a comparison
morphism `ι : Z ⟶ X.toLocallyRingedSpace` is a complex analytification of a `ℂ`-scheme `X`:
1. `topComparison`: `Z.carrier` is canonically homeomorphic to `X.Analytification ℂ` compatibly
   with `ι.base` and `Scheme.Analytification.toScheme`;
2. `universalProperty`: every `Spec ℂ`-morphism from a finite-dimensional boundaryless complex
   manifold `holomorphicLocallyRingedSpace E M` to `X` factors uniquely through `ι`;
3. `okaCoherent`: `Z` is Oka-coherent (`𝒪_Z` is coherent);
4. `exactPullback`: `modulePullback ι` preserves short exact sequences (flatness of `ι`);
5. `preservesCoherent`: `modulePullback ι` sends coherent `𝒪_X`-modules to coherent
   `𝒪_Z`-modules. -/
structure IsComplexAnalytification (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (Z : LocallyRingedSpace.{0}) (ι : Z ⟶ X.toLocallyRingedSpace) : Prop where
  /-- Compatibility of the underlying topological space of `Z` with `X.Analytification ℂ`. -/
  topComparison :
    Nonempty { e : Z.carrier ≃ₜ X.Analytification ℂ // ∀ z : Z.carrier, ι.base z = (e z).toScheme }
  /-- Universal property with respect to all boundaryless finite-dimensional complex manifolds. -/
  universalProperty :
    ∀ (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
      (ψ : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace),
      ψ ≫ (X ↘ Spec (.of ℂ)).toLRSHom = holomorphicToSpecComplex E M →
      ∃! φ : holomorphicLocallyRingedSpace E M ⟶ Z, φ ≫ ι = ψ
  /-- Oka coherence of the analytic structure sheaf `𝒪_Z`. -/
  okaCoherent : LocallyRingedSpace.IsOkaCoherent Z
  /-- Exactness of the analytification pullback functor `modulePullback ι`. -/
  exactPullback :
    ∀ (S : ShortComplex X.Modules), S.ShortExact → (S.map (modulePullback ι)).ShortExact
  /-- Preservation of coherent sheaves under `modulePullback ι`. -/
  preservesCoherent :
    ∀ (F : X.Modules), F.IsCoherent →
      LocallyRingedSpace.Modules.IsCoherent (Z := Z) ((modulePullback ι).obj F)

/-- The canonical coherent-sheaf analytification functor `Coh(X) ⥤ Coh(Z)` induced by a morphism
`ι : Z ⟶ X.toLocallyRingedSpace` whose module pullback preserves coherence. -/
@[expose]
noncomputable def analytifyCoherentSheaf {X : Scheme.{0}} {Z : LocallyRingedSpace.{0}}
    (ι : Z ⟶ X.toLocallyRingedSpace)
    (hcoh : ∀ F : X.Modules, F.IsCoherent →
      LocallyRingedSpace.Modules.IsCoherent (Z := Z) ((modulePullback ι).obj F)) :
    (_root_.AlgebraicGeometry.Scheme.Modules.isCoherent X).FullSubcategory ⥤
      LocallyRingedSpace.CoherentSheaf Z :=
  (LocallyRingedSpace.Modules.isCoherent Z).lift
    ((_root_.AlgebraicGeometry.Scheme.Modules.isCoherent X).ι ⋙ modulePullback ι)
    fun F ↦ hcoh F.obj F.property

/-- On objects, `analytifyCoherentSheaf ι hcoh` acts by `modulePullback ι`. -/
@[simp]
theorem analytifyCoherentSheaf_obj_obj {X : Scheme.{0}} {Z : LocallyRingedSpace.{0}}
    (ι : Z ⟶ X.toLocallyRingedSpace)
    (hcoh : ∀ F : X.Modules, F.IsCoherent →
      LocallyRingedSpace.Modules.IsCoherent (Z := Z) ((modulePullback ι).obj F))
    (F : (_root_.AlgebraicGeometry.Scheme.Modules.isCoherent X).FullSubcategory) :
    ((analytifyCoherentSheaf ι hcoh).obj F).obj = (modulePullback ι).obj F.obj :=
  rfl

/-- On morphisms, `analytifyCoherentSheaf ι hcoh` acts by `(modulePullback ι).map`. -/
@[simp]
theorem analytifyCoherentSheaf_map_hom {X : Scheme.{0}} {Z : LocallyRingedSpace.{0}}
    (ι : Z ⟶ X.toLocallyRingedSpace)
    (hcoh : ∀ F : X.Modules, F.IsCoherent →
      LocallyRingedSpace.Modules.IsCoherent (Z := Z) ((modulePullback ι).obj F))
    {F G : (_root_.AlgebraicGeometry.Scheme.Modules.isCoherent X).FullSubcategory} (α : F ⟶ G) :
    ((analytifyCoherentSheaf ι hcoh).map α).hom = (modulePullback ι).map α.hom :=
  rfl

/-- **Canonical uniqueness of universal complex analytifications**: any two complex analytic
spaces `(Z₁, ι₁)` and `(Z₂, ι₂)` over a `ℂ`-scheme `X` satisfying the full `ComplexAnalyticSpace`
universal analytification property admit a unique isomorphism `e : Z₁ ≅ Z₂` of locally ringed
spaces over `X` (`e.hom ≫ ι₂ = ι₁`). -/
theorem existsUnique_iso_of_isComplexAnalytic_universal
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Z₁ Z₂ : LocallyRingedSpace.{0}}
    {ι₁ : Z₁ ⟶ X.toLocallyRingedSpace} {ι₂ : Z₂ ⟶ X.toLocallyRingedSpace}
    (hA₁ : Z₁.IsComplexAnalytic (ι₁ ≫ (X ↘ Spec (.of ℂ)).toLRSHom))
    (hA₂ : Z₂.IsComplexAnalytic (ι₂ ≫ (X ↘ Spec (.of ℂ)).toLRSHom))
    (hU₁ : ∀ (T : ComplexAnalyticSpace) (ψ : T.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace),
      ψ ≫ (X ↘ Spec (.of ℂ)).toLRSHom = T.toSpecComplex →
      ∃! φ : T.toLocallyRingedSpace ⟶ Z₁, φ ≫ ι₁ = ψ)
    (hU₂ : ∀ (T : ComplexAnalyticSpace) (ψ : T.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace),
      ψ ≫ (X ↘ Spec (.of ℂ)).toLRSHom = T.toSpecComplex →
      ∃! φ : T.toLocallyRingedSpace ⟶ Z₂, φ ≫ ι₂ = ψ) :
    ∃! e : Z₁ ≅ Z₂, e.hom ≫ ι₂ = ι₁ := by
  let T₁ : ComplexAnalyticSpace := ⟨Z₁, ι₁ ≫ (X ↘ Spec (.of ℂ)).toLRSHom, hA₁⟩
  let T₂ : ComplexAnalyticSpace := ⟨Z₂, ι₂ ≫ (X ↘ Spec (.of ℂ)).toLRSHom, hA₂⟩
  obtain ⟨f, hf, hf_uniq⟩ := hU₂ T₁ ι₁ rfl
  obtain ⟨g, hg, _⟩ := hU₁ T₂ ι₂ rfl
  have hfg : f ≫ g = 𝟙 Z₁ := by
    obtain ⟨id₁, _, hid₁_uniq⟩ := hU₁ T₁ ι₁ rfl
    have h1 : f ≫ g = id₁ := hid₁_uniq (f ≫ g) (by dsimp only; rw [Category.assoc, hg, hf])
    have h2 : 𝟙 Z₁ = id₁ := hid₁_uniq (𝟙 Z₁) (Category.id_comp ι₁)
    exact h1.trans h2.symm
  have hgf : g ≫ f = 𝟙 Z₂ := by
    obtain ⟨id₂, _, hid₂_uniq⟩ := hU₂ T₂ ι₂ rfl
    have h1 : g ≫ f = id₂ := hid₂_uniq (g ≫ f) (by dsimp only; rw [Category.assoc, hf, hg])
    have h2 : 𝟙 Z₂ = id₂ := hid₂_uniq (𝟙 Z₂) (Category.id_comp ι₂)
    exact h1.trans h2.symm
  exact ⟨⟨f, g, hfg, hgf⟩, hf, fun e' he' ↦ Iso.ext (hf_uniq e'.hom he')⟩

end ComplexAnalytificationDef

/-! ### 2. Base Cases (under standard Lean axioms): `Spec ℂ` and Degree-0 Comparison on `ℙⁿ_ℂ` -/

section BaseCases

private noncomputable def modulePushforwardIdIso (X : Scheme.{u}) :
    modulePushforward (𝟙 X.toLocallyRingedSpace) ≅ 𝟭 X.Modules :=
  SheafOfModules.pushforwardCongr
    (CategoryTheory.Sheaf.hom_ext <| by
      rw [_root_.AlgebraicGeometry.LocallyRingedSpace.Hom.toRingCatSheafHom_def]
      exact NatTrans.ext (funext fun U ↦
        (forget₂ CommRingCat RingCat.{u}).map_id (X.presheaf.obj U))) ≪≫
    SheafOfModules.pushforwardId X.ringCatSheaf

private noncomputable def modulePullbackIdIso (X : Scheme.{u}) :
    modulePullback (𝟙 X.toLocallyRingedSpace) ≅ 𝟭 X.Modules :=
  Adjunction.leftAdjointUniq (modulePullbackPushforwardAdjunction (𝟙 X.toLocallyRingedSpace))
    (Adjunction.id.ofNatIsoRight (modulePushforwardIdIso X).symm)

private lemma isEquivalence_modulePullback_id (X : Scheme.{u}) :
    (modulePullback (𝟙 X.toLocallyRingedSpace)).IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _ (modulePullbackIdIso X).symm
    (CategoryTheory.Equivalence.refl (C := X.Modules)).isEquivalence_functor

/-- **Base Case (under standard Lean axioms) 1a**: `((Spec ℂ).toLocallyRingedSpace, 𝟙 _)` is a
complex analytification
of the complex point `Spec ℂ`. -/
theorem isComplexAnalytification_spec_complex :
    IsComplexAnalytification (Spec (.of ℂ)) (Spec (.of ℂ)).toLocallyRingedSpace
      (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace) where
  topComparison := by
    let hSpecUniq : Unique (Spec (.of ℂ)).carrier :=
      { default := IsLocalRing.closedPoint ℂ
        uniq p := PrimeSpectrum.ext <| by
          have hbot : p.asIdeal = ⊥ :=
            (Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top
          have hmax : (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ :=
            (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint ℂ).isPrime.ne_top
          exact hbot.trans hmax.symm }
    let hAlgUniq : Unique (ℂ →ₐ[ℂ] ℂ) :=
      { default := AlgHom.id ℂ ℂ
        uniq φ := AlgHom.ext fun c ↦ by simpa using φ.commutes c }
    let hAnUniq : Unique ((Spec (.of ℂ)).Analytification ℂ) :=
      (Spec.analytificationEquivAlgHom (K := ℂ) (A := ℂ)).unique
    let e : (Spec (.of ℂ)).carrier ≃ₜ (Spec (.of ℂ)).Analytification ℂ :=
      { toEquiv := Equiv.ofUnique _ _
        continuous_toFun := continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
        continuous_invFun := continuous_of_const fun _ _ ↦ Subsingleton.elim _ _ }
    exact ⟨⟨e, fun _ ↦ Subsingleton.elim _ _⟩⟩
  universalProperty E M _ _ _ _ _ _ ψ hψ := by
    have hOver : (Spec (.of ℂ) ↘ Spec (.of ℂ)).toLRSHom =
        𝟙 (Spec (.of ℂ)).toLocallyRingedSpace := by
      rw [specOverSpec_over]
      change (Spec.map (𝟙 (CommRingCat.of ℂ))).toLRSHom = _
      rw [Spec.map_id]
      rfl
    have hEq : ψ = holomorphicToSpecComplex E M := by
      rwa [hOver, Category.comp_id] at hψ
    refine ⟨holomorphicToSpecComplex E M, (Category.comp_id _).trans hEq.symm, fun φ hφ ↦ ?_⟩
    exact (Category.comp_id φ).symm.trans (hφ.trans hEq)
  okaCoherent := (Scheme.isOkaCoherent_iff_lrs (Spec (.of ℂ))).mp inferInstance
  exactPullback S hS := by
    have : (modulePullback (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)).IsEquivalence :=
      isEquivalence_modulePullback_id (Spec (.of ℂ))
    exact hS.map_of_exact (modulePullback (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace))
  preservesCoherent F hF :=
    (Scheme.Modules.isCoherent_iff_lrs
      ((modulePullback (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)).obj F)).mp <|
      @_root_.AlgebraicGeometry.Scheme.Modules.IsCoherent.of_iso _ _ _
        ((modulePullbackIdIso (Spec (.of ℂ))).app F).symm hF

/-- **Base Case (under standard Lean axioms) 1b**: on the complex point `Spec ℂ`, the cohomology
comparison map along
`𝟙 (Spec ℂ).toLocallyRingedSpace` is bijective in every degree `q : ℕ` for every coherent (in fact
every quasi-coherent) `𝒪_{Spec ℂ}`-module `F`. -/
theorem bijective_cohomologyComparison_spec_complex (F : (Spec (.of ℂ)).Modules)
    [F.IsQuasicoherent] (q : ℕ) :
    Function.Bijective
      (_root_.AlgebraicGeometry.LocallyRingedSpace.Hom.cohomologyComparison
        (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace) F q) := by
  cases q with
  | zero =>
    have : (modulePullback (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)).IsEquivalence :=
      isEquivalence_modulePullback_id (Spec (.of ℂ))
    have : IsIso (modulePullbackPushforwardAdjunction
        (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)).unit :=
      Adjunction.unit_isIso_of_L_fully_faithful _
    have : IsIso ((modulePullbackPushforwardAdjunction
        (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)).unit.app F) :=
      NatIso.isIso_app_of_isIso _ F
    have hpull : Function.Bijective
        (_root_.AlgebraicGeometry.LocallyRingedSpace.Hom.pullbackSections
          (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace) F ⊤) := by
      have hfun : ⇑(_root_.AlgebraicGeometry.LocallyRingedSpace.Hom.pullbackSections
            (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace) F ⊤) =
          ⇑(((modulePullbackPushforwardAdjunction
            (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)).unit.app F).app ⊤) :=
        funext (_root_.AlgebraicGeometry.LocallyRingedSpace.Hom.pullbackSections_apply _ F ⊤)
      rw [hfun]
      exact (ConcreteCategory.isIso_iff_bijective
        (((modulePullbackPushforwardAdjunction
          (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)).unit.app F).app ⊤)).mp inferInstance
    let eR := CategoryTheory.Sheaf.H.equiv₀
      ((SheafOfModules.toSheaf.{0}
        (Spec (.of ℂ)).toLocallyRingedSpace.toSheafedSpace.ringCatSheaf).obj
        ((modulePullback (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)).obj F))
      (isTerminalTop : IsTerminal (⊤ : Opens (Spec (.of ℂ)).toLocallyRingedSpace.toSheafedSpace))
    let eL := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv F
    have hcomp :
        (⇑eR ∘ ⇑(_root_.AlgebraicGeometry.LocallyRingedSpace.Hom.cohomologyComparison
          (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace) F 0)) =
        (⇑(_root_.AlgebraicGeometry.LocallyRingedSpace.Hom.pullbackSections
          (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace) F ⊤) ∘ ⇑eL) := by
      ext x
      exact _root_.AlgebraicGeometry.LocallyRingedSpace.Hom.cohomologyZeroEquiv_cohomologyComparison
        (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace) F x
    have hbij : Function.Bijective
        (⇑eR ∘ ⇑(_root_.AlgebraicGeometry.LocallyRingedSpace.Hom.cohomologyComparison
          (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace) F 0)) := by
      rw [hcomp]
      exact hpull.comp eL.bijective
    exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hbij
  | succ k =>
    have hSubL : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (k + 1)) :=
      _root_.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_succ_of_isAffine F k
    have : ((modulePullback (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)).obj F).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent (Spec (.of ℂ)).ringCatSheaf).prop_of_iso
        ((modulePullbackIdIso (Spec (.of ℂ))).app F).symm (inferInstance : F.IsQuasicoherent)
    have hSubR : Subsingleton (CategoryTheory.Sheaf.H.{0}
        ((SheafOfModules.toSheaf.{0}
          (Spec (.of ℂ)).toLocallyRingedSpace.toSheafedSpace.ringCatSheaf).obj
          ((modulePullback (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)).obj F)) (k + 1)) :=
      _root_.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_succ_of_isAffine
        ((modulePullback (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)).obj F) k
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- **Base Case (under standard Lean axioms) 1c**: on `Spec ℂ`, the coherent-sheaf analytification
functor along
`𝟙 (Spec ℂ).toLocallyRingedSpace` is an equivalence of categories. -/
theorem isEquivalence_analytifyCoherentSheaf_spec_complex :
    (analytifyCoherentSheaf (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)
      isComplexAnalytification_spec_complex.preservesCoherent).IsEquivalence := by
  let L := analytifyCoherentSheaf (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace)
    isComplexAnalytification_spec_complex.preservesCoherent
  let R : LocallyRingedSpace.CoherentSheaf (Spec (.of ℂ)).toLocallyRingedSpace ⥤
      (_root_.AlgebraicGeometry.Scheme.Modules.isCoherent (Spec (.of ℂ))).FullSubcategory :=
    { obj := fun F ↦ ⟨F.obj, (Scheme.Modules.isCoherent_iff_lrs F.obj).mpr F.property⟩
      map := fun α ↦ ObjectProperty.homMk α.hom }
  let uIso : 𝟭 ((_root_.AlgebraicGeometry.Scheme.Modules.isCoherent
        (Spec (.of ℂ))).FullSubcategory) ≅ L ⋙ R :=
    NatIso.ofComponents
      (fun F ↦
        { hom := ObjectProperty.homMk ((modulePullbackIdIso (Spec (.of ℂ))).inv.app F.obj)
          inv := ObjectProperty.homMk ((modulePullbackIdIso (Spec (.of ℂ))).hom.app F.obj)
          hom_inv_id := InducedCategory.Hom.ext
            ((modulePullbackIdIso (Spec (.of ℂ))).inv_hom_id_app F.obj)
          inv_hom_id := InducedCategory.Hom.ext
            ((modulePullbackIdIso (Spec (.of ℂ))).hom_inv_id_app F.obj) })
      fun α ↦ InducedCategory.Hom.ext
        ((modulePullbackIdIso (Spec (.of ℂ))).inv.naturality α.hom)
  let cIso : R ⋙ L ≅ 𝟭 (LocallyRingedSpace.CoherentSheaf (Spec (.of ℂ)).toLocallyRingedSpace) :=
    NatIso.ofComponents
      (fun F ↦
        { hom := ObjectProperty.homMk ((modulePullbackIdIso (Spec (.of ℂ))).hom.app F.obj)
          inv := ObjectProperty.homMk ((modulePullbackIdIso (Spec (.of ℂ))).inv.app F.obj)
          hom_inv_id := InducedCategory.Hom.ext
            ((modulePullbackIdIso (Spec (.of ℂ))).hom_inv_id_app F.obj)
          inv_hom_id := InducedCategory.Hom.ext
            ((modulePullbackIdIso (Spec (.of ℂ))).inv_hom_id_app F.obj) })
      fun α ↦ InducedCategory.Hom.ext
        ((modulePullbackIdIso (Spec (.of ℂ))).hom.naturality α.hom)
  exact (CategoryTheory.Equivalence.mk L R uIso cIso).isEquivalence_functor

private theorem isIso_holomorphicToSpecComplex_zero :
    IsIso (holomorphicToSpecComplex (Fin 0 → ℂ) (Fin 0 → ℂ)) := by
  let φ := holomorphicToSpecComplex (Fin 0 → ℂ) (Fin 0 → ℂ)
  have hbase : IsIso φ.base := by
    refine ⟨⟨TopCat.ofHom ⟨fun _ ↦ 0, continuous_const⟩, ?_, ?_⟩⟩
    · ext x; exact Subsingleton.elim (α := Fin 0 → ℂ) _ _
    · ext p; exact Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
  have hc : IsIso φ.c := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    let U₀ : Opens (Spec (.of ℂ)).carrier := unop U
    by_cases hU : (U₀ : Set (Spec (.of ℂ)).carrier).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hU
      have hUtop : U₀ = ⊤ :=
        Opens.ext <| Set.eq_univ_iff_forall.mpr fun p ↦
          Subsingleton.elim (α := PrimeSpectrum ℂ) p p₀ ▸ hp₀
      have hUop : U = op ⊤ := congrArg op hUtop
      rw [hUop]
      change IsIso (φ.c.app (op ⊤))
      rw [holomorphicToSpecComplex_c_app_top]
      have hconst : IsIso (holomorphicConstSectionHom (Fin 0 → ℂ) (Fin 0 → ℂ)) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr bijective_holomorphicConstSectionHom
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hconst
    · have hUbot : U₀ = ⊥ := Opens.ext <| Set.not_nonempty_iff_eq_empty.mp hU
      have h1 : U = op ⊥ := congrArg op hUbot
      rw [h1]
      have tSrc : Limits.IsTerminal ((Spec (.of ℂ)).presheaf.obj (op ⊥)) :=
        TopCat.Sheaf.isTerminalOfEmpty (Spec (.of ℂ)).sheaf
      have tTgt : Limits.IsTerminal
          (((TopCat.Presheaf.pushforward CommRingCat φ.base).obj
            (holomorphicLocallyRingedSpace (Fin 0 → ℂ) (Fin 0 → ℂ)).presheaf).obj (op ⊥)) :=
        TopCat.Sheaf.isTerminalOfEmpty
          (holomorphicLocallyRingedSpace (Fin 0 → ℂ) (Fin 0 → ℂ)).sheaf
      exact ⟨⟨tSrc.from _, tSrc.hom_ext _ _, tTgt.hom_ext _ _⟩⟩
  have hpre : IsIso ((_root_.AlgebraicGeometry.LocallyRingedSpace.forgetToSheafedSpace ⋙
      SheafedSpace.forgetToPresheafedSpace).map φ) :=
    @PresheafedSpace.isIso_of_components _ _ _ _
      ((_root_.AlgebraicGeometry.LocallyRingedSpace.forgetToSheafedSpace ⋙
        SheafedSpace.forgetToPresheafedSpace).map φ) hbase hc
  exact @isIso_of_reflects_iso _ _ _ _ _ _ φ
    (_root_.AlgebraicGeometry.LocallyRingedSpace.forgetToSheafedSpace ⋙
      SheafedSpace.forgetToPresheafedSpace)
    hpre inferInstance

/-- **Base Case (under standard Lean axioms) 1d**: on `Spec ℂ`, the identity comparison
`((Spec ℂ).toLocallyRingedSpace, 𝟙 _)` is a complex analytic space over `Spec ℂ` and satisfies
the full `ComplexAnalyticSpace` universal property of complex analytification. -/
theorem isComplexAnalytic_and_universal_spec_complex :
    (Spec (.of ℂ)).toLocallyRingedSpace.IsComplexAnalytic
        (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace ≫ (Spec (.of ℂ) ↘ Spec (.of ℂ)).toLRSHom) ∧
      (∀ (T : ComplexAnalyticSpace)
          (ψ : T.toLocallyRingedSpace ⟶ (Spec (.of ℂ)).toLocallyRingedSpace),
        ψ ≫ (Spec (.of ℂ) ↘ Spec (.of ℂ)).toLRSHom = T.toSpecComplex →
        ∃! φ : T.toLocallyRingedSpace ⟶ (Spec (.of ℂ)).toLocallyRingedSpace,
          φ ≫ 𝟙 (Spec (.of ℂ)).toLocallyRingedSpace = ψ) := by
  have hOver : (Spec (.of ℂ) ↘ Spec (.of ℂ)).toLRSHom =
      𝟙 (Spec (.of ℂ)).toLocallyRingedSpace := by
    rw [specOverSpec_over]
    change (Spec.map (𝟙 (CommRingCat.of ℂ))).toLRSHom = _
    rw [Spec.map_id]
    rfl
  constructor
  · have : IsIso (holomorphicToSpecComplex (Fin 0 → ℂ) (Fin 0 → ℂ)) :=
      isIso_holomorphicToSpecComplex_zero
    let e : (Spec (.of ℂ)).toLocallyRingedSpace ≅
        (ComplexAnalyticSpace.ofManifold (Fin 0 → ℂ) (Fin 0 → ℂ)).toLocallyRingedSpace :=
      (asIso (holomorphicToSpecComplex (Fin 0 → ℂ) (Fin 0 → ℂ))).symm
    refine _root_.AlgebraicGeometry.LocallyRingedSpace.IsComplexAnalytic.of_iso
      (ComplexAnalyticSpace.ofManifold (Fin 0 → ℂ) (Fin 0 → ℂ)).isComplexAnalytic e ?_
    rw [hOver, Category.id_comp]
    exact IsIso.inv_hom_id (holomorphicToSpecComplex (Fin 0 → ℂ) (Fin 0 → ℂ))
  · intro T ψ hψ
    have hEq : ψ = T.toSpecComplex := by rwa [hOver, Category.comp_id] at hψ
    refine ⟨T.toSpecComplex, (Category.comp_id _).trans hEq.symm, fun φ hφ ↦ ?_⟩
    exact (Category.comp_id φ).symm.trans (hφ.trans hEq)

private noncomputable def isoAppTopRingEquiv {X Y : Scheme.{0}} (e : Y ≅ X) :
    Γ(X, ⊤) ≃+* Γ(Y, ⊤) :=
  let eTop : Γ(X, ⊤) ≅ Γ(Y, ⊤) :=
    { hom := e.hom.appTop
      inv := e.inv.appTop
      hom_inv_id := by
        rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_appTop, e.inv_hom_id,
          _root_.AlgebraicGeometry.Scheme.Hom.id_appTop]
      inv_hom_id := by
        rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_appTop, e.hom_inv_id,
          _root_.AlgebraicGeometry.Scheme.Hom.id_appTop] }
  eTop.commRingCatIsoToRingEquiv

private lemma isoAppTopRingEquiv_baseRing {X Y : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    (e : Y ≅ X) [e.hom.IsOver (Spec (.of ℂ))] (c : ℂ) :
    isoAppTopRingEquiv e (_root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ X c) =
      _root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ Y c := by
  change e.hom.appTop (_root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ X c) = _
  simp only [_root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply]
  have hcomp : (X ↘ Spec (.of ℂ)).appTop ≫ e.hom.appTop = (Y ↘ Spec (.of ℂ)).appTop := by
    rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_appTop, comp_over e.hom (Spec (.of ℂ))]
  exact congrArg (fun f : Γ(Spec (.of ℂ), ⊤) ⟶ Γ(Y, ⊤) ↦
    f ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of ℂ)).inv c)) hcomp

private lemma bijective_baseRingToGlobalSections_projectiveSpace (n : ℕ) :
    Function.Bijective
      (_root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ (projectiveSpace ℂ n))
        := by
  cases n with
  | zero =>
    let U : (projectiveSpace ℂ 0).Opens := projectiveSpaceBasicOpen ℂ 0 0
    have hU : U = ⊤ := by
      have hsup := iSup_projectiveSpaceBasicOpen ℂ 0
      have hEq : (⨆ i : Fin 1, projectiveSpaceBasicOpen ℂ 0 i) = U :=
        le_antisymm (iSup_le fun i ↦ by rw [Fin.eq_zero i])
          (le_iSup (projectiveSpaceBasicOpen ℂ 0) 0)
      exact hEq.symm.trans hsup
    have : IsIso (projectiveSpaceChartι ℂ 0 0) := by
      change IsIso U.ι
      rw [hU]
      exact (projectiveSpace ℂ 0).topIso.isIso_hom
    let eIso : Spec (.of (MvPolynomial (Fin 0) ℂ)) ≅ projectiveSpace ℂ 0 :=
      (projectiveSpaceChartIsoSpec ℂ 0 0).symm ≪≫ asIso (projectiveSpaceChartι ℂ 0 0)
    have : eIso.hom.IsOver (Spec (.of ℂ)) := ⟨by
      change ((projectiveSpaceChartIsoSpec ℂ 0 0).inv ≫ projectiveSpaceChartι ℂ 0 0) ≫ _ = _
      rw [Category.assoc, comp_over (projectiveSpaceChartι ℂ 0 0) (Spec (.of ℂ)),
        comp_over (projectiveSpaceChartIsoSpec ℂ 0 0).inv (Spec (.of ℂ))]⟩
    let eRing : Γ(projectiveSpace ℂ 0, ⊤) ≃+* ℂ :=
      (isoAppTopRingEquiv eIso).trans <|
        ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso
          (.of (MvPolynomial (Fin 0) ℂ))).commRingCatIsoToRingEquiv).trans
          (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toRingEquiv
    have hcomp :
        (⇑eRing ∘
          ⇑(_root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ
            (projectiveSpace ℂ 0))) =
        id := by
      funext c
      change (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0))
          ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MvPolynomial (Fin 0) ℂ))).hom
            (isoAppTopRingEquiv eIso
              (_root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ
                (projectiveSpace ℂ 0) c))) = c
      rw [isoAppTopRingEquiv_baseRing eIso c,
        _root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply]
      have hSpec : (Spec (.of (MvPolynomial (Fin 0) ℂ)) ↘ Spec (.of ℂ)) =
          Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 0) ℂ)) := by
        rw [specOverSpec_over]
        rfl
      rw [hSpec]
      have hnat := _root_.AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 0) ℂ))
      have h1 := congrArg (fun f : CommRingCat.of ℂ ⟶ Γ(Spec (.of (MvPolynomial (Fin 0) ℂ)), ⊤) ↦
        f c) hnat
      have h2 : (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MvPolynomial (Fin 0) ℂ))).hom
          ((Spec.map (CommRingCat.ofHom
              (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 0) ℂ))).appTop
            ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of ℂ)).inv c)) = MvPolynomial.C c := by
        change (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MvPolynomial (Fin 0) ℂ))).hom
          (((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of ℂ)).inv ≫
            (Spec.map (CommRingCat.ofHom
              (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 0) ℂ))).appTop) c) = MvPolynomial.C c
        rw [← h1]
        change ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MvPolynomial (Fin 0) ℂ))).inv ≫
          (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MvPolynomial (Fin 0) ℂ))).hom)
          (MvPolynomial.C c) = _
        rw [Iso.inv_hom_id]
        rfl
      rw [h2]
      exact (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).commutes c
    exact (Function.Bijective.of_comp_iff' eRing.bijective _).mp
      (hcomp.symm ▸ Function.bijective_id)
  | succ m =>
    let b := Pi.basisFun ℂ (Fin (m + 2))
    let eIso := projSymmetricAlgebraIsoProjectiveSpace b
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (m + 2) → ℂ)
    let e0 : Γ(projectiveSpace ℂ (m + 1), ⊤) ≃+* Γ(Proj 𝒜, ⊤) := isoAppTopRingEquiv eIso
    let eTwist : Γ(Proj 𝒜, ⊤) ≃ₗ[Γ(Proj 𝒜, ⊤)] Γ(Proj.twistingSheaf 𝒜 0, ⊤) :=
      Proj.sectionsLinearEquivTwistingSheafZero 𝒜 ⊤
    let eDeg0 := (TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv ℂ (Fin (m + 2) → ℂ)).symm
    have hcomp :
        (⇑eTwist ∘ ⇑e0 ∘
          ⇑(_root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ
            (projectiveSpace ℂ (m + 1)))) =
          (Proj.toTwistingSheaf 𝒜 (rfl : ((0 : ℕ) : ℤ) = 0) ⊤ ∘ ⇑eDeg0) := by
      funext c
      dsimp only [Function.comp_apply]
      refine (congrArg eTwist (isoAppTopRingEquiv_baseRing eIso c)).trans ?_
      refine Proj.twistingSheaf.ext fun (x : (⊤ : (Proj 𝒜).Opens)) ↦ ?_
      refine (TauCeti.SymmetricAlgebra.val_baseRingToGlobalSections_apply c x).trans ?_
      refine Eq.trans ?_ (Proj.toTwistingSheaf_apply_apply (𝒜 := 𝒜) ..).symm
      dsimp only [eDeg0]
      rw [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleZeroEquiv_symm_apply]
    have hbij : Function.Bijective
        ((⇑eTwist ∘ ⇑e0) ∘
          ⇑(_root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ
            (projectiveSpace ℂ (m + 1)))) :=
      hcomp.symm ▸
        (TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top 0 b).comp eDeg0.bijective
    exact (Function.Bijective.of_comp_iff' (eTwist.bijective.comp e0.bijective) _).mp hbij

/-- **Base Case (under standard Lean axioms) 2a**: for every `n : ℕ`, the algebraic degree-`0`
structure-sheaf
cohomology `H⁰(ℙⁿ_ℂ, 𝒪)` of complex projective space `projectiveSpace ℂ n` is `ℂ`-linearly
isomorphic to `ℂ`. -/
noncomputable def projectiveSpaceCohomologyZeroLinearEquiv (n : ℕ) :
    TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (𝟙_ (projectiveSpace ℂ n).Modules) 0 ≃ₗ[ℂ] ℂ :=
  let eRing : Γ(projectiveSpace ℂ n, ⊤) ≃+* ℂ :=
    (RingEquiv.ofBijective
      (_root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ (projectiveSpace ℂ n))
      (bijective_baseRingToGlobalSections_projectiveSpace n)).symm
  (_root_.AlgebraicGeometry.Scheme.Modules.cohomologyZeroBaseLinearEquiv ℂ (projectiveSpace ℂ n)
    (𝟙_ (projectiveSpace ℂ n).Modules)).trans
    { eRing.toAddEquiv with
      map_smul' := fun c s ↦ by
        simp only [_root_.AlgebraicGeometry.Scheme.Modules.base_smul_globalSections,
          RingHom.id_apply, smul_eq_mul]
        let s' : Γ(projectiveSpace ℂ n, ⊤) := s
        change eRing (eRing.symm c * s') = c * eRing s'
        rw [eRing.map_mul, eRing.apply_symm_apply] }

/-- Applying the inverse of `projectiveSpaceCohomologyZeroLinearEquiv n` to `c : ℂ` corresponds
under `cohomologyZeroEquiv` to the constant global section
`baseRingToGlobalSections ℂ (projectiveSpace ℂ n) c`. -/
theorem projectiveSpaceCohomologyZeroLinearEquiv_symm_apply (n : ℕ) (c : ℂ) :
    TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv
        (𝟙_ (projectiveSpace ℂ n).Modules)
        ((projectiveSpaceCohomologyZeroLinearEquiv n).symm c) =
      _root_.AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ
        (projectiveSpace ℂ n) c := by
  rw [← _root_.AlgebraicGeometry.Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply ℂ
    (projectiveSpace ℂ n)]
  dsimp [projectiveSpaceCohomologyZeroLinearEquiv]
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- **Base Case (under standard Lean axioms) 2b**: for every `n : ℕ`, the ring of global holomorphic
sections on
complex projective space `ℙ ℂ (Fin (n + 1) → ℂ)` is canonically isomorphic to `ℂ`. -/
noncomputable def projectiveSpaceHolomorphicGlobalSectionsRingEquiv (n : ℕ) :
    ℂ ≃+* (holomorphicLocallyRingedSpace (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))).presheaf.obj (op ⊤) :=
  holomorphicGlobalSectionsRingEquiv (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))

/-- Applying `projectiveSpaceHolomorphicGlobalSectionsRingEquiv n` to `c : ℂ` gives the constant
global holomorphic section `holomorphicConstSectionHom (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) c`. -/
theorem projectiveSpaceHolomorphicGlobalSectionsRingEquiv_apply (n : ℕ) (c : ℂ) :
    projectiveSpaceHolomorphicGlobalSectionsRingEquiv n c =
      holomorphicConstSectionHom (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) c :=
  holomorphicGlobalSectionsRingEquiv_apply c

/-- **Base Case (under standard Lean axioms) 2c**: for every `n : ℕ`, algebraic degree-`0`
structure-sheaf cohomology
`H⁰(ℙⁿ_ℂ, 𝒪)` is canonically additively equivalent to analytic degree-`0` structure-sheaf
cohomology `H⁰(ℂℙⁿ, 𝒪^{an})`. -/
noncomputable def projectiveSpaceGagaCohomologyZeroAddEquiv (n : ℕ) :
    TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (𝟙_ (projectiveSpace ℂ n).Modules) 0 ≃+
      CategoryTheory.Sheaf.H.{0}
        ((SheafOfModules.toSheaf.{0}
          (holomorphicLocallyRingedSpace (Fin n → ℂ)
            (ℙ ℂ (Fin (n + 1) → ℂ))).toSheafedSpace.ringCatSheaf).obj
          (SheafOfModules.unit
            (holomorphicLocallyRingedSpace (Fin n → ℂ)
              (ℙ ℂ (Fin (n + 1) → ℂ))).toSheafedSpace.ringCatSheaf)) 0 :=
  let Z := holomorphicLocallyRingedSpace (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))
  let eAlg : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (𝟙_ (projectiveSpace ℂ n).Modules) 0 ≃+ ℂ :=
    (projectiveSpaceCohomologyZeroLinearEquiv n).toAddEquiv
  let eAn : ℂ ≃+ Z.presheaf.obj (op ⊤) :=
    (projectiveSpaceHolomorphicGlobalSectionsRingEquiv n).toAddEquiv
  let eH0 : CategoryTheory.Sheaf.H.{0}
      ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
        (SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf)) 0 ≃+ Z.presheaf.obj (op ⊤) :=
    CategoryTheory.Sheaf.H.equiv₀
      ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
        (SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf))
      (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
  eAlg.trans (eAn.trans eH0.symm)

/-- Under `H.equiv₀`, `projectiveSpaceGagaCohomologyZeroAddEquiv n` sends `x` to the constant
holomorphic section with value `projectiveSpaceCohomologyZeroLinearEquiv n x`. -/
theorem projectiveSpaceGagaCohomologyZeroAddEquiv_apply (n : ℕ)
    (x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (𝟙_ (projectiveSpace ℂ n).Modules) 0) :
    CategoryTheory.Sheaf.H.equiv₀
        ((SheafOfModules.toSheaf.{0}
          (holomorphicLocallyRingedSpace (Fin n → ℂ)
            (ℙ ℂ (Fin (n + 1) → ℂ))).toSheafedSpace.ringCatSheaf).obj
          (SheafOfModules.unit
            (holomorphicLocallyRingedSpace (Fin n → ℂ)
              (ℙ ℂ (Fin (n + 1) → ℂ))).toSheafedSpace.ringCatSheaf))
        (isTerminalTop : IsTerminal (⊤ : Opens
          (holomorphicLocallyRingedSpace (Fin n → ℂ)
            (ℙ ℂ (Fin (n + 1) → ℂ))).toSheafedSpace))
        (projectiveSpaceGagaCohomologyZeroAddEquiv n x) =
      holomorphicConstSectionHom (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))
        (projectiveSpaceCohomologyZeroLinearEquiv n x) := by
  let Z := holomorphicLocallyRingedSpace (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))
  let eH0 : CategoryTheory.Sheaf.H.{0}
      ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
        (SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf)) 0 ≃+ Z.presheaf.obj (op ⊤) :=
    CategoryTheory.Sheaf.H.equiv₀
      ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
        (SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf))
      (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
  change eH0 (eH0.symm (projectiveSpaceHolomorphicGlobalSectionsRingEquiv n
    (projectiveSpaceCohomologyZeroLinearEquiv n x))) = _
  rw [eH0.apply_symm_apply]
  exact projectiveSpaceHolomorphicGlobalSectionsRingEquiv_apply n
    (projectiveSpaceCohomologyZeroLinearEquiv n x)

end BaseCases

/-! ### 3. Hypothesis (under standard Lean axioms)-Sharpness Counterexample on `𝔸¹_ℂ` -/

section SharpnessCounterexample

/-- On the complex affine line `𝔸¹_ℂ = Spec ℂ[T]`, both properness over `Spec ℂ` and projectivity
over `ℂ` fail, and the topological analytification `(Spec ℂ[T]).Analytification ℂ` is noncompact
(in sharp contrast to `CompactSpace ((projectiveSpace ℂ 1).Analytification ℂ)`). -/
theorem affineLine_not_isProper_and_not_isProjectiveOver :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 1) ℂ))
    ¬ IsProper (X ↘ Spec (.of ℂ)) ∧
      ¬ X.IsProjectiveOver ℂ ∧
      ¬ CompactSpace (X.Analytification ℂ) ∧
      CompactSpace ((projectiveSpace ℂ 1).Analytification ℂ) := by
  intro X
  have hNotProper : ¬ IsProper (X ↘ Spec (.of ℂ)) := by
    rw [Spec.isProper_mvPolynomial_iff]
    omega
  have hNotCompact : ¬ CompactSpace (X.Analytification ℂ) := fun hComp ↦ by
    have hCompFin : CompactSpace (Fin 1 → ℂ) :=
      (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin 1)).compactSpace
    have hCompC : CompactSpace ℂ :=
      (Homeomorph.funUnique (Fin 1) ℂ).compactSpace
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)) hCompC
  have hNotProj : ¬ X.IsProjectiveOver ℂ := fun hProj ↦
    have : X.IsProjectiveOver ℂ := hProj
    hNotCompact _root_.AlgebraicGeometry.Scheme.Analytification.instCompactSpaceOfIsProjectiveOver
  exact ⟨hNotProper, hNotProj, hNotCompact, inferInstance⟩

/-- On `𝔸¹_ℂ = Spec ℂ[T]`, complex affine space
`holomorphicLocallyRingedSpace (Fin 1 → ℂ) (Fin 1 → ℂ)` equipped with
`complexAffineSpaceComparison 1` satisfies both the topological comparison property and the
manifold universal property of a complex analytification, and `𝟙_ X.Modules` is coherent. -/
theorem affineLine_topComparison_and_universalProperty :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 1) ℂ))
    let Z : LocallyRingedSpace.{0} := holomorphicLocallyRingedSpace (Fin 1 → ℂ) (Fin 1 → ℂ)
    let ι : Z ⟶ X.toLocallyRingedSpace := complexAffineSpaceComparison 1
    Nonempty { e : Z.carrier ≃ₜ X.Analytification ℂ //
        ∀ z : Z.carrier, ι.base z = (e z).toScheme } ∧
      (∀ (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
          [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
          (ψ : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace),
          ψ ≫ (X ↘ Spec (.of ℂ)).toLRSHom = holomorphicToSpecComplex E M →
          ∃! φ : holomorphicLocallyRingedSpace E M ⟶ Z, φ ≫ ι = ψ) ∧
      (𝟙_ X.Modules).IsCoherent := by
  intro X Z ι
  refine ⟨⟨⟨(Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin 1)).symm,
    complexAffineSpaceComparison_base_eq_toScheme 1⟩⟩, ?_, ?_⟩
  · intro E M _ _ _ _ _ _ ψ hψ
    rw [specOverSpec_over] at hψ
    exact existsUnique_comp_complexAffineSpaceComparison hψ
  · exact (_root_.AlgebraicGeometry.Scheme.isOkaCoherent_iff X).mp inferInstance

private lemma surjective_c_app_top_of_surjective_cohomologyComparison_zero
    {X : Scheme.{0}} {Z : LocallyRingedSpace.{0}} (ι : Z ⟶ X.toLocallyRingedSpace)
    (hSurj : Function.Surjective (ι.cohomologyComparison (𝟙_ X.Modules) 0)) :
    Function.Surjective (_root_.AlgebraicGeometry.LocallyRingedSpace.Γ.map ι.op) := by
  have hPullSurj : Function.Surjective (ι.pullbackSections (𝟙_ X.Modules) ⊤) := by
    let eR := CategoryTheory.Sheaf.H.equiv₀
      ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
        ((modulePullback ι).obj (𝟙_ X.Modules)))
      (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
    let eL := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv (𝟙_ X.Modules)
    intro y
    let y' : ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
        ((modulePullback ι).obj (𝟙_ X.Modules))).obj.obj (op ⊤) := y
    obtain ⟨x, hx⟩ := hSurj (eR.symm y')
    refine ⟨eL x, ?_⟩
    exact (ι.cohomologyZeroEquiv_cohomologyComparison (𝟙_ X.Modules) x).symm.trans
      ((congrArg eR hx).trans (eR.apply_symm_apply y'))
  let adj₁ := modulePullbackPushforwardAdjunction ι
  let adj₂ := SheafOfModules.pullbackPushforwardAdjunction.{0}
    (F := Opens.map ι.base) ι.toRingCatSheafHom
  let eL := adj₁.leftAdjointUniq adj₂
  let uIso := SheafOfModules.pullbackObjUnitToUnit (F := Opens.map ι.base) ι.toRingCatSheafHom
  have huIso : IsIso uIso :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal ι.toRingCatSheafHom
  let eUnit : (modulePullback ι).obj (𝟙_ X.Modules) ≅ 𝟙_ _ :=
    eL.app (𝟙_ X.Modules) ≪≫ @asIso _ _ _ _ uIso huIso
  let φTop : ((modulePullback ι).obj (𝟙_ X.Modules)).val.presheaf.obj
      (op ((Opens.map ι.base).obj ⊤)) → Z.presheaf.obj (op ⊤) :=
    fun u ↦ eUnit.hom.val.app (op ((Opens.map ι.base).obj ⊤)) u
  have hUnitTopIso : IsIso (eUnit.hom.val.app (op ((Opens.map ι.base).obj ⊤))) :=
    ((SheafOfModules.evaluation Z.toSheafedSpace.ringCatSheaf
      (op ((Opens.map ι.base).obj ⊤))).mapIso eUnit).isIso_hom
  have hUnitSurj : Function.Surjective φTop :=
    ((ConcreteCategory.isIso_iff_bijective
      (eUnit.hom.val.app (op ((Opens.map ι.base).obj ⊤)))).mp hUnitTopIso).2
  have hComp : adj₁.unit.app (𝟙_ X.Modules) ≫ (modulePushforward ι).map eUnit.hom =
      SheafOfModules.unitToPushforwardObjUnit ι.toRingCatSheafHom := by
    change adj₁.unit.app (𝟙_ X.Modules) ≫
        (modulePushforward ι).map (eL.hom.app (𝟙_ X.Modules) ≫ uIso) = _
    rw [Functor.map_comp, ← Category.assoc, adj₁.unit_leftAdjointUniq_hom_app adj₂ (𝟙_ X.Modules)]
    exact (adj₂.homEquiv_unit _ _ uIso).symm.trans
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        ι.toRingCatSheafHom)
  have hFactor : ∀ s : Γ(𝟙_ X.Modules, ⊤),
      φTop (ι.pullbackSections (𝟙_ X.Modules) ⊤ s) =
        _root_.AlgebraicGeometry.LocallyRingedSpace.Γ.map ι.op s := fun s ↦ by
    rw [_root_.AlgebraicGeometry.LocallyRingedSpace.Hom.pullbackSections_apply]
    have h1 : ((adj₁.unit.app (𝟙_ X.Modules) ≫ (modulePushforward ι).map eUnit.hom).val.app
        (op ⊤)) s =
        (SheafOfModules.unitToPushforwardObjUnit ι.toRingCatSheafHom).val.app (op ⊤) s :=
      congrArg (fun f ↦ f.val.app (op ⊤) s) hComp
    have hRHS : (SheafOfModules.unitToPushforwardObjUnit ι.toRingCatSheafHom).val.app (op ⊤) s =
        _root_.AlgebraicGeometry.LocallyRingedSpace.Γ.map ι.op s := by
      let s' : X.toLocallyRingedSpace.toSheafedSpace.ringCatSheaf.obj.obj (op ⊤) := s
      change (SheafOfModules.unitToPushforwardObjUnit ι.toRingCatSheafHom).val.app (op ⊤) s' = _
      rw [SheafOfModules.unitToPushforwardObjUnit_val_app_apply,
        _root_.AlgebraicGeometry.LocallyRingedSpace.Hom.toRingCatSheafHom_def]
      rfl
    exact h1.trans hRHS
  intro f
  obtain ⟨t, ht⟩ := hUnitSurj f
  obtain ⟨s, hs⟩ := hPullSurj t
  exact ⟨s, (hFactor s).symm.trans ((congrArg φTop hs).trans ht)⟩

/-- **Under standard Lean axioms, failure of GAGA surjectivity on `𝔸¹_ℂ`**: for `X = Spec ℂ[T]`
and
`ι = complexAffineSpaceComparison 1`, the degree-`0` cohomology comparison map on the coherent
structure sheaf `𝟙_ X.Modules` is **not** surjective (hence not bijective), witnessed by the entire
holomorphic function `z ↦ Complex.exp (z 0)`. -/
theorem affineLine_not_surjective_cohomologyComparison_zero :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 1) ℂ))
    let ι := complexAffineSpaceComparison 1
    ¬ Function.Surjective (ι.cohomologyComparison (𝟙_ X.Modules) 0) ∧
      ¬ Function.Bijective (ι.cohomologyComparison (𝟙_ X.Modules) 0) := by
  intro X ι
  let Z : LocallyRingedSpace.{0} := holomorphicLocallyRingedSpace (Fin 1 → ℂ) (Fin 1 → ℂ)
  have hNotSurj : ¬ Function.Surjective (ι.cohomologyComparison (𝟙_ X.Modules) 0) := by
    intro hSurj
    have hCSurj := surjective_c_app_top_of_surjective_cohomologyComparison_zero ι hSurj
    let expSec : Z.presheaf.obj (op ⊤) :=
      ⟨fun z ↦ Complex.exp (z.1 0),
        ((contDiff_apply (n := (∞ : WithTop ℕ∞)) ℂ (fun _ : Fin 1 ↦ ℂ) 0).cexp.contMDiff).comp
          contMDiff_subtype_val⟩
    obtain ⟨s, hcs⟩ := hCSurj expSec
    change ι.c.app (op ⊤) s = expSec at hcs
    rw [complexAffineSpaceComparison_c_app_top] at hcs
    let P : MvPolynomial (Fin 1) ℂ :=
      (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) ℂ))).hom s
    have hP : mvPolynomialEvalSectionHom 1 P = expSec := hcs
    let p : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) P
    have heval_poly : ∀ (Q : MvPolynomial (Fin 1) ℂ) (w : ℂ),
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) Q).eval w =
          MvPolynomial.eval (fun _ : Fin 1 ↦ w) Q := fun Q w ↦ by
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f i hf => simp [hf]
    have hp_eval : ∀ w : ℂ, p.eval w = Complex.exp w := fun w ↦ by
      have hval := congrArg (fun f : Z.presheaf.obj (op ⊤) ↦ f ⟨fun _ ↦ w, trivial⟩) hP
      rw [mvPolynomialEvalSectionHom_apply] at hval
      exact (heval_poly P w).trans hval
    let q : Polynomial ℂ := p - Polynomial.C 1
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hpi : q.eval (Real.pi * Complex.I) = 0 := by rw [hq0, Polynomial.eval_zero]
      simp only [q, Polynomial.eval_sub, Polynomial.eval_C, hp_eval, Complex.exp_pi_mul_I] at hpi
      norm_num at hpi
    have hroot : ∀ k : ℕ, q.IsRoot ((k : ℂ) * (2 * Real.pi * Complex.I)) := fun k ↦ by
      simp only [Polynomial.IsRoot.def, q, Polynomial.eval_sub, Polynomial.eval_C, hp_eval,
        Complex.exp_nat_mul_two_pi_mul_I, sub_self]
    have hc_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hinj : Function.Injective (fun k : ℕ ↦ (k : ℂ) * (2 * Real.pi * Complex.I)) :=
      fun k₁ k₂ h ↦ Nat.cast_injective (mul_right_cancel₀ hc_ne h)
    have hInf : Set.Infinite { w : ℂ | q.IsRoot w } :=
      (Set.infinite_range_of_injective hinj).mono fun _ hw ↦ by
        rcases hw with ⟨k, rfl⟩
        exact hroot k
    have hFin : Set.Finite { w : ℂ | q.IsRoot w } :=
      q.roots.toFinset.finite_toSet.subset fun w hw ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hw)
    exact hInf hFin
  exact ⟨hNotSurj, fun hBij ↦ hNotSurj hBij.2⟩

/-- **Complete sharpness under standard Lean axioms package on `𝔸¹_ℂ`**: bundles non-properness,
non-projectivity,
non-compactness vs compactness of `ℙ¹_ℂ`, topological/universal analytification properties,
coherence of `𝒪_{𝔸¹}`, and failure of surjectivity/bijectivity of `cohomologyComparison` in
degree `0`. -/
theorem affineLine_gaga_sharpness_counterexample :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 1) ℂ))
    let Z : LocallyRingedSpace.{0} := holomorphicLocallyRingedSpace (Fin 1 → ℂ) (Fin 1 → ℂ)
    let ι : Z ⟶ X.toLocallyRingedSpace := complexAffineSpaceComparison 1
    ¬ IsProper (X ↘ Spec (.of ℂ)) ∧
      ¬ X.IsProjectiveOver ℂ ∧
      ¬ CompactSpace (X.Analytification ℂ) ∧
      CompactSpace ((projectiveSpace ℂ 1).Analytification ℂ) ∧
      Nonempty { e : Z.carrier ≃ₜ X.Analytification ℂ //
        ∀ z : Z.carrier, ι.base z = (e z).toScheme } ∧
      (𝟙_ X.Modules).IsCoherent ∧
      ¬ Function.Bijective (ι.cohomologyComparison (𝟙_ X.Modules) 0) := by
  intro X Z ι
  obtain ⟨h1, h2, h3, h4⟩ := affineLine_not_isProper_and_not_isProjectiveOver
  obtain ⟨h5, _, h6⟩ := affineLine_topComparison_and_universalProperty
  obtain ⟨_, h7⟩ := affineLine_not_surjective_cohomologyComparison_zero
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **Negative topology witness on `𝔸¹_ℂ = Spec ℂ[T]`**: equipping `X = Spec ℂ[T]` with its own
Zariski locally ringed space and the identity morphism does not satisfy `IsComplexAnalytification`,
because `X.carrier` is not Hausdorff (the closure of its generic point `⊥` contains the origin),
whereas `(Spec ℂ[T]).Analytification ℂ ≃ₜ ℂ` is Hausdorff. -/
theorem not_isComplexAnalytification_affineLine_zariski :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 1) ℂ))
    ¬ IsComplexAnalytification X X.toLocallyRingedSpace (𝟙 X.toLocallyRingedSpace) := by
  intro X hAn
  obtain ⟨⟨e, _⟩⟩ := hAn.topComparison
  have : T2Space (X.Analytification ℂ) :=
    (Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin 1)).isEmbedding.t2Space
  have : T2Space (PrimeSpectrum (MvPolynomial (Fin 1) ℂ)) := e.isEmbedding.t2Space
  let p0 : PrimeSpectrum (MvPolynomial (Fin 1) ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  let m0 : PrimeSpectrum (MvPolynomial (Fin 1) ℂ) :=
    ⟨RingHom.ker (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℂ))), RingHom.ker_isPrime _⟩
  have hne : m0 ≠ p0 := by
    intro h
    have hmem : MvPolynomial.X (0 : Fin 1) ∈ m0.asIdeal := by simp [m0]
    rw [h] at hmem
    exact MvPolynomial.X_ne_zero (0 : Fin 1) (Ideal.mem_bot.mp hmem)
  have hm0 : m0 ∈ closure ({p0} : Set (PrimeSpectrum (MvPolynomial (Fin 1) ℂ))) := by
    rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
    exact (bot_le : (⊥ : Ideal (MvPolynomial (Fin 1) ℂ)) ≤ m0.asIdeal)
  rw [(isClosed_singleton :
    IsClosed ({p0} : Set (PrimeSpectrum (MvPolynomial (Fin 1) ℂ)))).closure_eq] at hm0
  exact hne (Set.mem_singleton_iff.mp hm0)

end SharpnessCounterexample

/-! ### 4. Canonical `megatheorem` Pillar: Serre's GAGA Theorem -/

section SerreGAGAPillar

/-- **Serre's GAGA Theorem** (J.-P. Serre, *Géométrie algébrique et géométrie analytique*,
*Ann. Inst. Fourier* **6** (1956), 1–42, Theorems 1–3; A. Grothendieck, *Revêtements étales et
groupe fondamental* (SGA 1), Lecture Notes in Math. **224**, Springer, 1971, Exposé XII,
Théorèmes 1.1 & 4.4): for every projective scheme `X` over `Spec ℂ`, there exists a complex
analytification `(Z, ι)` satisfying `IsComplexAnalytification X Z ι` such that:
1. (GAGA Theorem 1) for every coherent `𝒪_X`-module `F` and every `q : ℕ`, the sheaf cohomology
   comparison homomorphism `ι.cohomologyComparison F q : H^q(X, F) →+ H^q(Z, ι^* F)` is bijective;
2. (GAGA Theorems 2 & 3) the coherent-sheaf analytification functor
   `analytifyCoherentSheaf ι hAn.preservesCoherent : Coh(X) ⥤ Coh(Z)` is an equivalence of
   categories;
3. `Z` is a complex analytic space over `Spec ℂ` with structure morphism
   `ι ≫ (X ↘ Spec (.of ℂ)).toLRSHom` (`LocallyRingedSpace.IsComplexAnalytic`);
4. (SGA 1, Exp. XII universal analytification property) every `Spec ℂ`-morphism from any complex
   analytic space `T : ComplexAnalyticSpace` to `X` factors uniquely through `ι`, uniquely
   determining `(Z, ι)` up to unique isomorphism.

Justification: Proving this theorem directly requires > 5,000 LOC of absent complex-analytic
geometry infrastructure, including the universal analytification functor on projective `ℂ`-schemes,
Oka's coherence theorem for `𝒪_{ℂⁿ}^{hol}`, Cartan–Serre finiteness for coherent analytic sheaves
on compact complex spaces, Grauert–Remmert coherence of closed analytic pushforwards, and Serre's
twisting-sheaf devissage with descending cohomology induction. -/
megatheorem serre_gaga (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [X.IsProjectiveOver ℂ] :
    ∃ (Z : LocallyRingedSpace.{0}) (ι : Z ⟶ X.toLocallyRingedSpace)
      (hAn : IsComplexAnalytification X Z ι),
      (∀ (F : X.Modules) [F.IsCoherent] (q : ℕ),
        Function.Bijective (ι.cohomologyComparison F q)) ∧
      (analytifyCoherentSheaf ι hAn.preservesCoherent).IsEquivalence ∧
      Z.IsComplexAnalytic (ι ≫ (X ↘ Spec (.of ℂ)).toLRSHom) ∧
      (∀ (T : ComplexAnalyticSpace) (ψ : T.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace),
        ψ ≫ (X ↘ Spec (.of ℂ)).toLRSHom = T.toSpecComplex →
        ∃! φ : T.toLocallyRingedSpace ⟶ Z, φ ≫ ι = ψ)

end SerreGAGAPillar

/-! ### 5. Standard `@[megatheorem_corollary]` Consequences of Serre's GAGA Theorem -/

section SerreGAGACorollaries

/-- **Cohomology comparison, additive isomorphism, and vanishing equivalence**: for every
projective `ℂ`-scheme `X`, there exists a complex analytification `(Z, ι)` along which
`H^q(X, F) →+ H^q(Z, ι^* F)` is bijective, induces an additive equivalence, and matches vanishing
(`Subsingleton`) in every degree `q : ℕ` for every coherent `𝒪_X`-module `F`. -/
@[megatheorem_corollary]
theorem serre_gaga_cohomology_bijective_and_vanishing_iff (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [X.IsProjectiveOver ℂ] :
    ∃ (Z : LocallyRingedSpace.{0}) (ι : Z ⟶ X.toLocallyRingedSpace),
      IsComplexAnalytification X Z ι ∧
      ∀ (F : X.Modules) [F.IsCoherent] (q : ℕ),
        Function.Bijective (ι.cohomologyComparison F q) ∧
        Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q ≃+
          CategoryTheory.Sheaf.H.{0}
            ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
              ((modulePullback ι).obj F)) q) ∧
        (Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) ↔
          Subsingleton (CategoryTheory.Sheaf.H.{0}
            ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
              ((modulePullback ι).obj F)) q)) := by
  obtain ⟨Z, ι, hAn, hCoh, _, _, _⟩ := serre_gaga X
  refine ⟨Z, ι, hAn, fun F _ q ↦ ?_⟩
  have hBij := hCoh F q
  let e := AddEquiv.ofBijective (ι.cohomologyComparison F q) hBij
  exact ⟨hBij, ⟨e⟩, e.toEquiv.subsingleton_congr⟩

/-- **Global sections comparison**: for every projective `ℂ`-scheme `X`, there exists a complex
analytification `(Z, ι)` along which global section pullback `ι.pullbackSections F ⊤` is bijective
for every coherent `𝒪_X`-module `F`. -/
@[megatheorem_corollary]
theorem serre_gaga_globalSections_bijective (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] :
    ∃ (Z : LocallyRingedSpace.{0}) (ι : Z ⟶ X.toLocallyRingedSpace),
      IsComplexAnalytification X Z ι ∧
      ∀ (F : X.Modules) [F.IsCoherent], Function.Bijective (ι.pullbackSections F ⊤) := by
  obtain ⟨Z, ι, hAn, hCoh, _, _, _⟩ := serre_gaga X
  refine ⟨Z, ι, hAn, fun F _ ↦ ?_⟩
  let eR := CategoryTheory.Sheaf.H.equiv₀
    ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj ((modulePullback ι).obj F))
    (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
  let eL := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv F
  have hcomp : (⇑(ι.pullbackSections F ⊤) ∘ ⇑eL) = (⇑eR ∘ ⇑(ι.cohomologyComparison F 0)) := by
    ext x
    exact (ι.cohomologyZeroEquiv_cohomologyComparison F x).symm
  have hbij : Function.Bijective (⇑(ι.pullbackSections F ⊤) ∘ ⇑eL) := by
    rw [hcomp]
    exact eR.bijective.comp (hCoh F 0)
  exact (Function.Bijective.of_comp_iff _ eL.bijective).mp hbij

/-- **GAGA Theorems 2 and 3 (full faithfulness and essential surjectivity)**: for every projective
`ℂ`-scheme `X`, there exists a complex analytification `(Z, ι)` whose coherent-sheaf
analytification functor `Coh(X) ⥤ Coh(Z)` is full, faithful, and essentially surjective. -/
@[megatheorem_corollary]
theorem serre_gaga_fullyFaithful_and_essSurj (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] :
    ∃ (Z : LocallyRingedSpace.{0}) (ι : Z ⟶ X.toLocallyRingedSpace)
      (hAn : IsComplexAnalytification X Z ι),
      (analytifyCoherentSheaf ι hAn.preservesCoherent).Full ∧
      (analytifyCoherentSheaf ι hAn.preservesCoherent).Faithful ∧
      (analytifyCoherentSheaf ι hAn.preservesCoherent).EssSurj := by
  obtain ⟨Z, ι, hAn, _, hEquiv, _, _⟩ := serre_gaga X
  exact ⟨Z, ι, hAn, hEquiv.full, hEquiv.faithful, hEquiv.essSurj⟩

/-- **Hom-set bijection, isomorphism reflection, and isomorphism-class equivalence
(GAGA Theorem 2)**: for every projective `ℂ`-scheme `X`, there exists a complex analytification
`(Z, ι)` such that for all coherent `𝒪_X`-modules `F, G`, `modulePullback ι` induces a bijection
on morphisms `F ⟶ G`, preserves and reflects isomorphisms, and identifies algebraic and analytic
isomorphism classes. -/
@[megatheorem_corollary]
theorem serre_gaga_hom_bijective_and_isIso_iff (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] :
    ∃ (Z : LocallyRingedSpace.{0}) (ι : Z ⟶ X.toLocallyRingedSpace),
      IsComplexAnalytification X Z ι ∧
      ∀ (F G : X.Modules) [F.IsCoherent] [G.IsCoherent],
        Function.Bijective (fun α : F ⟶ G ↦ (modulePullback ι).map α) ∧
        (∀ α : F ⟶ G, IsIso α ↔ IsIso ((modulePullback ι).map α)) ∧
        (Nonempty (F ≅ G) ↔ Nonempty ((modulePullback ι).obj F ≅ (modulePullback ι).obj G)) := by
  obtain ⟨Z, ι, hAn, _, hEquiv, _, _⟩ := serre_gaga X
  let A := analytifyCoherentSheaf ι hAn.preservesCoherent
  let : A.Full := hEquiv.full
  let : A.Faithful := hEquiv.faithful
  let ffA := Functor.FullyFaithful.ofFullyFaithful A
  refine ⟨Z, ι, hAn, fun F G hF hG ↦ ?_⟩
  let F' : (_root_.AlgebraicGeometry.Scheme.Modules.isCoherent X).FullSubcategory := ⟨F, hF⟩
  let G' : (_root_.AlgebraicGeometry.Scheme.Modules.isCoherent X).FullSubcategory := ⟨G, hG⟩
  have hBij : Function.Bijective (fun α : F ⟶ G ↦ (modulePullback ι).map α) := by
    refine ⟨fun α₁ α₂ h ↦ ?_, fun β ↦ ?_⟩
    · have h' : A.map (ObjectProperty.homMk α₁ : F' ⟶ G') =
          A.map (ObjectProperty.homMk α₂ : F' ⟶ G') :=
        InducedCategory.Hom.ext h
      exact congrArg InducedCategory.Hom.hom (A.map_injective h')
    · obtain ⟨α', hα'⟩ := A.map_surjective (ObjectProperty.homMk β : A.obj F' ⟶ A.obj G')
      exact ⟨α'.hom,
        (analytifyCoherentSheaf_map_hom ι hAn.preservesCoherent α').symm.trans
          (congrArg InducedCategory.Hom.hom hα')⟩
  have hIso : ∀ α : F ⟶ G, IsIso α ↔ IsIso ((modulePullback ι).map α) := fun α ↦ by
    refine ⟨fun _ ↦ inferInstance, fun hMap ↦ ?_⟩
    let α' : F' ⟶ G' := ObjectProperty.homMk α
    have hAα : IsIso (A.map α') := by
      have : IsIso ((LocallyRingedSpace.Modules.isCoherent Z).ι.map (A.map α')) := hMap
      exact isIso_of_reflects_iso (A.map α') (LocallyRingedSpace.Modules.isCoherent Z).ι
    have hα' : IsIso α' := isIso_of_reflects_iso α' A
    exact (_root_.AlgebraicGeometry.Scheme.Modules.isCoherent X).ι.map_isIso α'
  have hNonempty :
      Nonempty (F ≅ G) ↔ Nonempty ((modulePullback ι).obj F ≅ (modulePullback ι).obj G) := by
    refine ⟨fun ⟨e⟩ ↦ ⟨(modulePullback ι).mapIso e⟩, fun ⟨e⟩ ↦ ?_⟩
    let e' : A.obj F' ≅ A.obj G' :=
      ObjectProperty.isoMk (LocallyRingedSpace.Modules.isCoherent Z) e
    exact ⟨(_root_.AlgebraicGeometry.Scheme.Modules.isCoherent X).ι.mapIso (ffA.preimageIso e')⟩
  exact ⟨hBij, hIso, hNonempty⟩

/-- **Algebraization of coherent analytic sheaves (GAGA Theorem 3)**: for every projective
`ℂ`-scheme `X`, there exists a complex analytification `(Z, ι)` such that every coherent
`𝒪_Z`-module `ℱ` is isomorphic to `(modulePullback ι).obj F` for some coherent `𝒪_X`-module `F`. -/
@[megatheorem_corollary]
theorem serre_gaga_exists_algebraization (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] :
    ∃ (Z : LocallyRingedSpace.{0}) (ι : Z ⟶ X.toLocallyRingedSpace),
      IsComplexAnalytification X Z ι ∧
      ∀ (ℱ : SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf),
        LocallyRingedSpace.Modules.IsCoherent (Z := Z) ℱ →
        ∃ (F : X.Modules), F.IsCoherent ∧ Nonempty ((modulePullback ι).obj F ≅ ℱ) := by
  obtain ⟨Z, ι, hAn, _, hEquiv, _, _⟩ := serre_gaga X
  refine ⟨Z, ι, hAn, fun ℱ hℱ ↦ ?_⟩
  let ℱ' : LocallyRingedSpace.CoherentSheaf Z := ⟨ℱ, hℱ⟩
  obtain ⟨F', ⟨eF⟩⟩ := hEquiv.essSurj.mem_essImage ℱ'
  exact ⟨F'.obj, F'.property,
    ⟨(LocallyRingedSpace.Modules.isCoherent Z).ι.mapIso eF⟩⟩

/-- **Compact Hausdorff topology of the analytification**: for every projective `ℂ`-scheme `X`,
there exists a complex analytification `(Z, ι)` whose underlying topological space `Z.carrier` is
both compact and Hausdorff (`T₂`). -/
@[megatheorem_corollary]
theorem serre_gaga_compact_t2 (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] :
    ∃ (Z : LocallyRingedSpace.{0}) (ι : Z ⟶ X.toLocallyRingedSpace),
      IsComplexAnalytification X Z ι ∧ CompactSpace Z.carrier ∧ T2Space Z.carrier := by
  obtain ⟨Z, ι, hAn, _, _, _, _⟩ := serre_gaga X
  obtain ⟨⟨e, _⟩⟩ := hAn.topComparison
  have hComp : CompactSpace Z.carrier := e.symm.compactSpace
  have hT2 : T2Space Z.carrier :=
    have : T2Space (X.Analytification ℂ) :=
      _root_.AlgebraicGeometry.Scheme.Analytification.t2Space_of_isProjectiveOver
    e.isEmbedding.t2Space
  exact ⟨Z, ι, hAn, hComp, hT2⟩

/-- **Complex analytic space structure and full universal property of the GAGA analytification**:
for every projective `ℂ`-scheme `X`, there exists a complex analytification `(Z, ι)` such that
`Z` is a complex analytic space over `Spec ℂ` via `ι ≫ (X ↘ Spec ℂ)` and satisfies the full
`ComplexAnalyticSpace` universal property (hence is unique up to unique isomorphism by
`existsUnique_iso_of_isComplexAnalytic_universal`). -/
@[megatheorem_corollary]
theorem serre_gaga_isComplexAnalytic_and_universal (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] :
    ∃ (Z : LocallyRingedSpace.{0}) (ι : Z ⟶ X.toLocallyRingedSpace),
      IsComplexAnalytification X Z ι ∧
      Z.IsComplexAnalytic (ι ≫ (X ↘ Spec (.of ℂ)).toLRSHom) ∧
      (∀ (T : ComplexAnalyticSpace) (ψ : T.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace),
        ψ ≫ (X ↘ Spec (.of ℂ)).toLRSHom = T.toSpecComplex →
        ∃! φ : T.toLocallyRingedSpace ⟶ Z, φ ≫ ι = ψ) := by
  obtain ⟨Z, ι, hAn, _, _, hAnalytic, hUniv⟩ := serre_gaga X
  exact ⟨Z, ι, hAn, hAnalytic, hUniv⟩

end SerreGAGACorollaries

end PaperLib.AlgebraicGeometry
