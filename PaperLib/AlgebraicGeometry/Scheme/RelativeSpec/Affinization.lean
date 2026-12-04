module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Modules.Algebra.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange

import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.RelativeSpec.Equivalence

/-!
# Relative Affinization of Quasi-Compact Quasi-Separated Morphisms

For a quasi-compact and quasi-separated morphism of schemes `f : Y ⟶ S`, Grothendieck's
direct-image quasi-coherence theorem endows the direct-image structure algebra `f_* 𝒪_Y`
(`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebra`) with a quasi-coherent `𝒪_S`-module
carrier
(`PaperLib.AlgebraicGeometry.Scheme.Hom.instIsQuasicoherentPushforwardStructureAlgebraOfQcqs`,
packaged in `AlgebraicGeometry.Scheme.Hom.pushforwardAlgebra`). Applying the relative spectrum over
`S` yields the **relative affinization** factorization

`Y ⟶ affinization f ⟶ S`, `toAffinization f ≫ fromAffinization f = f`,

realizing `affinization f = Spec_S(f_* 𝒪_Y)` as the initial affine `S`-scheme receiving an
`S`-morphism from `Y` (and the affine part of the Stein factorization when `f` is proper).

We establish the chart description of `toAffinization f`, the isomorphism on direct-image
structure algebras over `S` (and on sections over preimages of opens of `S`), quasi-compactness,
quasi-separatedness, schematic and topological dominance (`(toAffinization f).ker = ⊥`), the
initial universal property against affine `S`-morphisms (`affinizationDesc f`,
`affinizationHomEquiv f`), functoriality over `S` (`affinizationMap f`), the affineness criterion
`IsIso (toAffinization f) ↔ IsAffineHom f`, idempotence on both factors, commutation with flat base
change (`affinizationPullbackFst`, `affinizationPullbackIso`), and separating positive and negative
witnesses over `Spec (.of ℚ)` using `𝔸(Unit; Spec (.of ℚ))` and `ℙ¹_ℚ`.

## Main declarations

* `PaperLib.AlgebraicGeometry.Scheme.Hom.affinization`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.fromAffinization`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.toAffinization`
* `PaperLib.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap_toAffinization`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.toAffinizationAppLERingEquiv`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.instIsIsoToAffinizationAppPreimage`
* `PaperLib.AlgebraicGeometry.Scheme.Hom.ker_toAffinization`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.instIsSchemeTheoreticallyDominantToAffinization`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.instIsDominantToAffinization`
* `PaperLib.AlgebraicGeometry.Scheme.Hom.affinizationDesc`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.affinization_hom_ext`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.affinizationHomEquiv`
* `PaperLib.AlgebraicGeometry.Scheme.Hom.affinizationMap`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.isIso_toAffinization_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.fromAffinizationAffinizationIso`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.toAffinizationAffinizationIso`
* `PaperLib.AlgebraicGeometry.Scheme.Hom.affinizationBaseChangeFst`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.affinizationPullbackFst`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.isPullback_affinizationPullbackFst`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.affinizationPullbackIso`
* `PaperLib.AlgebraicGeometry.not_isAffineHom_projectiveLine_rat`,
  `PaperLib.AlgebraicGeometry.not_isIso_toAffinization_projectiveLine_rat`,
  `PaperLib.AlgebraicGeometry.isIso_toAffinization_affineSpace_rat`,
  `PaperLib.AlgebraicGeometry.exists_nontrivial_not_isIso_toAffinization`,
  `PaperLib.AlgebraicGeometry.exists_nontrivial_isIso_toAffinization`
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry Polynomial
open TauCeti.AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry.Scheme.Hom

section Construction

variable {Y S : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- For a quasi-compact quasi-separated morphism `f : Y ⟶ S`, the underlying `𝒪_S`-module of the
direct-image structure algebra `f_* 𝒪_Y` is quasi-coherent. -/
scoped instance instIsQuasicoherentPushforwardStructureAlgebraOfQcqs :
    f.pushforwardStructureAlgebra.X.IsQuasicoherent :=
  inferInstanceAs (((Scheme.Modules.pushforward f).obj (𝟙_ Y.Modules)).IsQuasicoherent)

/-- The relative affinization `Spec_S(f_* 𝒪_Y)` of a quasi-compact quasi-separated morphism
`f : Y ⟶ S`, realized as the relative spectrum over `S` of the quasi-coherent direct-image
structure algebra `f.pushforwardStructureAlgebra` (`= f.pushforwardAlgebra.obj`). -/
@[expose]
noncomputable def affinization : Scheme.{u} :=
  f.pushforwardStructureAlgebra.relativeSpec

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.Scheme.Hom.affinization` in terms of
`f.pushforwardStructureAlgebra.relativeSpec`. -/
theorem affinization_def : affinization f = f.pushforwardStructureAlgebra.relativeSpec := rfl

/-- The affine structure projection `fromAffinization f : affinization f ⟶ S` from the relative
affinization of `f` to its base scheme `S`. -/
@[expose]
noncomputable def fromAffinization : affinization f ⟶ S :=
  f.pushforwardStructureAlgebra.relativeSpecToBase

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.Scheme.Hom.fromAffinization`. -/
theorem fromAffinization_def :
    fromAffinization f = f.pushforwardStructureAlgebra.relativeSpecToBase := rfl

/-- The structure projection `fromAffinization f : affinization f ⟶ S` is an affine morphism (and
hence quasi-compact, separated, and quasi-separated). -/
instance instIsAffineHomFromAffinization : IsAffineHom (fromAffinization f) :=
  CommMon.isAffineHom_relativeSpecToBase f.pushforwardStructureAlgebra

/-- Over any affine open `U` of `S`, the preimage `fromAffinization f ⁻¹ᵁ U.1` equals the open
range of the relative-spectrum chart `Spec Γ(f_* 𝒪_Y, U) ⟶ affinization f`. -/
theorem fromAffinization_preimage (U : S.AffineZariskiSite) :
    fromAffinization f ⁻¹ᵁ U.1 =
      (f.pushforwardStructureAlgebra.relativeSpecCover.f U).opensRange :=
  f.pushforwardStructureAlgebra.relativeSpecToBase_preimage U

/-- The canonical `S`-morphism `Y ⟶ affinization f` into the relative affinization, corresponding
under the universal property of relative `Spec` along `f` to the identity morphism of
`f_* 𝒪_Y`. -/
@[expose]
noncomputable def toAffinization : Y ⟶ affinization f :=
  CommMon.relativeSpecLift (𝟙 f.pushforwardStructureAlgebra)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.Scheme.Hom.toAffinization`. -/
theorem toAffinization_def :
    toAffinization f = CommMon.relativeSpecLift (𝟙 f.pushforwardStructureAlgebra) := rfl

/-- The canonical factorization `Y ⟶ affinization f ⟶ S` recovers `f`. -/
@[reassoc (attr := simp)]
theorem toAffinization_fromAffinization :
    toAffinization f ≫ fromAffinization f = f :=
  CommMon.relativeSpecLift_relativeSpecToBase (𝟙 f.pushforwardStructureAlgebra)

/-- Preimages of opens of `S` along `fromAffinization f` and then `toAffinization f` coincide
with preimages along `f`. -/
@[simp, grind =]
theorem toAffinization_preimage_fromAffinization (U : S.Opens) :
    toAffinization f ⁻¹ᵁ (fromAffinization f ⁻¹ᵁ U) = f ⁻¹ᵁ U := by
  rw [← (toAffinization f).comp_preimage, toAffinization_fromAffinization f]

/-- On the preimage `f ⁻¹ᵁ U` of any affine open `U` of `S`, the canonical morphism
`toAffinization f` factors through `(f ⁻¹ᵁ U).toSpecΓ` and the relative-spectrum chart over `U`. -/
@[reassoc]
theorem ι_toAffinization (U : S.AffineZariskiSite) :
    (f ⁻¹ᵁ U.toOpens).ι ≫ toAffinization f =
      (f ⁻¹ᵁ U.toOpens).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom
          (f.pushforwardStructureAlgebraSectionsRingEquiv U.toOpens).toRingHom) ≫
        f.pushforwardStructureAlgebra.relativeSpecCover.f U := by
  refine (CommMon.ι_relativeSpecLift (𝟙 f.pushforwardStructureAlgebra) U).trans ?_
  rw [CommMon.sectionsAlgHom_id]
  rfl

end Construction

section UniversalProperty

variable {Y S : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- Pulling back regular functions along `toAffinization f` over `S` coincides with the canonical
algebra-side unit isomorphism `(fromAffinization f)_* 𝒪_{affinization f} ≅ f_* 𝒪_Y` of the
relative spectrum `Spec_S(f_* 𝒪_Y)`. -/
theorem pushforwardStructureAlgebraMap_toAffinization :
    Scheme.Hom.pushforwardStructureAlgebraMap (toAffinization f)
        (toAffinization_fromAffinization f) =
      f.pushforwardStructureAlgebra.relativeSpecPushforwardIso.hom := by
  have h := CommMon.relativeSpecPushforwardIso_inv_pushforwardStructureAlgebraMap_relativeSpecLift
    (𝟙 f.pushforwardStructureAlgebra)
  exact (Iso.inv_comp_eq f.pushforwardStructureAlgebra.relativeSpecPushforwardIso).mp
    (h.trans (Category.id_comp _).symm)

/-- The `𝒪_S`-algebra morphism pulling back regular functions along `toAffinization f` is an
isomorphism in `CommMon S.Modules`. -/
instance instIsIsoPushforwardStructureAlgebraMapToAffinization :
    IsIso (Scheme.Hom.pushforwardStructureAlgebraMap (toAffinization f)
      (toAffinization_fromAffinization f)) := by
  rw [pushforwardStructureAlgebraMap_toAffinization]
  exact Iso.isIso_hom _

/-- For every open subset `U` of `S`, `toAffinization f` induces a ring isomorphism between regular
functions on `fromAffinization f ⁻¹ᵁ U` and regular functions on `f ⁻¹ᵁ U`. -/
@[expose]
noncomputable def toAffinizationAppLERingEquiv (U : S.Opens) :
    Γ(affinization f, fromAffinization f ⁻¹ᵁ U) ≃+* Γ(Y, f ⁻¹ᵁ U) :=
  ((fromAffinization f).pushforwardStructureAlgebraSectionsRingEquiv U).symm.trans
    ((CommMon.sectionsAlgEquiv
      (asIso (Scheme.Hom.pushforwardStructureAlgebraMap (toAffinization f)
        (toAffinization_fromAffinization f))) U).toRingEquiv.trans
      (f.pushforwardStructureAlgebraSectionsRingEquiv U))

/-- Definitional unfolding of
`PaperLib.AlgebraicGeometry.Scheme.Hom.toAffinizationAppLERingEquiv`. -/
theorem toAffinizationAppLERingEquiv_def (U : S.Opens) :
    toAffinizationAppLERingEquiv f U =
      ((fromAffinization f).pushforwardStructureAlgebraSectionsRingEquiv U).symm.trans
        ((CommMon.sectionsAlgEquiv
          (asIso (Scheme.Hom.pushforwardStructureAlgebraMap (toAffinization f)
            (toAffinization_fromAffinization f))) U).toRingEquiv.trans
          (f.pushforwardStructureAlgebraSectionsRingEquiv U)) :=
  rfl

/-- Applying `toAffinizationAppLERingEquiv f U` agrees with `(toAffinization f).appLE` on sections
over `fromAffinization f ⁻¹ᵁ U`. -/
@[simp, grind =]
theorem toAffinizationAppLERingEquiv_apply (U : S.Opens)
    (y : Γ(affinization f, fromAffinization f ⁻¹ᵁ U)) :
    toAffinizationAppLERingEquiv f U y =
      (toAffinization f).appLE (fromAffinization f ⁻¹ᵁ U) (f ⁻¹ᵁ U)
        (by rw [← (toAffinization f).comp_preimage, toAffinization_fromAffinization f]) y := by
  simp only [toAffinizationAppLERingEquiv, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    CommMon.sectionsAlgEquiv_apply, asIso_hom,
    Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply,
    RingEquiv.apply_symm_apply]

/-- For every open `U` of `S`, the section pullback `(toAffinization f).appLE` from
`fromAffinization f ⁻¹ᵁ U` to `f ⁻¹ᵁ U` is an isomorphism in `CommRingCat`. -/
instance instIsIsoToAffinizationAppLEPreimage (U : S.Opens) :
    IsIso ((toAffinization f).appLE (fromAffinization f ⁻¹ᵁ U) (f ⁻¹ᵁ U)
      (by rw [← (toAffinization f).comp_preimage, toAffinization_fromAffinization f])) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h : ⇑((toAffinization f).appLE (fromAffinization f ⁻¹ᵁ U) (f ⁻¹ᵁ U)
      (by rw [← (toAffinization f).comp_preimage, toAffinization_fromAffinization f])) =
      ⇑(toAffinizationAppLERingEquiv f U) := by
    funext y
    exact (toAffinizationAppLERingEquiv_apply f U y).symm
  rw [h]
  exact (toAffinizationAppLERingEquiv f U).bijective

/-- For every open `U` of `S` (and in particular every affine open `U` of `S`), the ring morphism
`(toAffinization f).app (fromAffinization f ⁻¹ᵁ U)` is an isomorphism in `CommRingCat`. -/
instance instIsIsoToAffinizationAppPreimage (U : S.Opens) :
    IsIso ((toAffinization f).app (fromAffinization f ⁻¹ᵁ U)) := by
  have hEq : toAffinization f ⁻¹ᵁ (fromAffinization f ⁻¹ᵁ U) = f ⁻¹ᵁ U :=
    toAffinization_preimage_fromAffinization f U
  have hApp : (toAffinization f).app (fromAffinization f ⁻¹ᵁ U) =
      (toAffinization f).appLE (fromAffinization f ⁻¹ᵁ U) (f ⁻¹ᵁ U) hEq.symm.le ≫
        Y.presheaf.map (eqToHom hEq).op := by
    rw [Scheme.Hom.appLE_map, eqToHom_op]
    exact Scheme.Hom.app_eq_appLE (toAffinization f)
  rw [hApp]
  exact IsIso.comp_isIso

/-- For every open `U` of `S`, `(toAffinization f).app (fromAffinization f ⁻¹ᵁ U)` is
bijective. -/
theorem bijective_toAffinization_app_preimage (U : S.Opens) :
    Function.Bijective ((toAffinization f).app (fromAffinization f ⁻¹ᵁ U)) :=
  ConcreteCategory.bijective_of_isIso ((toAffinization f).app (fromAffinization f ⁻¹ᵁ U))

/-- The canonical morphism `toAffinization f : Y ⟶ affinization f` is quasi-compact. -/
instance instQuasiCompactToAffinization : QuasiCompact (toAffinization f) := by
  apply MorphismProperty.of_postcomp (W := @QuasiCompact) (W' := @QuasiSeparated)
    (toAffinization f) (fromAffinization f)
  · infer_instance
  · rw [toAffinization_fromAffinization f]
    infer_instance

/-- The canonical morphism `toAffinization f : Y ⟶ affinization f` is quasi-separated. -/
instance instQuasiSeparatedToAffinization : QuasiSeparated (toAffinization f) := by
  suffices QuasiSeparated (toAffinization f ≫ fromAffinization f) from
    .of_comp (toAffinization f) (fromAffinization f)
  rw [toAffinization_fromAffinization f]
  infer_instance

/-- The ideal-sheaf kernel of `toAffinization f` vanishes identically. -/
@[simp, grind =]
theorem ker_toAffinization : (toAffinization f).ker = ⊥ := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : S.affineOpens ↦ ⟨fromAffinization f ⁻¹ᵁ U.1, U.2.preimage (fromAffinization f)⟩)
    (TopologicalSpace.IsOpenCover.comap (iSup_affineOpens_eq_top S) _) fun U ↦ ?_
  have hKer := (toAffinization f).ker_apply
    ⟨fromAffinization f ⁻¹ᵁ U.1, U.2.preimage (fromAffinization f)⟩
  rw [hKer, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  exact (bijective_toAffinization_app_preimage f U.1).1 (hx.trans (map_zero _).symm)

/-- The canonical morphism `toAffinization f : Y ⟶ affinization f` is scheme-theoretically
dominant (`(toAffinization f).ker = ⊥`). -/
instance instIsSchemeTheoreticallyDominantToAffinization :
    IsSchemeTheoreticallyDominant (toAffinization f) := ⟨ker_toAffinization f⟩

/-- The canonical morphism `toAffinization f : Y ⟶ affinization f` is topologically dominant (has
dense image in `affinization f`). -/
instance instIsDominantToAffinization : IsDominant (toAffinization f) := inferInstance

/-- **Initial universal property of relative affinization (descent morphism).** Given any affine
morphism `p : V ⟶ S` and a factorization `g ≫ p = f` through `V`, `affinizationDesc f g p hg` is
the induced `S`-morphism `affinization f ⟶ V` obtained by applying `CommMon.relativeSpecMap` to
function pullback along `g` followed by the relative-`Spec` counit `p.relativeSpecFunctionsToScheme`
on `(V, p)`. -/
@[expose]
noncomputable def affinizationDesc {V : Scheme.{u}} (g : Y ⟶ V) (p : V ⟶ S) [IsAffineHom p]
    (hg : g ≫ p = f) : affinization f ⟶ V :=
  CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap g hg) ≫
    p.relativeSpecFunctionsToScheme

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.Scheme.Hom.affinizationDesc`. -/
theorem affinizationDesc_def {V : Scheme.{u}} (g : Y ⟶ V) (p : V ⟶ S) [IsAffineHom p]
    (hg : g ≫ p = f) :
    affinizationDesc f g p hg =
      CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap g hg) ≫
        p.relativeSpecFunctionsToScheme :=
  rfl

/-- The descended morphism `affinizationDesc f g p hg` is an affine morphism. -/
instance instIsAffineHomAffinizationDesc {V : Scheme.{u}} (g : Y ⟶ V) (p : V ⟶ S) [IsAffineHom p]
    (hg : g ≫ p = f) : IsAffineHom (affinizationDesc f g p hg) := by
  have hComp : affinizationDesc f g p hg ≫ p = fromAffinization f :=
    (Category.assoc _ _ p).trans
      ((congrArg (CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap g hg) ≫ ·)
        p.relativeSpecFunctionsToScheme_comp).trans
        (CommMon.relativeSpecMap_relativeSpecToBase _))
  apply MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated)
    (affinizationDesc f g p hg) p
  · infer_instance
  · rw [hComp]
    infer_instance

/-- The descended morphism `affinizationDesc f g p hg : affinization f ⟶ V` lies over `S`. -/
@[reassoc (attr := simp)]
theorem affinizationDesc_fromAffinization {V : Scheme.{u}} (g : Y ⟶ V) (p : V ⟶ S)
    [IsAffineHom p] (hg : g ≫ p = f) :
    affinizationDesc f g p hg ≫ p = fromAffinization f :=
  (Category.assoc _ _ p).trans
    ((congrArg (CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap g hg) ≫ ·)
      p.relativeSpecFunctionsToScheme_comp).trans
      (CommMon.relativeSpecMap_relativeSpecToBase _))

/-- Precomposing `affinizationDesc f g p hg` with `toAffinization f` recovers `g`. -/
@[reassoc (attr := simp)]
theorem toAffinization_affinizationDesc {V : Scheme.{u}} (g : Y ⟶ V) (p : V ⟶ S)
    [IsAffineHom p] (hg : g ≫ p = f) :
    toAffinization f ≫ affinizationDesc f g p hg = g := by
  have h1 : (g ≫ inv p.relativeSpecFunctionsToScheme) ≫
      p.pushforwardStructureAlgebra.relativeSpecToBase = f := by
    rw [Category.assoc, ← Scheme.Hom.relativeSpecFunctionsToScheme_comp,
      IsIso.inv_hom_id_assoc, hg]
  have hCounit :
      Scheme.Hom.pushforwardStructureAlgebraMap p.relativeSpecFunctionsToScheme
        p.relativeSpecFunctionsToScheme_comp =
      p.pushforwardStructureAlgebra.relativeSpecPushforwardIso.inv := by
    let V_over : AffineSchemeOver S := MorphismProperty.Over.mk ⊤ p inferInstance
    have h := congrArg (ObjectProperty.ι _).map
      (congrArg Quiver.Hom.unop (affineFunctions_map_relativeSpecCounit_hom_app S V_over))
    simp only [ObjectProperty.ι_map, affineFunctions_map_unop_hom,
      relativeSpecUnit_inv_app_unop_hom] at h
    refine Eq.trans ?_ h
    congr 1
    exact (relativeSpecCounit_hom_app_left V_over).symm
  have hComp :
      Scheme.Hom.pushforwardStructureAlgebraMap g hg =
        p.pushforwardStructureAlgebra.relativeSpecPushforwardIso.inv ≫
          Scheme.Hom.pushforwardStructureAlgebraMap
            (g ≫ inv p.relativeSpecFunctionsToScheme) h1 := by
    have hc := Scheme.Hom.pushforwardStructureAlgebraMap_comp
      (g ≫ inv p.relativeSpecFunctionsToScheme) p.relativeSpecFunctionsToScheme
      h1 p.relativeSpecFunctionsToScheme_comp
    have hCongr : Scheme.Hom.pushforwardStructureAlgebraMap
        ((g ≫ inv p.relativeSpecFunctionsToScheme) ≫ p.relativeSpecFunctionsToScheme)
        (by rw [Category.assoc, p.relativeSpecFunctionsToScheme_comp, h1]) =
        Scheme.Hom.pushforwardStructureAlgebraMap g hg := by
      congr 1
      simp
    rw [← hCongr, hc, hCounit]
  have hLift : CommMon.relativeSpecLift (Scheme.Hom.pushforwardStructureAlgebraMap g hg) =
      g ≫ inv p.relativeSpecFunctionsToScheme := by
    rw [hComp]
    exact CommMon.relativeSpecLift_relativeSpecPushforwardIso_inv_comp _ h1
  have hStep : (CommMon.relativeSpecLift (𝟙 f.pushforwardStructureAlgebra) ≫
      CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap g hg)) ≫
      p.relativeSpecFunctionsToScheme = g := by
    rw [← CommMon.relativeSpecLift_comp, Category.comp_id, hLift,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact (Category.assoc (CommMon.relativeSpecLift (𝟙 f.pushforwardStructureAlgebra))
    (CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap g hg))
    p.relativeSpecFunctionsToScheme).symm.trans hStep

/-- **Uniqueness in the universal property of relative affinization.** Two `S`-morphisms from
`affinization f` into a scheme `V` separated (in particular, affine) over `S` coincide as soon as
their precompositions with `toAffinization f` coincide. -/
theorem affinization_hom_ext {V : Scheme.{u}} {h₁ h₂ : affinization f ⟶ V}
    (p : V ⟶ S) [IsSeparated p]
    (hh₁ : h₁ ≫ p = fromAffinization f) (hh₂ : h₂ ≫ p = fromAffinization f)
    (ht : toAffinization f ≫ h₁ = toAffinization f ≫ h₂) : h₁ = h₂ :=
  TauCeti.ext_of_isSchemeTheoreticallyDominant (toAffinization f) p (hh₁.trans hh₂.symm) ht

/-- Any `S`-morphism `h : affinization f ⟶ V` into an affine `S`-scheme `(V, p)` satisfying
`toAffinization f ≫ h = g` equals `affinizationDesc f g p hg`. -/
theorem eq_affinizationDesc {V : Scheme.{u}} {g : Y ⟶ V} (p : V ⟶ S) [IsAffineHom p]
    (hg : g ≫ p = f) {h : affinization f ⟶ V} (hh : h ≫ p = fromAffinization f)
    (ht : toAffinization f ≫ h = g) :
    h = affinizationDesc f g p hg :=
  affinization_hom_ext f p hh (affinizationDesc_fromAffinization f g p hg)
    (ht.trans (toAffinization_affinizationDesc f g p hg).symm)

/-- **Initial universal property of relative affinization (bundled bijection).** For any affine
morphism `p : V ⟶ S`, precomposition with `toAffinization f` defines a bijection between
`S`-morphisms `affinization f ⟶ V` and `S`-morphisms `Y ⟶ V`. -/
@[expose]
noncomputable def affinizationHomEquiv {V : Scheme.{u}} (p : V ⟶ S) [IsAffineHom p] :
    {h : affinization f ⟶ V // h ≫ p = fromAffinization f} ≃ {g : Y ⟶ V // g ≫ p = f} where
  toFun h :=
    ⟨toAffinization f ≫ h.1, by rw [Category.assoc, h.2, toAffinization_fromAffinization f]⟩
  invFun g := ⟨affinizationDesc f g.1 p g.2, affinizationDesc_fromAffinization f g.1 p g.2⟩
  left_inv h := Subtype.ext <| affinization_hom_ext f p
    (affinizationDesc_fromAffinization f _ p _) h.2
    (toAffinization_affinizationDesc f _ p _)
  right_inv g := Subtype.ext <| toAffinization_affinizationDesc f g.1 p g.2

/-- Evaluating `affinizationHomEquiv f p` precomposes with `toAffinization f`. -/
theorem affinizationHomEquiv_apply {V : Scheme.{u}} (p : V ⟶ S) [IsAffineHom p]
    (h : {h : affinization f ⟶ V // h ≫ p = fromAffinization f}) :
    affinizationHomEquiv f p h =
      ⟨toAffinization f ≫ h.1, by rw [Category.assoc, h.2, toAffinization_fromAffinization f]⟩ :=
  rfl

/-- The underlying morphism of `affinizationHomEquiv f p h` is `toAffinization f ≫ h.1`. -/
@[simp, grind =]
theorem affinizationHomEquiv_apply_coe {V : Scheme.{u}} (p : V ⟶ S) [IsAffineHom p]
    (h : {h : affinization f ⟶ V // h ≫ p = fromAffinization f}) :
    (affinizationHomEquiv f p h).1 = toAffinization f ≫ h.1 :=
  rfl

/-- Evaluating `(affinizationHomEquiv f p).symm` produces the descended morphism
`affinizationDesc f`. -/
theorem affinizationHomEquiv_symm_apply {V : Scheme.{u}} (p : V ⟶ S) [IsAffineHom p]
    (g : {g : Y ⟶ V // g ≫ p = f}) :
    (affinizationHomEquiv f p).symm g =
      ⟨affinizationDesc f g.1 p g.2, affinizationDesc_fromAffinization f g.1 p g.2⟩ :=
  rfl

/-- The underlying morphism of `(affinizationHomEquiv f p).symm g` is
`affinizationDesc f g.1 p g.2`. -/
@[simp, grind =]
theorem affinizationHomEquiv_symm_apply_coe {V : Scheme.{u}} (p : V ⟶ S) [IsAffineHom p]
    (g : {g : Y ⟶ V // g ≫ p = f}) :
    ((affinizationHomEquiv f p).symm g).1 = affinizationDesc f g.1 p g.2 :=
  rfl

end UniversalProperty

section FunctorialityAndIdempotence

variable {Y Y' Y'' S : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- **Functoriality of relative affinization over `S`.** An `S`-morphism `u : Y ⟶ Y'` between
quasi-compact quasi-separated `S`-schemes induces a canonical `S`-morphism
`affinizationMap f f' u hu : affinization f ⟶ affinization f'`. -/
@[expose]
noncomputable def affinizationMap (f' : Y' ⟶ S) [QuasiCompact f'] [QuasiSeparated f']
    (u : Y ⟶ Y') (hu : u ≫ f' = f) : affinization f ⟶ affinization f' :=
  affinizationDesc f (u ≫ toAffinization f') (fromAffinization f')
    (by rw [Category.assoc, toAffinization_fromAffinization f', hu])

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.Scheme.Hom.affinizationMap`. -/
theorem affinizationMap_def (f' : Y' ⟶ S) [QuasiCompact f'] [QuasiSeparated f']
    (u : Y ⟶ Y') (hu : u ≫ f' = f) :
    affinizationMap f f' u hu =
      affinizationDesc f (u ≫ toAffinization f') (fromAffinization f')
        (by rw [Category.assoc, toAffinization_fromAffinization f', hu]) :=
  rfl

/-- The induced morphism `affinizationMap f f' u hu` is an affine morphism. -/
instance instIsAffineHomAffinizationMap (f' : Y' ⟶ S) [QuasiCompact f'] [QuasiSeparated f']
    (u : Y ⟶ Y') (hu : u ≫ f' = f) : IsAffineHom (affinizationMap f f' u hu) :=
  instIsAffineHomAffinizationDesc f _ _ _

/-- The induced morphism `affinizationMap f f' u hu` lies over `S`. -/
@[reassoc (attr := simp)]
theorem affinizationMap_fromAffinization (f' : Y' ⟶ S) [QuasiCompact f'] [QuasiSeparated f']
    (u : Y ⟶ Y') (hu : u ≫ f' = f) :
    affinizationMap f f' u hu ≫ fromAffinization f' = fromAffinization f :=
  affinizationDesc_fromAffinization f _ _ _

/-- The induced morphism `affinizationMap f f' u hu` commutes with `toAffinization`. -/
@[reassoc (attr := simp)]
theorem toAffinization_affinizationMap (f' : Y' ⟶ S) [QuasiCompact f'] [QuasiSeparated f']
    (u : Y ⟶ Y') (hu : u ≫ f' = f) :
    toAffinization f ≫ affinizationMap f f' u hu = u ≫ toAffinization f' :=
  toAffinization_affinizationDesc f _ _ _

/-- Uniqueness characterization of `affinizationMap f f' u hu`. -/
theorem eq_affinizationMap (f' : Y' ⟶ S) [QuasiCompact f'] [QuasiSeparated f']
    (u : Y ⟶ Y') (hu : u ≫ f' = f) {h : affinization f ⟶ affinization f'}
    (hh : h ≫ fromAffinization f' = fromAffinization f)
    (ht : toAffinization f ≫ h = u ≫ toAffinization f') :
    h = affinizationMap f f' u hu :=
  eq_affinizationDesc f (fromAffinization f') _ hh ht

/-- `affinizationMap f f' u hu` coincides with `CommMon.relativeSpecMap` of the function-algebra
pullback morphism induced by `u`. -/
theorem affinizationMap_eq_relativeSpecMap (f' : Y' ⟶ S) [QuasiCompact f'] [QuasiSeparated f']
    (u : Y ⟶ Y') (hu : u ≫ f' = f) :
    affinizationMap f f' u hu =
      CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap u hu) := by
  refine affinization_hom_ext f (fromAffinization f')
    (affinizationMap_fromAffinization f f' u hu)
    (CommMon.relativeSpecMap_relativeSpecToBase _) ?_
  have h0 : toAffinization f ≫ affinizationMap f f' u hu = u ≫ toAffinization f' :=
    toAffinization_affinizationMap f f' u hu
  have h1 : CommMon.relativeSpecLift (𝟙 f.pushforwardStructureAlgebra) ≫
      CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraMap u hu) =
      CommMon.relativeSpecLift (Scheme.Hom.pushforwardStructureAlgebraMap u hu) := by
    rw [← CommMon.relativeSpecLift_comp, Category.comp_id]
  have h2 : u ≫ CommMon.relativeSpecLift (𝟙 f'.pushforwardStructureAlgebra) =
      CommMon.relativeSpecLift (Scheme.Hom.pushforwardStructureAlgebraMap u hu) := by
    rw [← CommMon.relativeSpecLift_comp_pushforwardStructureAlgebraMap u hu
      (𝟙 f'.pushforwardStructureAlgebra), Category.id_comp]
  exact h0.trans (h2.trans h1.symm)

/-- Relative affinization preserves identity `S`-morphisms. -/
@[simp, grind =]
theorem affinizationMap_id :
    affinizationMap f f (𝟙 Y) (Category.id_comp f) = 𝟙 (affinization f) := by
  rw [affinizationMap_eq_relativeSpecMap, Scheme.Hom.pushforwardStructureAlgebraMap_id,
    CommMon.relativeSpecMap_id]
  rfl

/-- Relative affinization preserves composition of `S`-morphisms. -/
@[reassoc (attr := simp)]
theorem affinizationMap_comp (f' : Y' ⟶ S) [QuasiCompact f'] [QuasiSeparated f']
    (f'' : Y'' ⟶ S) [QuasiCompact f''] [QuasiSeparated f'']
    (u : Y ⟶ Y') (hu : u ≫ f' = f) (v : Y' ⟶ Y'') (hv : v ≫ f'' = f') :
    affinizationMap f f' u hu ≫ affinizationMap f' f'' v hv =
      affinizationMap f f'' (u ≫ v) (by rw [Category.assoc, hv, hu]) := by
  refine affinization_hom_ext f (fromAffinization f'')
    (by rw [Category.assoc, affinizationMap_fromAffinization, affinizationMap_fromAffinization])
    (affinizationMap_fromAffinization f f'' (u ≫ v) _) ?_
  rw [← Category.assoc, toAffinization_affinizationMap, Category.assoc,
    toAffinization_affinizationMap, toAffinization_affinizationMap, Category.assoc]

/-- When `f : Y ⟶ S` is an affine morphism, the canonical morphism `toAffinization f` is an
isomorphism of schemes. -/
instance instIsIsoToAffinizationOfIsAffineHom [IsAffineHom f] : IsIso (toAffinization f) := by
  refine ⟨⟨affinizationDesc f (𝟙 Y) f (Category.id_comp f),
    toAffinization_affinizationDesc f (𝟙 Y) f (Category.id_comp f), ?_⟩⟩
  refine affinization_hom_ext f (fromAffinization f)
    (by rw [Category.assoc, toAffinization_fromAffinization f,
      affinizationDesc_fromAffinization f])
    (Category.id_comp _) ?_
  rw [← Category.assoc, toAffinization_affinizationDesc f, Category.id_comp, Category.comp_id]

/-- **Characterization of affine morphisms via relative affinization.** A quasi-compact
quasi-separated morphism `f : Y ⟶ S` is affine if and only if
`toAffinization f : Y ⟶ affinization f` is an isomorphism of schemes. -/
@[grind =]
theorem isIso_toAffinization_iff : IsIso (toAffinization f) ↔ IsAffineHom f where
  mp _ := by
    rw [← toAffinization_fromAffinization f]
    infer_instance
  mpr _ := inferInstance

/-- **Idempotence on the affine factor.** Applying relative affinization to the affine projection
`fromAffinization f : affinization f ⟶ S` produces an isomorphism
`toAffinization (fromAffinization f) : affinization f ⟶ affinization (fromAffinization f)`. -/
instance instIsIsoToAffinizationFromAffinization : IsIso (toAffinization (fromAffinization f)) :=
  inferInstance

/-- Bundled idempotence isomorphism `affinization f ≅ affinization (fromAffinization f)`. -/
@[expose]
noncomputable def fromAffinizationAffinizationIso :
    affinization f ≅ affinization (fromAffinization f) :=
  asIso (toAffinization (fromAffinization f))

/-- Definitional unfolding of
`PaperLib.AlgebraicGeometry.Scheme.Hom.fromAffinizationAffinizationIso`. -/
theorem fromAffinizationAffinizationIso_def :
    fromAffinizationAffinizationIso f = asIso (toAffinization (fromAffinization f)) := rfl

/-- The forward morphism of `fromAffinizationAffinizationIso f` is
`toAffinization (fromAffinization f)`. -/
@[simp, grind =]
theorem fromAffinizationAffinizationIso_hom :
    (fromAffinizationAffinizationIso f).hom = toAffinization (fromAffinization f) := rfl

/-- The inverse of `fromAffinizationAffinizationIso f` commutes with the structure projections to
`S`. -/
@[reassoc (attr := simp)]
theorem fromAffinizationAffinizationIso_inv_fromAffinization :
    (fromAffinizationAffinizationIso f).inv ≫ fromAffinization f =
      fromAffinization (fromAffinization f) := by
  rw [Iso.inv_comp_eq, fromAffinizationAffinizationIso_hom, toAffinization_fromAffinization]

/-- **Idempotence on the dominant factor.** Applying relative affinization to the canonical
morphism `toAffinization f : Y ⟶ affinization f` over `affinization f` produces an isomorphism
`fromAffinization (toAffinization f) : affinization (toAffinization f) ⟶ affinization f`. -/
instance instIsIsoFromAffinizationToAffinization : IsIso (fromAffinization (toAffinization f)) := by
  let A := (toAffinization f).pushforwardStructureAlgebra
  let W : S.affineOpens → (affinization f).Opens := fun U ↦ fromAffinization f ⁻¹ᵁ U.1
  have hCover : ⨆ U : S.affineOpens, W U = ⊤ :=
    (fromAffinization f).iSup_preimage_eq_top (iSup_affineOpens_eq_top S)
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) _ hCover).mpr fun U ↦ ?_
  let V : (affinization f).AffineZariskiSite := ⟨W U, U.2.preimage (fromAffinization f)⟩
  have hpb := A.isPullback_relativeSpecCover V
  have hpb' := isPullback_morphismRestrict (fromAffinization (toAffinization f)) (W U)
  have hIsoApp : IsIso (A.toSectionsPresheaf.app (op V.1)) := by
    have hc := NatTrans.congr_app
      (toAffinization f).pushforwardStructureAlgebra_toSectionsPresheaf_comp (op V.1)
    rw [NatTrans.comp_app] at hc
    have hRhs : IsIso ((toAffinization f).c.app (op V.1)) :=
      instIsIsoToAffinizationAppPreimage f U.1
    rw [← hc] at hRhs
    exact IsIso.of_isIso_comp_right _
      ((toAffinization f).pushforwardStructureAlgebraPresheafIso.hom.app (op V.1))
  have hFst : IsIso (Spec.map (A.toSectionsPresheaf.app (op V.1)) ≫ V.2.isoSpec.inv) :=
    IsIso.comp_isIso
  have hEq := hpb.isoIsPullback_hom_fst _ _ hpb'
  rw [← hEq] at hFst
  exact IsIso.of_isIso_comp_left (hpb.isoIsPullback _ _ hpb').hom _

/-- Bundled idempotence isomorphism `affinization (toAffinization f) ≅ affinization f` over
`affinization f`. -/
@[expose]
noncomputable def toAffinizationAffinizationIso :
    affinization (toAffinization f) ≅ affinization f :=
  asIso (fromAffinization (toAffinization f))

/-- Definitional unfolding of
`PaperLib.AlgebraicGeometry.Scheme.Hom.toAffinizationAffinizationIso`. -/
theorem toAffinizationAffinizationIso_def :
    toAffinizationAffinizationIso f = asIso (fromAffinization (toAffinization f)) := rfl

/-- The forward morphism of `toAffinizationAffinizationIso f` is
`fromAffinization (toAffinization f)`. -/
@[simp, grind =]
theorem toAffinizationAffinizationIso_hom :
    (toAffinizationAffinizationIso f).hom = fromAffinization (toAffinization f) := rfl

/-- Composing `toAffinization f` with the inverse of `toAffinizationAffinizationIso f` recovers
`toAffinization (toAffinization f)`. -/
@[reassoc (attr := simp)]
theorem toAffinization_toAffinizationAffinizationIso_inv :
    toAffinization f ≫ (toAffinizationAffinizationIso f).inv =
      toAffinization (toAffinization f) := by
  rw [Iso.comp_inv_eq, toAffinizationAffinizationIso_hom, toAffinization_fromAffinization]

end FunctorialityAndIdempotence

section FlatBaseChange

variable {Y Y' S S' : Scheme.{u}} {f : Y ⟶ S} {f' : Y' ⟶ S'} {g : S' ⟶ S} {g' : Y' ⟶ Y}
  [QuasiCompact f] [QuasiSeparated f]

private noncomputable def pushforwardAlgebraObjSpecIso
    (h : Y ⟶ S) [QuasiCompact h] [QuasiSeparated h] :
    h.pushforwardAlgebra.obj.relativeSpec ≅ affinization h where
  hom := CommMon.relativeSpecMap (eqToHom (Scheme.Hom.pushforwardAlgebra_obj h).symm)
  inv := CommMon.relativeSpecMap (eqToHom (Scheme.Hom.pushforwardAlgebra_obj h))
  hom_inv_id := (CommMon.relativeSpecMap_comp _ _).symm.trans
    ((congrArg CommMon.relativeSpecMap (eqToHom_trans _ _)).trans
      (CommMon.relativeSpecMap_id _))
  inv_hom_id := (CommMon.relativeSpecMap_comp _ _).symm.trans
    ((congrArg CommMon.relativeSpecMap (eqToHom_trans _ _)).trans
      (CommMon.relativeSpecMap_id _))

private theorem pushforwardAlgebraObjSpecIso_hom_fromAffinization
    (h : Y ⟶ S) [QuasiCompact h] [QuasiSeparated h] :
    (pushforwardAlgebraObjSpecIso h).hom ≫ fromAffinization h =
      h.pushforwardAlgebra.obj.relativeSpecToBase :=
  CommMon.relativeSpecMap_relativeSpecToBase (eqToHom (Scheme.Hom.pushforwardAlgebra_obj h).symm)

/-- For any commutative square `w : CommSq g' f' f g` between quasi-compact quasi-separated
morphisms `f' : Y' ⟶ S'` and `f : Y ⟶ S`, the canonical base-change projection
`affinization f' ⟶ affinization f` induced by the algebra comparison
`g^*(f_* 𝒪_Y) ⟶ f'_* 𝒪_{Y'}` (`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraBaseChange`)
composed with `TauCeti.AlgebraicGeometry.relativeSpecPullbackFst`. -/
@[expose]
noncomputable def affinizationBaseChangeFst [QuasiCompact f'] [QuasiSeparated f']
    (w : CommSq g' f' f g) :
    affinization f' ⟶ affinization f :=
  CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraBaseChange w) ≫
    relativeSpecPullbackFst f.pushforwardAlgebra g ≫
      CommMon.relativeSpecMap (eqToHom (Scheme.Hom.pushforwardAlgebra_obj f).symm)

/-- Definitional unfolding of
`PaperLib.AlgebraicGeometry.Scheme.Hom.affinizationBaseChangeFst`. -/
theorem affinizationBaseChangeFst_def [QuasiCompact f'] [QuasiSeparated f']
    (w : CommSq g' f' f g) :
    affinizationBaseChangeFst w =
      CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraBaseChange w) ≫
        relativeSpecPullbackFst f.pushforwardAlgebra g ≫
          CommMon.relativeSpecMap (eqToHom (Scheme.Hom.pushforwardAlgebra_obj f).symm) :=
  rfl

/-- The base-change projection `affinizationBaseChangeFst w` forms a commutative square over `g`
with `fromAffinization f'` and `fromAffinization f`. -/
@[reassoc (attr := simp)]
theorem affinizationBaseChangeFst_fromAffinization [QuasiCompact f'] [QuasiSeparated f']
    (w : CommSq g' f' f g) :
    affinizationBaseChangeFst w ≫ fromAffinization f = fromAffinization f' ≫ g := by
  have h0 := pushforwardAlgebraObjSpecIso_hom_fromAffinization f
  have h1 := relativeSpecPullbackFst_relativeSpecToBase f.pushforwardAlgebra g
  have h2 := CommMon.relativeSpecMap_relativeSpecToBase
    (Scheme.Hom.pushforwardStructureAlgebraBaseChange w)
  exact (Category.assoc _ _ (fromAffinization f)).trans
    ((congrArg (_ ≫ ·) ((Category.assoc _ _ (fromAffinization f)).trans
      ((congrArg (_ ≫ ·) h0).trans h1))).trans
      ((Category.assoc _ _ g).symm.trans (congrArg (· ≫ g) h2)))

private lemma baseChange_step1 [QuasiCompact f'] [QuasiSeparated f'] (w : CommSq g' f' f g) :
    CommMon.relativeSpecLift (𝟙 f'.pushforwardStructureAlgebra) ≫
      CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraBaseChange w) =
    CommMon.relativeSpecLift (Scheme.Hom.pushforwardStructureAlgebraBaseChange w) :=
  (CommMon.relativeSpecLift_comp _ (𝟙 f'.pushforwardStructureAlgebra)).symm.trans
    (congrArg CommMon.relativeSpecLift (Category.comp_id _))

private lemma baseChange_step2_alg (w : CommSq g' f' f g) :
    let β := Scheme.Hom.pushforwardStructureAlgebraBaseChange w
    let B := (QuasicoherentAlgebra.pullback g).obj f.pushforwardAlgebra
    let pB := B.obj.relativeSpecToBase
    (QuasicoherentAlgebra.pullbackHomEquiv g f.pushforwardAlgebra _
        B.obj.relativeSpecPushforwardIso.inv ≫
        (Scheme.Hom.pushforwardStructureAlgebraCompIso pB g).hom) ≫
      Scheme.Hom.pushforwardStructureAlgebraMap (CommMon.relativeSpecLift β)
        (by rw [← Category.assoc, CommMon.relativeSpecLift_relativeSpecToBase]) =
      eqToHom (Scheme.Hom.pushforwardAlgebra_obj f) ≫
        Scheme.Hom.pushforwardStructureAlgebraMap g' w.w := by
  intro β B pB
  rw [Category.assoc (obj := CommMon S.Modules),
    ← Scheme.Hom.pushforwardStructureAlgebraCompIso_hom_naturality g
      (CommMon.relativeSpecLift β) (CommMon.relativeSpecLift_relativeSpecToBase β),
    ← Category.assoc (obj := CommMon S.Modules),
    ← QuasicoherentAlgebra.pullbackHomEquiv_naturality_right,
    CommMon.relativeSpecPushforwardIso_inv_pushforwardStructureAlgebraMap_relativeSpecLift,
    Scheme.Hom.pullbackHomEquiv_pushforwardStructureAlgebraBaseChange,
    Category.assoc (obj := CommMon S.Modules),
    Category.assoc (obj := CommMon S.Modules),
    Iso.inv_hom_id, Category.comp_id]

private lemma baseChange_step2 (w : CommSq g' f' f g) :
    CommMon.relativeSpecLift (Scheme.Hom.pushforwardStructureAlgebraBaseChange w) ≫
      relativeSpecPullbackFst f.pushforwardAlgebra g =
    CommMon.relativeSpecLift
      (eqToHom (Scheme.Hom.pushforwardAlgebra_obj f) ≫
        Scheme.Hom.pushforwardStructureAlgebraMap g' w.w) := by
  rw [relativeSpecPullbackFst_eq_relativeSpecLift]
  exact (CommMon.relativeSpecLift_comp_pushforwardStructureAlgebraMap
    (CommMon.relativeSpecLift (Scheme.Hom.pushforwardStructureAlgebraBaseChange w))
    (by rw [← Category.assoc, CommMon.relativeSpecLift_relativeSpecToBase]) _).symm.trans
    (congrArg CommMon.relativeSpecLift (baseChange_step2_alg w))

private lemma baseChange_step3 (w : CommSq g' f' f g) :
    CommMon.relativeSpecLift
      (eqToHom (Scheme.Hom.pushforwardAlgebra_obj f) ≫
        Scheme.Hom.pushforwardStructureAlgebraMap g' w.w) ≫
      CommMon.relativeSpecMap (eqToHom (Scheme.Hom.pushforwardAlgebra_obj f).symm) =
    CommMon.relativeSpecLift (Scheme.Hom.pushforwardStructureAlgebraMap g' w.w) := by
  rw [← CommMon.relativeSpecLift_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma baseChange_step4 (w : CommSq g' f' f g) :
    CommMon.relativeSpecLift (Scheme.Hom.pushforwardStructureAlgebraMap g' w.w) =
    g' ≫ CommMon.relativeSpecLift (𝟙 f.pushforwardStructureAlgebra) := by
  rw [← CommMon.relativeSpecLift_comp_pushforwardStructureAlgebraMap g' w.w
    (𝟙 f.pushforwardStructureAlgebra), Category.id_comp]

/-- The base-change projection `affinizationBaseChangeFst w` intertwines `toAffinization f'` and
`toAffinization f` along `g' : Y' ⟶ Y`. -/
@[reassoc (attr := simp)]
theorem toAffinization_affinizationBaseChangeFst [QuasiCompact f'] [QuasiSeparated f']
    (w : CommSq g' f' f g) :
    toAffinization f' ≫ affinizationBaseChangeFst w = g' ≫ toAffinization f := by
  let m₁ := CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraBaseChange w)
  let m₂ := relativeSpecPullbackFst f.pushforwardAlgebra g
  let m₃ := CommMon.relativeSpecMap (eqToHom (Scheme.Hom.pushforwardAlgebra_obj f).symm)
  change CommMon.relativeSpecLift (𝟙 f'.pushforwardStructureAlgebra) ≫ (m₁ ≫ m₂ ≫ m₃) =
    g' ≫ CommMon.relativeSpecLift (𝟙 f.pushforwardStructureAlgebra)
  rw [← Category.assoc _ m₁, ← Category.assoc _ m₂, baseChange_step1 w, baseChange_step2 w,
    baseChange_step3 w, baseChange_step4 w]

/-- For a Cartesian pullback square `H : IsPullback g' f' f g` (in which `f'` automatically
inherits `QuasiCompact` and `QuasiSeparated` from `f`), `affinizationPullbackFst H` is the induced
projection `affinization f' ⟶ affinization f`. -/
@[expose]
noncomputable def affinizationPullbackFst (H : IsPullback g' f' f g) :
    let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
    let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
    affinization f' ⟶ affinization f :=
  let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
  affinizationBaseChangeFst H.toCommSq

/-- Definitional unfolding of
`PaperLib.AlgebraicGeometry.Scheme.Hom.affinizationPullbackFst`. -/
theorem affinizationPullbackFst_def (H : IsPullback g' f' f g) :
    let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
    let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
    affinizationPullbackFst H = affinizationBaseChangeFst H.toCommSq := rfl

/-- `affinizationPullbackFst H` lies over `g : S' ⟶ S`. -/
@[reassoc (attr := simp)]
theorem affinizationPullbackFst_fromAffinization (H : IsPullback g' f' f g) :
    let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
    let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
    affinizationPullbackFst H ≫ fromAffinization f = fromAffinization f' ≫ g :=
  let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
  affinizationBaseChangeFst_fromAffinization H.toCommSq

/-- `affinizationPullbackFst H` commutes with the canonical affinization morphisms along `g'`. -/
@[reassoc (attr := simp)]
theorem toAffinization_affinizationPullbackFst (H : IsPullback g' f' f g) :
    let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
    let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
    toAffinization f' ≫ affinizationPullbackFst H = g' ≫ toAffinization f :=
  let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
  toAffinization_affinizationBaseChangeFst H.toCommSq

/-- **Relative affinization commutes with flat base change (Cartesian square).** Given a Cartesian
pullback square `H : IsPullback g' f' f g` with `f` quasi-compact quasi-separated and `g` flat,
the induced square `(affinizationPullbackFst H, fromAffinization f', fromAffinization f, g)` is a
Cartesian pullback square in `Scheme`. -/
theorem isPullback_affinizationPullbackFst (H : IsPullback g' f' f g) [Flat g] :
    let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
    let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
    IsPullback (affinizationPullbackFst H) (fromAffinization f') (fromAffinization f) g := by
  let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
  let eAlg : ((QuasicoherentAlgebra.pullback g).obj f.pushforwardAlgebra).obj ≅
      f'.pushforwardStructureAlgebra :=
    Scheme.Hom.pushforwardStructureAlgebraBaseChangeIso H
  let eSpec : affinization f' ≅
      ((QuasicoherentAlgebra.pullback g).obj f.pushforwardAlgebra).obj.relativeSpec :=
    { hom := CommMon.relativeSpecMap eAlg.hom
      inv := CommMon.relativeSpecMap eAlg.inv
      hom_inv_id := (CommMon.relativeSpecMap_comp _ _).symm.trans
        ((congrArg CommMon.relativeSpecMap eAlg.inv_hom_id).trans
          (CommMon.relativeSpecMap_id _))
      inv_hom_id := (CommMon.relativeSpecMap_comp _ _).symm.trans
        ((congrArg CommMon.relativeSpecMap eAlg.hom_inv_id).trans
          (CommMon.relativeSpecMap_id _)) }
  refine (isPullback_relativeSpecPullbackFst f.pushforwardAlgebra g).of_iso
    eSpec.symm (pushforwardAlgebraObjSpecIso f) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
  · have hInv : CommMon.relativeSpecMap eAlg.inv ≫ CommMon.relativeSpecMap eAlg.hom = 𝟙 _ :=
      eSpec.inv_hom_id
    let m := relativeSpecPullbackFst f.pushforwardAlgebra g ≫
      (pushforwardAlgebraObjSpecIso f).hom
    change m = CommMon.relativeSpecMap eAlg.inv ≫ affinizationPullbackFst H
    have hHom : CommMon.relativeSpecMap eAlg.hom =
        CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraBaseChange H.toCommSq) :=
      congrArg CommMon.relativeSpecMap (Scheme.Hom.pushforwardStructureAlgebraBaseChangeIso_hom H)
    have hDef : affinizationPullbackFst H = CommMon.relativeSpecMap eAlg.hom ≫ m :=
      congrArg (· ≫ m) hHom.symm
    rw [hDef]
    exact (Category.id_comp m).symm.trans
      ((congrArg (· ≫ m) hInv.symm).trans (Category.assoc _ _ m))
  · simp only [eSpec, Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    exact (CommMon.relativeSpecMap_relativeSpecToBase eAlg.inv).symm
  · simp only [Iso.refl_hom, Category.comp_id]
    exact (pushforwardAlgebraObjSpecIso_hom_fromAffinization f).symm

/-- **Relative affinization commutes with flat base change (fiber-product isomorphism).** Given a
Cartesian pullback square `H : IsPullback g' f' f g` with `f` quasi-compact quasi-separated and
`g` flat, `affinization f'` is canonically isomorphic over `S'` to
`pullback (fromAffinization f) g`. -/
@[expose]
noncomputable def affinizationPullbackIso (H : IsPullback g' f' f g) [Flat g] :
    let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
    let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
    affinization f' ≅ pullback (fromAffinization f) g :=
  let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
  (isPullback_affinizationPullbackFst H).isoPullback

/-- Composing `(affinizationPullbackIso H).hom` with the first pullback projection recovers
`affinizationPullbackFst H`. -/
@[reassoc (attr := simp)]
theorem affinizationPullbackIso_hom_fst (H : IsPullback g' f' f g) [Flat g] :
    let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
    let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
    (affinizationPullbackIso H).hom ≫ pullback.fst (fromAffinization f) g =
      affinizationPullbackFst H :=
  let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
  IsPullback.isoPullback_hom_fst _

/-- Composing `(affinizationPullbackIso H).hom` with the second pullback projection recovers
`fromAffinization f'`. -/
@[reassoc (attr := simp)]
theorem affinizationPullbackIso_hom_snd (H : IsPullback g' f' f g) [Flat g] :
    let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
    let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
    (affinizationPullbackIso H).hom ≫ pullback.snd (fromAffinization f) g =
      fromAffinization f' :=
  let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
  IsPullback.isoPullback_hom_snd _

/-- Composing `(affinizationPullbackIso H).inv` with `affinizationPullbackFst H` recovers the first
pullback projection `pullback.fst (fromAffinization f) g`. -/
@[reassoc (attr := simp)]
theorem affinizationPullbackIso_inv_affinizationPullbackFst (H : IsPullback g' f' f g) [Flat g] :
    let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
    let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
    (affinizationPullbackIso H).inv ≫ affinizationPullbackFst H =
      pullback.fst (fromAffinization f) g :=
  let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
  IsPullback.isoPullback_inv_fst _

/-- Composing `(affinizationPullbackIso H).inv` with `fromAffinization f'` recovers the second
pullback projection `pullback.snd (fromAffinization f) g`. -/
@[reassoc (attr := simp)]
theorem affinizationPullbackIso_inv_fromAffinization (H : IsPullback g' f' f g) [Flat g] :
    let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
    let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
    (affinizationPullbackIso H).inv ≫ fromAffinization f' =
      pullback.snd (fromAffinization f) g :=
  let := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  let := MorphismProperty.of_isPullback (P := @QuasiSeparated) H inferInstance
  IsPullback.isoPullback_inv_snd _

end FlatBaseChange

end PaperLib.AlgebraicGeometry.Scheme.Hom

namespace PaperLib.AlgebraicGeometry

section Witnesses

open scoped PaperLib.AlgebraicGeometry.Scheme.Hom

/-- Over any field `K`, the projective line `ℙ¹_K` is proper (and hence quasi-compact and
quasi-separated) over `Spec (.of K)`, yet its structure morphism `ℙ¹_K ↘ Spec (.of K)` is not an
affine morphism. -/
theorem not_isAffineHom_projectiveLine_over_field (K : Type u) [Field K] :
    ¬ IsAffineHom (projectiveLine K ↘ Spec (.of K)) := by
  intro h
  have : IsAffine (projectiveLine K) := isAffine_of_isAffineHom (projectiveLine K ↘ Spec (.of K))
  have hbij := projectiveLine.bijective_baseRingToGlobalSections K
  have hField : IsField Γ(projectiveLine K, ⊤) :=
    (RingEquiv.ofBijective _ hbij).symm.toMulEquiv.isField (Field.toIsField K)
  let : Field Γ(projectiveLine K, ⊤) := hField.toField
  have : Subsingleton (Spec Γ(projectiveLine K, ⊤)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum Γ(projectiveLine K, ⊤)))
  have hInj : Function.Injective (projectiveLine K).toSpecΓ :=
    (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map (projectiveLine K).toSpecΓ)).1
  obtain ⟨q⟩ : Nonempty (Spec (.of K[X])) := inferInstanceAs (Nonempty (PrimeSpectrum K[X]))
  have hEq : projectiveLine.polynomialChartι K 0 q = projectiveLine.infinity K :=
    hInj (Subsingleton.elim _ _)
  exact projectiveLine.infinity_notMem_range_polynomialChartι K ⟨q, hEq⟩

/-- The structure morphism `ℙ¹_ℚ ↘ Spec (.of ℚ)` of the projective line over `ℚ` is
quasi-compact. -/
theorem quasiCompact_projectiveLine_rat : QuasiCompact (projectiveLine ℚ ↘ Spec (.of ℚ)) :=
  inferInstance

/-- The structure morphism `ℙ¹_ℚ ↘ Spec (.of ℚ)` of the projective line over `ℚ` is
quasi-separated. -/
theorem quasiSeparated_projectiveLine_rat : QuasiSeparated (projectiveLine ℚ ↘ Spec (.of ℚ)) :=
  inferInstance

/-- The structure morphism `ℙ¹_ℚ ↘ Spec (.of ℚ)` is not an affine morphism. -/
theorem not_isAffineHom_projectiveLine_rat : ¬ IsAffineHom (projectiveLine ℚ ↘ Spec (.of ℚ)) :=
  not_isAffineHom_projectiveLine_over_field ℚ

/-- **Negative witness:** for the proper (hence quasi-compact and quasi-separated) projective-line
projection `p = (ℙ¹_ℚ ↘ Spec (.of ℚ))` over the nontrivial ring `ℚ`, the canonical affinization
morphism `Scheme.Hom.toAffinization p` is not an isomorphism of schemes. -/
theorem not_isIso_toAffinization_projectiveLine_rat :
    ¬ IsIso (Scheme.Hom.toAffinization (projectiveLine ℚ ↘ Spec (.of ℚ))) := by
  rw [Scheme.Hom.isIso_toAffinization_iff]
  exact not_isAffineHom_projectiveLine_rat

/-- **Positive witness:** for the relative affine line `𝔸(Unit; Spec (.of ℚ)) ↘ Spec (.of ℚ)` over
`Spec (.of ℚ)`, the canonical affinization morphism `toAffinization` is an isomorphism of
schemes. -/
theorem isIso_toAffinization_affineSpace_rat :
    IsIso (Scheme.Hom.toAffinization (𝔸(Unit; Spec (.of ℚ)) ↘ Spec (.of ℚ))) := inferInstance

/-- Existence of a quasi-compact quasi-separated morphism with nontrivial source scheme whose
canonical affinization morphism `toAffinization` is not an isomorphism. -/
theorem exists_nontrivial_not_isIso_toAffinization :
    ∃ (Y S : Scheme.{0}) (_ : Nontrivial Y) (f : Y ⟶ S) (_ : QuasiCompact f)
      (_ : QuasiSeparated f), ¬ IsIso (Scheme.Hom.toAffinization f) := by
  obtain ⟨q⟩ : Nonempty (Spec (.of ℚ[X])) := inferInstanceAs (Nonempty (PrimeSpectrum ℚ[X]))
  have hNontriv : Nontrivial (projectiveLine ℚ) :=
    ⟨projectiveLine.polynomialChartι ℚ 0 q, projectiveLine.infinity ℚ, fun hEq ↦
      projectiveLine.infinity_notMem_range_polynomialChartι ℚ ⟨q, hEq⟩⟩
  exact ⟨projectiveLine ℚ, Spec (.of ℚ), hNontriv, projectiveLine ℚ ↘ Spec (.of ℚ),
    inferInstance, inferInstance, not_isIso_toAffinization_projectiveLine_rat⟩

/-- Existence of a quasi-compact quasi-separated morphism with nontrivial source scheme (namely
`Spec (.of ℚ[X]) ⟶ Spec (.of ℚ)`) whose canonical affinization morphism `toAffinization` is an
isomorphism. -/
theorem exists_nontrivial_isIso_toAffinization :
    ∃ (Y S : Scheme.{0}) (_ : Nontrivial Y) (f : Y ⟶ S) (_ : QuasiCompact f)
      (_ : QuasiSeparated f), IsIso (Scheme.Hom.toAffinization f) := by
  have hNe : PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)) default ≠
      PrimeSpectrum.comap (Polynomial.evalRingHom (1 : ℚ)) default := by
    intro hEq
    have hMem : Polynomial.X ∈
        (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)) default).asIdeal := by
      change Polynomial.evalRingHom (0 : ℚ) Polynomial.X ∈ (default : PrimeSpectrum ℚ).asIdeal
      simp
    rw [hEq] at hMem
    change Polynomial.evalRingHom (1 : ℚ) Polynomial.X ∈ (default : PrimeSpectrum ℚ).asIdeal at hMem
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_X] at hMem
    exact (default : PrimeSpectrum ℚ).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hMem isUnit_one)
  have hNontriv : Nontrivial (Spec (.of ℚ[X])) :=
    ⟨PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)) default,
      PrimeSpectrum.comap (Polynomial.evalRingHom (1 : ℚ)) default, hNe⟩
  exact ⟨Spec (.of ℚ[X]), Spec (.of ℚ), hNontriv,
    Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])), inferInstance, inferInstance, inferInstance⟩

end Witnesses

end PaperLib.AlgebraicGeometry
