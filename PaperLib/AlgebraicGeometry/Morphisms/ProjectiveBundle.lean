module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.Proper
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf

import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.RelativeProj.ClosedImmersion

/-!
# Relative Projective Bundles and Projective Morphism Classes

Over an arbitrary base scheme `S`, this module defines the relative projective bundle
`S.projectiveBundle E := Proj_S(Sym_{𝒪_S}(E))` associated to a quasi-coherent `𝒪_S`-module `E`,
constructs its twisting sheaves, affine-open charts, contravariant functoriality along module
epimorphisms, and affine-base comparison isomorphisms over `Spec (.of R)`, introduces the classes
`AlgebraicGeometry.IsProjective` and `AlgebraicGeometry.IsQuasiProjective` of projective and
quasi-projective morphisms of schemes, and proves properness of finite-type projective bundles and
projective morphisms.

## Main declarations

- `AlgebraicGeometry.Scheme.projectiveBundle`, `AlgebraicGeometry.Scheme.projectiveBundleToBase`,
  `AlgebraicGeometry.Scheme.projectiveBundleTwistingSheaf`,
  `AlgebraicGeometry.Scheme.projectiveBundleChart`
- `AlgebraicGeometry.Scheme.projectiveBundleMapOfEpi`,
  `AlgebraicGeometry.Scheme.projectiveBundleCongr`,
  `AlgebraicGeometry.Scheme.projectiveBundleSpecIso`,
  `AlgebraicGeometry.Scheme.projectiveBundleSpecModuleIso`
- `AlgebraicGeometry.IsProjective`, `AlgebraicGeometry.isProjective_iff`,
  `AlgebraicGeometry.IsQuasiProjective`, `AlgebraicGeometry.isQuasiProjective_iff`
- `AlgebraicGeometry.Scheme.isSeparated_projectiveBundleToBase`,
  `AlgebraicGeometry.Scheme.isProper_projectiveBundleToBase`,
  `AlgebraicGeometry.Scheme.isProjective_projectiveBundleToBase`,
  `AlgebraicGeometry.isProper_of_isProjective`,
  `AlgebraicGeometry.isQuasiProjective_of_isProjective`
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry

namespace Scheme

section ProjectiveBundle

section FixedModule

variable (S : Scheme.{u}) (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S)

/-- The relative projective bundle `ℙ_S(E) := Proj_S(Sym_{𝒪_S}(E))` associated to a
quasi-coherent `𝒪_S`-module `E`. -/
@[expose]
noncomputable def projectiveBundle : Scheme.{u} :=
  ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj.relativeProj

/-- Definitional expansion of `Scheme.projectiveBundle`. -/
theorem projectiveBundle_def :
    S.projectiveBundle E =
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj.relativeProj := rfl

/-- The structure morphism `p_E : ℙ_S(E) ⟶ S` of the relative projective bundle. -/
@[expose]
noncomputable def projectiveBundleToBase : S.projectiveBundle E ⟶ S :=
  ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj.relativeProjToBase

/-- Definitional expansion of `Scheme.projectiveBundleToBase`. -/
theorem projectiveBundleToBase_def :
    S.projectiveBundleToBase E =
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj.relativeProjToBase := rfl

/-- The canonical `n`-th twisting sheaf `𝒪_{ℙ_S(E)}(n)` (`n : ℤ`) on `ℙ_S(E)`. -/
@[expose]
noncomputable def projectiveBundleTwistingSheaf (n : ℤ) : (S.projectiveBundle E).Modules :=
  ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj.relativeProjTwistingSheaf n

/-- Definitional expansion of `Scheme.projectiveBundleTwistingSheaf`. -/
theorem projectiveBundleTwistingSheaf_def (n : ℤ) :
    S.projectiveBundleTwistingSheaf E n =
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj.relativeProjTwistingSheaf
        n := rfl

/-- The graded symmetric algebra of any quasi-coherent `𝒪_S`-module is generated in degree one. -/
theorem isGeneratedInDegreeOne_gradedSymmetricAlgebra :
    ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj.IsGeneratedInDegreeOne := by
  refine CommMon.isGeneratedInDegreeOne_of_adjoin_eq_top fun U hU ↦ top_unique fun x _ ↦ ?_
  let e := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU
  suffices h : ∀ a, e a ∈ Algebra.adjoin Γ(S, U)
      ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj).gradedSectionsGrading
        U 1 : Set _) by simpa only [e.apply_symm_apply] using h (e.symm x)
  intro a
  have ha : a ∈ Algebra.adjoin Γ(S, U) (Set.range (SymmetricAlgebra.ι Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj (E.obj : S.Modules)))) := by
    rw [SymmetricAlgebra.adjoin_range_ι]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact Algebra.subset_adjoin
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff E hU 1 _).mpr
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ m))
  | algebraMap r => rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ r
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

/-- Every twisting sheaf `𝒪_{ℙ_S(E)}(n)` on `ℙ_S(E)` is quasi-coherent. -/
instance isQuasicoherent_projectiveBundleTwistingSheaf (n : ℤ) :
    (S.projectiveBundleTwistingSheaf E n).IsQuasicoherent :=
  CommMon.isQuasicoherent_relativeProjTwistingSheaf _ n

/-- Every twisting sheaf `𝒪_{ℙ_S(E)}(n)` on `ℙ_S(E)` is an invertible `𝒪_{ℙ_S(E)}`-module. -/
instance isInvertible_projectiveBundleTwistingSheaf (n : ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (S.projectiveBundle E)
      (S.projectiveBundleTwistingSheaf E n) :=
  CommMon.isInvertible_relativeProjTwistingSheaf _
    (S.isGeneratedInDegreeOne_gradedSymmetricAlgebra E) n

private noncomputable def symSectionsGradedHom {U : S.Opens} (hU : IsAffineOpen U) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj (E.obj : S.Modules)) →+*ᵍ
      (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj).gradedSectionsGrading
        U where
  __ := (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).toRingHom
  map_mem hx :=
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff E hU _ _).mpr hx

private noncomputable def symSectionsGradedHomInv {U : S.Opens} (hU : IsAffineOpen U) :
    (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj).gradedSectionsGrading U →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
        ((Scheme.Modules.sectionsFunctor U).obj (E.obj : S.Modules)) where
  __ := (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).symm.toRingHom
  map_mem {_ x} hx :=
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff E hU _ _).mp <| by
      convert hx using 1
      exact (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).apply_symm_apply x

private theorem symSectionsGradedHom_leftInverse {U : S.Opens} (hU : IsAffineOpen U) :
    Function.LeftInverse (S.symSectionsGradedHomInv E hU) (S.symSectionsGradedHom E hU) :=
  (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).symm_apply_apply

private theorem symSectionsGradedHom_rightInverse {U : S.Opens} (hU : IsAffineOpen U) :
    Function.RightInverse (S.symSectionsGradedHomInv E hU) (S.symSectionsGradedHom E hU) :=
  (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).apply_symm_apply

/-- Canonical isomorphism `Proj (Sym_{Γ(S, U)}(Γ(E, U))) ≅ Proj (⨁ k, Γ(Sym^k(E), U))` over an
affine open `U` of `S`. -/
noncomputable def projSymSectionsIso {U : S.Opens} (hU : IsAffineOpen U) :
    Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj (E.obj : S.Modules))) ≅
      Proj ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj).gradedSectionsGrading
        U) :=
  Proj.mapIso (S.symSectionsGradedHomInv E hU) (S.symSectionsGradedHom E hU)
    (S.symSectionsGradedHom_leftInverse E hU) (S.symSectionsGradedHom_rightInverse E hU)

/-- The forward morphism of `projSymSectionsIso` commutes with the canonical projections to
`Spec Γ(S, U)`. -/
@[reassoc]
theorem projSymSectionsIso_hom_toSpecCoeff {U : S.Opens} (hU : IsAffineOpen U) :
    (S.projSymSectionsIso E hU).hom ≫ Proj.toSpecCoeff
      ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj).gradedSectionsGrading
        U) =
      Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
        ((Scheme.Modules.sectionsFunctor U).obj (E.obj : S.Modules))) :=
  (congrArg (· ≫ _) (Proj.mapIso_hom _ _ _ _)).trans <|
    Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext <| by
      rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
        SetLike.GradeZero.coe_algebraMap]
      exact (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU).symm.commutes r

/-- The open chart immersion `Proj (Sym_{Γ(S, U)}(Γ(E, U))) ⟶ ℙ_S(E)` over an affine open `U`. -/
noncomputable def projectiveBundleChart {U : S.Opens} (hU : IsAffineOpen U) :
    Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj (E.obj : S.Modules))) ⟶ S.projectiveBundle E :=
  (projSymSectionsIso S E hU).hom ≫
    (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj).relativeProjCover.f
      (⟨U, hU⟩ : S.AffineZariskiSite)

/-- Each affine-base chart `projectiveBundleChart` is an open immersion. -/
instance isOpenImmersion_projectiveBundleChart {U : S.Opens} (hU : IsAffineOpen U) :
    IsOpenImmersion (S.projectiveBundleChart E hU) :=
  @IsOpenImmersion.comp _ _ _ _ _ inferInstance
    ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj
      ).isOpenImmersion_relativeProjCover_f ⟨U, hU⟩)

/-- The chart `projectiveBundleChart` commutes with the structure morphisms over `U`. -/
@[reassoc]
theorem projectiveBundleChart_toBase {U : S.Opens} (hU : IsAffineOpen U) :
    S.projectiveBundleChart E hU ≫ S.projectiveBundleToBase E =
      TauCeti.SymmetricAlgebra.projToSpec Γ(S, U)
        ((Scheme.Modules.sectionsFunctor U).obj (E.obj : S.Modules)) ≫ hU.fromSpec := by
  rw [projectiveBundleChart, projectiveBundleToBase_def]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj
      ).relativeProjCover_f_relativeProjToBase ⟨U, hU⟩)).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ hU.fromSpec) ((projSymSectionsIso_hom_toSpecCoeff S E hU).trans
      (Proj.toSpecCoeff_homogeneousSubmodule _ _)))))

/-- Over an affine open `U` of `S`, `ℙ_S(E)` pulls back to `Proj (Sym_{Γ(S, U)}(Γ(E, U)))`. -/
theorem isPullback_projectiveBundleChart {U : S.Opens} (hU : IsAffineOpen U) :
    IsPullback (TauCeti.SymmetricAlgebra.projToSpec Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj (E.obj : S.Modules)) ≫ hU.isoSpec.inv)
      (S.projectiveBundleChart E hU) U.ι (S.projectiveBundleToBase E) := by
  refine ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj
    ).isPullback_relativeProjCover (⟨U, hU⟩ : S.AffineZariskiSite)).of_iso'
      (projSymSectionsIso S E hU) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_
      (Category.comp_id _).symm (Category.id_comp _) (Category.id_comp _)
  rw [Iso.refl_hom, Category.comp_id, ← Category.assoc, projSymSectionsIso_hom_toSpecCoeff,
    Proj.toSpecCoeff_homogeneousSubmodule]

/-- Cartesian square identifying `projectiveBundleChart` as the base change of `ℙ_S(E) ⟶ S`
along `hU.fromSpec : Spec Γ(S, U) ⟶ S`. -/
theorem isPullback_projectiveBundleChart_fromSpec {U : S.Opens} (hU : IsAffineOpen U) :
    IsPullback (TauCeti.SymmetricAlgebra.projToSpec Γ(S, U)
      ((Scheme.Modules.sectionsFunctor U).obj (E.obj : S.Modules)))
      (S.projectiveBundleChart E hU) hU.fromSpec (S.projectiveBundleToBase E) :=
  (S.isPullback_projectiveBundleChart E hU).of_iso (Iso.refl _) hU.isoSpec (Iso.refl _)
    (Iso.refl _) (by simp) (by simp)
    (by rw [← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]) (by simp)

end FixedModule

section Functoriality

variable {S : Scheme.{u}} {E' E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S}

private lemma epi_gradedSymmetricAlgebra_map_one (φ : E' ⟶ E) [Epi φ.hom] :
    Epi ((((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).map φ).hom).hom.hom 1) := by
  refine TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.epi_hom_hom_of_epi_degree_map _ 1 ?_
  have hfac : ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso S).hom.app E').hom ≫
      φ.hom = (TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.degreeOne.map
        ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).map φ)).hom ≫
        ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso S).hom.app E).hom :=
    congrArg (·.hom)
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso S).hom.naturality φ).symm
  have : IsIso
      (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso S).hom.app E').hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).map
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso S).hom.app E')))
  have h1 : Epi (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso S).hom.app
      E').hom ≫ φ.hom) := epi_comp _ _
  rw [hfac] at h1
  have : IsIso (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso S).hom.app E).hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).map
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso S).hom.app E)))
  have h2 : Epi ((TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.degreeOne.map
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).map φ)).hom ≫
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso S).hom.app E).hom ≫
      inv (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso S).hom.app E).hom)) := by
    rw [← Category.assoc]; exact epi_comp _ _
  simpa using h2

/-- An epimorphism `φ : E' ⟶ E` of quasi-coherent `𝒪_S`-modules induces a contravariant
`S`-morphism `ℙ_S(E) ⟶ ℙ_S(E')` of projective bundles. -/
noncomputable def projectiveBundleMapOfEpi (φ : E' ⟶ E) [Epi φ.hom] :
    S.projectiveBundle E ⟶ S.projectiveBundle E' :=
  have := epi_gradedSymmetricAlgebra_map_one φ
  CommMon.relativeProjMap (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).map φ).hom)
    fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
      (CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi_one _ U hU
        (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp
          (S.isGeneratedInDegreeOne_gradedSymmetricAlgebra E) U hU))

/-- The bundle morphism induced by an epimorphism `φ : E' ⟶ E` is a closed immersion. -/
instance isClosedImmersion_projectiveBundleMapOfEpi (φ : E' ⟶ E) [Epi φ.hom] :
    IsClosedImmersion (projectiveBundleMapOfEpi φ) :=
  have := epi_gradedSymmetricAlgebra_map_one φ
  CommMon.isClosedImmersion_relativeProjMap_of_epi_one _
    (S.isGeneratedInDegreeOne_gradedSymmetricAlgebra E)

/-- `projectiveBundleMapOfEpi` commutes with the projections to the base scheme `S`. -/
@[reassoc (attr := simp)]
theorem projectiveBundleMapOfEpi_toBase (φ : E' ⟶ E) [Epi φ.hom] :
    projectiveBundleMapOfEpi φ ≫ S.projectiveBundleToBase E' = S.projectiveBundleToBase E :=
  CommMon.relativeProjMap_relativeProjToBase _ _

private lemma relativeProjMap_comp_eq_id {A B : CommMon (GradedObject ℕ S.Modules)}
    [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent]
    (φ : B ⟶ A) (ψ : A ⟶ B) (hcomp : ψ ≫ φ = 𝟙 A)
    (hφ : ∀ U : S.Opens, IsAffineOpen U → HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ U))
    (hψ : ∀ U : S.Opens, IsAffineOpen U → HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom ψ U)) :
    CommMon.relativeProjMap φ hφ ≫ CommMon.relativeProjMap ψ hψ = 𝟙 A.relativeProj := by
  have hφψ : ∀ U : S.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom (ψ ≫ φ) U) := fun U _ ↦ by
    rw [hcomp, CommMon.gradedSectionsGradedHom_id]; exact HomogeneousIdeal.map_id.ge
  refine (CommMon.relativeProjMap_comp ψ φ hψ hφ hφψ).symm.trans ?_
  revert hφψ; rw [hcomp]; exact CommMon.relativeProjMap_id

/-- An isomorphism `e : E' ≅ E` of quasi-coherent `𝒪_S`-modules induces a canonical `S`-isomorphism
`ℙ_S(E) ≅ ℙ_S(E')`. -/
noncomputable def projectiveBundleCongr (e : E' ≅ E) :
    S.projectiveBundle E ≅ S.projectiveBundle E' where
  hom := have : IsIso e.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.hom))
    projectiveBundleMapOfEpi e.hom
  inv := have : IsIso e.inv.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.inv))
    projectiveBundleMapOfEpi e.inv
  hom_inv_id := relativeProjMap_comp_eq_id _ _ (by
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id]; rfl) _ _
  inv_hom_id := relativeProjMap_comp_eq_id _ _ (by
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id]; rfl) _ _

/-- The forward morphism of `projectiveBundleCongr` is a closed immersion. -/
instance isClosedImmersion_projectiveBundleCongr_hom (e : E' ≅ E) :
    IsClosedImmersion (projectiveBundleCongr e).hom := inferInstance

/-- `(projectiveBundleCongr e).hom` commutes with the projections to the base scheme `S`. -/
@[reassoc (attr := simp)]
theorem projectiveBundleCongr_hom_toBase (e : E' ≅ E) :
    (projectiveBundleCongr e).hom ≫ S.projectiveBundleToBase E' = S.projectiveBundleToBase E :=
  have : IsIso e.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.hom))
  projectiveBundleMapOfEpi_toBase e.hom

/-- `(projectiveBundleCongr e).inv` commutes with the projections to the base scheme `S`. -/
@[reassoc (attr := simp)]
theorem projectiveBundleCongr_inv_toBase (e : E' ≅ E) :
    (projectiveBundleCongr e).inv ≫ S.projectiveBundleToBase E = S.projectiveBundleToBase E' :=
  have : IsIso e.inv.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.inv))
  projectiveBundleMapOfEpi_toBase e.inv

end Functoriality

section AffineBase

private lemma projMapIso_inv_projToSpec_aux {R : Type u} [CommRing R] (A : CommRingCat.{u})
    {M : Type u} [AddCommGroup M] [Module R M] (N : ModuleCat.{u} A) (φ₀ : CommRingCat.of R ⟶ A)
    (φ : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule A N)
    (ψ : TauCeti.SymmetricAlgebra.homogeneousSubmodule A N →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
    (hright : Function.RightInverse ψ φ) (hleft : Function.LeftInverse ψ φ)
    (halg : ∀ r : R, (φ (algebraMap R _ r) : SymmetricAlgebra A N) = algebraMap A _ (φ₀ r)) :
    (Proj.mapIso φ ψ hright hleft).inv ≫ (TauCeti.SymmetricAlgebra.projToSpec A N ≫ Spec.map φ₀) =
      TauCeti.SymmetricAlgebra.projToSpec R M := by
  rw [Iso.inv_comp_eq, eq_comm]
  have hring : CommRingCat.ofHom (algebraMap R
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M 0)) ≫
      CommRingCat.ofHom φ.gradedZeroRingHom = φ₀ ≫ CommRingCat.ofHom
        (algebraMap A (TauCeti.SymmetricAlgebra.homogeneousSubmodule A N 0)) :=
    CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext <| by
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom,
        CommRingCat.hom_ofHom, RingHom.comp_apply, RingHom.comp_apply,
        GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
        SetLike.GradeZero.coe_algebraMap]
      exact halg r)
  rw [Proj.mapIso_hom, TauCeti.SymmetricAlgebra.projToSpec_def R M, Proj.map_toSpecZero_assoc,
    TauCeti.SymmetricAlgebra.projToSpec_def A N, Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    hring]

private theorem isIso_projectiveBundleChart_top (X : Scheme.{u}) [IsAffine X]
    (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X) :
    IsIso (X.projectiveBundleChart E (isAffineOpen_top X)) :=
  have : IsIso (Scheme.Opens.ι (⊤ : X.Opens)) := inferInstanceAs (IsIso X.topIso.hom)
  (X.isPullback_projectiveBundleChart E (isAffineOpen_top X)).isIso_snd_of_isIso

section CommRingCatTilde

variable (R₀ : CommRingCat.{u}) (M₀ : ModuleCat.{u} R₀)

private lemma smul_tilde_top_eq_commRingCat (r : R₀) (x : Γ(tilde M₀, ⊤)) :
    (r • x : ((modulesSpecToSheaf (R := R₀)).obj (tilde M₀)).presheaf.obj (.op ⊤)) =
      (Scheme.ΓSpecIso R₀).inv r • x := by
  refine (Scheme.Modules.smul_Spec_def (R := R₀) (M := tilde M₀) (U := ⊤) r x).trans ?_
  have hid : ((Spec R₀).presheaf.map (⊤ : (Spec R₀).Opens).leTop.op) = 𝟙 Γ(Spec R₀, ⊤) := by
    rw [Subsingleton.elim (⊤ : (Spec R₀).Opens).leTop (𝟙 ⊤), op_id, CategoryTheory.Functor.map_id]
  exact congrArg (· • x) (ConcreteCategory.congr_hom hid ((Scheme.ΓSpecIso R₀).inv r))

private noncomputable def specTildeTopSemilinear :
    M₀ →ₛₗ[(Scheme.ΓSpecIso R₀).symm.commRingCatIsoToRingEquiv.toRingHom]
      ((Scheme.Modules.sectionsFunctor ⊤).obj (tilde M₀)) where
  toFun m := (tilde.isoTop M₀).hom m
  map_add' x y := map_add (tilde.isoTop M₀).hom.hom x y
  map_smul' r m := (map_smul (tilde.isoTop M₀).hom.hom r m).trans
    (smul_tilde_top_eq_commRingCat R₀ M₀ r ((tilde.isoTop M₀).hom m))

private noncomputable def specTildeTopSemilinearInv :
    ((Scheme.Modules.sectionsFunctor ⊤).obj (tilde M₀)) →ₛₗ[
      (Scheme.ΓSpecIso R₀).commRingCatIsoToRingEquiv.toRingHom] M₀ where
  toFun x := (tilde.isoTop M₀).inv x
  map_add' x y := map_add (tilde.isoTop M₀).inv.hom x y
  map_smul' s x := by
    let r : R₀ := (Scheme.ΓSpecIso R₀).hom s
    let x' : Γ(tilde M₀, ⊤) := x
    have hs : s = (Scheme.ΓSpecIso R₀).inv r := by simp [r]
    exact (congrArg (tilde.isoTop M₀).inv ((congrArg (· • x') hs).trans
      (smul_tilde_top_eq_commRingCat R₀ M₀ r x').symm)).trans
      (map_smul (tilde.isoTop M₀).inv.hom r x')

private noncomputable def specSymTopGradedHom :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R₀ M₀ →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Spec R₀, ⊤)
        ((Scheme.Modules.sectionsFunctor ⊤).obj (tilde M₀)) where
  __ := SymmetricAlgebra.mapₛₗ (specTildeTopSemilinear R₀ M₀)
  map_mem hx := TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ hx

private noncomputable def specSymTopGradedHomInv :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Spec R₀, ⊤)
      ((Scheme.Modules.sectionsFunctor ⊤).obj (tilde M₀)) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R₀ M₀ where
  __ := SymmetricAlgebra.mapₛₗ (specTildeTopSemilinearInv R₀ M₀)
  map_mem hx := TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ hx

private lemma specSymTopGradedHom_leftInv :
    Function.LeftInverse (specSymTopGradedHomInv R₀ M₀) (specSymTopGradedHom R₀ M₀) := by
  have h : (specSymTopGradedHomInv R₀ M₀).toRingHom.comp (specSymTopGradedHom R₀ M₀).toRingHom =
      RingHom.id _ := SymmetricAlgebra.ringHom_ext (RingHom.ext fun r ↦ by
    change SymmetricAlgebra.mapₛₗ (specTildeTopSemilinearInv R₀ M₀)
      (SymmetricAlgebra.mapₛₗ (specTildeTopSemilinear R₀ M₀) (algebraMap R₀ _ r)) = _
    rw [SymmetricAlgebra.mapₛₗ_algebraMap, SymmetricAlgebra.mapₛₗ_algebraMap]
    exact congrArg (algebraMap R₀ _) ((Scheme.ΓSpecIso R₀).inv_hom_id_apply r)) fun m ↦ by
    change SymmetricAlgebra.mapₛₗ (specTildeTopSemilinearInv R₀ M₀)
      (SymmetricAlgebra.mapₛₗ (specTildeTopSemilinear R₀ M₀) (SymmetricAlgebra.ι R₀ M₀ m)) = _
    rw [SymmetricAlgebra.mapₛₗ_ι, SymmetricAlgebra.mapₛₗ_ι]
    exact congrArg (SymmetricAlgebra.ι R₀ M₀) ((tilde.isoTop M₀).hom_inv_id_apply m)
  exact fun x ↦ RingHom.congr_fun h x

private lemma specSymTopGradedHom_rightInv :
    Function.RightInverse (specSymTopGradedHomInv R₀ M₀) (specSymTopGradedHom R₀ M₀) := by
  have h : (specSymTopGradedHom R₀ M₀).toRingHom.comp (specSymTopGradedHomInv R₀ M₀).toRingHom =
      RingHom.id _ := SymmetricAlgebra.ringHom_ext (RingHom.ext fun s ↦ by
    change SymmetricAlgebra.mapₛₗ (specTildeTopSemilinear R₀ M₀)
      (SymmetricAlgebra.mapₛₗ (specTildeTopSemilinearInv R₀ M₀)
        (algebraMap Γ(Spec R₀, ⊤) _ s)) = _
    rw [SymmetricAlgebra.mapₛₗ_algebraMap, SymmetricAlgebra.mapₛₗ_algebraMap]
    exact congrArg (algebraMap Γ(Spec R₀, ⊤) _)
      ((Scheme.ΓSpecIso R₀).hom_inv_id_apply s)) fun y ↦ by
    change SymmetricAlgebra.mapₛₗ (specTildeTopSemilinear R₀ M₀)
      (SymmetricAlgebra.mapₛₗ (specTildeTopSemilinearInv R₀ M₀) (SymmetricAlgebra.ι _ _ y)) = _
    rw [SymmetricAlgebra.mapₛₗ_ι, SymmetricAlgebra.mapₛₗ_ι]
    exact congrArg (SymmetricAlgebra.ι _ _) ((tilde.isoTop M₀).inv_hom_id_apply y)
  exact fun x ↦ RingHom.congr_fun h x

end CommRingCatTilde

variable (R : Type u) [CommRing R]

/-- Over an affine base `Spec R`, the relative projective bundle of `tilde M` is canonically
isomorphic to `Proj (Sym_R M)`. -/
noncomputable def projectiveBundleSpecIso (M : ModuleCat.{u} R) :
    (Spec (.of R)).projectiveBundle ⟨tilde (R := .of R) M, inferInstance⟩ ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) :=
  have := isIso_projectiveBundleChart_top (Spec (.of R)) ⟨tilde (R := .of R) M, inferInstance⟩
  (asIso ((Spec (.of R)).projectiveBundleChart ⟨tilde (R := .of R) M, inferInstance⟩
    (isAffineOpen_top (Spec (.of R))))).symm ≪≫
    Proj.mapIso (specSymTopGradedHom (.of R) M) (specSymTopGradedHomInv (.of R) M)
      (specSymTopGradedHom_rightInv (.of R) M) (specSymTopGradedHom_leftInv (.of R) M)

/-- `(projectiveBundleSpecIso R M).inv` commutes with the structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)]
theorem projectiveBundleSpecIso_inv_toBase (M : ModuleCat.{u} R) :
    (projectiveBundleSpecIso R M).inv ≫
      (Spec (.of R)).projectiveBundleToBase ⟨tilde (R := .of R) M, inferInstance⟩ =
      TauCeti.SymmetricAlgebra.projToSpec R M := by
  have hchart := (Spec (.of R)).projectiveBundleChart_toBase
    ⟨tilde (R := .of R) M, inferInstance⟩ (isAffineOpen_top (Spec (.of R)))
  have hfrom : (isAffineOpen_top (Spec (.of R))).fromSpec =
      Spec.map (Scheme.ΓSpecIso (.of R)).inv :=
    (IsAffineOpen.fromSpec_top (X := Spec (.of R))).trans (Scheme.isoSpec_Spec_inv (.of R))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hchart).trans
    ((congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hfrom)).trans <|
      projMapIso_inv_projToSpec_aux Γ(Spec (.of R), ⊤)
        ((Scheme.Modules.sectionsFunctor ⊤).obj (tilde (R := .of R) M))
        (Scheme.ΓSpecIso (.of R)).inv (specSymTopGradedHom (.of R) M)
        (specSymTopGradedHomInv (.of R) M)
        (specSymTopGradedHom_rightInv (.of R) M) (specSymTopGradedHom_leftInv (.of R) M)
        fun r ↦ SymmetricAlgebra.mapₛₗ_algebraMap (specTildeTopSemilinear (.of R) M) r))

/-- `(projectiveBundleSpecIso R M).hom` commutes with the structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)]
theorem projectiveBundleSpecIso_hom_projToSpec (M : ModuleCat.{u} R) :
    (projectiveBundleSpecIso R M).hom ≫ TauCeti.SymmetricAlgebra.projToSpec R M =
      (Spec (.of R)).projectiveBundleToBase ⟨tilde (R := .of R) M, inferInstance⟩ := by
  rw [← projectiveBundleSpecIso_inv_toBase R M, Iso.hom_inv_id_assoc]

/-- Over `Spec R`, the relative projective bundle of the quasi-coherent module attached to any
`R`-module `M` is canonically isomorphic to `Proj (Sym_R M)`. -/
noncomputable def projectiveBundleSpecModuleIso (M : Type u) [AddCommGroup M] [Module R M] :
    (Spec (.of R)).projectiveBundle ⟨tilde (R := .of R) (ModuleCat.of R M), inferInstance⟩ ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) :=
  projectiveBundleSpecIso R (ModuleCat.of R M)

/-- `(projectiveBundleSpecModuleIso R M).hom` commutes with the structure morphisms to
`Spec R`. -/
@[reassoc (attr := simp)]
theorem projectiveBundleSpecModuleIso_hom_projToSpec (M : Type u) [AddCommGroup M] [Module R M] :
    (projectiveBundleSpecModuleIso R M).hom ≫ TauCeti.SymmetricAlgebra.projToSpec R M =
      (Spec (.of R)).projectiveBundleToBase
        ⟨tilde (R := .of R) (ModuleCat.of R M), inferInstance⟩ :=
  projectiveBundleSpecIso_hom_projToSpec R (ModuleCat.of R M)

/-- `(projectiveBundleSpecModuleIso R M).inv` commutes with the structure morphisms to
`Spec R`. -/
@[reassoc (attr := simp)]
theorem projectiveBundleSpecModuleIso_inv_toBase (M : Type u) [AddCommGroup M] [Module R M] :
    (projectiveBundleSpecModuleIso R M).inv ≫ (Spec (.of R)).projectiveBundleToBase
      ⟨tilde (R := .of R) (ModuleCat.of R M), inferInstance⟩ =
      TauCeti.SymmetricAlgebra.projToSpec R M :=
  projectiveBundleSpecIso_inv_toBase R (ModuleCat.of R M)

end AffineBase

end ProjectiveBundle

end Scheme

/-! ### Projective and quasi-projective morphisms -/

/-- A morphism of schemes `f : X ⟶ S` is *projective* if there exist a quasi-coherent
`𝒪_S`-module `E` of finite type and a closed immersion `i : X ⟶ S.projectiveBundle E` such that
`i ≫ S.projectiveBundleToBase E = f`. -/
class IsProjective {X S : Scheme.{u}} (f : X ⟶ S) : Prop where
  /-- Existence of a finite-type quasi-coherent sheaf `E` on `S` and a closed `S`-immersion into
  `S.projectiveBundle E`. -/
  exists_isClosedImmersion :
    ∃ (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S) (_ : E.obj.IsFiniteType)
      (i : X ⟶ S.projectiveBundle E), IsClosedImmersion i ∧ i ≫ S.projectiveBundleToBase E = f

/-- Unpacking equivalence for `AlgebraicGeometry.IsProjective`. -/
@[grind =]
theorem isProjective_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    IsProjective f ↔
      ∃ (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S) (_ : E.obj.IsFiniteType)
        (i : X ⟶ S.projectiveBundle E), IsClosedImmersion i ∧ i ≫ S.projectiveBundleToBase E = f :=
  ⟨fun h ↦ h.exists_isClosedImmersion, fun h ↦ ⟨h⟩⟩

/-- A morphism of schemes `f : X ⟶ S` is *quasi-projective* if `f` is locally of finite type and
quasi-compact (i.e. of finite type) and admits an `S`-immersion `i : X ⟶ S.projectiveBundle E`
into the relative projective bundle of a finite-type quasi-coherent `𝒪_S`-module `E`. -/
class IsQuasiProjective {X S : Scheme.{u}} (f : X ⟶ S) : Prop extends
    LocallyOfFiniteType f, QuasiCompact f where
  /-- Existence of a finite-type quasi-coherent sheaf `E` on `S` and an `S`-immersion into
  `S.projectiveBundle E`. -/
  exists_isImmersion :
    ∃ (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S) (_ : E.obj.IsFiniteType)
      (i : X ⟶ S.projectiveBundle E), IsImmersion i ∧ i ≫ S.projectiveBundleToBase E = f

/-- Unpacking equivalence for `AlgebraicGeometry.IsQuasiProjective`. -/
@[grind =]
theorem isQuasiProjective_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    IsQuasiProjective f ↔
      LocallyOfFiniteType f ∧ QuasiCompact f ∧
        ∃ (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S) (_ : E.obj.IsFiniteType)
          (i : X ⟶ S.projectiveBundle E), IsImmersion i ∧ i ≫ S.projectiveBundleToBase E = f :=
  ⟨fun h ↦ ⟨h.toLocallyOfFiniteType, h.toQuasiCompact, h.exists_isImmersion⟩,
    fun ⟨hlft, hqc, hex⟩ ↦
      { toLocallyOfFiniteType := hlft, toQuasiCompact := hqc, exists_isImmersion := hex }⟩

namespace Scheme

/-- The structure morphism `ℙ_S(E) ⟶ S` of any relative projective bundle is separated. -/
instance isSeparated_projectiveBundleToBase (S : Scheme.{u})
    (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S) :
    IsSeparated (S.projectiveBundleToBase E) :=
  CommMon.isSeparated_relativeProjToBase _

/-- When `E` is of finite type, the relative projective bundle `ℙ_S(E) ⟶ S` is proper. -/
instance isProper_projectiveBundleToBase (S : Scheme.{u})
    (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S) [E.obj.IsFiniteType] :
    IsProper (S.projectiveBundleToBase E) := by
  refine CommMon.isProper_relativeProjToBase (fun U hU ↦ ?_) (fun U _ ↦ ?_)
  · have : Module.Finite Γ(S, U) ((Scheme.Modules.sectionsFunctor U).obj (E.obj : S.Modules)) :=
      Scheme.Modules.finite_sections_of_isAffineOpen (E.obj : S.Modules) U hU
    exact Algebra.FiniteType.equiv inferInstance
      (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv E hU)
  · refine Module.Finite.of_surjective
      (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) ≫
        (Scheme.Modules.sectionsFunctor U).map
          (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj).toMon.one).hom ?_
    have : IsIso (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U)) := by
      rw [Scheme.Modules.sectionsFunctor_ε]; exact IsIso.id _
    have : IsIso (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj E).obj).toMon.one := by
      rw [TauCeti.AlgebraicGeometry.one_gradedSymmetricAlgebra]
      exact (Iso.app (SheafOfModules.symmetricPowerZeroIso S.sheaf).symm E.obj ≪≫
        eqToIso (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X E 0).symm).isIso_hom
    exact (ConcreteCategory.bijective_of_isIso _).2

/-- When `E` is of finite type, `ℙ_S(E) ⟶ S` is projective. -/
instance isProjective_projectiveBundleToBase (S : Scheme.{u})
    (E : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S) [E.obj.IsFiniteType] :
    IsProjective (S.projectiveBundleToBase E) :=
  ⟨⟨E, inferInstance, 𝟙 _, inferInstance, Category.id_comp _⟩⟩

end Scheme

/-- Every projective morphism of schemes is proper. -/
instance isProper_of_isProjective {X S : Scheme.{u}} (f : X ⟶ S) [h : IsProjective f] :
    IsProper f := by
  obtain ⟨E, _, i, _, rfl⟩ := h.exists_isClosedImmersion; infer_instance

/-- Every projective morphism of schemes is quasi-projective. -/
instance isQuasiProjective_of_isProjective {X S : Scheme.{u}} (f : X ⟶ S) [h : IsProjective f] :
    IsQuasiProjective f where
  exists_isImmersion := by
    obtain ⟨E, hE, i, _, hfac⟩ := h.exists_isClosedImmersion
    exact ⟨E, hE, i, inferInstance, hfac⟩

end AlgebraicGeometry
