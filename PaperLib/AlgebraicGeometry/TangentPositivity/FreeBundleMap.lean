module

public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.RelativeProj.BaseChange.SymmetricAlgebra
public import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Positivity
public import PaperLib.AlgebraicGeometry.TangentPositivity.ProjBundleTrivial

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Projection Map from a Trivial Projective Bundle to Projective Space

Constructs the canonical projection `freeProjMap Y K n : ℙ_Y(𝒪_Y^{⊕(n+1)}) ⟶ ℙⁿ_K` as a
base-change pullback square and identifies `freeProjMap^* 𝒪_{ℙⁿ_K}(1)` with
`𝒪_{ℙ(𝒪_Y^{⊕(n+1)})}(1)`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

section FreeBundleMap

/-- The free quasi-coherent sheaf `𝒪_Y^{⊕(n+1)}` on `Y`. -/
noncomputable abbrev freeQcoh (Y : Scheme.{u}) (n : ℕ) : QuasicoherentSheaf Y :=
  QuasicoherentSheaf.free Y (ULift.{u} (Fin (n + 1)))

private noncomputable def freeQcohBasis (Y : Scheme.{u}) (n : ℕ) (U : Y.Opens) :
    Module.Basis (Fin (n + 1)) Γ(Y, U)
      ((Scheme.Modules.sectionsFunctor U).obj (freeQcoh Y n).obj) :=
  (TauCeti.SheafOfModules.freeBasis (R := Y.sheaf) (ULift.{u} (Fin (n + 1))) (op U)).reindex
    Equiv.ulift

private lemma freeQcohBasis_apply (Y : Scheme.{u}) (n : ℕ) (U : Y.Opens) (k : Fin (n + 1)) :
    freeQcohBasis Y n U k =
      (SheafOfModules.freeSection (R := Y.ringCatSheaf) (ULift.up k)).eval (op U) :=
  (Module.Basis.reindex_apply
      (TauCeti.SheafOfModules.freeBasis (R := Y.sheaf) (ULift.{u} (Fin (n + 1))) (op U))
      Equiv.ulift k).trans
    (TauCeti.SheafOfModules.freeBasis_apply (R := Y.sheaf)
      (ULift.{u} (Fin (n + 1))) (op U) (ULift.up k))

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def freeBundleChartEquiv (Y : Scheme.{u}) (n : ℕ)
    (U : Y.AffineZariskiSite) :
    MvPolynomial (Fin (n + 1)) Γ(Y, U.toOpens) ≃ₐ[Γ(Y, U.toOpens)]
      (DirectSum ℕ fun m ↦
        Γ(((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.X m, U.toOpens)) :=
  (SymmetricAlgebra.equivMvPolynomial (freeQcohBasis Y n U.toOpens)).symm.trans
    (gradedSymmetricAlgebraSectionsEquiv (freeQcoh Y n) U.2)

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def freeBundleChartGradedHom {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) (n : ℕ) (U : Y.AffineZariskiSite) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ
      ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.gradedSectionsGrading U.toOpens :=
  let rU := (g.appLE ⊤ U.toOpens (le_top.trans g.preimage_top.ge)).hom.comp
    (Scheme.ΓSpecIso (.of R)).inv.hom
  { toRingHom := (freeBundleChartEquiv Y n U).toRingHom.comp (MvPolynomial.map rU)
    map_mem := fun {m} p hp ↦ by
      change gradedSymmetricAlgebraSectionsEquiv (freeQcoh Y n) U.2
          ((SymmetricAlgebra.equivMvPolynomial (freeQcohBasis Y n U.toOpens)).symm
            (MvPolynomial.map rU p)) ∈
        ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.gradedSectionsGrading U.toOpens m
      rw [gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff,
        ← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff
          _ _ (freeQcohBasis Y n U.toOpens) m,
        AlgEquiv.apply_symm_apply]
      exact ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp).map rU }

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma freeBundleChartGradedHom_naturality {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) (n : ℕ) {V U : Y.AffineZariskiSite} (i : V ⟶ U) :
    (((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.restrictGradedSectionsGradedHom
        ((Scheme.AffineZariskiSite.toOpensFunctor Y).map i)).comp
      (freeBundleChartGradedHom g n U) = freeBundleChartGradedHom g n V := by
  let j : V.toOpens ⟶ U.toOpens := (Scheme.AffineZariskiSite.toOpensFunctor Y).map i
  let rU := (g.appLE ⊤ U.toOpens (le_top.trans g.preimage_top.ge)).hom.comp
    (Scheme.ΓSpecIso (.of R)).inv.hom
  let rV := (g.appLE ⊤ V.toOpens (le_top.trans g.preimage_top.ge)).hom.comp
    (Scheme.ΓSpecIso (.of R)).inv.hom
  apply GradedRingHom.ext
  suffices hring :
      ((((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.restrictGradedSectionsGradedHom j).comp
          (freeBundleChartGradedHom g n U)).toRingHom =
        (freeBundleChartGradedHom g n V).toRingHom from fun x ↦ congrArg (· x) hring
  apply MvPolynomial.ringHom_ext
  · intro r
    change ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.restrictGradedSectionsGradedHom j
      (freeBundleChartGradedHom g n U (MvPolynomial.C r)) =
      freeBundleChartGradedHom g n V (MvPolynomial.C r)
    rw [CommMon.restrictGradedSectionsGradedHom_apply]
    change ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.restrictGradedSections j
      (freeBundleChartEquiv Y n U (MvPolynomial.map rU (MvPolynomial.C r))) =
      freeBundleChartEquiv Y n V (MvPolynomial.map rV (MvPolynomial.C r))
    rw [MvPolynomial.map_C, MvPolynomial.map_C]
    have hC (W : Y.AffineZariskiSite) (c : Γ(Y, W.toOpens)) :
        freeBundleChartEquiv Y n W (MvPolynomial.C c) = algebraMap Γ(Y, W.toOpens) _ c :=
      (freeBundleChartEquiv Y n W).commutes c
    rw [hC U, hC V, CommMon.restrictGradedSections_algebraMap]
    have hres : (Scheme.ΓSpecIso (.of R)).inv ≫
        g.appLE ⊤ U.toOpens (le_top.trans g.preimage_top.ge) ≫ Y.presheaf.map j.op =
        (Scheme.ΓSpecIso (.of R)).inv ≫
          g.appLE ⊤ V.toOpens (le_top.trans g.preimage_top.ge) := by
      rw [g.appLE_map]
    exact congrArg (algebraMap Γ(Y, V.toOpens) _) (ConcreteCategory.congr_hom hres r)
  · intro k
    change ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.restrictGradedSectionsGradedHom j
      (freeBundleChartGradedHom g n U (MvPolynomial.X k)) =
      freeBundleChartGradedHom g n V (MvPolynomial.X k)
    rw [CommMon.restrictGradedSectionsGradedHom_apply]
    change ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.restrictGradedSections j
      (freeBundleChartEquiv Y n U (MvPolynomial.map rU (MvPolynomial.X k))) =
      freeBundleChartEquiv Y n V (MvPolynomial.map rV (MvPolynomial.X k))
    rw [MvPolynomial.map_X, MvPolynomial.map_X]
    have hX (W : Y.AffineZariskiSite) :
        freeBundleChartEquiv Y n W (MvPolynomial.X k) =
          gradedSymmetricAlgebraSectionsEquiv (freeQcoh Y n) W.2
            (SymmetricAlgebra.ι Γ(Y, W.toOpens) _ (freeQcohBasis Y n W.toOpens k)) := by
      change gradedSymmetricAlgebraSectionsEquiv (freeQcoh Y n) W.2
        ((SymmetricAlgebra.equivMvPolynomial (freeQcohBasis Y n W.toOpens)).symm
          (MvPolynomial.X k)) = _
      congr 1
      apply (SymmetricAlgebra.equivMvPolynomial (freeQcohBasis Y n W.toOpens)).injective
      rw [AlgEquiv.apply_symm_apply, SymmetricAlgebra.equivMvPolynomial_ι,
        Module.Basis.constr_basis]
    rw [hX U, hX V, gradedSymmetricAlgebraSectionsEquiv_restrict (freeQcoh Y n) U.2 V.2 j]
    congr 1
    refine (SymmetricAlgebra.mapₛₗ_ι _ _).trans
      (congrArg (SymmetricAlgebra.ι Γ(Y, V.toOpens) _) ?_)
    change ((freeQcoh Y n).obj.val.map j.op) (freeQcohBasis Y n U.toOpens k) =
      freeQcohBasis Y n V.toOpens k
    rw [freeQcohBasis_apply, freeQcohBasis_apply]
    exact (SheafOfModules.freeSection (R := Y.ringCatSheaf) (ULift.up k)).property j.op

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma isBaseChange_freeBundleChartGradedHom {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) (n : ℕ) (U : Y.AffineZariskiSite) :
    let A := ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj
    let φ := freeBundleChartGradedHom g n U
    let rU := (g.appLE ⊤ U.toOpens (le_top.trans g.preimage_top.ge)).hom.comp
      (Scheme.ΓSpecIso (.of R)).inv.hom
    HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U.toOpens) ≤
      HomogeneousIdeal.map φ
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) ∧
    ∀ hirr, IsPullback (Proj.map φ hirr) (Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens))
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
      (Spec.map (CommRingCat.ofHom rU)) := by
  intro A φ rU
  let _ : Algebra R Γ(Y, U.toOpens) := rU.toAlgebra
  let _ : Algebra R (DirectSum ℕ fun m ↦ Γ(A.X m, U.toOpens)) :=
    ((algebraMap Γ(Y, U.toOpens) _).comp rU).toAlgebra
  have : IsScalarTower R Γ(Y, U.toOpens) (DirectSum ℕ fun m ↦ Γ(A.X m, U.toOpens)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f : MvPolynomial (Fin (n + 1)) R →ₐ[R] (DirectSum ℕ fun m ↦ Γ(A.X m, U.toOpens)) :=
    AlgHom.mk φ.toRingHom fun r ↦ by
      change freeBundleChartEquiv Y n U (MvPolynomial.map rU (MvPolynomial.C r)) = _
      rw [MvPolynomial.map_C]
      exact (freeBundleChartEquiv Y n U).commutes (rU r)
  let e := (MvPolynomial.algebraTensorAlgEquiv R Γ(Y, U.toOpens)).toLinearEquiv.trans
    (freeBundleChartEquiv Y n U).toLinearEquiv
  have hbc : IsBaseChange Γ(Y, U.toOpens) f.toLinearMap :=
    IsBaseChange.of_equiv e fun p ↦ by
      change freeBundleChartEquiv Y n U
        (MvPolynomial.algebraTensorAlgEquiv R Γ(Y, U.toOpens) (1 ⊗ₜ p)) = _
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]; rfl
  exact ⟨HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ φ _ hbc,
    fun hirr ↦ Proj.isPullback_map_of_isBaseChange _ φ _ hbc⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def freeProjToMvProj {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) (n : ℕ) :
    Y.projectiveBundle (freeQcoh Y n) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  let A := ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj
  colimit.desc A.relativeProjGluingData.functor
    { pt := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      ι :=
        { app := fun U ↦ Proj.map (freeBundleChartGradedHom g n U)
            (isBaseChange_freeBundleChartGradedHom g n U).1
          naturality := fun {V U} i ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map]
            have hcomp := Proj.map_comp
              (f := freeBundleChartGradedHom g n U)
              (g := A.restrictGradedSectionsGradedHom
                ((Scheme.AffineZariskiSite.toOpensFunctor Y).map i))
              (hf := (isBaseChange_freeBundleChartGradedHom g n U).1)
              (hg := A.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)
            have hcongr : Proj.map ((A.restrictGradedSectionsGradedHom
                ((Scheme.AffineZariskiSite.toOpensFunctor Y).map i)).comp
                  (freeBundleChartGradedHom g n U))
                  (HomogeneousIdeal.irrelevant_le_map_comp
                    (isBaseChange_freeBundleChartGradedHom g n U).1
                    (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)) =
                Proj.map (freeBundleChartGradedHom g n V)
                  (isBaseChange_freeBundleChartGradedHom g n V).1 :=
              Proj.map_congr (freeBundleChartGradedHom_naturality g n i) _ _
            exact (congrArg (· ≫ _) (A.relativeProjGluingData_functor_map i)).trans
              (hcomp.symm.trans (hcongr.trans (Category.comp_id _).symm)) } }

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma isPullback_freeProjToMvProj {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) (n : ℕ) :
    IsPullback (Y.projectiveBundleToBase (freeQcoh Y n)) (freeProjToMvProj g n) g
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) := by
  let A := ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj
  refine Scheme.isPullback_of_openCover (Y.projectiveBundleToBase (freeQcoh Y n))
    (freeProjToMvProj g n) g (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (Scheme.AffineZariskiSite.directedCover Y) fun U ↦ ?_
  let rU := (g.appLE ⊤ U.toOpens (le_top.trans g.preimage_top.ge)).hom.comp
    (Scheme.ΓSpecIso (.of R)).inv.hom
  have hirr := (isBaseChange_freeBundleChartGradedHom g n U).1
  have hpbU := (isBaseChange_freeBundleChartGradedHom g n U).2 hirr
  have hSpecU : Spec.map (CommRingCat.ofHom rU) = U.2.fromSpec ≫ g := by
    change Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫
      g.appLE ⊤ U.toOpens (le_top.trans g.preimage_top.ge)) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top _) U.2
      (le_top.trans g.preimage_top.ge)
  have hcov := A.isPullback_relativeProjCover U
  have hfac : A.relativeProjCover.f U ≫ freeProjToMvProj g n =
      Proj.map (freeBundleChartGradedHom g n U) hirr :=
    colimit.ι_desc _ U
  have hpbU' : IsPullback (Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens) ≫ U.2.isoSpec.inv)
      (A.relativeProjCover.f U ≫ freeProjToMvProj g n) (U.toOpens.ι ≫ g)
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :=
    hpbU.flip.of_iso (Iso.refl _) U.2.isoSpec.symm (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]; rfl)
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; exact hfac.symm)
      (by rw [Iso.refl_hom, Category.comp_id, hSpecU, ← Category.assoc]; rfl) (by simp)
  exact hpbU'.of_iso hcov.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id]; exact hcov.flip.isoPullback_hom_snd.symm)
    (by
      simp only [Iso.refl_hom, Category.comp_id]
      exact (hcov.flip.isoPullback_hom_fst_assoc (freeProjToMvProj g n)).symm)
    (by simp) (by simp)

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def mvToSymGradedHom (K : Type u) [CommRing K] (n : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K) where
  toRingHom :=
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (n + 1)))).symm.toRingHom
  map_mem {d p} hp := by
    refine (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K _
      (Pi.basisFun K (Fin (n + 1))) d _).mp ?_
    change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (n + 1)))
      ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (n + 1)))).symm p)).IsHomogeneous d
    rw [AlgEquiv.apply_symm_apply]
    exact (MvPolynomial.mem_homogeneousSubmodule d p).mp hp

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def symToMvGradedHom (K : Type u) [CommRing K] (n : ℕ) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K where
  toRingHom :=
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (n + 1)))).toRingHom
  map_mem {d x} hx :=
    (MvPolynomial.mem_homogeneousSubmodule d _).mpr
      ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K _
        (Pi.basisFun K (Fin (n + 1))) d x).mpr hx)

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def mvProjIsoSym (K : Type u) [CommRing K] (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) :=
  Proj.mapIso (symToMvGradedHom K n) (mvToSymGradedHom K n)
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (n + 1)))).apply_symm_apply
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (n + 1)))).symm_apply_apply

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def mvProjIsoProjectiveSpace (K : Type u) [CommRing K] (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) ≅ projectiveSpace K n :=
  mvProjIsoSym K n ≪≫ projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma isPullback_freeProjToProjSpace {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (n : ℕ) :
    let α_pb : Y.projectiveBundle (freeQcoh Y n) ⟶ projectiveSpace K n :=
      freeProjToMvProj (Y ↘ Spec (.of K)) n ≫ (mvProjIsoProjectiveSpace K n).hom
    IsPullback (Y.projectiveBundleToBase (freeQcoh Y n)) α_pb
      (Y ↘ Spec (.of K)) (projectiveSpace K n ↘ Spec (.of K)) := by
  intro α_pb
  have hover1 : (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))).hom ≫
      (projectiveSpace K n ↘ Spec (.of K)) =
      Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) := by
    rw [comp_over, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      Proj.toSpecCoeff_homogeneousSubmodule]
  have hhom : (mvProjIsoSym K n).hom =
      Proj.map (symToMvGradedHom K n)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (n + 1)))).surjective) :=
    Proj.mapIso_hom _ _ _ _
  have hover2 : (mvProjIsoSym K n).hom ≫
      Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := by
    rw [hhom]
    refine Proj.map_toSpecCoeff _ (symToMvGradedHom K n) _ fun r ↦ Subtype.ext ?_
    exact (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (n + 1)))).commutes r
  have hover : (mvProjIsoProjectiveSpace K n).hom ≫ (projectiveSpace K n ↘ Spec (.of K)) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := by
    change ((mvProjIsoSym K n).hom ≫
      (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))).hom) ≫
      (projectiveSpace K n ↘ Spec (.of K)) = _
    rw [Category.assoc, hover1, hover2]
  exact (isPullback_freeProjToMvProj (Y ↘ Spec (.of K)) n).of_iso (Iso.refl _) (Iso.refl _)
    (mvProjIsoProjectiveSpace K n) (Iso.refl _) (by simp) (by simp [α_pb]) (by simp)
    (by simpa using hover.symm)

/-- The `i`-th canonical global section of `𝒪_{ℙ_Y(𝒪_Y^{⊕(n+1)})}(1)`. -/
noncomputable def freeTwistSec (Y : Scheme.{u}) (n : ℕ) (i : Fin (n + 1)) :
    Γ((Y.projectiveBundleTwistingInvertibleSheaf (freeQcoh Y n) 1).obj, ⊤) :=
  let GQ := freeQcoh Y n
  let π₀ := Y.projectiveBundleToBase GQ
  let L₀ := Y.projectiveBundleTwistingInvertibleSheaf GQ 1
  let e_i : Γ(GQ.obj, ⊤) :=
    (SheafOfModules.freeSection (R := Y.ringCatSheaf) (ULift.up i)).eval (op ⊤)
  let s1 : Γ((SheafOfModules.symmetricPower Y.sheaf 1).obj GQ.obj, ⊤) :=
    ((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app GQ.obj).val.app (op ⊤) e_i
  let s2 : Γ(L₀.obj, π₀ ⁻¹ᵁ ⊤) :=
    Scheme.Modules.Hom.app (Y.projectiveBundleSymToTwistingSheaf GQ 1) ⊤ s1
  L₀.obj.presheaf.map (eqToHom π₀.preimage_top).op s2

private lemma symmetricPowerSectionsIso_one_hom_inv {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (m : Γ(F, U)) :
    (F.symmetricPowerSectionsIso hU 1).hom
        ((ModuleCat.symmetricPower.iso₁
          (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U))).inv m) =
      ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app F).val.app (op U) m := by
  let S : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := F
  let e1 := (PresheafOfModulesOfCommRing.symmetricPowerOneIso X.sheaf.obj).hom.app S.val
  let P₁ := (PresheafOfModulesOfCommRing.symmetricPower (R := X.sheaf.obj) 1).obj S.val
  let x₁ : P₁.obj (op U) :=
    (ModuleCat.symmetricPower.iso₁
      (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U))).inv m
  have h1 : (_root_.SheafOfModules.symmetricPowerIso (R := X.sheaf) 1 S).inv ≫
      (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app S =
    (PresheafOfModules.sheafification
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).map e1 ≫
      (TauCeti.SheafOfModules.sheafificationIso
        (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) S).hom :=
    (congrArg ((_root_.SheafOfModules.symmetricPowerIso (R := X.sheaf) 1 S).inv ≫ ·)
      (_root_.SheafOfModules.symmetricPowerOneIso_hom_app (R := X.sheaf) S)).trans
      (Iso.inv_hom_id_assoc _ _)
  have hunit : (PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app P₁ ≫
      (((_root_.SheafOfModules.symmetricPowerIso (R := X.sheaf) 1 S).inv ≫
        (_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app S)).val = e1 :=
    (congrArg _ (congrArg SheafOfModules.Hom.val h1)).trans
      (TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
        (R := TauCeti.SheafOfModules.ringCatSheaf X.sheaf) (P := P₁) (M := S) e1)
  have he1 : e1.app (op U) x₁ = m :=
    (ConcreteCategory.congr_hom
      (PresheafOfModulesOfCommRing.symmetricPowerOneIso_hom_app_app
        (R := X.sheaf.obj) S.val (op U)) x₁).trans
      ((ModuleCat.symmetricPower.iso₁
        (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U))).inv_hom_id_apply m)
  have hkey : ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app S).val.app (op U)
      ((F.symmetricPowerSectionsIso hU 1).hom x₁) = m :=
    (congrArg (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app S).val.app (op U))
      (Scheme.Modules.symmetricPowerSectionsIso_hom_apply F hU 1 x₁)).trans
      ((ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app (op U)) hunit) x₁).trans he1)
  have hl : ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app S).val.app (op U)
      (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app S).val.app (op U)
        ((F.symmetricPowerSectionsIso hU 1).hom x₁)) =
      (F.symmetricPowerSectionsIso hU 1).hom x₁ :=
    ConcreteCategory.congr_hom
      (congrArg (fun α ↦ α.val.app (op U))
        ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).hom_inv_id_app S))
      ((F.symmetricPowerSectionsIso hU 1).hom x₁)
  exact hl.symm.trans (congrArg
    (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app S).val.app (op U)) hkey)

private lemma gradedSymmetricAlgebraSectionsEquiv_ι {X : Scheme.{u}} (F : QuasicoherentSheaf X)
    {U : X.Opens} (hU : IsAffineOpen U) (m : Γ(F.obj, U)) :
    gradedSymmetricAlgebraSectionsEquiv F hU
        (SymmetricAlgebra.ι Γ(X, U) ((Scheme.Modules.sectionsFunctor U).obj F.obj) m) =
      DirectSum.of (fun n ↦ Γ(((gradedSymmetricAlgebra X).obj F).obj.X n, U)) 1
        (((eqToHom (gradedSymmetricAlgebra_obj_obj_X F 1).symm).app U)
          (((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app F.obj).val.app
            (op U) m)) := by
  let M_U : ModuleCat.{u} Γ(X, U) := (Scheme.Modules.sectionsFunctor U).obj F.obj
  let x₁ : M_U.symmetricPower 1 := (ModuleCat.symmetricPower.iso₁ M_U).inv m
  have h1 : SymmetricAlgebra.ι Γ(X, U) M_U m = x₁.1 :=
    (ModuleCat.symmetricPower.coe_iso₁_inv_apply M_U m).symm
  exact (congrArg (gradedSymmetricAlgebraSectionsEquiv F hU) h1).trans <|
    (gradedSymmetricAlgebraSectionsEquiv_homogeneous F hU 1 x₁).trans <|
      congrArg (DirectSum.of _ 1) (congrArg
        ((eqToHom (gradedSymmetricAlgebra_obj_obj_X F 1).symm).app U)
        (symmetricPowerSectionsIso_one_hom_inv F.obj hU m))

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma freeBundleChartGradedHom_X {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) (n : ℕ) (U : Y.AffineZariskiSite) (i : Fin (n + 1)) :
    (freeBundleChartGradedHom g n U (MvPolynomial.X i) :
        DirectSum ℕ fun m ↦
          Γ(((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.X m, U.toOpens)) =
      DirectSum.of (fun m ↦
        Γ(((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.X m, U.toOpens)) 1
        (((eqToHom (gradedSymmetricAlgebra_obj_obj_X (freeQcoh Y n) 1).symm).app U.toOpens)
          (((_root_.SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app
            (freeQcoh Y n).obj).val.app (op U.toOpens) (freeQcohBasis Y n U.toOpens i))) := by
  change freeBundleChartEquiv Y n U (MvPolynomial.map _ (MvPolynomial.X i)) = _
  rw [MvPolynomial.map_X]
  have hX : freeBundleChartEquiv Y n U (MvPolynomial.X i) =
      gradedSymmetricAlgebraSectionsEquiv (freeQcoh Y n) U.2
        (SymmetricAlgebra.ι Γ(Y, U.toOpens) _ (freeQcohBasis Y n U.toOpens i)) := by
    change gradedSymmetricAlgebraSectionsEquiv (freeQcoh Y n) U.2
      ((SymmetricAlgebra.equivMvPolynomial (freeQcohBasis Y n U.toOpens)).symm
        (MvPolynomial.X i)) = _
    congr 1
    apply (SymmetricAlgebra.equivMvPolynomial (freeQcohBasis Y n U.toOpens)).injective
    rw [AlgEquiv.apply_symm_apply, SymmetricAlgebra.equivMvPolynomial_ι,
      Module.Basis.constr_basis]
  exact hX.trans (gradedSymmetricAlgebraSectionsEquiv_ι (freeQcoh Y n) U.2 _)

private noncomputable def chartPullbackTwistingIso {Y : Scheme.{u}}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ m, (A.X m).IsQuasicoherent]
    (U : Y.AffineZariskiSite) :
    (Scheme.Modules.pullback (A.relativeProjCover.f U)).obj (A.relativeProjTwistingSheaf 1) ≅
      Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1 :=
  ((Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).symm.app
      (A.relativeProjTwistingSheaf 1)) ≪≫
    (A.restrictRelativeProjTwistingSheafIso 1 U)

private lemma restrictFunctorIsoPullback_inv_pullbackSectionsLE
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.restrictFunctorIsoPullback f).inv.app M).app ⊤
        (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) =
      ((Scheme.Modules.restrictFunctor f).obj M).presheaf.map (homOfLE f.preimage_top.ge).op
        (M.presheaf.map (homOfLE (f.image_preimage_le ⊤)).op s) := by
  let isoRP := Scheme.Modules.restrictFunctorIsoPullback f
  have hadj : (Scheme.Modules.restrictAdjunction f).unit.app M ≫
      (Scheme.Modules.pushforward f).map (isoRP.hom.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M :=
    Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction f)
      (Scheme.Modules.pullbackPushforwardAdjunction f) M
  have he := congrArg (fun a ↦ a.app ⊤ s) hadj
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app, ← Scheme.Hom.pullbackSections_apply] at he
  have hinv_pb : (isoRP.inv.app M).app (f ⁻¹ᵁ ⊤) (f.pullbackSections M ⊤ s) =
      M.presheaf.map (homOfLE (f.image_preimage_le ⊤)).op s := by
    rw [← he]
    have hhi := congrArg (fun a ↦ a.app (f ⁻¹ᵁ ⊤)
      (M.presheaf.map (homOfLE (f.image_preimage_le ⊤)).op s))
      (isoRP.hom_inv_id_app M)
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at hhi
    exact hhi
  rw [f.pullbackSectionsLE_apply]
  exact (NatTrans.naturality_apply (isoRP.inv.app M).mapPresheaf
    (homOfLE f.preimage_top.ge).op (f.pullbackSections M ⊤ s)).trans
    (congrArg _ hinv_pb)

private lemma presheaf_map_comp_subsingleton {X : Scheme.{u}} (T : X.Modules)
    {U V W : X.Opens} (f : V ⟶ W) (g : U ⟶ V) (h : U ⟶ W) (x : Γ(T, W)) :
    T.presheaf.map g.op (T.presheaf.map f.op x) = T.presheaf.map h.op x :=
  (Functor.map_comp_apply T.presheaf f.op g.op x).symm.trans
    (congrArg (fun k ↦ T.presheaf.map k x) (Subsingleton.elim _ _))

private lemma chartPullbackTwistingIso_pullbackSections {Y : Scheme.{u}}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ m, (A.X m).IsQuasicoherent]
    (U : Y.AffineZariskiSite) (s : Γ(A.relativeProjTwistingSheaf 1, ⊤)) :
    (chartPullbackTwistingIso A U).hom.app ⊤
        ((A.relativeProjCover.f U).pullbackSectionsLE (A.relativeProjTwistingSheaf 1) ⊤ ⊤
          (A.relativeProjCover.f U).preimage_top.ge s) =
      (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1).presheaf.map
        (eqToHom (A.relativeProjCover.f U).preimage_top).op
        (((A.relativeProjTwistingSheafGlueData 1).π U).app ⊤ s) := by
  let jU := A.relativeProjCover.f U
  let M := A.relativeProjTwistingSheaf 1
  let T := Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1
  let D := A.relativeProjTwistingSheafGlueData 1
  have hres1 := restrictFunctorIsoPullback_inv_pullbackSectionsLE jU M s
  have hle_img : jU ''ᵁ (jU ⁻¹ᵁ ⊤) ≤ ⊤ := jU.image_preimage_le ⊤
  have hres2 : (A.restrictRelativeProjTwistingSheafIso 1 U).hom.app ⊤
      (((Scheme.Modules.restrictFunctor jU).obj M).presheaf.map (homOfLE jU.preimage_top.ge).op
        (M.presheaf.map (homOfLE hle_img).op s)) =
      T.presheaf.map (homOfLE jU.preimage_top.ge).op
        ((D.restrictGluedHom U).app (jU ⁻¹ᵁ ⊤) (M.presheaf.map (homOfLE hle_img).op s)) :=
    (NatTrans.naturality_apply
      (A.restrictRelativeProjTwistingSheafIso 1 U).hom.mapPresheaf
      (homOfLE jU.preimage_top.ge).op (M.presheaf.map (homOfLE hle_img).op s)).trans
      (congrArg (fun (φ : (Scheme.Modules.restrictFunctor jU).obj M ⟶ T) ↦
          T.presheaf.map (homOfLE jU.preimage_top.ge).op
            (φ.app (jU ⁻¹ᵁ ⊤) (M.presheaf.map (homOfLE hle_img).op s)))
        (A.restrictRelativeProjTwistingSheafIso_hom 1 U))
  have hglue : (D.restrictGluedHom U).app (jU ⁻¹ᵁ ⊤)
        (M.presheaf.map (homOfLE hle_img).op s) =
      T.presheaf.map (eqToHom (jU.preimage_image_eq (jU ⁻¹ᵁ ⊤)).symm).op
        ((D.π U).app (jU ''ᵁ (jU ⁻¹ᵁ ⊤)) (M.presheaf.map (homOfLE hle_img).op s)) :=
    D.restrictGluedHom_app_apply U (jU ⁻¹ᵁ ⊤) (M.presheaf.map (homOfLE hle_img).op s)
  have hnat_pi : (D.π U).app (jU ''ᵁ (jU ⁻¹ᵁ ⊤))
      (M.presheaf.map (homOfLE hle_img).op s) =
      T.presheaf.map ((Opens.map jU.base).map (homOfLE hle_img)).op ((D.π U).app ⊤ s) :=
    NatTrans.naturality_apply (D.π U).mapPresheaf (homOfLE hle_img).op s
  have hglue2 : T.presheaf.map (eqToHom (jU.preimage_image_eq (jU ⁻¹ᵁ ⊤)).symm).op
      ((D.π U).app (jU ''ᵁ (jU ⁻¹ᵁ ⊤)) (M.presheaf.map (homOfLE hle_img).op s)) =
      T.presheaf.map (homOfLE jU.preimage_top.ge ≫
        eqToHom (A.relativeProjCover.f U).preimage_top).op ((D.π U).app ⊤ s) :=
    (congrArg (T.presheaf.map _) hnat_pi).trans
      (presheaf_map_comp_subsingleton T ((Opens.map jU.base).map (homOfLE hle_img))
        (eqToHom (jU.preimage_image_eq (jU ⁻¹ᵁ ⊤)).symm) _ _)
  have hstep3 : T.presheaf.map (homOfLE jU.preimage_top.ge).op
      ((D.restrictGluedHom U).app (jU ⁻¹ᵁ ⊤) (M.presheaf.map (homOfLE hle_img).op s)) =
      T.presheaf.map (eqToHom (A.relativeProjCover.f U).preimage_top).op ((D.π U).app ⊤ s) :=
    (congrArg (T.presheaf.map _) (hglue.trans hglue2)).trans
      (presheaf_map_comp_subsingleton T _ (homOfLE jU.preimage_top.ge) _ _)
  exact (congrArg ((A.restrictRelativeProjTwistingSheafIso 1 U).hom.app ⊤) hres1).trans
    (hres2.trans hstep3)

private lemma chartPullbackTwistingIso_pi_res_apply {Y : Scheme.{u}}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ m, (A.X m).IsQuasicoherent]
    (U : Y.AffineZariskiSite) (s : Γ(A.relativeProjTwistingSheaf 1, ⊤)) :
    (chartPullbackTwistingIso A U).hom.app ⊤
        ((A.relativeProjCover.f U).pullbackSectionsLE (A.relativeProjTwistingSheaf 1) ⊤ ⊤
          (A.relativeProjCover.f U).preimage_top.ge s) =
      (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1).presheaf.map
        (eqToHom (show A.relativeProjCover.f U ⁻¹ᵁ
            (A.relativeProjToBase ⁻¹ᵁ U.toOpens) = ⊤ from
          top_unique fun x _ ↦ by
            change (A.relativeProjCover.f U).base x ∈ A.relativeProjToBase ⁻¹ᵁ U.toOpens
            rw [A.relativeProjToBase_preimage U]
            exact Set.mem_range_self x).symm).op
        (((A.relativeProjTwistingSheafGlueData 1).π U).app
          (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
          ((A.relativeProjTwistingSheaf 1).presheaf.map
            (homOfLE (le_top : A.relativeProjToBase ⁻¹ᵁ U.toOpens ≤ ⊤)).op s)) := by
  let jU := A.relativeProjCover.f U
  let T := Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1
  let D := A.relativeProjTwistingSheafGlueData 1
  have hleU : A.relativeProjToBase ⁻¹ᵁ U.toOpens ≤ ⊤ := le_top
  have htopU : jU ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens) = ⊤ :=
    top_unique fun x _ ↦ by
      change jU.base x ∈ A.relativeProjToBase ⁻¹ᵁ U.toOpens
      rw [A.relativeProjToBase_preimage U]
      exact Set.mem_range_self x
  have h1 := chartPullbackTwistingIso_pullbackSections A U s
  have hnat : (D.π U).app (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
      ((A.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hleU).op s) =
      T.presheaf.map ((Opens.map jU.base).map (homOfLE hleU)).op ((D.π U).app ⊤ s) :=
    NatTrans.naturality_apply (D.π U).mapPresheaf (homOfLE hleU).op s
  have h2 : T.presheaf.map (eqToHom htopU.symm).op
      (T.presheaf.map ((Opens.map jU.base).map (homOfLE hleU)).op ((D.π U).app ⊤ s)) =
      T.presheaf.map (eqToHom jU.preimage_top).op ((D.π U).app ⊤ s) :=
    presheaf_map_comp_subsingleton T ((Opens.map jU.base).map (homOfLE hleU))
      (eqToHom htopU.symm) (eqToHom jU.preimage_top) ((D.π U).app ⊤ s)
  exact h1.trans (h2.symm.trans (congrArg (T.presheaf.map (eqToHom htopU.symm).op) hnat.symm))

private lemma res_projectiveBundleSymToTwistingSheaf {Y : Scheme.{u}}
    (n : ℕ) (U : Y.AffineZariskiSite) (i : Fin (n + 1)) :
    let GQ := freeQcoh Y n
    let e_top : Γ(GQ.obj, ⊤) :=
      (SheafOfModules.freeSection (R := Y.ringCatSheaf) (ULift.up i)).eval (op ⊤)
    let e_U : Γ(GQ.obj, U.toOpens) :=
      (SheafOfModules.freeSection (R := Y.ringCatSheaf) (ULift.up i)).eval (op U.toOpens)
    (((gradedSymmetricAlgebra Y).obj GQ).obj.relativeProjTwistingSheaf 1).presheaf.map
        (homOfLE (le_top : ((gradedSymmetricAlgebra Y).obj GQ).obj.relativeProjToBase ⁻¹ᵁ
          U.toOpens ≤ ⊤)).op
        ((((gradedSymmetricAlgebra Y).obj GQ).obj.relativeProjTwistingSheaf 1).presheaf.map
          (eqToHom ((gradedSymmetricAlgebra Y).obj GQ).obj.relativeProjToBase.preimage_top).op
          (Scheme.Modules.Hom.app (Y.projectiveBundleSymToTwistingSheaf GQ 1) ⊤
            (((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app GQ.obj).val.app (op ⊤)
              e_top))) =
      Scheme.Modules.Hom.app (Y.projectiveBundleSymToTwistingSheaf GQ 1) U.toOpens
        (((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app GQ.obj).val.app (op U.toOpens)
          e_U) := by
  intro GQ e_top e_U
  let A := ((gradedSymmetricAlgebra Y).obj GQ).obj
  let π₀ := A.relativeProjToBase
  have he_i : GQ.obj.val.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op e_top = e_U :=
    (SheafOfModules.freeSection (R := Y.ringCatSheaf) (ULift.up i)).property (homOfLE le_top).op
  have hs1_nat : ((SheafOfModules.symmetricPower Y.sheaf 1).obj GQ.obj).val.map
      (homOfLE (le_top : U.toOpens ≤ ⊤)).op
      (((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app GQ.obj).val.app (op ⊤) e_top) =
      ((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app GQ.obj).val.app (op U.toOpens) e_U :=
    (PresheafOfModules.naturality_apply
      ((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app GQ.obj).val
      (homOfLE (le_top : U.toOpens ≤ ⊤)).op e_top).symm.trans (congrArg _ he_i)
  have hnat_sym :
      (A.relativeProjTwistingSheaf 1).presheaf.map
        ((Opens.map π₀.base).map (homOfLE (le_top : U.toOpens ≤ ⊤))).op
        (Scheme.Modules.Hom.app (Y.projectiveBundleSymToTwistingSheaf GQ 1) ⊤
          (((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app GQ.obj).val.app (op ⊤)
            e_top)) =
      Scheme.Modules.Hom.app (Y.projectiveBundleSymToTwistingSheaf GQ 1) U.toOpens
        (((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app GQ.obj).val.app (op U.toOpens)
          e_U) :=
    (PresheafOfModules.naturality_apply (Y.projectiveBundleSymToTwistingSheaf GQ 1).val
      (homOfLE (le_top : U.toOpens ≤ ⊤)).op _).symm.trans (congrArg _ hs1_nat)
  exact (presheaf_map_comp_subsingleton (A.relativeProjTwistingSheaf 1)
    (eqToHom π₀.preimage_top) (homOfLE (le_top : π₀ ⁻¹ᵁ U.toOpens ≤ ⊤))
    ((Opens.map π₀.base).map (homOfLE (le_top : U.toOpens ≤ ⊤))) _).trans hnat_sym

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma chartPullbackTwistingIso_freeTwistSec {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) (n : ℕ) (U : Y.AffineZariskiSite) (i : Fin (n + 1)) :
    (chartPullbackTwistingIso ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj U).hom.app ⊤
        ((((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.relativeProjCover.f
            U).pullbackSectionsLE
          (((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.relativeProjTwistingSheaf 1) ⊤ ⊤
          (((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.relativeProjCover.f
            U).preimage_top.ge
          (freeTwistSec Y n i)) =
      Proj.toTwistingSheaf
        (((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.gradedSectionsGrading U.toOpens)
        (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
        ⟨freeBundleChartGradedHom g n U (MvPolynomial.X i),
          (freeBundleChartGradedHom g n U).map_mem
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X R i))⟩ := by
  let GQ := freeQcoh Y n
  let A := ((gradedSymmetricAlgebra Y).obj GQ).obj
  let T := Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1
  have hpi := chartPullbackTwistingIso_pi_res_apply A U (freeTwistSec Y n i)
  have hres := res_projectiveBundleSymToTwistingSheaf (Y := Y) n U i
  have hbasis : (SheafOfModules.freeSection (R := Y.ringCatSheaf) (ULift.up i)).eval
      (op U.toOpens) = freeQcohBasis Y n U.toOpens i :=
    (freeQcohBasis_apply Y n U.toOpens i).symm
  have hpi2 := Y.π_app_projectiveBundleSymToTwistingSheaf_app GQ 1 U
    (((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app GQ.obj).val.app (op U.toOpens)
      (freeQcohBasis Y n U.toOpens i))
  have hL0 : ((A.relativeProjTwistingSheafGlueData 1).π U).app
        (A.relativeProjToBase ⁻¹ᵁ U.toOpens)
        ((A.relativeProjTwistingSheaf 1).presheaf.map
          (homOfLE (le_top : A.relativeProjToBase ⁻¹ᵁ U.toOpens ≤ ⊤)).op
          (freeTwistSec Y n i)) =
      Proj.toTwistingSheaf (A.gradedSectionsGrading U.toOpens) (rfl : ((1 : ℕ) : ℤ) = 1)
        (A.relativeProjCover.f U ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens))
        ⟨freeBundleChartGradedHom g n U (MvPolynomial.X i),
          (freeBundleChartGradedHom g n U).map_mem
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X R i))⟩ := by
    refine (congrArg (((A.relativeProjTwistingSheafGlueData 1).π U).app _)
      (hres.trans (congrArg
        (fun x ↦ Scheme.Modules.Hom.app (Y.projectiveBundleSymToTwistingSheaf GQ 1) U.toOpens
          (((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app GQ.obj).val.app (op U.toOpens)
            x))
        hbasis))).trans (hpi2.trans ?_)
    congr 1
    exact Subtype.ext (by
      have hX := freeBundleChartGradedHom_X g n U i
      change (DirectSum.of _ 1 _ : DirectSum ℕ fun m ↦ Γ(A.X m, U.toOpens)) = _
      rw [← hX])
  exact hpi.trans ((congrArg (T.presheaf.map _) hL0).trans (Proj.res_toTwistingSheaf _ _ _))

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma symToMvGradedHom_ι {K : Type u} [CommRing K] (n : ℕ) (i : Fin (n + 1)) :
    symToMvGradedHom K n (SymmetricAlgebra.ι K (Fin (n + 1) → K) (Pi.single i 1)) =
      MvPolynomial.X i := by
  change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (n + 1))))
    (SymmetricAlgebra.ι K (Fin (n + 1) → K) (Pi.single i 1)) = _
  rw [SymmetricAlgebra.equivMvPolynomial_ι, ← Pi.basisFun_apply K (Fin (n + 1)) i,
    Module.Basis.constr_basis]

private lemma span_single_eq_top (R : Type u) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range fun i : Fin (n + 1) ↦ Pi.single i (1 : R)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rw [← (Pi.basisFun R (Fin (n + 1))).sum_repr x]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨i, (Pi.basisFun_apply R (Fin (n + 1)) i).symm⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma iSup_basicOpen_freeBundleChartGradedHom_X {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) (n : ℕ) (U : Y.AffineZariskiSite) :
    ⨆ i : Fin (n + 1), Proj.basicOpen
      (((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.gradedSectionsGrading U.toOpens)
      (freeBundleChartGradedHom g n U (MvPolynomial.X i)) = ⊤ := by
  let A := ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj
  let F := (freeBundleChartGradedHom g n U).comp (symToMvGradedHom R n)
  have hF : HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U.toOpens) ≤
      HomogeneousIdeal.map F
        (HomogeneousIdeal.irrelevant
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))) :=
    HomogeneousIdeal.irrelevant_le_map_comp
      (HomogeneousIdeal.irrelevant_le_map_of_surjective (symToMvGradedHom R n)
        (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (n + 1)))).surjective)
      (isBaseChange_freeBundleChartGradedHom g n U).1
  have hpre (i : Fin (n + 1)) :
      Proj.map F hF ⁻¹ᵁ
          Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))
            (SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single i 1)) =
        Proj.basicOpen (A.gradedSectionsGrading U.toOpens)
          (freeBundleChartGradedHom g n U (MvPolynomial.X i)) := by
    rw [Proj.map_preimage_basicOpen]
    change Proj.basicOpen _
        (freeBundleChartGradedHom g n U
          (symToMvGradedHom R n (SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single i 1)))) = _
    rw [symToMvGradedHom_ι]
  have hiSup : ⨆ i : Fin (n + 1),
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))
        (SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single i 1)) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (n + 1) → R)
      (fun i : Fin (n + 1) ↦ Pi.single i 1) (span_single_eq_top R n)
  rw [← funext hpre |> fun h ↦ congrArg iSup h, ← Scheme.Hom.preimage_iSup, hiSup,
    Scheme.Hom.preimage_top]

private lemma nonvanishingLocus_hom_app_noinst {X : Scheme.{u}} {M N : X.Modules}
    (hM : SheafOfModules.isInvertible X M) (hN : SheafOfModules.isInvertible X N)
    (e : M ≅ N) {U : X.Opens} (s : Γ(M, U)) :
    N.nonvanishingLocus (e.hom.app U s) = M.nonvanishingLocus s :=
  Scheme.Modules.nonvanishingLocus_hom_app e s

private lemma isGeneratingSectionFamily_freeTwistSec_chart
    {Y : Scheme.{u}} {A : CommMon (GradedObject ℕ Y.Modules)} [∀ m, (A.X m).IsQuasicoherent]
    (U : Y.AffineZariskiSite) (L₀ : InvertibleSheaf A.relativeProj) (s : Γ(L₀.obj, ⊤))
    (jU : Proj (A.gradedSectionsGrading U.toOpens) ⟶ A.relativeProj)
    (chIso : (Scheme.Modules.pullback jU).obj L₀.obj ≅
      Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1)
    {ι : Type u} (gen : ι → DirectSum ℕ fun d ↦ Γ(A.X d, U.toOpens))
    (hgen_mem : ∀ k, gen k ∈ A.gradedSectionsGrading U.toOpens 1)
    (hcover : ⨆ k, Proj.basicOpen (A.gradedSectionsGrading U.toOpens) (gen k) = ⊤)
    (b : A.gradedSectionsGrading U.toOpens 1)
    (hchSec : chIso.hom.app ⊤ (jU.pullbackSectionsLE L₀.obj ⊤ ⊤ jU.preimage_top.ge s) =
      Proj.toTwistingSheaf (A.gradedSectionsGrading U.toOpens) (rfl : ((1 : ℕ) : ℤ) = 1) ⊤ b)
    {y : Proj (A.gradedSectionsGrading U.toOpens)}
    (hy : y ∈ Proj.basicOpen (A.gradedSectionsGrading U.toOpens) b.1) :
    y ∈ jU ⁻¹ᵁ L₀.obj.nonvanishingLocus s := by
  let Z := Proj (A.gradedSectionsGrading U.toOpens)
  let _ : SheafOfModules.isInvertible Z ((Scheme.Modules.pullback jU).obj L₀.obj) :=
    ((InvertibleSheaf.pullback jU).obj L₀).property
  let _ : SheafOfModules.isInvertible Z
      (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1) :=
    (SheafOfModules.isInvertible _).prop_of_iso chIso
      ((InvertibleSheaf.pullback jU).obj L₀).property
  have hnv : ((Scheme.Modules.pullback jU).obj L₀.obj).nonvanishingLocus
      (jU.pullbackSectionsLE L₀.obj ⊤ ⊤ jU.preimage_top.ge s) =
      jU ⁻¹ᵁ L₀.obj.nonvanishingLocus s :=
    (InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE
        jU L₀ ⊤ ⊤ jU.preimage_top.ge s).trans (top_inf_eq _)
  have heq_loc : ((Scheme.Modules.pullback jU).obj L₀.obj).nonvanishingLocus
      (jU.pullbackSectionsLE L₀.obj ⊤ ⊤ jU.preimage_top.ge s) =
      (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1).nonvanishingLocus
        (chIso.hom.app ⊤ (jU.pullbackSectionsLE L₀.obj ⊤ ⊤ jU.preimage_top.ge s)) :=
    (nonvanishingLocus_hom_app_noinst inferInstance inferInstance chIso _).symm
  have hnv2 : (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1).nonvanishingLocus
      (chIso.hom.app ⊤ (jU.pullbackSectionsLE L₀.obj ⊤ ⊤ jU.preimage_top.ge s)) =
      Proj.basicOpen (A.gradedSectionsGrading U.toOpens) b.1 :=
    (congrArg (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1).nonvanishingLocus
      hchSec).trans
      (Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf gen hgen_mem hcover 1 b)
  exact SetLike.mem_coe.mp ((congrArg (fun W : Z.Opens ↦ y ∈ W)
    (hnv.symm.trans (heq_loc.trans hnv2))).mpr hy)

/-- The sections `freeTwistSec Y n` generate `𝒪_{ℙ(𝒪_Y^{⊕(n+1)})}(1)` globally. -/
theorem isGeneratingSectionFamily_freeTwistSec (K : Type u) [Field K] (Y : Scheme.{u})
    [Y.Over (Spec (.of K))] (n : ℕ) :
    (Y.projectiveBundleTwistingInvertibleSheaf (freeQcoh Y n) 1).IsGeneratingSectionFamily
      (freeTwistSec Y n) := by
  let L₀ := Y.projectiveBundleTwistingInvertibleSheaf (freeQcoh Y n) 1
  rw [InvertibleSheaf.isGeneratingSectionFamily_iff]
  refine top_unique fun x _ ↦ ?_
  obtain ⟨U, y, rfl⟩ :=
    ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.relativeProjCover.exists_eq x
  have hy : y ∈ ⨆ i : Fin (n + 1), Proj.basicOpen
      (((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.gradedSectionsGrading U.toOpens)
      (freeBundleChartGradedHom (Y ↘ Spec (.of K)) n U (MvPolynomial.X i)) := by
    have := iSup_basicOpen_freeBundleChartGradedHom_X (Y ↘ Spec (.of K)) n U
    rw [this]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
  refine Opens.mem_iSup.mpr ⟨i, ?_⟩
  exact isGeneratingSectionFamily_freeTwistSec_chart U L₀ (freeTwistSec Y n i)
    (((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.relativeProjCover.f U)
    (chartPullbackTwistingIso ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj U)
    (fun k : ULift.{u} (Fin (n + 1)) ↦
      freeBundleChartGradedHom (Y ↘ Spec (.of K)) n U (MvPolynomial.X k.down))
    (fun k ↦ (freeBundleChartGradedHom (Y ↘ Spec (.of K)) n U).map_mem
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K k.down)))
    ((iSup_ulift _).trans (iSup_basicOpen_freeBundleChartGradedHom_X (Y ↘ Spec (.of K)) n U))
    ⟨freeBundleChartGradedHom (Y ↘ Spec (.of K)) n U (MvPolynomial.X i),
      (freeBundleChartGradedHom (Y ↘ Spec (.of K)) n U).map_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i))⟩
    (chartPullbackTwistingIso_freeTwistSec (Y ↘ Spec (.of K)) n U i) hi

/-- Canonical projection `ℙ_Y(𝒪_Y^{⊕(n+1)}) ⟶ ℙⁿ_K` induced by the global generating
sections `freeTwistSec Y n`. -/
noncomputable def freeProjMap (Y : Scheme.{u}) (K : Type u) [Field K] [Y.Over (Spec (.of K))]
    (n : ℕ) : Y.projectiveBundle (freeQcoh Y n) ⟶ projectiveSpace K n :=
  let _ : Scheme.Over (Y.projectiveBundle (freeQcoh Y n)) (Spec (.of K)) :=
    ⟨Y.projectiveBundleToBase (freeQcoh Y n) ≫ (Y ↘ Spec (.of K))⟩
  (Y.projectiveBundleTwistingInvertibleSheaf (freeQcoh Y n) 1).toProjectiveSpace K
    (freeTwistSec Y n) (isGeneratingSectionFamily_freeTwistSec K Y n)

private lemma freeProjMap_chart_witness1 (K : Type u) [Field K] (n : ℕ)
    {P : Scheme.{u}} [P.Over (Spec (.of K))]
    (L₀ : InvertibleSheaf P) (sec : Fin (n + 1) → Γ(L₀.obj, ⊤))
    (hgen : L₀.IsGeneratingSectionFamily sec)
    {Z : Scheme.{u}} (jU : Z ⟶ P) (LT : InvertibleSheaf Z)
    (chIso : (Scheme.Modules.pullback jU).obj L₀.obj ≅ LT.obj) :
    let _ : Scheme.Over Z (Spec (.of K)) := ⟨jU ≫ (P ↘ Spec (.of K))⟩
    let f₁ : Z ⟶ projectiveSpace K n := jU ≫ L₀.toProjectiveSpace K sec hgen
    have hf₁ : f₁ ≫ (projectiveSpace K n ↘ Spec (.of K)) = Z ↘ Spec (.of K) := by
      dsimp only [f₁]
      rw [Category.assoc]
      exact congrArg (jU ≫ ·) (L₀.toProjectiveSpace_over sec hgen)
    let _ : Scheme.Hom.IsOver f₁ (Spec (.of K)) := ⟨hf₁⟩
    ∃ η₁ : ((projectiveSpaceUniversalFamily K n).pullback f₁).lineBundle ≅ LT,
      ∀ i : Fin (n + 1),
        η₁.hom.hom.app ⊤ (((projectiveSpaceUniversalFamily K n).pullback f₁).sections i) =
          chIso.hom.app ⊤
            (jU.pullbackSectionsLE L₀.obj ⊤ ⊤ jU.preimage_top.ge (sec i)) := by
  let _ : Scheme.Over Z (Spec (.of K)) := ⟨jU ≫ (P ↘ Spec (.of K))⟩
  let f₁ : Z ⟶ projectiveSpace K n := jU ≫ L₀.toProjectiveSpace K sec hgen
  have hf₁ : f₁ ≫ (projectiveSpace K n ↘ Spec (.of K)) = Z ↘ Spec (.of K) := by
    dsimp only [f₁]
    rw [Category.assoc]
    exact congrArg (jU ≫ ·) (L₀.toProjectiveSpace_over sec hgen)
  let _ : Scheme.Hom.IsOver f₁ (Spec (.of K)) := ⟨hf₁⟩
  let S₁ := (projectiveSpaceUniversalFamily K n).pullback f₁
  let e_pb := (InvertibleSheaf.pullbackComp jU (L₀.toProjectiveSpace K sec hgen)).app
    (projectiveSpaceTwistingOne K n)
  let e_to := (InvertibleSheaf.pullback jU).mapIso
    (L₀.pullbackTwistingIsoOfToProjectiveSpace K sec hgen)
  let e_ch : (InvertibleSheaf.pullback jU).obj L₀ ≅ LT :=
    ObjectProperty.isoMk (SheafOfModules.isInvertible _) chIso
  refine ⟨e_pb.symm ≪≫ e_to ≪≫ e_ch, fun i ↦ ?_⟩
  change e_ch.hom.hom.app ⊤ (e_to.hom.hom.app ⊤ (e_pb.inv.hom.app ⊤ (S₁.sections i))) = _
  have hsec : S₁.sections i =
      f₁.pullbackSectionsLE (projectiveSpaceTwistingOne K n).obj ⊤ ⊤ f₁.preimage_top.ge
        (projectiveSpaceCoordSection K n i) :=
    GeneratingSectionFamily.pullback_sections_apply f₁ (projectiveSpaceUniversalFamily K n) i
  have hstep1a : e_pb.inv.hom.app ⊤ (S₁.sections i) =
      e_pb.inv.hom.app ⊤ (f₁.pullbackSectionsLE (projectiveSpaceTwistingOne K n).obj ⊤ ⊤
        f₁.preimage_top.ge (projectiveSpaceCoordSection K n i)) :=
    congrArg (e_pb.inv.hom.app ⊤) hsec
  have hstep1b : e_pb.inv.hom.app ⊤
      (f₁.pullbackSectionsLE (projectiveSpaceTwistingOne K n).obj ⊤ ⊤ f₁.preimage_top.ge
        (projectiveSpaceCoordSection K n i)) =
      jU.pullbackSectionsLE
        ((InvertibleSheaf.pullback (L₀.toProjectiveSpace K sec hgen)).obj
          (projectiveSpaceTwistingOne K n)).obj
        ⊤ ⊤ jU.preimage_top.ge
        ((L₀.toProjectiveSpace K sec hgen).pullbackSectionsLE
          (projectiveSpaceTwistingOne K n).obj ⊤ ⊤
          (L₀.toProjectiveSpace K sec hgen).preimage_top.ge
          (projectiveSpaceCoordSection K n i)) := by
    change ((InvertibleSheaf.pullbackComp jU (L₀.toProjectiveSpace K sec hgen)).inv.app
        (projectiveSpaceTwistingOne K n)).hom.app ⊤ _ = _
    rw [InvertibleSheaf.pullbackComp_inv_app_hom]
    exact Scheme.Hom.pullbackSectionsLE_comp (L₀.toProjectiveSpace K sec hgen)
      (projectiveSpaceTwistingOne K n).obj ⊤ jU ⊤
      (L₀.toProjectiveSpace K sec hgen).preimage_top.ge
      jU.preimage_top.ge (projectiveSpaceCoordSection K n i)
  have hstep2 : e_to.hom.hom.app ⊤ (e_pb.inv.hom.app ⊤ (S₁.sections i)) =
      jU.pullbackSectionsLE L₀.obj ⊤ ⊤ jU.preimage_top.ge (sec i) := by
    refine (congrArg (e_to.hom.hom.app ⊤) (hstep1a.trans hstep1b)).trans ?_
    refine (Scheme.Hom.pullbackSectionsLE_naturality jU
      ((InvertibleSheaf.pullback (L₀.toProjectiveSpace K sec hgen)).obj
        (projectiveSpaceTwistingOne K n)).obj
      ⊤ ⊤ jU.preimage_top.ge
      (L₀.pullbackTwistingIsoOfToProjectiveSpace K sec hgen).hom.hom _).trans ?_
    exact congrArg (jU.pullbackSectionsLE L₀.obj ⊤ ⊤ jU.preimage_top.ge)
      (L₀.pullbackTwistingIsoOfToProjectiveSpace_hom_app_top sec hgen i)
  exact congrArg (e_ch.hom.hom.app ⊤) hstep2

private lemma projectiveSpaceCoordSection_eq_pullback (K : Type u) [Field K] (n : ℕ)
    (i : Fin (n + 1)) :
    projectiveSpaceCoordSection K n i =
      (projSymmetricAlgebraIsoProjectiveSpace
          (Pi.basisFun K (Fin (n + 1)))).inv.pullbackSectionsLE
        (symTwistingOne K (Fin (n + 1) → K)).obj ⊤ ⊤
        (projSymmetricAlgebraIsoProjectiveSpace
          (Pi.basisFun K (Fin (n + 1)))).inv.preimage_top.ge
        (symUniversalLinearMap K (Fin (n + 1) → K) (Pi.single i 1)) :=
  (projectiveSpaceCoordSection_def K n i).trans
    (GeneratingLinearPair.pullback_linearMap_apply _ _ _)

private theorem eqToHom_comp_app_top_eq {X : Scheme.{u}} {A₁ B₁ B₂ A₂ : X.Modules}
    (e₁ : A₁ = B₁) (φ : B₁ ⟶ B₂) (e₂ : B₂ = A₂)
    {s : Γ(A₁, ⊤)} {s' : Γ(B₁, ⊤)} (hs : HEq s s')
    {t : Γ(A₂, ⊤)} {t' : Γ(B₂, ⊤)} (ht : HEq t t') (hφ : φ.app ⊤ s' = t') :
    (eqToHom e₁ ≫ φ ≫ eqToHom e₂).app ⊤ s = t := by
  subst e₁; subst e₂; cases eq_of_heq hs; cases eq_of_heq ht
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hφ

private theorem heq_pullbackSectionsLE {X Y : Scheme.{u}} (f : X ⟶ Y) {M₁ M₂ : Y.Modules}
    (hM : M₁ = M₂) {s₁ : Γ(M₁, ⊤)} {s₂ : Γ(M₂, ⊤)} (hs : HEq s₁ s₂) :
    HEq (f.pullbackSectionsLE M₁ ⊤ ⊤ f.preimage_top.ge s₁)
      (f.pullbackSectionsLE M₂ ⊤ ⊤ f.preimage_top.ge s₂) := by
  subst hM; cases eq_of_heq hs; exact HEq.rfl

private lemma freeProjMap_chart_witness2a (K : Type u) [Field K] (n : ℕ)
    {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    (f₂ : Z ⟶ projectiveSpace K n)
    (g : Z ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)))
    (hf₂e : f₂ ≫
      (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))).inv = g) :
    ∃ η : ((projectiveSpaceUniversalFamily K n).pullback f₂).lineBundle ≅
        (InvertibleSheaf.pullback g).obj (symTwistingOne K (Fin (n + 1) → K)),
      ∀ i : Fin (n + 1),
        η.hom.hom.app ⊤ (((projectiveSpaceUniversalFamily K n).pullback f₂).sections i) =
          g.pullbackSectionsLE (symTwistingOne K (Fin (n + 1) → K)).obj ⊤ ⊤ g.preimage_top.ge
            (symUniversalLinearMap K (Fin (n + 1) → K) (Pi.single i 1)) := by
  let S₂ := (projectiveSpaceUniversalFamily K n).pullback f₂
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))
  let sym1 := symTwistingOne K (Fin (n + 1) → K)
  let e_pb2 := (InvertibleSheaf.pullbackComp f₂ e.inv).app sym1
  let e_cg : (InvertibleSheaf.pullback (f₂ ≫ e.inv)).obj sym1 ≅
      (InvertibleSheaf.pullback g).obj sym1 :=
    ObjectProperty.isoMk (SheafOfModules.isInvertible _)
      ((Scheme.Modules.pullbackCongr hf₂e).app sym1.obj)
  refine ⟨e_pb2 ≪≫ e_cg, fun i ↦ ?_⟩
  change e_cg.hom.hom.app ⊤ (e_pb2.hom.hom.app ⊤ (S₂.sections i)) = _
  have hsec : S₂.sections i =
      f₂.pullbackSectionsLE (projectiveSpaceTwistingOne K n).obj ⊤ ⊤ f₂.preimage_top.ge
        (projectiveSpaceCoordSection K n i) :=
    GeneratingSectionFamily.pullback_sections_apply f₂ (projectiveSpaceUniversalFamily K n) i
  have hstep1a : e_pb2.hom.hom.app ⊤ (S₂.sections i) =
      e_pb2.hom.hom.app ⊤ (f₂.pullbackSectionsLE (projectiveSpaceTwistingOne K n).obj ⊤ ⊤
        f₂.preimage_top.ge (projectiveSpaceCoordSection K n i)) :=
    congrArg (e_pb2.hom.hom.app ⊤) hsec
  have hstep1b : e_pb2.hom.hom.app ⊤
      (f₂.pullbackSectionsLE (projectiveSpaceTwistingOne K n).obj ⊤ ⊤ f₂.preimage_top.ge
        (projectiveSpaceCoordSection K n i)) =
      (f₂ ≫ e.inv).pullbackSectionsLE sym1.obj ⊤ ⊤ (f₂ ≫ e.inv).preimage_top.ge
        (symUniversalLinearMap K (Fin (n + 1) → K) (Pi.single i 1)) := by
    have hobj : (projectiveSpaceTwistingOne K n).obj =
        ((InvertibleSheaf.pullback e.inv).obj sym1).obj :=
      congrArg (·.obj) (projectiveSpaceTwistingOne_def K n)
    change ((InvertibleSheaf.pullbackComp f₂ e.inv).hom.app sym1).hom.app ⊤ _ = _
    rw [InvertibleSheaf.pullbackComp_hom_app_hom]
    refine eqToHom_comp_app_top_eq _ _ _ ?_ HEq.rfl
      (e.inv.pullbackSectionsLE_comp_hom sym1.obj ⊤ f₂ ⊤
        e.inv.preimage_top.ge f₂.preimage_top.ge
        (symUniversalLinearMap K (Fin (n + 1) → K) (Pi.single i 1)))
    exact heq_pullbackSectionsLE f₂ hobj
      (heq_of_eq (projectiveSpaceCoordSection_eq_pullback K n i))
  have hstep1 : e_pb2.hom.hom.app ⊤ (S₂.sections i) =
      (f₂ ≫ e.inv).pullbackSectionsLE sym1.obj ⊤ ⊤ (f₂ ≫ e.inv).preimage_top.ge
        (symUniversalLinearMap K (Fin (n + 1) → K) (Pi.single i 1)) :=
    hstep1a.trans hstep1b
  exact (congrArg (e_cg.hom.hom.app ⊤) hstep1).trans
    ((f₂ ≫ e.inv).pullbackSectionsLE_congr sym1.obj ⊤ ⊤
      (f₂ ≫ e.inv).preimage_top.ge hf₂e
      (symUniversalLinearMap K (Fin (n + 1) → K) (Pi.single i 1)))

private lemma pullbackTwistingSheafMap_toTwistingSheaf_app_top (K : Type u) [Field K] (n : ℕ)
    {B : Type u} [CommRing B] {σ : Type u} [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (F : TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K) →+*ᵍ 𝒜)
    (hF : HomogeneousIdeal.irrelevant 𝒜 ≤ HomogeneousIdeal.map F
      (HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))))
    (x : TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K) 1) :
    (Proj.pullbackTwistingSheafMap F hF 1).app ⊤
      ((Proj.map F hF).pullbackSectionsLE
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) 1)
        ⊤ ⊤ (Proj.map F hF).preimage_top.ge
        (Proj.toTwistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))
          (rfl : ((1 : ℕ) : ℤ) = 1) ⊤ x)) =
      Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤ ⟨F x.1, F.map_mem x.2⟩ := by
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  have hnat_pb := NatTrans.naturality_apply (Proj.pullbackTwistingSheafMap F hF 1).mapPresheaf
    (homOfLE (Proj.map F hF).preimage_top.ge).op
    ((Proj.map F hF).pullbackSections
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) 1)
      ⊤ (Proj.toTwistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))
        (rfl : ((1 : ℕ) : ℤ) = 1) ⊤ x))
  refine hnat_pb.trans ?_
  have h1 : (Proj.pullbackTwistingSheafMap F hF 1).app ((Proj.map F hF) ⁻¹ᵁ ⊤)
      ((Proj.map F hF).pullbackSections
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) 1)
        ⊤ (Proj.toTwistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))
          (rfl : ((1 : ℕ) : ℤ) = 1) ⊤ x)) =
      Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ((Proj.map F hF) ⁻¹ᵁ ⊤)
        ⟨F x.1, F.map_mem x.2⟩ :=
    (Proj.pullbackTwistingSheafMap_app_pullbackSections ..).trans
      (Proj.comap_toTwistingSheaf ..)
  refine (congrArg ((Proj.twistingSheaf 𝒜 1).presheaf.map
    (homOfLE (Proj.map F hF).preimage_top.ge).op) h1).trans ?_
  exact Proj.res_toTwistingSheaf ..

private lemma freeProjMap_chart_witness2b (K : Type u) [Field K] (n : ℕ)
    {B : Type u} [CommRing B] {σ : Type u} [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (F : TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K) →+*ᵍ 𝒜)
    (hF : HomogeneousIdeal.irrelevant 𝒜 ≤ HomogeneousIdeal.map F
      (HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))))
    (hLT : SheafOfModules.isInvertible (Proj 𝒜) (Proj.twistingSheaf 𝒜 1)) :
    let LT : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 1, hLT⟩
    ∃ η : (InvertibleSheaf.pullback (Proj.map F hF)).obj
        (symTwistingOne K (Fin (n + 1) → K)) ≅ LT,
      ∀ i : Fin (n + 1),
        η.hom.hom.app ⊤
          ((Proj.map F hF).pullbackSectionsLE (symTwistingOne K (Fin (n + 1) → K)).obj ⊤ ⊤
            (Proj.map F hF).preimage_top.ge
            (symUniversalLinearMap K (Fin (n + 1) → K) (Pi.single i 1))) =
          Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
            ⟨F (SymmetricAlgebra.ι K (Fin (n + 1) → K) (Pi.single i 1)),
              F.map_mem (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K
                (Fin (n + 1) → K) (Pi.single i 1))⟩ := by
  intro LT
  let e_tw : (InvertibleSheaf.pullback (Proj.map F hF)).obj
        (symTwistingOne K (Fin (n + 1) → K)) ≅ LT :=
    ObjectProperty.isoMk (SheafOfModules.isInvertible _)
      (Proj.pullbackTwistingSheafIso F hF
        (fun i : Fin (n + 1) ↦ SymmetricAlgebra.ι K (Fin (n + 1) → K) (Pi.single i 1))
        (fun i ↦ TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (n + 1) → K)
          (Pi.single i 1))
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin (n + 1) → K)
          (fun i ↦ Pi.single i 1) (span_single_eq_top K n)) 1)
  refine ⟨e_tw, fun i ↦ ?_⟩
  have he_tw : e_tw.hom.hom = Proj.pullbackTwistingSheafMap F hF 1 :=
    Proj.pullbackTwistingSheafIso_hom F hF _ _ _ 1
  have hobj : (symTwistingOne K (Fin (n + 1) → K)).obj =
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) 1 :=
    rfl
  let x : TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K) 1 :=
    ⟨SymmetricAlgebra.ι K (Fin (n + 1) → K) (Pi.single i 1),
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (n + 1) → K) (Pi.single i 1)⟩
  have hs : HEq ((Proj.map F hF).pullbackSectionsLE
        (symTwistingOne K (Fin (n + 1) → K)).obj ⊤ ⊤ (Proj.map F hF).preimage_top.ge
        (symUniversalLinearMap K (Fin (n + 1) → K) (Pi.single i 1)))
      ((Proj.map F hF).pullbackSectionsLE
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) 1)
        ⊤ ⊤ (Proj.map F hF).preimage_top.ge
        (Proj.toTwistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))
          (rfl : ((1 : ℕ) : ℤ) = 1) ⊤ x)) :=
    heq_pullbackSectionsLE (Proj.map F hF) hobj
      (heq_of_eq (symUniversalLinearMap_apply K (Fin (n + 1) → K) (Pi.single i 1)))
  have hfn : HEq e_tw.hom.hom (Proj.pullbackTwistingSheafMap F hF 1) := heq_of_eq he_tw
  have h0 : e_tw.hom.hom.app ⊤
      ((Proj.map F hF).pullbackSectionsLE (symTwistingOne K (Fin (n + 1) → K)).obj ⊤ ⊤
        (Proj.map F hF).preimage_top.ge
        (symUniversalLinearMap K (Fin (n + 1) → K) (Pi.single i 1))) =
      (Proj.pullbackTwistingSheafMap F hF 1).app ⊤
        ((Proj.map F hF).pullbackSectionsLE
          (Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) 1)
          ⊤ ⊤ (Proj.map F hF).preimage_top.ge
          (Proj.toTwistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))
            (rfl : ((1 : ℕ) : ℤ) = 1) ⊤ x)) := by
    cases hobj
    cases eq_of_heq hs
    exact congrArg (fun f : (Scheme.Modules.pullback (Proj.map F hF)).obj
        (Proj.twistingSheaf _ 1) ⟶ Proj.twistingSheaf 𝒜 1 ↦ f.app ⊤ _) he_tw
  exact h0.trans (pullbackTwistingSheafMap_toTwistingSheaf_app_top K n 𝒜 F hF x)

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma freeProjMap_chart_witness2 (K : Type u) [Field K] (n : ℕ)
    {B : Type u} [CommRing B] {σ : Type u} [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [(Proj 𝒜).Over (Spec (.of K))]
    (f₂ : Proj 𝒜 ⟶ projectiveSpace K n)
    (φU : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K →+*ᵍ 𝒜)
    (hφU : HomogeneousIdeal.irrelevant 𝒜 ≤
      HomogeneousIdeal.map φU
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)))
    (hf₂_eq : f₂ = Proj.map φU hφU ≫ (mvProjIsoProjectiveSpace K n).hom)
    (hLT : SheafOfModules.isInvertible (Proj 𝒜) (Proj.twistingSheaf 𝒜 1)) :
    let LT : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 1, hLT⟩
    ∃ η₂ : ((projectiveSpaceUniversalFamily K n).pullback f₂).lineBundle ≅ LT,
      ∀ i : Fin (n + 1),
        η₂.hom.hom.app ⊤ (((projectiveSpaceUniversalFamily K n).pullback f₂).sections i) =
          Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
            ⟨φU (MvPolynomial.X i), φU.map_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X K i))⟩ := by
  intro LT
  let ψU := symToMvGradedHom K n
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))
  let F := φU.comp ψU
  have hψ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) ≤
      HomogeneousIdeal.map ψU
        (HomogeneousIdeal.irrelevant
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))) :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective ψU
      (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (n + 1)))).surjective
  have hF : HomogeneousIdeal.irrelevant 𝒜 ≤
      HomogeneousIdeal.map F
        (HomogeneousIdeal.irrelevant
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K))) :=
    HomogeneousIdeal.irrelevant_le_map_comp hψ hφU
  have hf₂e : f₂ ≫ e.inv = Proj.map F hF := by
    have hmv_sym : (mvProjIsoSym K n).hom = Proj.map ψU hψ := Proj.mapIso_hom _ _ _ _
    have hmv_eq : (mvProjIsoProjectiveSpace K n).hom = (mvProjIsoSym K n).hom ≫ e.hom := rfl
    rw [hf₂_eq, hmv_eq, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id, hmv_sym]
    exact (Proj.map_comp ψU φU hψ hφU).symm
  obtain ⟨ηa, hηa⟩ := freeProjMap_chart_witness2a K n f₂ (Proj.map F hF) hf₂e
  obtain ⟨ηb, hηb⟩ := freeProjMap_chart_witness2b K n 𝒜 F hF hLT
  refine ⟨ηa ≪≫ ηb, fun i ↦ ?_⟩
  change ηb.hom.hom.app ⊤ (ηa.hom.hom.app ⊤
    (((projectiveSpaceUniversalFamily K n).pullback f₂).sections i)) = _
  rw [hηa i, hηb i]
  congr 1
  exact Subtype.ext (congrArg φU (symToMvGradedHom_ι n i))

private lemma freeProjMap_chart_witness3 (K : Type u) [Field K] (n : ℕ)
    {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    (f₁ f₂ : Z ⟶ projectiveSpace K n)
    [Scheme.Hom.IsOver f₁ (Spec (.of K))] [Scheme.Hom.IsOver f₂ (Spec (.of K))]
    (LT : InvertibleSheaf Z) (secT : Fin (n + 1) → Γ(LT.obj, ⊤))
    (η₁ : ((projectiveSpaceUniversalFamily K n).pullback f₁).lineBundle ≅ LT)
    (hη₁ : ∀ i : Fin (n + 1),
      η₁.hom.hom.app ⊤ (((projectiveSpaceUniversalFamily K n).pullback f₁).sections i) =
        secT i)
    (η₂ : ((projectiveSpaceUniversalFamily K n).pullback f₂).lineBundle ≅ LT)
    (hη₂ : ∀ i : Fin (n + 1),
      η₂.hom.hom.app ⊤ (((projectiveSpaceUniversalFamily K n).pullback f₂).sections i) =
        secT i) :
    f₁ = f₂ := by
  have h1 := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := K) f₁
  have h2 := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := K) f₂
  rw [← h1, ← h2]
  let S₁ := (projectiveSpaceUniversalFamily K n).pullback f₁
  let S₂ := (projectiveSpaceUniversalFamily K n).pullback f₂
  exact InvertibleSheaf.toProjectiveSpace_eq_of_iso S₁.isGeneratingSectionFamily
    S₂.isGeneratingSectionFamily (η₁ ≪≫ η₂.symm) fun i ↦ by
      change η₂.inv.hom.app ⊤ (η₁.hom.hom.app ⊤ (S₁.sections i)) = S₂.sections i
      rw [hη₁ i, ← hη₂ i]
      exact congrArg
        (fun x : S₂.lineBundle ⟶ S₂.lineBundle ↦ x.hom.app ⊤ (S₂.sections i))
        η₂.hom_inv_id

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma freeProjMap_comp_eq_of_chart (Y : Scheme.{u}) (K : Type u) [Field K]
    [Y.Over (Spec (.of K))] (n : ℕ) (U : Y.AffineZariskiSite)
    (jU : Proj
      (((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.gradedSectionsGrading U.toOpens) ⟶
      Y.projectiveBundle (freeQcoh Y n))
    (hjU_free : jU ≫ freeProjToMvProj (Y ↘ Spec (.of K)) n =
      Proj.map (freeBundleChartGradedHom (Y ↘ Spec (.of K)) n U)
        (isBaseChange_freeBundleChartGradedHom (Y ↘ Spec (.of K)) n U).1)
    (chIso : (Scheme.Modules.pullback jU).obj
        (Y.projectiveBundleTwistingInvertibleSheaf (freeQcoh Y n) 1).obj ≅
      Proj.twistingSheaf
        (((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.gradedSectionsGrading U.toOpens) 1)
    (hchSec : ∀ i : Fin (n + 1),
      chIso.hom.app ⊤ (jU.pullbackSectionsLE
        (Y.projectiveBundleTwistingInvertibleSheaf (freeQcoh Y n) 1).obj ⊤ ⊤ jU.preimage_top.ge
        (freeTwistSec Y n i)) =
      Proj.toTwistingSheaf
        (((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.gradedSectionsGrading U.toOpens)
        (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
        ⟨freeBundleChartGradedHom (Y ↘ Spec (.of K)) n U (MvPolynomial.X i),
          (freeBundleChartGradedHom (Y ↘ Spec (.of K)) n U).map_mem
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X K i))⟩) :
    jU ≫ freeProjMap Y K n =
      jU ≫ (freeProjToMvProj (Y ↘ Spec (.of K)) n ≫ (mvProjIsoProjectiveSpace K n).hom) := by
  let L₀ := Y.projectiveBundleTwistingInvertibleSheaf (freeQcoh Y n) 1
  let A := ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj
  let Z := Proj (A.gradedSectionsGrading U.toOpens)
  let _ : Scheme.Over (Y.projectiveBundle (freeQcoh Y n)) (Spec (.of K)) :=
    ⟨Y.projectiveBundleToBase (freeQcoh Y n) ≫ (Y ↘ Spec (.of K))⟩
  let α_pb : Y.projectiveBundle (freeQcoh Y n) ⟶ projectiveSpace K n :=
    freeProjToMvProj (Y ↘ Spec (.of K)) n ≫ (mvProjIsoProjectiveSpace K n).hom
  let _ : Scheme.Over Z (Spec (.of K)) :=
    ⟨jU ≫ (Y.projectiveBundle (freeQcoh Y n) ↘ Spec (.of K))⟩
  let f₁ : Z ⟶ projectiveSpace K n := jU ≫ freeProjMap Y K n
  let f₂ : Z ⟶ projectiveSpace K n := jU ≫ α_pb
  have hf₁ : f₁ ≫ (projectiveSpace K n ↘ Spec (.of K)) = Z ↘ Spec (.of K) := by
    dsimp only [f₁]
    rw [Category.assoc]
    exact congrArg (jU ≫ ·) (L₀.toProjectiveSpace_over
      (freeTwistSec Y n) (isGeneratingSectionFamily_freeTwistSec K Y n))
  have hf₂ : f₂ ≫ (projectiveSpace K n ↘ Spec (.of K)) = Z ↘ Spec (.of K) := by
    have hpb := (isPullback_freeProjToProjSpace (K := K) (Y := Y) n).w
    dsimp only [f₂]
    rw [Category.assoc]
    exact congrArg (jU ≫ ·) hpb.symm
  let _ : Scheme.Hom.IsOver f₁ (Spec (.of K)) := ⟨hf₁⟩
  let _ : Scheme.Hom.IsOver f₂ (Spec (.of K)) := ⟨hf₂⟩
  let φU := freeBundleChartGradedHom (Y ↘ Spec (.of K)) n U
  have hinv_pb : SheafOfModules.isInvertible Z ((Scheme.Modules.pullback jU).obj L₀.obj) :=
    ((InvertibleSheaf.pullback jU).obj L₀).property
  have hLT : SheafOfModules.isInvertible Z
      (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1) :=
    (SheafOfModules.isInvertible _).prop_of_iso chIso hinv_pb
  let LT : InvertibleSheaf Z :=
    ⟨Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1, hLT⟩
  let secT (i : Fin (n + 1)) : Γ(LT.obj, ⊤) :=
    Proj.toTwistingSheaf (A.gradedSectionsGrading U.toOpens) (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
      ⟨φU (MvPolynomial.X i), φU.map_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_X K i))⟩
  obtain ⟨η₁, hη₁'⟩ := freeProjMap_chart_witness1 K n L₀ (freeTwistSec Y n)
    (isGeneratingSectionFamily_freeTwistSec K Y n) jU LT chIso
  obtain ⟨η₂, hη₂⟩ := freeProjMap_chart_witness2 K n (A.gradedSectionsGrading U.toOpens)
    f₂ φU
    (isBaseChange_freeBundleChartGradedHom (Y ↘ Spec (.of K)) n U).1
    (by
      change jU ≫ (freeProjToMvProj (Y ↘ Spec (.of K)) n ≫
        (mvProjIsoProjectiveSpace K n).hom) = _
      rw [← Category.assoc, hjU_free])
    hLT
  exact freeProjMap_chart_witness3 K n f₁ f₂ LT secT η₁
    (fun i ↦ (hη₁' i).trans (hchSec i)) η₂ hη₂

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma freeProjMap_chart_eq (Y : Scheme.{u}) (K : Type u) [Field K] [Y.Over (Spec (.of K))]
    (n : ℕ) (U : Y.AffineZariskiSite) :
    ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.relativeProjCover.f U ≫
        freeProjMap Y K n =
      ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.relativeProjCover.f U ≫
        (freeProjToMvProj (Y ↘ Spec (.of K)) n ≫ (mvProjIsoProjectiveSpace K n).hom) :=
  freeProjMap_comp_eq_of_chart Y K n U
    (((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.relativeProjCover.f U)
    (colimit.ι_desc _ U)
    (chartPullbackTwistingIso ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj U)
    (chartPullbackTwistingIso_freeTwistSec (Y ↘ Spec (.of K)) n U)

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma freeProjMap_eq (Y : Scheme.{u}) (K : Type u) [Field K] [Y.Over (Spec (.of K))]
    (n : ℕ) :
    freeProjMap Y K n =
      freeProjToMvProj (Y ↘ Spec (.of K)) n ≫ (mvProjIsoProjectiveSpace K n).hom :=
  ((gradedSymmetricAlgebra Y).obj (freeQcoh Y n)).obj.relativeProjCover.hom_ext _ _
    (freeProjMap_chart_eq Y K n)

/-- The canonical projection `freeProjMap Y K n : ℙ_Y(𝒪_Y^{⊕(n+1)}) ⟶ ℙⁿ_K` fits into a
Cartesian square over `Spec K`. -/
theorem isPullback_freeProjMap {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (n : ℕ) :
    IsPullback (Y.projectiveBundleToBase (freeQcoh Y n)) (freeProjMap Y K n)
      (Y ↘ Spec (.of K)) (projectiveSpace K n ↘ Spec (.of K)) := by
  rw [freeProjMap_eq]
  exact isPullback_freeProjToProjSpace n

@[simp]
lemma freeProjMap_over {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (n : ℕ) :
    freeProjMap Y K n ≫ (projectiveSpace K n ↘ Spec (.of K)) =
      Y.projectiveBundleToBase (freeQcoh Y n) ≫ (Y ↘ Spec (.of K)) :=
  (isPullback_freeProjMap n).w.symm

/-- Pullback of `𝒪_{ℙⁿ_K}(1)` along `freeProjMap Y K n` is isomorphic to
`𝒪_{ℙ(𝒪_Y^{⊕(n+1)})}(1)`, identifying the pulled-back coordinate sections with
`freeTwistSec Y n`. -/
noncomputable def pullbackTwistingOneFreeProjMapIso (Y : Scheme.{u}) (K : Type u) [Field K]
    [Y.Over (Spec (.of K))] (n : ℕ) :
    (InvertibleSheaf.pullback (freeProjMap Y K n)).obj (projectiveSpaceTwistingOne K n) ≅
      Y.projectiveBundleTwistingInvertibleSheaf (freeQcoh Y n) 1 :=
  let _ : Scheme.Over (Y.projectiveBundle (freeQcoh Y n)) (Spec (.of K)) :=
    ⟨Y.projectiveBundleToBase (freeQcoh Y n) ≫ (Y ↘ Spec (.of K))⟩
  (Y.projectiveBundleTwistingInvertibleSheaf (freeQcoh Y n)
    1).pullbackTwistingIsoOfToProjectiveSpace K (freeTwistSec Y n)
    (isGeneratingSectionFamily_freeTwistSec K Y n)

end FreeBundleMap

end AlgebraicGeometry
