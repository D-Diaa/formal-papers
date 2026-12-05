module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.HorizMultScheme

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence
import PaperLib.AlgebraicGeometry.Variety.AffineProper
import PaperLib.RingTheory.Henselian.CompleteValuation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Over
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-!
# Scheme-Level Horizontal Multiplicity Bridge on Projective Curve Models

Sets up the affine chart-1 ring homomorphism `R[X] →+* Γ(𝒳, D(s₁))` induced by a finite
basepoint-free pair `(s₀, s₁)` on `M : InvertibleSheaf 𝒳` (`modelChart1_isAffineOpen_and_finite`,
`modelChart1PolyHom_finite`), proves generic-fiber base-change isomorphisms
(`pullback_tensor_field_iso`, `modelChart1_quot_tensor_field_iso`), and connects
`Q₁ := Γ(X, D(s₁|_X)) ⧸ (s₀|_X / s₁|_X)` to the Henselian connected-component decomposition over
`HenselianPolyOrigin` (`chart1_connectedComponent_reductionCenter`).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open AlgebraicGeometry.CurveDegree AlgebraicGeometry.CurveHorizontalMult
open AlgebraicGeometry.CurveHorizontalMultScheme AlgebraicGeometry.CurveWeilCurve
open AlgebraicGeometry.FiberMultiplicity AlgebraicGeometry.GraphCompactification
open PaperLib.RingTheory
open scoped BigOperators TensorProduct

namespace AlgebraicGeometry.CurveHorizontalMultBridge

section ChartOneSetup

/-- Given a basepoint-free pair `(s₀, s₁)` on `M : InvertibleSheaf 𝒳` over `R := K°` such
that `ψ := pairToProjectiveLine R M s₀ s₁ hcov` is finite,
`U₁ := M.obj.nonvanishingLocus s₁` is affine and chart-1 global sections map is finite. -/
lemma modelChart1_isAffineOpen_and_finite {K : Type u} [NormedField K] [IsUltrametricDist K]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov)) :
    let R := NormedField.valuationSubring K
    let ψ := pairToProjectiveLine R M s₀ s₁ hcov
    let W := Proj.basicOpen (plGrading R) (coord R 1)
    let U := M.obj.nonvanishingLocus s₁
    IsAffineOpen U ∧
      (ψ.appLE W U
        (pairToProjectiveLine_preimage_basicOpen R M s₀ s₁ hcov 1).ge).hom.Finite := by
  classical
  intro R ψ W U
  have hW_aff : IsAffineOpen W := by
    have h0 : ((polynomialChartι R 1).opensRange : (projectiveLine R).Opens) = W :=
      opensRange_polynomialChartι R 1
    rw [← h0]
    exact isAffineOpen_opensRange (polynomialChartι R 1)
  have _ : IsAffine W.toScheme := hW_aff
  have _ : IsAffine (ψ ⁻¹ᵁ W).toScheme := isAffine_of_isAffineHom (ψ ∣_ W)
  have hpre_eq : ψ ⁻¹ᵁ W = U := pairToProjectiveLine_preimage_basicOpen R M s₀ s₁ hcov 1
  have hU_aff : IsAffineOpen U := by
    rw [← hpre_eq]
    exact (inferInstance : IsAffine (ψ ⁻¹ᵁ W).toScheme)
  refine ⟨hU_aff, ?_⟩
  have _ : IsFinite (ψ ∣_ W) := inferInstance
  have htop : (ψ ∣_ W).appTop.hom.Finite := (ψ ∣_ W).finite_appTop
  have hres : (ψ ∣_ W).appTop =
      W.topIso.hom ≫ ψ.appLE W (ψ ⁻¹ᵁ W) le_rfl ≫ (ψ ⁻¹ᵁ W).topIso.inv := by
    have h1 := ψ.resLE_app_top (U := W) (V := ψ ⁻¹ᵁ W) le_rfl
    have heq : ψ.resLE W (ψ ⁻¹ᵁ W) le_rfl = ψ ∣_ W := ψ.resLE_eq_morphismRestrict
    have hcongr : ∀ {g₁ g₂ : (ψ ⁻¹ᵁ W).toScheme ⟶ W.toScheme},
        g₁ = g₂ → g₁.appTop = g₂.appTop := by rintro g _ rfl; rfl
    exact (hcongr heq).symm.trans h1
  have hle_eq : ψ.appLE W (ψ ⁻¹ᵁ W) le_rfl =
      ψ.appLE W U hpre_eq.ge ≫ 𝒳.presheaf.map (eqToHom hpre_eq).op := by
    rw [Scheme.Hom.appLE_map]
  have hfac : W.topIso.inv ≫ (ψ ∣_ W).appTop ≫ (ψ ⁻¹ᵁ W).topIso.hom ≫
      𝒳.presheaf.map (eqToHom hpre_eq.symm).op = ψ.appLE W U hpre_eq.ge := by
    simp only [hres, hle_eq, Category.assoc, Iso.inv_hom_id_assoc,
      ← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← hfac]
  have hf1 : W.topIso.inv.hom.Finite :=
    RingHom.Finite.of_surjective _ W.topIso.symm.commRingCatIsoToRingEquiv.surjective
  have hf2 : (ψ ⁻¹ᵁ W).topIso.hom.hom.Finite :=
    RingHom.Finite.of_surjective _ (ψ ⁻¹ᵁ W).topIso.commRingCatIsoToRingEquiv.surjective
  have hf3 : (𝒳.presheaf.map (eqToHom hpre_eq.symm).op).hom.Finite :=
    RingHom.Finite.of_surjective _
      (𝒳.presheaf.mapIso (eqToIso hpre_eq.symm).op).commRingCatIsoToRingEquiv.surjective
  exact ((hf3.comp hf2).comp htop).comp hf1

/-- Chart-1 polynomial homomorphism `R[X] →+* Γ(𝒳, D(s₁))` induced by
`[s₀ : s₁] : 𝒳 ⟶ ℙ¹_R`. -/
noncomputable def modelChart1PolyHom {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤) :
    Polynomial R →+* Γ(𝒳, M.obj.nonvanishingLocus s₁) :=
  let ψ := pairToProjectiveLine R M s₀ s₁ hcov
  let W := Proj.basicOpen (plGrading R) (coord R 1)
  let U := M.obj.nonvanishingLocus s₁
  ((ψ.appLE W U (pairToProjectiveLine_preimage_basicOpen R M s₀ s₁ hcov 1).ge).hom.comp
    ((projectiveLine R).presheaf.map (eqToHom (image_awayι_top R 1).symm).op).hom).comp
      (chartSectionsEquiv R 1).symm.toRingHom

lemma modelChart1PolyHom_C {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤) (c : R) :
    modelChart1PolyHom M s₀ s₁ hcov (Polynomial.C c) =
      (𝒳 ↘ Spec (.of R)).appLE ⊤ (M.obj.nonvanishingLocus s₁) le_top
        ((Scheme.ΓSpecIso (.of R)).inv c) := by
  let ψ := pairToProjectiveLine R M s₀ s₁ hcov
  let W := Proj.basicOpen (plGrading R) (coord R 1)
  let U := M.obj.nonvanishingLocus s₁
  have h1 : (chartSectionsEquiv R 1).symm (Polynomial.C c) =
      (projectiveLine R ↘ Spec (.of R)).appLE ⊤ (awayι R 1 ''ᵁ ⊤) le_top
        ((Scheme.ΓSpecIso (.of R)).inv c) := by
    apply (chartSectionsEquiv R 1).injective
    rw [RingEquiv.apply_symm_apply, chartSectionsEquiv_appLE, Iso.inv_hom_id_apply]
  have h2 : (projectiveLine R).presheaf.map (eqToHom (image_awayι_top R 1).symm).op
      ((projectiveLine R ↘ Spec (.of R)).appLE ⊤ (awayι R 1 ''ᵁ ⊤) le_top
        ((Scheme.ΓSpecIso (.of R)).inv c)) =
      (projectiveLine R ↘ Spec (.of R)).appLE ⊤ W le_top
        ((Scheme.ΓSpecIso (.of R)).inv c) := by
    simp only [Scheme.Hom.appLE, ← ConcreteCategory.comp_apply, Category.assoc,
      ← CategoryTheory.Functor.map_comp, ← op_comp]
    rfl
  have h3 : ψ.appLE W U (pairToProjectiveLine_preimage_basicOpen R M s₀ s₁ hcov 1).ge
      ((projectiveLine R ↘ Spec (.of R)).appLE ⊤ W le_top
        ((Scheme.ΓSpecIso (.of R)).inv c)) =
      (𝒳 ↘ Spec (.of R)).appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of R)).inv c) := by
    have hcomp := Scheme.Hom.appLE_comp_appLE ψ (projectiveLine R ↘ Spec (.of R))
      ⊤ W U (by exact le_top) (pairToProjectiveLine_preimage_basicOpen R M s₀ s₁ hcov 1).ge
    rw [← ConcreteCategory.comp_apply]
    have hcomp_c := ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of R)).inv c)
    refine hcomp_c.trans ?_
    exact congrArg (fun φ : 𝒳 ⟶ Spec (.of R) ↦
      φ.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of R)).inv c))
      (pairToProjectiveLine_over R M s₀ s₁ hcov)
  dsimp only [modelChart1PolyHom]
  change (ψ.appLE W U _).hom ((projectiveLine R).presheaf.map _
    ((chartSectionsEquiv R 1).symm (Polynomial.C c))) = _
  rw [h1, h2, h3]

lemma modelChart1PolyHom_X {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤) :
    modelChart1PolyHom (R := R) M s₀ s₁ hcov Polynomial.X =
      InvertibleSheaf.sectionRatio M s₁ s₀ le_rfl := by
  let a := HomogeneousLocalization.Away.mk (plGrading R) (coord_mem R 1) 1 (coord R 0)
    (by simpa using coord_mem R 0)
  have ha : (awayEquivPolynomial R 1) a = Polynomial.X := by
    change (awayEquivPolynomial R 1)
      (HomogeneousLocalization.Away.mk (plGrading R) (coord_mem R 1) 1 (coord R 0) _) = _
    rw [awayEquivPolynomial_mk, show (0 : Fin 2) = (1 : Fin 2).rev from (Fin.rev_last 1).symm,
      dehomogenize_coord_rev]
  have hcs : (chartSectionsEquiv R 1).symm Polynomial.X =
      (projectiveLine R).presheaf.map (eqToHom (image_awayι_top R 1)).op
        (Proj.awayToSection (plGrading R) (coord R 1) a) := by
    apply (chartSectionsEquiv R 1).injective
    rw [RingEquiv.apply_symm_apply, chartSectionsEquiv_awayToSection, ha]
  dsimp only [modelChart1PolyHom]
  change ((pairToProjectiveLine R M s₀ s₁ hcov).appLE _ _ _).hom
    ((projectiveLine R).presheaf.map (eqToHom (image_awayι_top R 1).symm).op
      ((chartSectionsEquiv R 1).symm Polynomial.X)) = _
  rw [hcs, ← CategoryTheory.Functor.map_comp_apply, ← op_comp, eqToHom_trans,
    eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  exact awayToSection_comp_pairToProjectiveLine_appLE R M s₀ s₁ hcov 1

lemma modelChart1PolyHom_finite {K : Type u} [NormedField K] [IsUltrametricDist K]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov)) :
    (modelChart1PolyHom (R := NormedField.valuationSubring K) M s₀ s₁ hcov).Finite := by
  let R := NormedField.valuationSubring K
  have hfin1 := (modelChart1_isAffineOpen_and_finite M s₀ s₁ hcov hfin).2
  have heq : RingHom.Finite (chartSectionsEquiv R 1).symm.toRingHom :=
    RingHom.Finite.of_surjective _ (chartSectionsEquiv R 1).symm.surjective
  have hres : RingHom.Finite
      ((projectiveLine R).presheaf.map (eqToHom (image_awayι_top R 1).symm).op).hom :=
    RingHom.Finite.of_surjective _
      ((projectiveLine R).presheaf.mapIso
        (eqToIso (image_awayι_top R 1).symm).op).commRingCatIsoToRingEquiv.surjective
  exact (hfin1.comp hres).comp heq

end ChartOneSetup

section GenericFiberBridge

lemma j_appLE_sectionRatio {X 𝒳 : Scheme.{u}} (j : X ⟶ 𝒳) (M : InvertibleSheaf 𝒳)
    (s₀ s₁ : Γ(M.obj, ⊤)) :
    let M_X := (InvertibleSheaf.pullback j).obj M
    let s₀_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₀
    let s₁_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₁
    let U₁_𝒳 := M.obj.nonvanishingLocus s₁
    let U₁_X := M_X.obj.nonvanishingLocus s₁_X
    U₁_X = j ⁻¹ᵁ U₁_𝒳 ∧
      (j.appLE U₁_𝒳 U₁_X
        ((InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j M ⊤ ⊤ le_top s₁).trans
          (top_inf_eq _)).le).hom
        (InvertibleSheaf.sectionRatio M s₁ s₀ le_rfl) =
      InvertibleSheaf.sectionRatio M_X s₁_X s₀_X le_rfl := by
  intro M_X s₀_X s₁_X U₁_𝒳 U₁_X
  have hU_eq : U₁_X = j ⁻¹ᵁ U₁_𝒳 :=
    (InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j M ⊤ ⊤ le_top s₁).trans
      (top_inf_eq _)
  refine ⟨hU_eq, ?_⟩
  refine InvertibleSheaf.eq_sectionRatio_of_smul_eq M_X s₁_X s₀_X le_rfl ?_
  have hsmul := InvertibleSheaf.sectionRatio_smul M s₁ s₀ le_rfl
  have hpb := congrArg (j.pullbackSectionsLE M.obj U₁_𝒳 U₁_X hU_eq.le) hsmul
  rw [map_smulₛₗ] at hpb
  have hmap (s : Γ(M.obj, ⊤)) :
      j.pullbackSectionsLE M.obj U₁_𝒳 U₁_X hU_eq.le
          (M.obj.presheaf.map U₁_𝒳.leTop.op s) =
        M_X.obj.presheaf.map U₁_X.leTop.op
          (j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s) := by
    refine (Scheme.Hom.pullbackSectionsLE_map j M.obj ⊤ U₁_X
      (hU_eq.le.trans (j.preimage_mono le_top)) U₁_𝒳.leTop hU_eq.le s).trans ?_
    have h2 := Scheme.Hom.pullbackSectionsLE_apply j M.obj ⊤ U₁_X
      (hU_eq.le.trans (j.preimage_mono le_top)) s
    have h3 := Scheme.Hom.pullbackSectionsLE_apply j M.obj ⊤ ⊤ le_top s
    rw [h2, h3]
    dsimp only [M_X]
    change _ = (((Scheme.Modules.pullback j).obj M.obj).presheaf.map (Opens.leTop U₁_X).op) _
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  rw [hmap s₁, hmap s₀] at hpb; exact hpb

lemma fromSpec_over_base {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (U : 𝒳.Opens) (hU : IsAffineOpen U) :
    let _ : Algebra R Γ(𝒳, U) :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (𝒳 ↘ Spec (.of R)).appLE ⊤ U le_top).hom.toAlgebra
    hU.fromSpec ≫ (𝒳 ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R Γ(𝒳, U))) := by
  intro _
  let φD : CommRingCat.of R ⟶ Γ(𝒳, U) := CommRingCat.ofHom (algebraMap R Γ(𝒳, U))
  obtain ⟨φ₁, hφ₁⟩ :=
    Spec.map_surjective (hU.isoSpec.inv ≫ U.ι ≫ (𝒳 ↘ Spec (.of R)))
  have hφ_eq : φ₁ = φD := by
    have htop := congrArg (fun g : Spec Γ(𝒳, U) ⟶ Spec (.of R) ↦
      (Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso Γ(𝒳, U)).hom) hφ₁
    have hLHS : (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map φ₁).appTop ≫
        (Scheme.ΓSpecIso Γ(𝒳, U)).hom = φ₁ := by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    have htop_eq : (hU.isoSpec.inv ≫ U.ι ≫ (𝒳 ↘ Spec (.of R))).appTop =
        (𝒳 ↘ Spec (.of R)).appLE ⊤ U le_top ≫ U.topIso.inv ≫ hU.isoSpec.inv.appTop := by
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc]
      congr 1
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
      dsimp only [Scheme.Hom.appLE]
      erw [Category.assoc, ← Functor.map_comp]
      rfl
    have hRHS : (Scheme.ΓSpecIso (.of R)).inv ≫
        (hU.isoSpec.inv ≫ U.ι ≫ (𝒳 ↘ Spec (.of R))).appTop ≫
        (Scheme.ΓSpecIso Γ(𝒳, U)).hom = φD := by
      rw [htop_eq, hU.isoSpec_inv_appTop]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
    exact hLHS.symm.trans (htop.trans hRHS)
  rw [hφ_eq] at hφ₁; exact hφ₁.symm

lemma nonempty_nonvanishingLocus_s₁ {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov)) :
    let M_X := (InvertibleSheaf.pullback j).obj M
    let s₁_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₁
    Nonempty (M_X.obj.nonvanishingLocus s₁_X) ∧ Nonempty (M.obj.nonvanishingLocus s₁) := by
  intro M_X s₁_X
  let R := NormedField.valuationSubring K
  let ψ := pairToProjectiveLine R M s₀ s₁ hcov
  let U₀_𝒳 := M.obj.nonvanishingLocus s₀; let U₁_𝒳 := M.obj.nonvanishingLocus s₁
  let s₀_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₀
  let U₀_X := M_X.obj.nonvanishingLocus s₀_X; let U₁_X := M_X.obj.nonvanishingLocus s₁_X
  have hU₀_eq : U₀_X = j ⁻¹ᵁ U₀_𝒳 :=
    (InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j M ⊤ ⊤ le_top s₀).trans
      (top_inf_eq _)
  have hU₁_eq : U₁_X = j ⁻¹ᵁ U₁_𝒳 :=
    (InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j M ⊤ ⊤ le_top s₁).trans
      (top_inf_eq _)
  have hU₁X_ne : Nonempty U₁_X := by
    by_contra hemp
    have hbot : U₁_X = ⊥ :=
      TopologicalSpace.Opens.ext
        (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hemp ⟨⟨x, hx⟩⟩)
    have hcov_X : U₀_X ⊔ U₁_X = ⊤ := by
      rw [hU₀_eq, hU₁_eq]; apply TopologicalSpace.Opens.ext; ext x
      have hx : j x ∈ (U₀_𝒳 ⊔ U₁_𝒳 : 𝒳.Opens) := hcov ▸ trivial
      exact iff_true_intro hx
    rw [hbot, sup_bot_eq] at hcov_X
    have hW₀_aff : IsAffineOpen (Proj.basicOpen (plGrading R) (coord R 0)) := by
      rw [← opensRange_polynomialChartι R 0]
      exact isAffineOpen_opensRange (polynomialChartι R 0)
    have hpre₀ : ψ ⁻¹ᵁ Proj.basicOpen (plGrading R) (coord R 0) = U₀_𝒳 :=
      pairToProjectiveLine_preimage_basicOpen R M s₀ s₁ hcov 0
    have _ : IsAffine (Proj.basicOpen (plGrading R) (coord R 0)).toScheme := hW₀_aff
    have _ : IsAffine (ψ ⁻¹ᵁ Proj.basicOpen (plGrading R) (coord R 0)).toScheme :=
      isAffine_of_isAffineHom (ψ ∣_ Proj.basicOpen (plGrading R) (coord R 0))
    have hU₀_aff : IsAffineOpen U₀_𝒳 := by
      rw [← hpre₀]; exact (inferInstance :
        IsAffine (ψ ⁻¹ᵁ Proj.basicOpen (plGrading R) (coord R 0)).toScheme)
    have hpb_j : IsPullback (j ∣_ U₀_𝒳) ((j ⁻¹ᵁ U₀_𝒳).ι ≫ (X ↘ Spec (.of K)))
        (U₀_𝒳.ι ≫ (𝒳 ↘ Spec (.of R))) (NormedField.specValuationSubringMap K) :=
      (isPullback_morphismRestrict j U₀_𝒳).paste_vert h𝒳.isPullback
    let _ : Algebra R Γ(𝒳, U₀_𝒳) := ((Scheme.ΓSpecIso (.of R)).inv ≫
      (𝒳 ↘ Spec (.of R)).appLE ⊤ U₀_𝒳 le_top).hom.toAlgebra
    let _ : Algebra R K := (NormedField.valuationSubring K).subtype.toAlgebra
    have hU₀_pb : IsPullback ((j ∣_ U₀_𝒳) ≫ hU₀_aff.isoSpec.hom)
        ((j ⁻¹ᵁ U₀_𝒳).ι ≫ (X ↘ Spec (.of K)))
        (Spec.map (CommRingCat.ofHom (algebraMap R Γ(𝒳, U₀_𝒳))))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
      refine hpb_j.of_iso (Iso.refl _) hU₀_aff.isoSpec (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) ?_ (by simp; rfl)
      rw [Iso.refl_hom, Category.comp_id]; symm; rw [← fromSpec_over_base U₀_𝒳 hU₀_aff]
      change hU₀_aff.isoSpec.hom ≫ (hU₀_aff.isoSpec.inv ≫ U₀_𝒳.ι) ≫
        (𝒳 ↘ Spec (.of R)) = _
      rw [← Category.assoc, Iso.hom_inv_id_assoc]
    let eU₀ : (j ⁻¹ᵁ U₀_𝒳).toScheme ≅ Spec (.of (Γ(𝒳, U₀_𝒳) ⊗[R] K)) :=
      hU₀_pb.isoPullback ≪≫ pullbackSpecIso R Γ(𝒳, U₀_𝒳) K
    have _ : IsAffine (j ⁻¹ᵁ U₀_𝒳).toScheme := IsAffine.of_isIso eU₀.hom
    have _ : IsAffine X :=
      IsAffine.of_isIso (X.topIso.inv ≫ (X.isoOfEq (hU₀_eq.symm.trans hcov_X)).inv)
    exact Scheme.not_isQuasiAffine_of_isProper_of_one_le_varietyDim
      (by omega) h𝒳.isProper_over inferInstance
  exact ⟨hU₁X_ne, ⟨⟨j hU₁X_ne.some.1,
    (Set.ext_iff.mp (congrArg SetLike.coe hU₁_eq) _).mp hU₁X_ne.some.2⟩⟩⟩

/-- Away-1 localization equivalence `Localization.Away (1 : Polynomial R) ≃+* Polynomial R`. -/
noncomputable def awayOnePolyEquiv (R : Type u) [CommRing R] :
    Localization.Away (1 : Polynomial R) ≃+* Polynomial R :=
  (IsLocalization.atUnits (Polynomial R) (Submonoid.powers (1 : Polynomial R))
    (by rintro _ ⟨n, rfl⟩; simp)).toRingEquiv.symm

@[simp]
lemma awayOnePolyEquiv_algebraMap {R : Type u} [CommRing R] (P : Polynomial R) :
    awayOnePolyEquiv R (algebraMap (Polynomial R) (Localization.Away (1 : Polynomial R)) P) = P :=
  (IsLocalization.atUnits (Polynomial R) (Submonoid.powers (1 : Polynomial R))
    (by rintro _ ⟨n, rfl⟩; simp)).symm_apply_apply P

private lemma topIso_inv_isoOfEq_topIso_hom (X : Scheme.{u}) {U V : X.Opens} (h : U = V) :
    V.topIso.inv ≫ (X.isoOfEq h).hom.appTop ≫ U.topIso.hom =
      X.presheaf.map (homOfLE h.le).op := by
  subst h
  rw [Scheme.isoOfEq_rfl, Iso.refl_hom, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
  exact (X.presheaf.map_id (op U)).symm

lemma pullback_tensor_field_iso {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (U_𝒳 : 𝒳.Opens) (hU_aff : IsAffineOpen U_𝒳)
    (U_X : X.Opens) (hU_eq : U_X = j ⁻¹ᵁ U_𝒳) :
    let R := NormedField.valuationSubring K
    let D := Γ(𝒳, U_𝒳)
    let _ : Algebra R D :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫
        (𝒳 ↘ Spec (.of R)).appLE ⊤ U_𝒳 le_top).hom.toAlgebra
    let _ : Algebra K Γ(X, U_X) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U_X le_top).hom.toAlgebra
    ∃ (_ : IsAffineOpen U_X) (e : (K ⊗[R] D) ≃ₐ[K] Γ(X, U_X)),
      ∀ d : D, e (1 ⊗ₜ[R] d) = (j.appLE U_𝒳 U_X hU_eq.le).hom d := by
  classical
  intro R D _ _
  let _ : Algebra R K := (NormedField.valuationSubring K).subtype.toAlgebra
  have hφD : Spec.map (CommRingCat.ofHom (algebraMap R D)) =
      hU_aff.isoSpec.inv ≫ U_𝒳.ι ≫ (𝒳 ↘ Spec (.of R)) :=
    (fromSpec_over_base U_𝒳 hU_aff).symm
  have hpb_j : IsPullback (j ∣_ U_𝒳) ((j ⁻¹ᵁ U_𝒳).ι ≫ (X ↘ Spec (.of K)))
      (U_𝒳.ι ≫ (𝒳 ↘ Spec (.of R))) (NormedField.specValuationSubringMap K) :=
    (isPullback_morphismRestrict j U_𝒳).paste_vert h𝒳.isPullback
  have hU_pb : IsPullback ((X.isoOfEq hU_eq).hom ≫ (j ∣_ U_𝒳) ≫ hU_aff.isoSpec.hom)
      (U_X.ι ≫ (X ↘ Spec (.of K)))
      (Spec.map (CommRingCat.ofHom (algebraMap R D)))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    refine hpb_j.of_iso (X.isoOfEq hU_eq).symm hU_aff.isoSpec (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ (by simp; rfl)
    · dsimp only [Iso.symm_hom]; rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Scheme.isoOfEq_inv_ι_assoc]
    · rw [Iso.refl_hom, Category.comp_id]
      symm
      rw [hφD, Iso.hom_inv_id_assoc]
  let eU : U_X.toScheme ≅ Spec (.of (D ⊗[R] K)) :=
    hU_pb.isoPullback ≪≫ pullbackSpecIso R D K
  let eΓ : Γ(X, U_X) ≃+* (D ⊗[R] K) :=
    (U_X.topIso.symm.commRingCatIsoToRingEquiv).trans
      ((Scheme.Γ.mapIso eU.op).symm.commRingCatIsoToRingEquiv.trans
        (Scheme.ΓSpecIso (.of (D ⊗[R] K))).commRingCatIsoToRingEquiv)
  have heΓ_K : ∀ k : K, eΓ (algebraMap K Γ(X, U_X) k) = (1 : D) ⊗ₜ[R] k := by
    intro k
    let incR : CommRingCat.of K ⟶ CommRingCat.of (D ⊗[R] K) :=
      CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight (R := R) (A := D) (B := K)))
    have hcompR : eU.hom ≫ Spec.map incR = U_X.ι ≫ (X ↘ Spec (.of K)) := by
      dsimp only [eU, incR]; rw [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_snd]
      exact hU_pb.isoPullback_hom_snd
    have hmor := congrArg (fun g : U_X.toScheme ⟶ Spec (.of K) ↦
      (Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop ≫ U_X.topIso.hom) hcompR
    have hLHS_hom : (Scheme.ΓSpecIso (.of K)).inv ≫ (eU.hom ≫ Spec.map incR).appTop ≫
        U_X.topIso.hom = incR ≫ (Scheme.ΓSpecIso (.of (D ⊗[R] K))).inv ≫
          eU.hom.appTop ≫ U_X.topIso.hom := by
      rw [Scheme.Hom.comp_appTop]; simp only [← Category.assoc]
      rw [← Scheme.ΓSpecIso_inv_naturality]
    have hRHS_hom : (Scheme.ΓSpecIso (.of K)).inv ≫ (U_X.ι ≫ (X ↘ Spec (.of K))).appTop ≫
        U_X.topIso.hom =
        (Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U_X le_top := by
      rw [Scheme.Hom.comp_appTop, Category.assoc]; congr 1
      exact Scheme.Hom.appLE_map' (X ↘ Spec (.of K)) le_top U_X.ι_image_top.symm
    apply eΓ.symm.injective
    rw [eΓ.symm_apply_apply]
    exact (ConcreteCategory.congr_hom (hLHS_hom.symm.trans (hmor.trans hRHS_hom)) k).symm
  have heΓ_D : ∀ d : D, eΓ ((j.appLE U_𝒳 U_X hU_eq.le).hom d) = d ⊗ₜ[R] (1 : K) := by
    intro d
    let incL : CommRingCat.of D ⟶ CommRingCat.of (D ⊗[R] K) :=
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
    have hcompL : eU.hom ≫ Spec.map incL =
        (X.isoOfEq hU_eq).hom ≫ (j ∣_ U_𝒳) ≫ hU_aff.isoSpec.hom := by
      dsimp only [eU, incL]; rw [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst]
      exact hU_pb.isoPullback_hom_fst
    have hmor := congrArg (fun g : U_X.toScheme ⟶ Spec (.of D) ↦
      (Scheme.ΓSpecIso (.of D)).inv ≫ g.appTop ≫ U_X.topIso.hom) hcompL
    have hLHS_hom : (Scheme.ΓSpecIso (.of D)).inv ≫ (eU.hom ≫ Spec.map incL).appTop ≫
        U_X.topIso.hom = incL ≫ (Scheme.ΓSpecIso (.of (D ⊗[R] K))).inv ≫
          eU.hom.appTop ≫ U_X.topIso.hom := by
      rw [Scheme.Hom.comp_appTop]; simp only [← Category.assoc]
      rw [← Scheme.ΓSpecIso_inv_naturality]
    have hres_eq : U_𝒳.topIso.inv ≫ (j ∣_ U_𝒳).appTop =
        j.appLE U_𝒳 (j ⁻¹ᵁ U_𝒳) le_rfl ≫ (j ⁻¹ᵁ U_𝒳).topIso.inv := by
      have h1 : (j.resLE U_𝒳 (j ⁻¹ᵁ U_𝒳) le_rfl).appTop =
          U_𝒳.topIso.hom ≫ j.appLE U_𝒳 (j ⁻¹ᵁ U_𝒳) le_rfl ≫
            (j ⁻¹ᵁ U_𝒳).topIso.inv :=
        j.resLE_app_top (U := U_𝒳) (V := j ⁻¹ᵁ U_𝒳) le_rfl
      have heq := j.resLE_eq_morphismRestrict (U := U_𝒳)
      have hcongr : ∀ {g₁ g₂ : (j ⁻¹ᵁ U_𝒳).toScheme ⟶ U_𝒳.toScheme},
          g₁ = g₂ → g₁.appTop = g₂.appTop := by rintro g _ rfl; rfl
      rw [← hcongr heq, h1]
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hRHS_hom : (Scheme.ΓSpecIso (.of D)).inv ≫
        ((X.isoOfEq hU_eq).hom ≫ (j ∣_ U_𝒳) ≫ hU_aff.isoSpec.hom).appTop ≫
        U_X.topIso.hom = j.appLE U_𝒳 U_X hU_eq.le := by
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hU_aff.isoSpec_hom_appTop]
      simp only [← Category.assoc]
      rw [show (Scheme.ΓSpecIso (.of D)).inv ≫
          (Scheme.ΓSpecIso Γ(𝒳, U_𝒳)).hom = 𝟙 _ from
        Iso.inv_hom_id _, Category.id_comp]
      rw [hres_eq, Category.assoc, Category.assoc,
        topIso_inv_isoOfEq_topIso_hom X hU_eq, Scheme.Hom.appLE_map]
    apply eΓ.symm.injective
    rw [eΓ.symm_apply_apply]
    exact (ConcreteCategory.congr_hom (hLHS_hom.symm.trans (hmor.trans hRHS_hom)) d).symm
  let eRing : (K ⊗[R] D) ≃+* Γ(X, U_X) :=
    (Algebra.TensorProduct.comm R K D).toRingEquiv.trans eΓ.symm
  refine ⟨IsAffine.of_isIso eU.hom,
    AlgEquiv.ofRingEquiv (f := eRing) fun k ↦ ?_, fun d ↦ ?_⟩
  · apply eΓ.injective
    exact (show eΓ (eRing (algebraMap K (K ⊗[R] D) k)) = (1 : D) ⊗ₜ[R] k from
      eΓ.apply_symm_apply _).trans (heΓ_K k).symm
  · apply eΓ.injective
    exact (show eΓ (eRing (1 ⊗ₜ[R] d)) = d ⊗ₜ[R] (1 : K) from
      eΓ.apply_symm_apply _).trans (heΓ_D d).symm

lemma modelChart1_domain_and_faithful {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov)) :
    let R := NormedField.valuationSubring K
    let U₁_𝒳 := M.obj.nonvanishingLocus s₁
    let D := Γ(𝒳, U₁_𝒳)
    let M_X := (InvertibleSheaf.pullback j).obj M
    let s₁_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₁
    let U₁_X := M_X.obj.nonvanishingLocus s₁_X
    let hU_eq : U₁_X = j ⁻¹ᵁ U₁_𝒳 := (j_appLE_sectionRatio j M s₀ s₁).1
    IsDomain D ∧ IsDomain Γ(X, U₁_X) ∧
      Function.Injective (j.appLE U₁_𝒳 U₁_X hU_eq.le).hom ∧
      Function.Injective (modelChart1PolyHom (R := R) M s₀ s₁ hcov) := by
  classical
  intro R U₁_𝒳 D M_X s₁_X U₁_X hU_eq
  obtain ⟨hU₁X_ne, hU₁𝒳_ne⟩ :=
    nonempty_nonvanishingLocus_s₁ h𝒳 hdim M s₀ s₁ hcov hfin
  have _ : Nonempty U₁_X := hU₁X_ne
  have _ : Nonempty U₁_𝒳 := hU₁𝒳_ne
  have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have _ : IsDominant j := inferInstance
  have hD_inj : Function.Injective (𝒳.germToFunctionField U₁_𝒳) :=
    𝒳.germToFunctionField_injective U₁_𝒳
  have hX_inj : Function.Injective (X.germToFunctionField U₁_X) :=
    X.germToFunctionField_injective U₁_X
  have hD_dom : IsDomain D := Function.Injective.isDomain _ hD_inj
  have hX_dom : IsDomain Γ(X, U₁_X) := Function.Injective.isDomain _ hX_inj
  have hj_inj : Function.Injective (j.appLE U₁_𝒳 U₁_X hU_eq.le).hom := by
    have hcomp : j.appLE U₁_𝒳 U₁_X hU_eq.le ≫ X.germToFunctionField U₁_X =
        𝒳.germToFunctionField U₁_𝒳 ≫ j.functionFieldMap := by
      rw [Scheme.Hom.germToFunctionField_functionFieldMap j U₁_𝒳]
      simp [Scheme.Hom.appLE, Scheme.germToFunctionField]
    have hinj_comp : Function.Injective
        (X.germToFunctionField U₁_X ∘ (j.appLE U₁_𝒳 U₁_X hU_eq.le).hom) := by
      have heq : (X.germToFunctionField U₁_X ∘ (j.appLE U₁_𝒳 U₁_X hU_eq.le).hom) =
          (j.functionFieldMap ∘ 𝒳.germToFunctionField U₁_𝒳) := by
        ext x; exact ConcreteCategory.congr_hom hcomp x
      rw [heq]
      exact (RingHom.injective j.functionFieldMap.hom).comp hD_inj
    exact Function.Injective.of_comp hinj_comp
  refine ⟨hD_dom, hX_dom, hj_inj, ?_⟩
  let _ : Algebra R D :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫
      (𝒳 ↘ Spec (.of R)).appLE ⊤ U₁_𝒳 le_top).hom.toAlgebra
  let _ : Algebra K Γ(X, U₁_X) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U₁_X le_top).hom.toAlgebra
  have hU₁_aff : IsAffineOpen U₁_𝒳 :=
    (modelChart1_isAffineOpen_and_finite M s₀ s₁ hcov hfin).1
  obtain ⟨hU₁X_aff, eKD, heKD⟩ :=
    pullback_tensor_field_iso h𝒳 U₁_𝒳 hU₁_aff U₁_X hU_eq
  let s₀_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₀
  let t₁_X := InvertibleSheaf.sectionRatio M_X s₁_X s₀_X le_rfl
  let φK : Polynomial K →+* Γ(X, U₁_X) :=
    Polynomial.eval₂RingHom (algebraMap K Γ(X, U₁_X)) t₁_X
  have hφK_comp : ∀ P : Polynomial R,
      (j.appLE U₁_𝒳 U₁_X hU_eq.le).hom (modelChart1PolyHom (R := R) M s₀ s₁ hcov P) =
        φK (Polynomial.map R.subtype P) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, Polynomial.map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow, map_mul, map_pow,
        modelChart1PolyHom_C, modelChart1PolyHom_X, (j_appLE_sectionRatio j M s₀ s₁).2]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        φK, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      congr 1
      change (j.appLE U₁_𝒳 U₁_X hU_eq.le).hom (algebraMap R D a) = _
      rw [← heKD (algebraMap R D a)]
      have halg : (1 : K) ⊗ₜ[R] algebraMap R D a =
          algebraMap K (K ⊗[R] D) (a : K) := by
        rw [← mul_one (algebraMap R D a), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one]
        rfl
      change eKD ((1 : K) ⊗ₜ[R] algebraMap R D a) = algebraMap K Γ(X, U₁_X) (a : K)
      rw [halg, AlgEquiv.commutes]
  have hφK_fin : φK.Finite := by
    have hpoly_fin := modelChart1PolyHom_finite M s₀ s₁ hcov hfin
    let _ : Algebra (Polynomial R) D := (modelChart1PolyHom (R := R) M s₀ s₁ hcov).toAlgebra
    have _ : Module.Finite (Polynomial R) D := hpoly_fin
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := Polynomial R) (M := D)
    let _ : Algebra (Polynomial K) Γ(X, U₁_X) := φK.toAlgebra
    change Module.Finite (Polynomial K) Γ(X, U₁_X)
    refine ⟨⟨S.image (fun d ↦ eKD (1 ⊗ₜ[R] d)),
      Submodule.eq_top_iff'.mpr fun y ↦ ?_⟩⟩
    obtain ⟨t, rfl⟩ := eKD.surjective y
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul k d =>
      have h1 : eKD ((1 : K) ⊗ₜ[R] d) ∈ Submodule.span (Polynomial K)
          (S.image (fun d ↦ eKD (1 ⊗ₜ[R] d)) : Set Γ(X, U₁_X)) := by
        have hd : d ∈ Submodule.span (Polynomial R) (S : Set D) := by rw [hS]; trivial
        induction hd using Submodule.span_induction with
        | mem d' hd' => exact Submodule.subset_span (Finset.mem_image_of_mem _ hd')
        | zero => simp
        | add x y _ _ hx hy =>
          rw [TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ hx hy
        | smul P x _ hx =>
          have hmul : (1 : K) ⊗ₜ[R] (P • x) =
              ((1 : K) ⊗ₜ[R] modelChart1PolyHom (R := R) M s₀ s₁ hcov P) *
                ((1 : K) ⊗ₜ[R] x) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl
          have hsmul : eKD ((1 : K) ⊗ₜ[R] (P • x)) =
              (Polynomial.map R.subtype P) • eKD ((1 : K) ⊗ₜ[R] x) := by
            rw [hmul, map_mul]
            change eKD ((1 : K) ⊗ₜ[R] modelChart1PolyHom (R := R) M s₀ s₁ hcov P) *
                eKD ((1 : K) ⊗ₜ[R] x) =
              φK (Polynomial.map R.subtype P) * eKD ((1 : K) ⊗ₜ[R] x)
            rw [heKD, hφK_comp P]
          rw [hsmul]; exact Submodule.smul_mem _ _ hx
      have hk_fac : eKD (k ⊗ₜ[R] d) = (Polynomial.C k) • eKD ((1 : K) ⊗ₜ[R] d) := by
        have heq : k ⊗ₜ[R] d = k • ((1 : K) ⊗ₜ[R] d) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [heq, map_smul]
        change k • eKD (1 ⊗ₜ[R] d) = φK (Polynomial.C k) * eKD (1 ⊗ₜ[R] d)
        simp [φK, Algebra.smul_def]
      rw [hk_fac]
      exact Submodule.smul_mem _ _ h1
  have hφK_inj : Function.Injective φK := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro P hP
    by_contra hP0
    let I := RingHom.ker φK
    have hI_prime : I.IsPrime := RingHom.ker_isPrime φK
    have hI_ne : I ≠ ⊥ := fun heq ↦ hP0 (heq ▸ (Ideal.mem_bot.mp hP))
    have hI_max : I.IsMaximal := hI_prime.isMaximal hI_ne
    let _ : Field (Polynomial K ⧸ I) := Ideal.Quotient.field I
    let _ : Algebra K (Polynomial K ⧸ I) := inferInstance
    let _ : Algebra (Polynomial K) Γ(X, U₁_X) := φK.toAlgebra
    let _ : Algebra (Polynomial K ⧸ I) Γ(X, U₁_X) :=
      (Ideal.Quotient.lift I φK fun _ h ↦ RingHom.mem_ker.mp h).toAlgebra
    have _ : IsScalarTower (Polynomial K) (Polynomial K ⧸ I) Γ(X, U₁_X) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower K (Polynomial K ⧸ I) Γ(X, U₁_X) :=
      IsScalarTower.of_algebraMap_eq fun k ↦ by
        change algebraMap K Γ(X, U₁_X) k =
          (Ideal.Quotient.lift I φK fun _ h ↦ RingHom.mem_ker.mp h)
            (Ideal.Quotient.mk I (Polynomial.C k))
        rw [Ideal.Quotient.lift_mk]; simp [φK]
    have _ : Module.Finite (Polynomial K ⧸ I) Γ(X, U₁_X) := by
      have _ : Module.Finite (Polynomial K) Γ(X, U₁_X) := hφK_fin
      exact Module.Finite.of_restrictScalars_finite
        (Polynomial K) (Polynomial K ⧸ I) Γ(X, U₁_X)
    have _ : IsField Γ(X, U₁_X) :=
      isField_of_isIntegral_of_isField' (R := Polynomial K ⧸ I) (S := Γ(X, U₁_X))
        (Field.toIsField _)
    let _ : Field Γ(X, U₁_X) := IsField.toField ‹_›
    have _ : FiniteDimensional K (Polynomial K ⧸ I) := by
      have _ : FiniteDimensional K (AdjoinRoot P) := (AdjoinRoot.powerBasis hP0).finite
      have hdeg : FiniteDimensional K (Polynomial K ⧸ Ideal.span {P}) := ‹_›
      have hle : Ideal.span {P} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hP)
      exact Module.Finite.of_surjective
        (Ideal.Quotient.factorₐ K hle).toLinearMap (Ideal.Quotient.factor_surjective hle)
    have _ : FiniteDimensional K Γ(X, U₁_X) :=
      Module.Finite.trans (Polynomial K ⧸ I) Γ(X, U₁_X)
    have _ : IsFractionRing Γ(X, U₁_X) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X U₁_X hU₁X_aff
    let _ : Algebra K X.functionField := X.functionFieldBaseAlgebra K
    have _ : IsScalarTower K Γ(X, U₁_X) X.functionField :=
      IsScalarTower.of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE K X U₁_X)
    let eFrac : Γ(X, U₁_X) ≃ₐ[K] X.functionField :=
      AlgEquiv.ofBijective ((Algebra.ofId Γ(X, U₁_X) X.functionField).restrictScalars K)
        ⟨IsFractionRing.injective Γ(X, U₁_X) X.functionField, fun y ↦ by
          obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U₁_X)) y
          have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
          exact ⟨a * b⁻¹, by simp [map_mul, div_eq_mul_inv]⟩⟩
    have _ : FiniteDimensional K X.functionField := eFrac.toLinearEquiv.finiteDimensional
    have _ : Algebra.IsAlgebraic K X.functionField := Algebra.IsAlgebraic.of_finite K _
    have htr0 : Algebra.trdeg K X.functionField = 0 := trdeg_eq_zero
    have htr1 : Algebra.trdeg K X.functionField = (1 : Cardinal) := by
      rw [← Scheme.cast_varietyDim_eq_trdeg_functionField K (X := X), hdim, Nat.cast_one]
    exact one_ne_zero (htr1.symm.trans htr0)
  intro P Q hPQ
  apply Polynomial.map_injective R.subtype Subtype.val_injective
  apply hφK_inj
  rw [← hφK_comp P, ← hφK_comp Q, hPQ]

private noncomputable def tensorLiftAlgHom {R A B S : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing S] [Algebra R A] [Algebra R B] (algS : Algebra R S)
    (f : @AlgHom R A S _ _ _ _ algS) (g : @AlgHom R B S _ _ _ _ algS)
    (hcomm : ∀ a b, Commute (f a) (g b)) : @AlgHom R (A ⊗[R] B) S _ _ _ _ algS :=
  let _ := algS; Algebra.TensorProduct.lift f g hcomm

private lemma tensorLiftAlgHom_tmul {R A B S : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing S] [Algebra R A] [Algebra R B] (algS : Algebra R S)
    (f : @AlgHom R A S _ _ _ _ algS) (g : @AlgHom R B S _ _ _ _ algS)
    (hcomm : ∀ a b, Commute (f a) (g b)) (a : A) (b : B) :
    tensorLiftAlgHom algS f g hcomm (a ⊗ₜ[R] b) = f a * g b :=
  let _ := algS; Algebra.TensorProduct.lift_tmul f g hcomm a b

lemma modelChart1_quot_tensor_field_iso {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov)) :
    let R := NormedField.valuationSubring K
    let C := Localization.Away (1 : Polynomial R)
    let U₁_𝒳 := M.obj.nonvanishingLocus s₁
    let D := Γ(𝒳, U₁_𝒳)
    let M_X := (InvertibleSheaf.pullback j).obj M
    let s₀_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₀
    let s₁_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₁
    let U₁_X := M_X.obj.nonvanishingLocus s₁_X
    let t₁_X := InvertibleSheaf.sectionRatio M_X s₁_X s₀_X le_rfl
    let Q₁ := Γ(X, U₁_X) ⧸ Ideal.span {t₁_X}
    let hU_eq : U₁_X = j ⁻¹ᵁ U₁_𝒳 := (j_appLE_sectionRatio j M s₀ s₁).1
    let _ : Algebra C D :=
      ((modelChart1PolyHom (R := R) M s₀ s₁ hcov).comp (awayOnePolyEquiv R).toRingHom).toAlgebra
    let _ : Algebra C K := (awayToField (K := K) (f := 1) (by simp)).toAlgebra
    let _ : Algebra K Γ(X, U₁_X) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫
        (X ↘ Spec (.of K)).appLE ⊤ U₁_X le_top).hom.toAlgebra
    ∃ (_ : IsAffineOpen U₁_X) (e : (K ⊗[C] D) ≃ₐ[K] Q₁),
      ∀ d : D, e (1 ⊗ₜ[C] d) = Ideal.Quotient.mk (Ideal.span {t₁_X})
        ((j.appLE U₁_𝒳 U₁_X hU_eq.le).hom d) := by
  classical
  intro R C U₁_𝒳 D M_X s₀_X s₁_X U₁_X t₁_X Q₁ hU_eq _ _ _
  let _ : Algebra R D :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫
      (𝒳 ↘ Spec (.of R)).appLE ⊤ U₁_𝒳 le_top).hom.toAlgebra
  have hU₁_aff : IsAffineOpen U₁_𝒳 :=
    (modelChart1_isAffineOpen_and_finite M s₀ s₁ hcov hfin).1
  obtain ⟨hU₁X_aff, eKD, heKD⟩ :=
    pullback_tensor_field_iso h𝒳 U₁_𝒳 hU₁_aff U₁_X hU_eq
  let toQ : D →+* Q₁ :=
    (Ideal.Quotient.mk (Ideal.span {t₁_X})).comp (j.appLE U₁_𝒳 U₁_X hU_eq.le).hom
  have hC_K : ∀ P : Polynomial R,
      algebraMap C K (algebraMap (Polynomial R) C P) = (P.coeff 0 : K) := fun P ↦ by
    change awayToField (K := K) (f := 1) (by simp)
      (algebraMap (Polynomial R) (Localization.Away (1 : Polynomial R)) P) = _
    rw [awayToField_algebraMap]
  have hC_D : ∀ P : Polynomial R,
      algebraMap C D (algebraMap (Polynomial R) C P) =
        modelChart1PolyHom (R := R) M s₀ s₁ hcov P := fun P ↦ by
    change modelChart1PolyHom (R := R) M s₀ s₁ hcov (awayOnePolyEquiv R
      (algebraMap (Polynomial R) (Localization.Away (1 : Polynomial R)) P)) = _
    rw [awayOnePolyEquiv_algebraMap]
  have htoQ_C : ∀ c : C,
      toQ (algebraMap C D c) = algebraMap K Q₁ (algebraMap C K c) := fun c ↦ by
    have hc_eq : ∃ P : Polynomial R, c = algebraMap (Polynomial R) C P := by
      refine ⟨awayOnePolyEquiv R c, ?_⟩
      change c = (awayOnePolyEquiv R).symm (awayOnePolyEquiv R c)
      rw [(awayOnePolyEquiv R).symm_apply_apply]
    obtain ⟨P, rfl⟩ := hc_eq
    rw [hC_D P, hC_K P]
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Polynomial.coeff_add] at hp hq ⊢
      rw [hp, hq, ← map_add]
      rfl
    | monomial n a =>
      rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow, modelChart1PolyHom_C,
        modelChart1PolyHom_X]
      dsimp only [toQ]
      rw [RingHom.comp_apply, map_mul, map_pow, (j_appLE_sectionRatio j M s₀ s₁).2]
      have ht0 : Ideal.Quotient.mk (Ideal.span {t₁_X}) t₁_X = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      have ha_eq : (j.appLE U₁_𝒳 U₁_X hU_eq.le).hom (algebraMap R D a) =
          algebraMap K Γ(X, U₁_X) (a : K) := by
        rw [← heKD (algebraMap R D a)]
        have halg : (1 : K) ⊗ₜ[R] algebraMap R D a = algebraMap K (K ⊗[R] D) (a : K) := by
          rw [← mul_one (algebraMap R D a), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one]
          rfl
        change eKD ((1 : K) ⊗ₜ[R] algebraMap R D a) = _
        rw [halg, AlgEquiv.commutes]
      cases n with
      | zero =>
        simp only [pow_zero, mul_one, Polynomial.coeff_C_zero]
        change Ideal.Quotient.mk (Ideal.span {t₁_X})
            ((j.appLE U₁_𝒳 U₁_X hU_eq.le).hom (algebraMap R D a)) =
          algebraMap K Q₁ (a : K)
        rw [ha_eq]; rfl
      | succ m =>
        have hzero : (Polynomial.C a * Polynomial.X ^ (m + 1)).coeff 0 = 0 := by
          simp [pow_succ]
        rw [hzero, ZeroMemClass.coe_zero, map_zero, pow_succ, map_mul, map_mul, ht0,
          mul_zero, mul_zero]
  let _ : Algebra C Q₁ := ((algebraMap K Q₁).comp (algebraMap C K)).toAlgebra
  have _ : IsScalarTower C K Q₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let toQ_C : D →ₐ[C] Q₁ := { toRingHom := toQ, commutes' := htoQ_C }
  let fwd : (K ⊗[C] D) →ₐ[K] Q₁ :=
    Algebra.TensorProduct.lift (Algebra.ofId K Q₁) toQ_C fun k d ↦ mul_comm _ _
  have hC_R : ∀ r : R,
      algebraMap R D r = algebraMap C D (algebraMap (Polynomial R) C (Polynomial.C r)) :=
    fun r ↦ by rw [hC_D, modelChart1PolyHom_C]; rfl
  let algR_KCD : Algebra R (K ⊗[C] D) := ((algebraMap K (K ⊗[C] D)).comp R.subtype).toAlgebra
  let piCD_R := tensorLiftAlgHom algR_KCD
    (@AlgHom.mk R K (K ⊗[C] D) _ _ _ _ algR_KCD
      (@Algebra.TensorProduct.includeLeftRingHom C K D _ _ _ _ _)
      fun _ ↦ rfl)
    (@AlgHom.mk R D (K ⊗[C] D) _ _ _ _ algR_KCD
      (Algebra.TensorProduct.includeRight (R := C) (A := K) (B := D)).toRingHom
      fun r ↦ by
        change (1 : K) ⊗ₜ[C] algebraMap R D r = algebraMap K (K ⊗[C] D) (r : K)
        rw [hC_R r, ← mul_one (algebraMap C D _), ← Algebra.smul_def,
          ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        change algebraMap C K (algebraMap (Polynomial R) C (Polynomial.C r)) ⊗ₜ[C] (1 : D) = _
        rw [hC_K, Polynomial.coeff_C_zero]; rfl)
    fun _ _ ↦ mul_comm _ _
  have hpiCD_tmul (k : K) (d : D) : piCD_R (k ⊗ₜ[R] d) = k ⊗ₜ[C] d :=
    (tensorLiftAlgHom_tmul algR_KCD _ _ _ k d).trans (by
      change (k ⊗ₜ[C] (1 : D)) * ((1 : K) ⊗ₜ[C] d) = k ⊗ₜ[C] d
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
  have hfwd_tmul (k : K) (d : D) : fwd (k ⊗ₜ[C] d) = algebraMap K Q₁ k * toQ d :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  let piCD : (K ⊗[R] D) →ₐ[K] (K ⊗[C] D) :=
    { toRingHom := piCD_R.toRingHom
      commutes' := fun k ↦ by
        change piCD_R (k ⊗ₜ[R] (1 : D)) = k ⊗ₜ[C] (1 : D)
        exact hpiCD_tmul k 1 }
  have hpi_t1 : (piCD.comp eKD.symm.toAlgHom) t₁_X = 0 := by
    have ht1_eq : eKD.symm t₁_X =
        (1 : K) ⊗ₜ[R] (modelChart1PolyHom (R := R) M s₀ s₁ hcov Polynomial.X) := by
      apply eKD.injective
      rw [eKD.apply_symm_apply, heKD, modelChart1PolyHom_X]
      exact (j_appLE_sectionRatio j M s₀ s₁).2.symm
    change piCD_R (eKD.symm t₁_X) = 0
    rw [ht1_eq, hpiCD_tmul]
    rw [(hC_D Polynomial.X).symm, ← mul_one (algebraMap C D _), ← Algebra.smul_def,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hC_K]
    simp
  have hker_le : Ideal.span {t₁_X} ≤ RingHom.ker (piCD.comp eKD.symm.toAlgHom).toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hpi_t1
  let bwd : Q₁ →ₐ[K] (K ⊗[C] D) :=
    Ideal.Quotient.liftₐ (Ideal.span {t₁_X}) (piCD.comp eKD.symm.toAlgHom)
      fun a ha ↦ hker_le ha
  have hleft : bwd.comp fwd = AlgHom.id K (K ⊗[C] D) := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun k ↦ ?_) (AlgHom.ext fun d ↦ ?_)
    · simp only [AlgHom.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply]
      have hk : (k ⊗ₜ[C] (1 : D)) = algebraMap K (K ⊗[C] D) k := rfl
      rw [hk, AlgHom.commutes, AlgHom.commutes]
    · simp only [AlgHom.restrictScalars_apply, AlgHom.comp_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      have hfwd : fwd ((1 : K) ⊗ₜ[C] d) =
          Ideal.Quotient.mk (Ideal.span {t₁_X}) ((j.appLE U₁_𝒳 U₁_X hU_eq.le).hom d) := by
        rw [hfwd_tmul, map_one, one_mul]; rfl
      rw [hfwd]
      change piCD_R (eKD.symm ((j.appLE U₁_𝒳 U₁_X hU_eq.le).hom d)) = (1 : K) ⊗ₜ[C] d
      rw [← heKD d, eKD.symm_apply_apply, hpiCD_tmul]
  have hright : fwd.comp bwd = AlgHom.id K Q₁ := by
    apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro x
    obtain ⟨t, rfl⟩ := eKD.surjective x
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
    | tmul k d =>
      have h1 : k ⊗ₜ[R] d = k • ((1 : K) ⊗ₜ[R] d) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1, map_smul, map_smul]
      have hLHS : ((fwd.comp bwd).comp (Ideal.Quotient.mkₐ K (Ideal.span {t₁_X})))
          (eKD ((1 : K) ⊗ₜ[R] d)) = fwd (piCD_R (eKD.symm (eKD ((1 : K) ⊗ₜ[R] d)))) := rfl
      rw [hLHS, eKD.symm_apply_apply, hpiCD_tmul, hfwd_tmul, map_one, one_mul, heKD]
      rfl
  refine ⟨hU₁X_aff, AlgEquiv.ofAlgHom fwd bwd hright hleft, fun d ↦ ?_⟩
  change fwd ((1 : K) ⊗ₜ[C] d) = _
  rw [hfwd_tmul, map_one, one_mul]; rfl

end GenericFiberBridge

section HenselianComponentBridge

private lemma evalZero_localPolyOrigin_unit (K : Type u) [NormedField K] [IsUltrametricDist K]
    (s : (originMaximalIdeal (NormedField.valuationSubring K)).primeCompl) :
    IsUnit (Polynomial.evalRingHom (0 : NormedField.valuationSubring K) s.1) := by
  rw [show Polynomial.evalRingHom (0 : NormedField.valuationSubring K) s.1 = s.1.coeff 0 from
    (Polynomial.coeff_zero_eq_eval_zero s.1).symm]
  exact (notMem_originMaximalIdeal_iff_isUnit s.1).mp s.2

private noncomputable def evalZeroLocalPolyHom (K : Type u) [NormedField K] [IsUltrametricDist K] :
    LocalPolyOrigin (NormedField.valuationSubring K) →+* NormedField.valuationSubring K :=
  IsLocalization.lift (evalZero_localPolyOrigin_unit K)

private lemma evalZeroLocalPolyHom_map_le (K : Type u) [NormedField K] [IsUltrametricDist K] :
    (IsLocalRing.maximalIdeal (LocalPolyOrigin (NormedField.valuationSubring K))).map
        (evalZeroLocalPolyHom K) ≤
      IsLocalRing.maximalIdeal (NormedField.valuationSubring K) := by
  let R := NormedField.valuationSubring K
  let A := LocalPolyOrigin R
  let fA := evalZeroLocalPolyHom K
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (originMaximalIdeal R).primeCompl a
  have hp : p ∈ originMaximalIdeal R := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff A (originMaximalIdeal R) p]
    have hmul := Ideal.mul_mem_right (algebraMap (Polynomial R) A s.1) _ ha
    change IsLocalization.mk' A p s * algebraMap (Polynomial R) A s.1 ∈
      IsLocalRing.maximalIdeal A at hmul
    rwa [IsLocalization.mk'_spec A p s] at hmul
  have hp0 : p.coeff 0 ∈ IsLocalRing.maximalIdeal R := (mem_originMaximalIdeal_iff p).mp hp
  have hmul : fA (IsLocalization.mk' A p s) * (s.1.coeff 0) = p.coeff 0 := by
    have hsp := congrArg fA (IsLocalization.mk'_spec A p s)
    rw [map_mul] at hsp
    dsimp only [fA, evalZeroLocalPolyHom] at hsp
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at hsp
    simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coe_evalRingHom] at hsp ⊢
    exact hsp
  have hu := evalZero_localPolyOrigin_unit K s
  change fA (IsLocalization.mk' A p s) ∈ IsLocalRing.maximalIdeal R
  rw [show fA (IsLocalization.mk' A p s) = p.coeff 0 * hu.unit⁻¹.1 by
    rw [← hmul, mul_assoc]
    have hinv : s.1.coeff 0 * hu.unit⁻¹.1 = 1 := by
      simp [Polynomial.coeff_zero_eq_eval_zero]
    rw [hinv, mul_one]]
  exact Ideal.mul_mem_right _ _ hp0

/-- Evaluation at `X = 0` lifts to a `LocalPolyOrigin (NormedField.valuationSubring K)`-algebra
map `A_H →+* K°`. -/
noncomputable def henselianPolyOriginToValuationSubring (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] :
    HenselianPolyOrigin (NormedField.valuationSubring K) →+* NormedField.valuationSubring K :=
  let _ : HenselianLocalRing (NormedField.valuationSubring K) :=
    PaperLib.NormedField.henselianLocalRing_of_mem_iff_norm_le_one (NormedField.valuationSubring K)
      fun _ ↦ NormedField.mem_valuationSubring_iff
  let _ : Algebra (LocalPolyOrigin (NormedField.valuationSubring K))
      (NormedField.valuationSubring K) :=
    (evalZeroLocalPolyHom K).toAlgebra
  (TauCeti.Henselization.lift (evalZeroLocalPolyHom_map_le K)).toRingHom

lemma henselianPolyOriginToValuationSubring_poly {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (P : Polynomial (NormedField.valuationSubring K)) :
    henselianPolyOriginToValuationSubring K (polyToHenselianPolyOrigin K P) = P.coeff 0 := by
  let R := NormedField.valuationSubring K
  let A := LocalPolyOrigin R
  let _ : HenselianLocalRing R :=
    PaperLib.NormedField.henselianLocalRing_of_mem_iff_norm_le_one (NormedField.valuationSubring K)
      fun _ ↦ NormedField.mem_valuationSubring_iff
  let _ : Algebra A R := (evalZeroLocalPolyHom K).toAlgebra
  rw [henselianPolyOriginToValuationSubring, polyToHenselianPolyOrigin_def, RingHom.comp_apply]
  change (TauCeti.Henselization.lift (evalZeroLocalPolyHom_map_le K))
    (algebraMap A (HenselianPolyOrigin R) (algebraMap (Polynomial R) A P)) = P.coeff 0
  rw [AlgHom.commutes]
  change evalZeroLocalPolyHom K (algebraMap (Polynomial R) A P) = P.coeff 0
  dsimp only [evalZeroLocalPolyHom]
  rw [IsLocalization.lift_eq]
  exact (Polynomial.coeff_zero_eq_eval_zero P).symm

/-- `C`-algebra homomorphism `A_H →ₐ[C] K` induced by evaluation at `X = 0`. -/
noncomputable def henselianPolyOriginToFieldAlg (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] :
    let _ : Algebra (Localization.Away (1 : Polynomial (NormedField.valuationSubring K)))
        (HenselianPolyOrigin (NormedField.valuationSubring K)) :=
      (awayToHenselianPolyOrigin (K := K) (f := 1) (by simp)).toAlgebra
    let _ : Algebra (Localization.Away (1 : Polynomial (NormedField.valuationSubring K))) K :=
      (awayToField (K := K) (f := 1) (by simp)).toAlgebra
    (HenselianPolyOrigin (NormedField.valuationSubring K)) →ₐ[
      Localization.Away (1 : Polynomial (NormedField.valuationSubring K))] K :=
  let R := NormedField.valuationSubring K
  let C := Localization.Away (1 : Polynomial R)
  let _ : Algebra C (HenselianPolyOrigin R) :=
    (awayToHenselianPolyOrigin (K := K) (f := 1) (by simp)).toAlgebra
  let _ : Algebra C K := (awayToField (K := K) (f := 1) (by simp)).toAlgebra
  { toRingHom := R.subtype.comp (henselianPolyOriginToValuationSubring K)
    commutes' := fun c ↦ by
      obtain ⟨P, rfl⟩ : ∃ P : Polynomial R, c = algebraMap (Polynomial R) C P :=
        ⟨awayOnePolyEquiv R c, ((awayOnePolyEquiv R).symm_apply_apply c).symm⟩
      have hC_K : algebraMap C K (algebraMap (Polynomial R) C P) = (P.coeff 0 : K) := by
        change awayToField (K := K) (f := 1) (by simp) (algebraMap _ C P) = _
        rw [awayToField_algebraMap]
      have hC_AH : algebraMap C (HenselianPolyOrigin R) (algebraMap (Polynomial R) C P) =
          polyToHenselianPolyOrigin K P := by
        change awayToHenselianPolyOrigin (K := K) (f := 1) (by simp) (algebraMap _ C P) = _
        rw [awayToHenselianPolyOrigin_algebraMap]
      rw [hC_AH, hC_K]
      change ((henselianPolyOriginToValuationSubring K (polyToHenselianPolyOrigin K P) : R) :
        K) = _
      rw [henselianPolyOriginToValuationSubring_poly P] }

lemma henselianPolyOriginToFieldAlg_apply {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K]
    (a : HenselianPolyOrigin (NormedField.valuationSubring K)) :
    henselianPolyOriginToFieldAlg K a = (henselianPolyOriginToValuationSubring K a : K) := by
  dsimp only [henselianPolyOriginToFieldAlg]; rfl

lemma modelChart1_module_finite_C_D {K : Type u} [NormedField K] [IsUltrametricDist K]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov)) :
    let R := NormedField.valuationSubring K
    let C := Localization.Away (1 : Polynomial R)
    let D := Γ(𝒳, M.obj.nonvanishingLocus s₁)
    let _ : Algebra C D :=
      ((modelChart1PolyHom (R := R) M s₀ s₁ hcov).comp (awayOnePolyEquiv R).toRingHom).toAlgebra
    Module.Finite C D := by
  intro R C D _
  let _ : Algebra (Polynomial R) D := (modelChart1PolyHom (R := R) M s₀ s₁ hcov).toAlgebra
  have hpoly_fin : Module.Finite (Polynomial R) D :=
    modelChart1PolyHom_finite M s₀ s₁ hcov hfin
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := Polynomial R) (M := D)
  refine ⟨⟨S, Submodule.eq_top_iff'.mpr fun d ↦ ?_⟩⟩
  have hd : d ∈ Submodule.span (Polynomial R) (S : Set D) := by rw [hS]; trivial
  induction hd using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul P x _ hx =>
    have hsmul : P • x = (algebraMap (Polynomial R) C P) • x := by
      change modelChart1PolyHom (R := R) M s₀ s₁ hcov P * x =
        modelChart1PolyHom (R := R) M s₀ s₁ hcov (awayOnePolyEquiv R (algebraMap _ C P)) * x
      rw [awayOnePolyEquiv_algebraMap]
    rw [hsmul]
    exact Submodule.smul_mem _ _ hx

private lemma ideal_map_quotientMk_ne_top_of_le {A : Type u} [CommRing A]
    {I P : Ideal A} (hP : P.IsPrime) (hIP : I ≤ P) :
    P.map (Ideal.Quotient.mk I) ≠ ⊤ := fun htop ↦ by
  obtain ⟨x, hx, hx1⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
      (htop.symm ▸ Submodule.mem_top)
  have hsub : 1 - x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hx1, sub_self]
  exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using P.add_mem hx (hIP hsub)))

private lemma localHom_of_isIntegral {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [Algebra.IsIntegral A B] :
    IsLocalHom (algebraMap A B) := by
  let mB := IsLocalRing.maximalIdeal B
  let qA : Ideal A := mB.comap (algebraMap A B)
  have hqA_prime : qA.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
  let _ : IsDomain (A ⧸ qA) := (Ideal.Quotient.isDomain_iff_prime qA).mpr hqA_prime
  let _ : Field (B ⧸ mB) := Ideal.Quotient.field mB
  let φq : (A ⧸ qA) →+* (B ⧸ mB) :=
    Ideal.Quotient.lift qA ((Ideal.Quotient.mk mB).comp (algebraMap A B)) fun _ ha ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact ha
  have hφq_inj : Function.Injective φq := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro x hx; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, Ideal.Quotient.lift_mk, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]; exact hx
  let _ : Algebra (A ⧸ qA) (B ⧸ mB) := φq.toAlgebra
  have _ : Algebra.IsIntegral (A ⧸ qA) (B ⧸ mB) := ⟨fun y ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, hPm, hPb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    refine ⟨P.map (Ideal.Quotient.mk qA), hPm.map _, ?_⟩
    have h0 := congrArg (Ideal.Quotient.mk mB) hPb
    rw [map_zero, Polynomial.hom_eval₂] at h0; rw [Polynomial.eval₂_map, ← h0]; rfl⟩
  have hqA_max : qA.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient qA).mpr
    (isField_of_isIntegral_of_isField hφq_inj (Field.toIsField _))
  have hqA_eq : qA = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal hqA_max
  refine ⟨fun a ha ↦ by_contra fun hnu ↦ ?_⟩
  have ha_m : a ∈ qA := hqA_eq.symm ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnu
  exact ((IsLocalRing.mem_maximalIdeal _).mp ha_m) ha

private lemma chart1_reductionCenter_of_bridge {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov))
    (hU₁_aff : IsAffineOpen (M.obj.nonvanishingLocus s₁))
    (hU₁X_aff : IsAffineOpen (((InvertibleSheaf.pullback j).obj M).obj.nonvanishingLocus
      (j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₁)))
    (z η : 𝒳) (pC : Ideal Γ(𝒳, M.obj.nonvanishingLocus s₁)) (hpC_prime : pC.IsPrime)
    (hR_comap_C : let R := NormedField.valuationSubring K
      let _ : Algebra R Γ(𝒳, M.obj.nonvanishingLocus s₁) :=
        ((Scheme.ΓSpecIso (.of R)).inv ≫
          (𝒳 ↘ Spec (.of R)).appLE ⊤ (M.obj.nonvanishingLocus s₁) le_top).hom.toAlgebra
      pC.comap (algebraMap R Γ(𝒳, M.obj.nonvanishingLocus s₁)) = IsLocalRing.maximalIdeal R)
    (hfromSpec_over : let R := NormedField.valuationSubring K
      let _ : Algebra R Γ(𝒳, M.obj.nonvanishingLocus s₁) :=
        ((Scheme.ΓSpecIso (.of R)).inv ≫
          (𝒳 ↘ Spec (.of R)).appLE ⊤ (M.obj.nonvanishingLocus s₁) le_top).hom.toAlgebra
      ∀ q' : PrimeSpectrum Γ(𝒳, M.obj.nonvanishingLocus s₁),
        (𝒳 ↘ Spec (.of R)) (hU₁_aff.fromSpec q') =
          ⟨q'.asIdeal.comap (algebraMap R _), q'.isPrime.comap (algebraMap R _)⟩)
    (hz_fromSpec : z = hU₁_aff.fromSpec ⟨pC, hpC_prime⟩) (hη_cl : z ∈ closure ({η} : Set 𝒳))
    (𝔪 : MaximalSpectrum (Γ(X, ((InvertibleSheaf.pullback j).obj M).obj.nonvanishingLocus
        (j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₁)) ⧸
      Ideal.span (Set.singleton (InvertibleSheaf.sectionRatio ((InvertibleSheaf.pullback j).obj M)
        (j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₁)
        (j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₀) le_rfl))))
    (q : X.BerkovichAnalytification K)
    (hq_pt : q.point = hU₁X_aff.fromSpec
      ⟨𝔪.asIdeal.comap (Ideal.Quotient.mk _),
        (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective).isPrime⟩)
    (hp_le_C : (𝔪.asIdeal.comap (Ideal.Quotient.mk _)).comap
      (j.appLE (M.obj.nonvanishingLocus s₁) _ (j_appLE_sectionRatio j M s₀ s₁).1.le).hom ≤ pC) :
    reductionCenter h𝒳 q = z ∧ reductionCenter h𝒳 q ∈ closure ({η} : Set 𝒳) := by
  classical
  let R := NormedField.valuationSubring K; let U₁_𝒳 := M.obj.nonvanishingLocus s₁
  let D := Γ(𝒳, U₁_𝒳); let M_X := (InvertibleSheaf.pullback j).obj M
  let s₀_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₀
  let s₁_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₁
  let U₁_X := M_X.obj.nonvanishingLocus s₁_X
  let t₁_X := InvertibleSheaf.sectionRatio M_X s₁_X s₀_X le_rfl
  let hU_eq : U₁_X = j ⁻¹ᵁ U₁_𝒳 := (j_appLE_sectionRatio j M s₀ s₁).1
  let _ : Algebra R D :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (𝒳 ↘ Spec (.of R)).appLE ⊤ U₁_𝒳 le_top).hom.toAlgebra
  let t₁_𝒳 : D := InvertibleSheaf.sectionRatio M s₁ s₀ le_rfl
  let 𝔪₀ : Ideal Γ(X, U₁_X) := 𝔪.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {t₁_X}))
  have h𝔪₀ : 𝔪₀.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hq_mem : q.point ∈ U₁_X := by
    rw [hq_pt]; exact (hU₁X_aff.isoSpec.inv ⟨𝔪₀, h𝔪₀.isPrime⟩).2
  have hred_mem : reductionCenter h𝒳 q ∈ U₁_𝒳 := by
    by_contra hnot
    have hmem_top : reductionCenter h𝒳 q ∈ (⊤ : 𝒳.Opens) := trivial
    rw [← hcov] at hmem_top
    rcases Opens.mem_sup.mp hmem_top with hU₀ | hU₁
    · have hq_U₀ : q.point ∈ j ⁻¹ᵁ M.obj.nonvanishingLocus s₀ :=
        mem_of_reductionCenter_mem h𝒳 hU₀
      have hU₀_eq : M_X.obj.nonvanishingLocus s₀_X = j ⁻¹ᵁ M.obj.nonvanishingLocus s₀ :=
        (InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j M ⊤ ⊤ le_top s₀).trans
          (top_inf_eq _)
      have hq_in : q.point ∈ M_X.obj.nonvanishingLocus s₀_X ⊓ U₁_X := ⟨hU₀_eq ▸ hq_U₀, hq_mem⟩
      have hnv_X : X.basicOpen t₁_X = M_X.obj.nonvanishingLocus s₀_X ⊓ U₁_X := by
        dsimp only [t₁_X, U₁_X]
        exact (InvertibleSheaf.basicOpen_sectionRatio M_X s₁_X s₀_X le_rfl).trans (inf_comm _ _)
      have hq_bo : q.point ∈ X.basicOpen t₁_X := hnv_X ▸ hq_in
      have hspec_bo : (⟨𝔪₀, h𝔪₀.isPrime⟩ : PrimeSpectrum Γ(X, U₁_X)) ∈
          PrimeSpectrum.basicOpen t₁_X := by
        rw [← hU₁X_aff.fromSpec_preimage_basicOpen t₁_X]
        change hU₁X_aff.fromSpec ⟨𝔪₀, h𝔪₀.isPrime⟩ ∈ X.basicOpen t₁_X
        rw [show hU₁X_aff.fromSpec ⟨𝔪₀, h𝔪₀.isPrime⟩ = q.point from hq_pt.symm]; exact hq_bo
      exact hspec_bo (Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton t₁_X)) ▸ 𝔪.asIdeal.zero_mem))
    · exact hnot hU₁
  let P_red : PrimeSpectrum D := hU₁_aff.primeIdealOf ⟨reductionCenter h𝒳 q, hred_mem⟩
  have hP_red_fromSpec : hU₁_aff.fromSpec P_red = reductionCenter h𝒳 q :=
    hU₁_aff.fromSpec_primeIdealOf ⟨reductionCenter h𝒳 q, hred_mem⟩
  have hP_red_R : P_red.asIdeal.comap (algebraMap R D) = IsLocalRing.maximalIdeal R := by
    have hsp := hfromSpec_over P_red
    rw [hP_red_fromSpec] at hsp
    have hcl_red :
        (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 q) = IsLocalRing.closedPoint R := by
      rw [reductionCenter_def]
      change ((reductionLift h𝒳 q) ≫ (𝒳 ↘ Spec (.of R))) (IsLocalRing.closedPoint _) = _
      rw [reductionLift_fac_right h𝒳 q]
      exact IsLocalRing.comap_closedPoint q.baseToValuationSubring
    rw [hcl_red] at hsp
    exact (PrimeSpectrum.ext_iff.mp hsp).symm
  let p_𝔪 : Ideal D := 𝔪₀.comap (j.appLE U₁_𝒳 U₁_X hU_eq.le).hom
  have hp_𝔪_prime : p_𝔪.IsPrime := have _ := h𝔪₀.isPrime; Ideal.IsPrime.comap _
  have hp_𝔪_le_red : p_𝔪 ≤ P_red.asIdeal := by
    intro d hd; by_contra hd_not
    have hmem_bo : P_red ∈ PrimeSpectrum.basicOpen d := hd_not
    rw [← hU₁_aff.fromSpec_preimage_basicOpen d] at hmem_bo
    change hU₁_aff.fromSpec P_red ∈ 𝒳.basicOpen d at hmem_bo
    rw [hP_red_fromSpec] at hmem_bo
    have hev1 : X.evalNorm K (j ⁻¹ᵁ U₁_𝒳) (j.app U₁_𝒳 d) q = 1 :=
      evalNorm_pullback_eq_one_of_mem_basicOpen_reductionCenter h𝒳 q d hmem_bo
    have hle_eq : X.evalNorm K (j ⁻¹ᵁ U₁_𝒳) (j.app U₁_𝒳 d) q =
        X.evalNorm K U₁_X ((j.appLE U₁_𝒳 U₁_X hU_eq.le).hom d) q := by
      have happ : (j.appLE U₁_𝒳 U₁_X hU_eq.le).hom d =
          X.presheaf.map (homOfLE hU_eq.le).op (j.app U₁_𝒳 d) := by rw [Scheme.Hom.appLE]; rfl
      rw [happ]; exact (X.evalNorm_res hU_eq.le (j.app U₁_𝒳 d) hq_mem).symm
    have hev0 : X.evalNorm K U₁_X ((j.appLE U₁_𝒳 U₁_X hU_eq.le).hom d) q = 0 := by
      rw [X.evalNorm_of_mem _ hq_mem]
      have hspec_not : (⟨𝔪₀, h𝔪₀.isPrime⟩ : PrimeSpectrum Γ(X, U₁_X)) ∉
          PrimeSpectrum.basicOpen ((j.appLE U₁_𝒳 U₁_X hU_eq.le).hom d) := fun h ↦ h hd
      rw [← hU₁X_aff.fromSpec_preimage_basicOpen] at hspec_not
      change hU₁X_aff.fromSpec ⟨𝔪₀, h𝔪₀.isPrime⟩ ∉ X.basicOpen _ at hspec_not
      rw [show hU₁X_aff.fromSpec ⟨𝔪₀, h𝔪₀.isPrime⟩ = q.point from hq_pt.symm] at hspec_not
      have heval0 : X.evaluation U₁_X q.point hq_mem ((j.appLE U₁_𝒳 U₁_X hU_eq.le).hom d) = 0 := by
        by_contra hne
        exact hspec_not ((X.evaluation_ne_zero_iff_mem_basicOpen q.point hq_mem _).mp hne)
      rw [heval0]; exact q.seminorm.map_zero
    rw [hle_eq, hev0] at hev1; exact zero_ne_one hev1
  have ht₁_p_𝔪 : t₁_𝒳 ∈ p_𝔪 := by
    have ht := (j_appLE_sectionRatio j M s₀ s₁).2
    change (j.appLE U₁_𝒳 U₁_X hU_eq.le).hom t₁_𝒳 = t₁_X at ht
    change Ideal.Quotient.mk (Ideal.span {t₁_X}) ((j.appLE U₁_𝒳 U₁_X hU_eq.le).hom t₁_𝒳) ∈
      𝔪.asIdeal
    rw [ht, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t₁_X))]
    exact 𝔪.asIdeal.zero_mem
  let D_m := D ⧸ p_𝔪
  have _ : IsDomain D_m := (Ideal.Quotient.isDomain_iff_prime p_𝔪).mpr hp_𝔪_prime
  have _ : Module.Finite R D_m := by
    let _ : Algebra (Polynomial R) D := (modelChart1PolyHom (R := R) M s₀ s₁ hcov).toAlgebra
    have _ : Module.Finite (Polynomial R) D := modelChart1PolyHom_finite M s₀ s₁ hcov hfin
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := Polynomial R) (M := D)
    refine ⟨⟨S.image (Ideal.Quotient.mk p_𝔪), Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩⟩
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hd : d ∈ Submodule.span (Polynomial R) (S : Set D) := by rw [hS]; trivial
    induction hd using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (Finset.mem_image_of_mem _ hy)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul P y _ hy =>
      have hP_split : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
        have h := Polynomial.divX_mul_X_add P; linear_combination h.symm
      have hmod : Ideal.Quotient.mk p_𝔪 (P • y) = (P.coeff 0) • Ideal.Quotient.mk p_𝔪 y := by
        change Ideal.Quotient.mk p_𝔪 (modelChart1PolyHom (R := R) M s₀ s₁ hcov P * y) =
          Ideal.Quotient.mk p_𝔪 (algebraMap R D (P.coeff 0)) * Ideal.Quotient.mk p_𝔪 y
        rw [← map_mul, Ideal.Quotient.eq]
        have hsplit : modelChart1PolyHom (R := R) M s₀ s₁ hcov P = algebraMap R D (P.coeff 0) +
            t₁_𝒳 * modelChart1PolyHom (R := R) M s₀ s₁ hcov P.divX := by
          conv_lhs => rw [hP_split]
          rw [map_add, map_mul, modelChart1PolyHom_C, modelChart1PolyHom_X]; rfl
        rw [hsplit, show ((algebraMap R D (P.coeff 0) +
              t₁_𝒳 * modelChart1PolyHom M s₀ s₁ hcov P.divX) * y) -
              algebraMap R D (P.coeff 0) * y =
            t₁_𝒳 * (modelChart1PolyHom M s₀ s₁ hcov P.divX * y) by ring]
        exact Ideal.mul_mem_right _ _ ht₁_p_𝔪
      rw [hmod]; exact Submodule.smul_mem _ _ hy
  have _ : Algebra.IsIntegral R D_m := Algebra.IsIntegral.of_finite R D_m
  have _ : HenselianLocalRing R :=
    PaperLib.NormedField.henselianLocalRing_of_mem_iff_norm_le_one (NormedField.valuationSubring K)
      fun _ ↦ NormedField.mem_valuationSubring_iff
  have _ : IsLocalRing D_m := TauCeti.HenselianLocalRing.isLocalRing_of_isIntegral_of_isDomain R D_m
  have hisMax_of_comap : ∀ Q : Ideal D, Q.IsPrime → p_𝔪 ≤ Q →
      Q.comap (algebraMap R D) = IsLocalRing.maximalIdeal R → Q.IsMaximal := by
    intro Q hQp hpQ hQR; rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have _ : IsDomain (D ⧸ Q) := (Ideal.Quotient.isDomain_iff_prime Q).mpr hQp
    let κ := IsLocalRing.ResidueField R
    let φQ : κ →+* (D ⧸ Q) := Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
      ((Ideal.Quotient.mk Q).comp (algebraMap R D)) fun r hr ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hQR]; exact hr
    let _ : Algebra κ (D ⧸ Q) := φQ.toAlgebra
    have _ : Module.Finite κ (D ⧸ Q) := by
      let πQ : D_m →+* (D ⧸ Q) := Ideal.Quotient.factor hpQ
      obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := D_m)
      refine ⟨⟨S.image πQ, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩⟩
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hmem : ∀ z : D_m, z ∈ Submodule.span R (S : Set D_m) →
          πQ z ∈ Submodule.span κ (S.image πQ : Set (D ⧸ Q)) := fun z hz ↦ by
        induction hz using Submodule.span_induction with
        | mem y hy => exact Submodule.subset_span (Finset.mem_image_of_mem _ hy)
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul r y _ hy =>
          have hsm : πQ (r • y) = (IsLocalRing.residue R r) • πQ y := by
            change πQ (Ideal.Quotient.mk p_𝔪 (algebraMap R D r) * y) =
              φQ (IsLocalRing.residue R r) * πQ y
            rw [map_mul]; congr 1
          rw [hsm]; exact Submodule.smul_mem _ _ hy
      exact hmem (Ideal.Quotient.mk p_𝔪 d) (hS ▸ trivial)
    have _ : Algebra.IsIntegral κ (D ⧸ Q) := Algebra.IsIntegral.of_finite κ (D ⧸ Q)
    exact isField_of_isIntegral_of_isField' (Field.toIsField κ)
  have hP_red_max := hisMax_of_comap P_red.asIdeal P_red.isPrime hp_𝔪_le_red hP_red_R
  have hpC_max := hisMax_of_comap pC hpC_prime hp_le_C hR_comap_C
  have hmax_eq_unique : P_red.asIdeal = pC := by
    let mk_m := Ideal.Quotient.mk p_𝔪
    have hmap_le : ∀ Q : Ideal D, Q.IsMaximal → p_𝔪 ≤ Q →
        Q = (IsLocalRing.maximalIdeal D_m).comap mk_m := fun Q hQm hpQ ↦ by
      have hne_top : Q.map mk_m ≠ ⊤ := ideal_map_quotientMk_ne_top_of_le hQm.isPrime hpQ
      have hcom_ne : (IsLocalRing.maximalIdeal D_m).comap mk_m ≠ ⊤ := fun htop ↦ by
        rw [Ideal.eq_top_iff_one, Ideal.mem_comap, map_one] at htop
        exact (IsLocalRing.maximalIdeal.isMaximal D_m).ne_top ((Ideal.eq_top_iff_one _).mpr htop)
      exact hQm.eq_of_le hcom_ne fun x hx ↦
        Ideal.mem_comap.mpr ((IsLocalRing.le_maximalIdeal hne_top) (Ideal.mem_map_of_mem mk_m hx))
    exact (hmap_le P_red.asIdeal hP_red_max hp_𝔪_le_red).trans
      (hmap_le pC hpC_max hp_le_C).symm
  have hred_eq_z : reductionCenter h𝒳 q = z := by
    rw [← hP_red_fromSpec, hz_fromSpec]; congr 1; exact PrimeSpectrum.ext hmax_eq_unique
  exact ⟨hred_eq_z, hred_eq_z ▸ hη_cl⟩

private lemma exists_henselianComponent_prime {K C D : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [CommRing C] [CommRing D]
    [Algebra (Polynomial (NormedField.valuationSubring K)) C]
    [Algebra (NormedField.valuationSubring K) D] [Algebra C D]
    [Algebra C (HenselianPolyOrigin (NormedField.valuationSubring K))]
    [Module.Finite (HenselianPolyOrigin (NormedField.valuationSubring K))
      (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[C] D)]
    [DiscreteTopology (ConnectedComponents
      (PrimeSpectrum (HenselianPolyOrigin (NormedField.valuationSubring K) ⊗[C] D)))]
    (hC_AH : ∀ P : Polynomial (NormedField.valuationSubring K),
      algebraMap C (HenselianPolyOrigin (NormedField.valuationSubring K)) (algebraMap _ C P) =
        polyToHenselianPolyOrigin K P)
    (t₁ : D) (ht₁ : t₁ = algebraMap C D
      (algebraMap (Polynomial (NormedField.valuationSubring K)) C Polynomial.X))
    (hR_D : ∀ r : NormedField.valuationSubring K,
      algebraMap _ D r = algebraMap C D (algebraMap _ C (Polynomial.C r))) :
    let A_H := HenselianPolyOrigin (NormedField.valuationSubring K)
    let dToDH : D →+* (A_H ⊗[C] D) :=
      RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := C) (A := A_H) (B := D))
    ∃ pOfC : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)) → Ideal D,
      (∀ c, (pOfC c).IsPrime) ∧ (∀ c, t₁ ∈ pOfC c) ∧
      (∀ c, (pOfC c).comap (algebraMap (NormedField.valuationSubring K) D) =
        IsLocalRing.maximalIdeal (NormedField.valuationSubring K)) ∧
      (∀ c (P : Ideal (A_H ⊗[C] D)), P.IsPrime →
        PrimeSpectrum.connectedComponentsIdeal c ≤ P → P.comap dToDH ≤ pOfC c) := by
  intro A_H dToDH
  let R := NormedField.valuationSubring K
  have _ : HenselianLocalRing R :=
    PaperLib.NormedField.henselianLocalRing_of_mem_iff_norm_le_one (NormedField.valuationSubring K)
      fun _ ↦ NormedField.mem_valuationSubring_iff
  let Dc (c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) :=
    (A_H ⊗[C] D) ⧸ PrimeSpectrum.connectedComponentsIdeal c
  have hDc_hens : ∀ c, HenselianLocalRing (Dc c) := fun c ↦
    TauCeti.HenselianLocalRing.henselianLocalRing_quotient_connectedComponentsIdeal_of_finite
      A_H (A_H ⊗[C] D) c
  let dToDc (c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) : D →+* Dc c :=
    (Ideal.Quotient.mk (PrimeSpectrum.connectedComponentsIdeal c)).comp dToDH
  let pOfC (c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) : Ideal D :=
    let _ := hDc_hens c; (IsLocalRing.maximalIdeal (Dc c)).comap (dToDc c)
  have hDc_loc : ∀ c, let _ := hDc_hens c; IsLocalHom (algebraMap A_H (Dc c)) := fun c ↦ by
    let _ := hDc_hens c
    have _ : Module.Finite A_H (Dc c) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ A_H (PrimeSpectrum.connectedComponentsIdeal c)).toLinearMap
      Ideal.Quotient.mk_surjective
    have _ : Algebra.IsIntegral A_H (Dc c) := Algebra.IsIntegral.of_finite A_H (Dc c)
    exact localHom_of_isIntegral
  have ht₁_mem : ∀ c, t₁ ∈ pOfC c := fun c ↦ by
    let _ := hDc_hens c; have _ := hDc_loc c
    have ht1_eq : dToDH t₁ = algebraMap A_H (A_H ⊗[C] D)
        (polyToHenselianPolyOrigin K Polynomial.X) := by
      change (1 : A_H) ⊗ₜ[C] t₁ = (polyToHenselianPolyOrigin K Polynomial.X) ⊗ₜ[C] (1 : D)
      rw [ht₁, ← mul_one (algebraMap C D _), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one, hC_AH]
    have hX0 : algebraMap (Polynomial R) (LocalPolyOrigin R) Polynomial.X ∈
        IsLocalRing.maximalIdeal (LocalPolyOrigin R) := by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (originMaximalIdeal R),
        mem_originMaximalIdeal_iff]
      simp
    have hX_max : polyToHenselianPolyOrigin K Polynomial.X ∈ IsLocalRing.maximalIdeal A_H := by
      rw [polyToHenselianPolyOrigin_def, RingHom.comp_apply]
      exact (IsLocalRing.maximalIdeal_comap _).ge hX0
    change dToDc c t₁ ∈ IsLocalRing.maximalIdeal (Dc c)
    rw [show dToDc c t₁ = algebraMap A_H (Dc c) (polyToHenselianPolyOrigin K Polynomial.X) by
      change Ideal.Quotient.mk _ (dToDH t₁) = _; rw [ht1_eq]; rfl]
    exact (IsLocalRing.maximalIdeal_comap (algebraMap A_H (Dc c))).ge hX_max
  have hR_comap_C : ∀ c, (pOfC c).comap (algebraMap R D) = IsLocalRing.maximalIdeal R := fun c ↦ by
    let _ := hDc_hens c; have hloc2 := hDc_loc c
    have hcomp : (dToDc c).comp (algebraMap R D) =
        (algebraMap A_H (Dc c)).comp ((polyToHenselianPolyOrigin K).comp Polynomial.C) := by
      ext r
      change Ideal.Quotient.mk _ ((1 : A_H) ⊗ₜ[C] algebraMap R D r) =
        Ideal.Quotient.mk _ ((polyToHenselianPolyOrigin K (Polynomial.C r)) ⊗ₜ[C] (1 : D))
      rw [hR_D r, ← mul_one (algebraMap C D _), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one, hC_AH]
    have hloc1 : IsLocalHom ((polyToHenselianPolyOrigin K).comp Polynomial.C) := ⟨fun r hr ↦ by
      by_contra hr_nu
      have hr_m : algebraMap (Polynomial R) (LocalPolyOrigin R) (Polynomial.C r) ∈
          IsLocalRing.maximalIdeal (LocalPolyOrigin R) := by
        rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (originMaximalIdeal R),
          mem_originMaximalIdeal_iff, Polynomial.coeff_C_zero]
        exact (IsLocalRing.mem_maximalIdeal _).mpr hr_nu
      have hr_AH : (polyToHenselianPolyOrigin K).comp Polynomial.C r ∈
          IsLocalRing.maximalIdeal A_H := by
        rw [RingHom.comp_apply, polyToHenselianPolyOrigin_def, RingHom.comp_apply]
        exact (IsLocalRing.maximalIdeal_comap _).ge hr_m
      exact (IsLocalRing.mem_maximalIdeal _).mp hr_AH hr⟩
    have _ : IsLocalHom ((dToDc c).comp (algebraMap R D)) := by rw [hcomp]; infer_instance
    exact IsLocalRing.maximalIdeal_comap ((dToDc c).comp (algebraMap R D))
  refine ⟨pOfC, fun c ↦ by let _ := hDc_hens c; exact Ideal.IsPrime.comap (dToDc c),
    ht₁_mem, hR_comap_C, fun c P hP hcP d hd ↦ ?_⟩
  let _ := hDc_hens c
  exact IsLocalRing.le_maximalIdeal (ideal_map_quotientMk_ne_top_of_le hP hcP)
    (Ideal.mem_map_of_mem _ hd)

/-- For every maximal ideal `𝔪` of `Q₁ := Γ(X, U₁_X) ⧸ (t₁_X)`, its closed
point `x_𝔪` in `U₁_X` has `reductionCenter h𝒳 q` equal to the image in `U₁_𝒳` of the
closed point of `Dc (cOf 𝔪)`, which lies on a unique maximal special-fiber point
`ηOf (cOf 𝔪)` whenever `s₀` avoids pairwise component intersections. -/
theorem chart1_connectedComponent_reductionCenter {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (_hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov))
    (hs₀_avoid : ∀ ξ₁ ξ₂ : 𝒳,
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ₁ =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ₁ →
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ₂ =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ₂ →
      ξ₁ ≠ ξ₂ →
      closure ({ξ₁} : Set 𝒳) ∩ closure ({ξ₂} : Set 𝒳) ⊆
        (M.obj.nonvanishingLocus s₀ : Set 𝒳)) :
    let R := NormedField.valuationSubring K
    let C := Localization.Away (1 : Polynomial R)
    let A_H := HenselianPolyOrigin R
    let U₁_𝒳 := M.obj.nonvanishingLocus s₁
    let D := Γ(𝒳, U₁_𝒳)
    let M_X := (InvertibleSheaf.pullback j).obj M
    let s₀_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₀
    let s₁_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₁
    let U₁_X := M_X.obj.nonvanishingLocus s₁_X
    let t₁_X := InvertibleSheaf.sectionRatio M_X s₁_X s₀_X le_rfl
    let Q₁ := Γ(X, U₁_X) ⧸ Ideal.span {t₁_X}
    let hU_eq : U₁_X = j ⁻¹ᵁ U₁_𝒳 := (j_appLE_sectionRatio j M s₀ s₁).1
    let Ms : Set 𝒳 := {ξ : 𝒳 | (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R ∧
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ}
    let _ : Algebra C D :=
      ((modelChart1PolyHom (R := R) M s₀ s₁ hcov).comp (awayOnePolyEquiv R).toRingHom).toAlgebra
    let _ : Algebra C K := (awayToField (K := K) (f := 1) (by simp)).toAlgebra
    let _ : Algebra C A_H := (awayToHenselianPolyOrigin (K := K) (f := 1) (by simp)).toAlgebra
    let _ : Algebra K Γ(X, U₁_X) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫
        (X ↘ Spec (.of K)).appLE ⊤ U₁_X le_top).hom.toAlgebra
    let _ : Module.Finite C D := modelChart1_module_finite_C_D M s₀ s₁ hcov hfin
    let _ : Module.Finite A_H (A_H ⊗[C] D) := Module.Finite.base_change C A_H D
    let _ : Finite (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) :=
      TauCeti.HenselianLocalRing.finite_connectedComponents_primeSpectrum_of_finite
        A_H (A_H ⊗[C] D)
    let _ : DiscreteTopology (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) :=
      TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
        A_H (A_H ⊗[C] D)
    ∃ (hU₁_aff : IsAffineOpen U₁_𝒳) (hU₁X_aff : IsAffineOpen U₁_X)
      (eQ₁ : (K ⊗[C] D) ≃ₐ[K] Q₁)
      (cOf : MaximalSpectrum Q₁ → ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))
      (ηOf : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)) → Ms)
      (zOf : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)) → 𝒳),
      (∀ d : D, eQ₁ (1 ⊗ₜ[C] d) = Ideal.Quotient.mk (Ideal.span {t₁_X})
        ((j.appLE U₁_𝒳 U₁_X hU_eq.le).hom d)) ∧
      (∀ 𝔪 : MaximalSpectrum Q₁,
        let dhToQ₁ : (A_H ⊗[C] D) →+* Q₁ :=
          (RingHomClass.toRingHom eQ₁.toAlgHom).comp
            (Algebra.TensorProduct.map (henselianPolyOriginToFieldAlg K)
              (AlgHom.id C D)).toRingHom
        PrimeSpectrum.connectedComponentsIdeal (cOf 𝔪) ≤ 𝔪.asIdeal.comap dhToQ₁) ∧
      (∀ c (P : Ideal (A_H ⊗[C] D)) (hP : P.IsPrime),
        PrimeSpectrum.connectedComponentsIdeal c ≤ P →
        (𝒳 ↘ Spec (.of R)) (hU₁_aff.fromSpec ⟨P.comap
          (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := C) (A := A_H)
            (B := D))), hP.comap _⟩) = IsLocalRing.closedPoint R →
        hU₁_aff.fromSpec ⟨P.comap
          (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := C) (A := A_H)
            (B := D))), hP.comap _⟩ ∈ closure ({(ηOf c).1} : Set 𝒳)) ∧
      (∀ c, zOf c ∈ U₁_𝒳 ∧ zOf c ∈ closure ({(ηOf c).1} : Set 𝒳) ∧
        ∀ η' : Ms, zOf c ∈ closure ({η'.1} : Set 𝒳) → η' = ηOf c) ∧
      (∀ (𝔪 : MaximalSpectrum Q₁) (q : X.BerkovichAnalytification K),
        q.point = (hU₁X_aff.fromSpec
          ⟨𝔪.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {t₁_X})),
            (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective).isPrime⟩) →
        reductionCenter h𝒳 q = zOf (cOf 𝔪) ∧
        reductionCenter h𝒳 q ∈ closure ({(ηOf (cOf 𝔪)).1} : Set 𝒳)) := by
  classical
  intro R C A_H U₁_𝒳 D M_X s₀_X s₁_X U₁_X t₁_X Q₁ hU_eq Ms _ _ _ _ _ _ _ _
  have hU₁_aff : IsAffineOpen U₁_𝒳 := (modelChart1_isAffineOpen_and_finite M s₀ s₁ hcov hfin).1
  obtain ⟨hU₁X_aff, eQ₁, heQ₁⟩ := modelChart1_quot_tensor_field_iso h𝒳 M s₀ s₁ hcov hfin
  let _ : Algebra R D :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (𝒳 ↘ Spec (.of R)).appLE ⊤ U₁_𝒳 le_top).hom.toAlgebra
  have hC_D : ∀ P : Polynomial R, algebraMap C D (algebraMap (Polynomial R) C P) =
      modelChart1PolyHom (R := R) M s₀ s₁ hcov P := fun P ↦ by
    change modelChart1PolyHom (R := R) M s₀ s₁ hcov (awayOnePolyEquiv R
      (algebraMap (Polynomial R) (Localization.Away (1 : Polynomial R)) P)) = _
    rw [awayOnePolyEquiv_algebraMap]
  have hC_AH : ∀ P : Polynomial R, algebraMap C A_H (algebraMap (Polynomial R) C P) =
      polyToHenselianPolyOrigin K P := fun P ↦ by
    change awayToHenselianPolyOrigin (K := K) (f := 1) (by simp)
      (algebraMap (Polynomial R) (Localization.Away (1 : Polynomial R)) P) = _
    rw [awayToHenselianPolyOrigin_algebraMap]
  let dhToQ₁ : (A_H ⊗[C] D) →+* Q₁ :=
    (RingHomClass.toRingHom eQ₁.toAlgHom).comp
      (Algebra.TensorProduct.map (henselianPolyOriginToFieldAlg K) (AlgHom.id C D)).toRingHom
  have hdhToQ₁_tmul : ∀ d : D, dhToQ₁ (1 ⊗ₜ[C] d) =
      Ideal.Quotient.mk (Ideal.span {t₁_X}) ((j.appLE U₁_𝒳 U₁_X hU_eq.le).hom d) := fun d ↦ by
    change eQ₁ ((Algebra.TensorProduct.map (henselianPolyOriginToFieldAlg K) (AlgHom.id C D))
      (1 ⊗ₜ[C] d)) = _
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]; exact heQ₁ d
  let cOf (𝔪 : MaximalSpectrum Q₁) : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)) :=
    ConnectedComponents.mk ⟨𝔪.asIdeal.comap dhToQ₁, have _ := 𝔪.isMaximal.isPrime; inferInstance⟩
  let dToDH : D →+* (A_H ⊗[C] D) :=
    RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := C) (A := A_H) (B := D))
  let t₁_𝒳 : D := InvertibleSheaf.sectionRatio M s₁ s₀ le_rfl
  obtain ⟨pOfC, hpOfC_prime, ht₁_mem, hR_comap_C, hle_pOfC⟩ :=
    exists_henselianComponent_prime (C := C) hC_AH t₁_𝒳
      (by rw [hC_D, modelChart1PolyHom_X]) (fun r ↦ by rw [hC_D, modelChart1PolyHom_C]; rfl)
  have hfromSpec_over : ∀ q : PrimeSpectrum D, (𝒳 ↘ Spec (.of R)) (hU₁_aff.fromSpec q) =
      ⟨q.asIdeal.comap (algebraMap R D), q.isPrime.comap (algebraMap R D)⟩ := fun q ↦
    congrArg (fun f : Spec (.of D) ⟶ Spec (.of R) ↦ f q) (fromSpec_over_base U₁_𝒳 hU₁_aff)
  let zOf (c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) : 𝒳 :=
    hU₁_aff.fromSpec ⟨pOfC c, hpOfC_prime c⟩
  have hzOf_mem : ∀ c, zOf c ∈ U₁_𝒳 := fun c ↦ (hU₁_aff.isoSpec.inv ⟨pOfC c, hpOfC_prime c⟩).2
  have hzOf_not_U₀ : ∀ c, zOf c ∉ M.obj.nonvanishingLocus s₀ := fun c hz₀ ↦ by
    have hnv : 𝒳.basicOpen t₁_𝒳 = M.obj.nonvanishingLocus s₀ ⊓ U₁_𝒳 :=
      (InvertibleSheaf.basicOpen_sectionRatio M s₁ s₀ le_rfl).trans (inf_comm _ _)
    have hz_bo : zOf c ∈ 𝒳.basicOpen t₁_𝒳 := hnv ▸ ⟨hz₀, hzOf_mem c⟩
    have hspec_bo : (⟨pOfC c, hpOfC_prime c⟩ : PrimeSpectrum D) ∈ PrimeSpectrum.basicOpen t₁_𝒳 := by
      rw [← hU₁_aff.fromSpec_preimage_basicOpen t₁_𝒳]; exact hz_bo
    exact hspec_bo (ht₁_mem c)
  have hzOf_spec : ∀ c, (𝒳 ↘ Spec (.of R)) (zOf c) = IsLocalRing.closedPoint R := fun c ↦ by
    dsimp only [zOf]; rw [hfromSpec_over]; exact PrimeSpectrum.ext (hR_comap_C c)
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have hMs_exists : ∀ c, ∃ η : Ms, zOf c ∈ closure ({η.1} : Set 𝒳) := fun c ↦ by
    obtain ⟨ξ, hξs, hξm, hcl⟩ := exists_maximal_specialFiber_specializes K 𝒳 (hzOf_spec c)
    exact ⟨⟨ξ, hξs, hξm⟩, hcl⟩
  let ηOf (c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) : Ms := (hMs_exists c).choose
  have hηOf_cl : ∀ c, zOf c ∈ closure ({(ηOf c).1} : Set 𝒳) := fun c ↦ (hMs_exists c).choose_spec
  have hηOf_uniq : ∀ c (η' : Ms), zOf c ∈ closure ({η'.1} : Set 𝒳) → η' = ηOf c :=
    fun c η' hcl ↦ by_contra fun hne ↦ hzOf_not_U₀ c
      (hs₀_avoid η'.1 (ηOf c).1 η'.2.1 η'.2.2 (ηOf c).2.1 (ηOf c).2.2
        (fun h ↦ hne (Subtype.ext h)) ⟨hcl, hηOf_cl c⟩)
  have hcOf_mem : ∀ 𝔪 : MaximalSpectrum Q₁,
      PrimeSpectrum.connectedComponentsIdeal (cOf 𝔪) ≤ 𝔪.asIdeal.comap dhToQ₁ := fun 𝔪 ↦ by
    let qH : PrimeSpectrum (A_H ⊗[C] D) :=
      ⟨𝔪.asIdeal.comap dhToQ₁, have _ := 𝔪.isMaximal.isPrime; inferInstance⟩
    change qH ∈ PrimeSpectrum.zeroLocus (PrimeSpectrum.connectedComponentsIdeal (cOf 𝔪) : Set _)
    rw [PrimeSpectrum.zeroLocus_connectedComponentsIdeal]; rfl
  have hP_cl : ∀ c (P : Ideal (A_H ⊗[C] D)) (hP : P.IsPrime),
      PrimeSpectrum.connectedComponentsIdeal c ≤ P →
      (𝒳 ↘ Spec (.of R)) (hU₁_aff.fromSpec ⟨P.comap dToDH, hP.comap dToDH⟩) =
        IsLocalRing.closedPoint R →
      hU₁_aff.fromSpec ⟨P.comap dToDH, hP.comap dToDH⟩ ∈ closure ({(ηOf c).1} : Set 𝒳) :=
    fun c P hP hcP hxP_s ↦ by
      have hsp : (⟨P.comap dToDH, hP.comap dToDH⟩ : PrimeSpectrum D) ⤳ ⟨pOfC c, hpOfC_prime c⟩ :=
        (PrimeSpectrum.le_iff_specializes _ _).mp (hle_pOfC c P hP hcP)
      obtain ⟨ξ', hξ's, hξ'm, hcl'⟩ := exists_maximal_specialFiber_specializes K 𝒳 hxP_s
      have hz_cl' : zOf c ∈ closure ({ξ'} : Set 𝒳) :=
        isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hcl')
          (specializes_iff_mem_closure.mp (hsp.map hU₁_aff.fromSpec.continuous))
      rw [← congrArg Subtype.val (hηOf_uniq c ⟨ξ', hξ's, hξ'm⟩ hz_cl')]; exact hcl'
  refine ⟨hU₁_aff, hU₁X_aff, eQ₁, cOf, ηOf, zOf, heQ₁, hcOf_mem, hP_cl,
    fun c ↦ ⟨hzOf_mem c, hηOf_cl c, hηOf_uniq c⟩, fun 𝔪 q hq_pt ↦ ?_⟩
  refine chart1_reductionCenter_of_bridge h𝒳 M s₀ s₁ hcov hfin hU₁_aff hU₁X_aff
    (zOf (cOf 𝔪)) (ηOf (cOf 𝔪)).1 (pOfC (cOf 𝔪)) (hpOfC_prime (cOf 𝔪)) (hR_comap_C (cOf 𝔪))
    hfromSpec_over rfl (hηOf_cl (cOf 𝔪)) 𝔪 q hq_pt ?_
  let qH : PrimeSpectrum (A_H ⊗[C] D) :=
    ⟨𝔪.asIdeal.comap dhToQ₁, have _ := 𝔪.isMaximal.isPrime; inferInstance⟩
  refine le_trans (le_of_eq ?_) (hle_pOfC (cOf 𝔪) qH.asIdeal qH.isPrime (hcOf_mem 𝔪))
  ext d; simp only [qH, Ideal.mem_comap]
  change _ ↔ dhToQ₁ (1 ⊗ₜ[C] d) ∈ 𝔪.asIdeal; rw [hdhToQ₁_tmul d]; rfl

end HenselianComponentBridge
end AlgebraicGeometry.CurveHorizontalMultBridge
