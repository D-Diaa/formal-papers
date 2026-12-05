/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.Variety.AffineProper
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Localization.Away.Basic
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.RelativeProj.ClosedImmersion

/-!
# Artin Elementary Fibrations: Base Change, Realizations, and Sharpness

This module establishes the foundational scheme-theoretic API for Artin elementary fibrations
(M. Artin, SGA 4, Exposé XI, Définition 3.1):

1. **Arbitrary base change of projective morphisms** (`isProjective_pullback_snd`,
   `isProjective_pullback_fst`, `isStableUnderBaseChange_isProjective`): full base-change
   stability of `AlgebraicGeometry.IsProjective` via relative `Proj` pullback of graded
   quasicoherent algebras.
2. **Artin elementary fibrations and stability** (`ArtinElementaryFibration`, `baseChange`,
   `restrict`, `precompIso`, `postcompIso`, `coprod_desc_closed_finite_etale`): open immersion
   `j : U ↪ X̄` into a smooth projective relative-dimension-1 morphism `π̄ : X̄ ⟶ S` with
   geometrically irreducible curve fibers whose closed complement `D = X̄ \ U` is finite étale and
   fiberwise nonempty over `S`, with affine structure morphism `π = π̄ ∘ j : U ⟶ S`.
3. **Concrete realizations and drop-one sharpness**: closed realizations for `𝔸¹`, `𝔸^d`, `𝔾_m`,
   `𝔾_m^d`, and the smooth affine hyperbola `{X Y = 1}`, together with drop-one counterexamples
   demonstrating the necessity of `d ≥ 1`, blowing up the pencil base locus, and nonemptiness of
   the boundary divisor `D`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace DirectSum MvPolynomial Polynomial
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
  (pullbackGradedSections pullbackGradedSections_algebraMap pullbackGradedSectionsGradedHom
    pullbackGradedSectionsGradedHom_apply
    restrictGradedSectionsGradedHom_comp_pullbackGradedSectionsGradedHom
    pullbackGradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom
    isPushout_pullbackGradedSections adjoin_gradedSectionsGrading_zero_union_one_eq_top_pullback
    grade_subset_range_gradedSymmetricAlgebraLift)

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### 1. Arbitrary Base Change of Projective Morphisms -/

section ProjectiveBaseChange

/-- Pullback of a factorization `i ≫ p` along `g : S' ⟶ S` into the base change `P ×_S S'`. -/
@[expose] noncomputable def pullbackMapFst {X P S' S : Scheme.{u}}
    (i : X ⟶ P) (p : P ⟶ S) (g : S' ⟶ S) : pullback (i ≫ p) g ⟶ pullback p g :=
  pullback.map (i ≫ p) g p g i (𝟙 S') (𝟙 S) (Category.comp_id _) (by simp)

/-- The canonical square between `pullbackMapFst` and `i` is a pullback. -/
theorem isPullback_pullbackMapFst {X P S' S : Scheme.{u}}
    (i : X ⟶ P) (p : P ⟶ S) (g : S' ⟶ S) :
    IsPullback (pullback.fst (i ≫ p) g) (pullbackMapFst i p g) i (pullback.fst p g) :=
  (IsPullback.of_right (by simpa [pullbackMapFst] using (IsPullback.of_hasPullback (i ≫ p) g).flip)
    (by simp [pullbackMapFst]) (IsPullback.of_hasPullback p g).flip).flip

/-- `pullbackMapFst` commutes with the second projection to `S'`. -/
@[simp] theorem pullbackMapFst_snd {X P S' S : Scheme.{u}} (i : X ⟶ P) (p : P ⟶ S) (g : S' ⟶ S) :
    pullbackMapFst i p g ≫ pullback.snd p g = pullback.snd (i ≫ p) g := by
  simp [pullbackMapFst]

section RelativeProjBaseChange

variable {S' S : Scheme.{u}} (g : S' ⟶ S) (A : GradedQuasicoherentAlgebra S)

private abbrev AffinePair (g : S' ⟶ S) : Type u :=
  { p : S.AffineZariskiSite × S'.AffineZariskiSite // p.2.toOpens ≤ g ⁻¹ᵁ p.1.toOpens }

private lemma isBaseChange_pullbackGradedSections (p : AffinePair g) :
    let U := p.1.1.toOpens; let V := p.1.2.toOpens
    let _ : Algebra Γ(S, U) Γ(S', V) := (g.appLE U V p.2).hom.toAlgebra
    let _ : Algebra Γ(S, U) (⨁ n, Γ(((GradedQuasicoherentAlgebra.pullback g).obj A).obj.X n, V)) :=
      ((algebraMap Γ(S', V) _).comp (g.appLE U V p.2).hom).toAlgebra
    have : IsScalarTower Γ(S, U) Γ(S', V)
        (⨁ n, Γ(((GradedQuasicoherentAlgebra.pullback g).obj A).obj.X n, V)) :=
      .of_algebraMap_eq fun _ ↦ rfl
    IsBaseChange Γ(S', V)
      (AlgHom.mk (pullbackGradedSectionsGradedHom g A p.2).toRingHom
        (fun r ↦ (pullbackGradedSectionsGradedHom_apply g A p.2 _).trans
          (pullbackGradedSections_algebraMap g A p.2 r))).toLinearMap := by
  dsimp only; let U := p.1.1.toOpens; let V := p.1.2.toOpens
  let B := (GradedQuasicoherentAlgebra.pullback g).obj A
  let _ : Algebra Γ(S, U) Γ(S', V) := (g.appLE U V p.2).hom.toAlgebra
  let _ : Algebra Γ(S, U) (⨁ n, Γ(B.obj.X n, V)) :=
    ((algebraMap Γ(S', V) _).comp (g.appLE U V p.2).hom).toAlgebra
  let _ : Algebra (⨁ n, Γ(A.obj.X n, U)) (⨁ n, Γ(B.obj.X n, V)) :=
    (pullbackGradedSections g A p.2).toAlgebra
  have : IsScalarTower Γ(S, U) Γ(S', V) (⨁ n, Γ(B.obj.X n, V)) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(S, U) (⨁ n, Γ(A.obj.X n, U)) (⨁ n, Γ(B.obj.X n, V)) :=
    .of_algebraMap_eq fun r ↦ (pullbackGradedSections_algebraMap g A p.2 r).symm
  have hpo : Algebra.IsPushout Γ(S, U) Γ(S', V) (⨁ n, Γ(A.obj.X n, U)) (⨁ n, Γ(B.obj.X n, V)) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (isPushout_pullbackGradedSections g A p.2 p.1.1.2 p.1.2.2)
  convert hpo.out using 1
  exact LinearMap.ext fun x ↦ pullbackGradedSectionsGradedHom_apply g A p.2 x

private lemma irrelevant_le_map_pullbackGradedSections (p : AffinePair g) :
    HomogeneousIdeal.irrelevant
        (((GradedQuasicoherentAlgebra.pullback g).obj A).obj.gradedSectionsGrading p.1.2.toOpens) ≤
      (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading p.1.1.toOpens)).map
        (pullbackGradedSectionsGradedHom g A p.2) := by
  let U := p.1.1.toOpens; let V := p.1.2.toOpens
  let B := (GradedQuasicoherentAlgebra.pullback g).obj A
  let _ : Algebra Γ(S, U) Γ(S', V) := (g.appLE U V p.2).hom.toAlgebra
  let _ : Algebra Γ(S, U) (⨁ n, Γ(B.obj.X n, V)) :=
    ((algebraMap Γ(S', V) _).comp (g.appLE U V p.2).hom).toAlgebra
  have : IsScalarTower Γ(S, U) Γ(S', V) (⨁ n, Γ(B.obj.X n, V)) := .of_algebraMap_eq fun _ ↦ rfl
  exact HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (A.obj.gradedSectionsGrading U)
    (pullbackGradedSectionsGradedHom g A p.2)
    (fun r ↦ (pullbackGradedSectionsGradedHom_apply g A p.2 _).trans
      (pullbackGradedSections_algebraMap g A p.2 r))
    (isBaseChange_pullbackGradedSections g A p)

private noncomputable def chartPullProjHom (p : AffinePair g) :
    Proj (((GradedQuasicoherentAlgebra.pullback g).obj A).obj.gradedSectionsGrading p.1.2.toOpens) ⟶
      Proj (A.obj.gradedSectionsGrading p.1.1.toOpens) :=
  Proj.map (pullbackGradedSectionsGradedHom g A p.2)
    (irrelevant_le_map_pullbackGradedSections g A p)

private lemma isPullback_chartPullProjHom (p : AffinePair g) :
    IsPullback (chartPullProjHom g A p)
      (Proj.toSpecCoeff (((GradedQuasicoherentAlgebra.pullback g).obj A).obj.gradedSectionsGrading
        p.1.2.toOpens))
      (Proj.toSpecCoeff (A.obj.gradedSectionsGrading p.1.1.toOpens))
      (Spec.map (g.appLE p.1.1.toOpens p.1.2.toOpens p.2)) := by
  let U := p.1.1.toOpens; let V := p.1.2.toOpens
  let B := (GradedQuasicoherentAlgebra.pullback g).obj A
  let _ : Algebra Γ(S, U) Γ(S', V) := (g.appLE U V p.2).hom.toAlgebra
  let _ : Algebra Γ(S, U) (⨁ n, Γ(B.obj.X n, V)) :=
    ((algebraMap Γ(S', V) _).comp (g.appLE U V p.2).hom).toAlgebra
  have : IsScalarTower Γ(S, U) Γ(S', V) (⨁ n, Γ(B.obj.X n, V)) := .of_algebraMap_eq fun _ ↦ rfl
  exact Proj.isPullback_map_of_isBaseChange (A.obj.gradedSectionsGrading U)
    (pullbackGradedSectionsGradedHom g A p.2)
    (fun r ↦ (pullbackGradedSectionsGradedHom_apply g A p.2 _).trans
      (pullbackGradedSections_algebraMap g A p.2 r))
    (isBaseChange_pullbackGradedSections g A p)

private noncomputable def affinePairCoverS' : S'.OpenCover :=
  Scheme.Cover.mkOfCovers (AffinePair g) (fun p ↦ (p.1.2.toOpens : Scheme.{u}))
    (fun p ↦ p.1.2.toOpens.ι) fun y ↦ by
      obtain ⟨U, hU, hgyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (g y))
      obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ U) hgyU
      exact ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, ⟨y, hyV⟩, rfl⟩

private noncomputable def affinePairCoverProj :
    (((GradedQuasicoherentAlgebra.pullback g).obj A).obj).relativeProj.OpenCover :=
  let B := (GradedQuasicoherentAlgebra.pullback g).obj A
  Scheme.Cover.mkOfCovers (AffinePair g)
    (fun p ↦ Proj (B.obj.gradedSectionsGrading p.1.2.toOpens))
    (fun p ↦ B.obj.relativeProjCover.f p.1.2)
    (fun z ↦ by
      let y : S' := B.obj.relativeProjToBase z
      obtain ⟨U, hU, hgyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (g y))
      obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ U) hgyU
      have : IsOpenImmersion (B.obj.relativeProjCover.f ⟨V, hV⟩) :=
        B.obj.isOpenImmersion_relativeProjCover_f ⟨V, hV⟩
      obtain ⟨w, hw⟩ : z ∈ (B.obj.relativeProjCover.f ⟨V, hV⟩).opensRange := by
        rw [← B.obj.relativeProjToBase_preimage ⟨V, hV⟩]; exact hyV
      exact ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, w, hw⟩)
    (fun p ↦ B.obj.isOpenImmersion_relativeProjCover_f p.1.2)

private lemma chartPullProjHom_compat (p₁ p₂ : AffinePair g) :
    let 𝒱 := affinePairCoverProj g A
    pullback.fst (𝒱.f p₁) (𝒱.f p₂) ≫ chartPullProjHom g A p₁ ≫ A.obj.relativeProjCover.f p₁.1.1 =
      pullback.snd (𝒱.f p₁) (𝒱.f p₂) ≫ chartPullProjHom g A p₂ ≫
        A.obj.relativeProjCover.f p₂.1.1 := by
  dsimp only; let B := (GradedQuasicoherentAlgebra.pullback g).obj A
  let 𝒱 := affinePairCoverProj g A; let P := pullback (𝒱.f p₁) (𝒱.f p₂)
  let q₁ : P ⟶ Proj (B.obj.gradedSectionsGrading p₁.1.2.toOpens) := pullback.fst (𝒱.f p₁) (𝒱.f p₂)
  let q₂ : P ⟶ Proj (B.obj.gradedSectionsGrading p₂.1.2.toOpens) := pullback.snd (𝒱.f p₁) (𝒱.f p₂)
  let U₁ := p₁.1.1; let V₁ := p₁.1.2; let U₂ := p₂.1.1; let V₂ := p₂.1.2
  have hopen1 : IsOpenImmersion (𝒱.f p₁) := B.obj.isOpenImmersion_relativeProjCover_f V₁
  have hopen2 : IsOpenImmersion (𝒱.f p₂) := B.obj.isOpenImmersion_relativeProjCover_f V₂
  have hq1 : IsOpenImmersion q₁ := MorphismProperty.pullback_fst (𝒱.f p₁) (𝒱.f p₂) hopen2
  have hq1f1 : IsOpenImmersion (q₁ ≫ 𝒱.f p₁) := @IsOpenImmersion.comp _ _ _ _ _ hq1 hopen1
  let Idx' := { d : S.AffineZariskiSite × S'.AffineZariskiSite //
      Nonempty (d.1 ⟶ U₁) ∧ Nonempty (d.1 ⟶ U₂) ∧
      Nonempty (d.2 ⟶ V₁) ∧ Nonempty (d.2 ⟶ V₂) ∧ d.2.toOpens ≤ g ⁻¹ᵁ d.1.toOpens }
  let toP (d : Idx') : Proj (B.obj.gradedSectionsGrading d.1.2.toOpens) ⟶ P :=
    pullback.lift (B.obj.relativeProjGluingData.functor.map d.2.2.2.1.some)
      (B.obj.relativeProjGluingData.functor.map d.2.2.2.2.1.some)
      ((colimit.w B.obj.relativeProjGluingData.functor d.2.2.2.1.some).trans
        (colimit.w B.obj.relativeProjGluingData.functor d.2.2.2.2.1.some).symm)
  have hcomp (d : Idx') : toP d ≫ (q₁ ≫ 𝒱.f p₁) = B.obj.relativeProjCover.f d.1.2 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ 𝒱.f p₁) (pullback.lift_fst _ _ _)).trans
      (colimit.w B.obj.relativeProjGluingData.functor d.2.2.2.1.some))
  have htoP_open : ∀ d : Idx', IsOpenImmersion (toP d) := fun d ↦ by
    have : IsOpenImmersion (toP d ≫ (q₁ ≫ 𝒱.f p₁)) :=
      hcomp d ▸ B.obj.isOpenImmersion_relativeProjCover_f d.1.2
    exact IsOpenImmersion.of_comp (toP d) (q₁ ≫ 𝒱.f p₁)
  let 𝒲 : P.OpenCover := Scheme.Cover.mkOfCovers Idx'
    (fun d ↦ Proj (B.obj.gradedSectionsGrading d.1.2.toOpens)) toP (fun z ↦ by
      let zB : B.obj.relativeProj := (q₁ ≫ 𝒱.f p₁) z; let y : S' := B.obj.relativeProjToBase zB
      have hz1 : zB ∈ (B.obj.relativeProjCover.f V₁).opensRange := ⟨q₁ z, rfl⟩
      have hz2 : zB ∈ (B.obj.relativeProjCover.f V₂).opensRange :=
        ⟨q₂ z, congrArg (fun f : P ⟶ B.obj.relativeProj ↦ f z) pullback.condition.symm⟩
      rw [← B.obj.relativeProjToBase_preimage V₁] at hz1
      rw [← B.obj.relativeProjToBase_preimage V₂] at hz2
      obtain ⟨s₁, s₂, hs_eq, hgy_s₁⟩ :=
        exists_basicOpen_le_affine_inter U₁.2 U₂.2 (g y) ⟨p₁.2 hz1, p₂.2 hz2⟩
      let U' : S.AffineZariskiSite := ⟨S.basicOpen s₁, U₁.2.basicOpen s₁⟩
      obtain ⟨t₁, t₂, ht_eq, hy_t₁⟩ := exists_basicOpen_le_affine_inter V₁.2 V₂.2 y ⟨hz1, hz2⟩
      let V₀ : S'.AffineZariskiSite := ⟨S'.basicOpen t₁, V₁.2.basicOpen t₁⟩
      obtain ⟨t₀, ht₀_le, hy_t₀⟩ :=
        V₀.2.exists_basicOpen_le (V := g ⁻¹ᵁ U'.toOpens) ⟨y, hgy_s₁⟩ hy_t₁
      let V' : S'.AffineZariskiSite := ⟨S'.basicOpen t₀, V₀.2.basicOpen t₀⟩
      let d : Idx' := ⟨(U', V'), ⟨homOfLE ⟨s₁, rfl⟩⟩, ⟨homOfLE ⟨s₂, hs_eq.symm⟩⟩,
        ⟨homOfLE ⟨t₀, rfl⟩ ≫ homOfLE ⟨t₁, rfl⟩⟩,
        ⟨homOfLE ⟨t₀, rfl⟩ ≫ homOfLE ⟨t₂, ht_eq.symm⟩⟩, ht₀_le⟩
      obtain ⟨w, hw⟩ : zB ∈ (B.obj.relativeProjCover.f V').opensRange := by
        rw [← B.obj.relativeProjToBase_preimage V']; exact hy_t₀
      refine ⟨d, w, hq1f1.base_open.injective ?_⟩
      change (toP d ≫ (q₁ ≫ 𝒱.f p₁)) w = zB
      exact (congrArg (fun f : Proj (B.obj.gradedSectionsGrading V'.toOpens) ⟶ _ ↦ f w)
        (hcomp d)).trans hw) htoP_open
  refine 𝒲.hom_ext _ _ fun (d : Idx') ↦ ?_
  have hside (p : AffinePair g) (iV : d.1.2 ⟶ p.1.2) (jU : d.1.1 ⟶ p.1.1) :
      B.obj.relativeProjGluingData.functor.map iV ≫ chartPullProjHom g A p ≫
          A.obj.relativeProjCover.f p.1.1 =
        chartPullProjHom g A ⟨d.1, d.2.2.2.2.2⟩ ≫ A.obj.relativeProjCover.f d.1.1 := by
    have hmap : B.obj.relativeProjGluingData.functor.map iV ≫ chartPullProjHom g A p =
        chartPullProjHom g A ⟨d.1, d.2.2.2.2.2⟩ ≫ A.obj.relativeProjGluingData.functor.map jU := by
      dsimp only [chartPullProjHom]
      rw [CommMon.relativeProjGluingData_functor_map, CommMon.relativeProjGluingData_functor_map]
      refine (Proj.map_comp _ _ _ _).symm.trans ((Proj.map_congr ?_ _ _).trans (Proj.map_comp ..))
      exact (restrictGradedSectionsGradedHom_comp_pullbackGradedSectionsGradedHom g A p.2
        ((Scheme.AffineZariskiSite.toOpensFunctor S').map iV)).trans
        (pullbackGradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom g A
          ((Scheme.AffineZariskiSite.toOpensFunctor S).map jU) d.2.2.2.2.2).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hmap).trans
      ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (colimit.w A.obj.relativeProjGluingData.functor jU))))
  change toP d ≫ (q₁ ≫ chartPullProjHom g A p₁ ≫ A.obj.relativeProjCover.f U₁) =
    toP d ≫ (q₂ ≫ chartPullProjHom g A p₂ ≫ A.obj.relativeProjCover.f U₂)
  have h1 : toP d ≫ q₁ = B.obj.relativeProjGluingData.functor.map d.2.2.2.1.some :=
    pullback.lift_fst ..
  have h2 : toP d ≫ q₂ = B.obj.relativeProjGluingData.functor.map d.2.2.2.2.1.some :=
    pullback.lift_snd ..
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans
    ((hside p₁ d.2.2.2.1.some d.2.1.some).trans
      ((hside p₂ d.2.2.2.2.1.some d.2.2.1.some).symm.trans
        ((congrArg (· ≫ _) h2.symm).trans (Category.assoc _ _ _))))

private noncomputable def pullProjHom :
    (((GradedQuasicoherentAlgebra.pullback g).obj A).obj).relativeProj ⟶ A.obj.relativeProj :=
  (affinePairCoverProj g A).glueMorphisms
    (fun p ↦ chartPullProjHom g A p ≫ A.obj.relativeProjCover.f p.1.1)
    (chartPullProjHom_compat g A)

private lemma isPullback_pullProjHom :
    IsPullback ((((GradedQuasicoherentAlgebra.pullback g).obj A).obj).relativeProjToBase)
      (pullProjHom g A) g A.obj.relativeProjToBase := by
  let B := (GradedQuasicoherentAlgebra.pullback g).obj A
  refine Scheme.isPullback_of_openCover B.obj.relativeProjToBase (pullProjHom g A)
    g A.obj.relativeProjToBase (affinePairCoverS' g) fun (p : AffinePair g) ↦ ?_
  let U := p.1.1; let V := p.1.2
  have hB := B.obj.isPullback_relativeProjCover V
  have hP := IsPullback.of_hasPullback B.obj.relativeProjToBase V.toOpens.ι
  have hA_from : IsPullback (Proj.toSpecCoeff (A.obj.gradedSectionsGrading U.toOpens))
      (A.obj.relativeProjCover.f U) U.2.fromSpec A.obj.relativeProjToBase :=
    (A.obj.isPullback_relativeProjCover U).of_iso (Iso.refl _) U.2.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) ((Category.comp_id _).trans (Category.id_comp _).symm)
      (by rw [← U.2.isoSpec_inv_ι, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id])
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hchart_from : IsPullback (Proj.toSpecCoeff (B.obj.gradedSectionsGrading V.toOpens))
      (chartPullProjHom g A p ≫ A.obj.relativeProjCover.f U)
      (Spec.map (g.appLE U.toOpens V.toOpens p.2) ≫ U.2.fromSpec) A.obj.relativeProjToBase :=
    (isPullback_chartPullProjHom g A p).flip.paste_vert hA_from
  have hfrom_eq : Spec.map (g.appLE U.toOpens V.toOpens p.2) ≫ U.2.fromSpec =
      V.2.isoSpec.inv ≫ V.toOpens.ι ≫ g := by
    rw [IsAffineOpen.SpecMap_appLE_fromSpec g U.2 V.2 p.2, ← Category.assoc, V.2.isoSpec_inv_ι]
  have hι : B.obj.relativeProjCover.f V ≫ pullProjHom g A =
      chartPullProjHom g A p ≫ A.obj.relativeProjCover.f U :=
    (affinePairCoverProj g A).ι_glueMorphisms _ _ p
  have hchart : IsPullback
      (Proj.toSpecCoeff (B.obj.gradedSectionsGrading V.toOpens) ≫ V.2.isoSpec.inv)
      (B.obj.relativeProjCover.f V ≫ pullProjHom g A)
      (V.toOpens.ι ≫ g) A.obj.relativeProjToBase := by
    refine hchart_from.of_iso (Iso.refl _) V.2.isoSpec.symm (Iso.refl _) (Iso.refl _)
      (by simp) ((Category.comp_id _).trans (hι.symm.trans (Category.id_comp _).symm)) ?_
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, hfrom_eq]
  exact hchart.of_iso (hB.flip.isoIsPullback _ _ hP) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (hB.flip.isoIsPullback_hom_snd _ _ hP).symm)
    ((Category.comp_id _).trans
      ((congrArg (· ≫ pullProjHom g A) (hB.flip.isoIsPullback_hom_fst _ _ hP)).symm.trans
        (Category.assoc _ _ _)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

private lemma epi_gradedSymmetricAlgebraLift_pullback
    (hA : A.obj.IsGeneratedInDegreeOne) (i : ℕ) (hi : 0 < i) :
    let B := (GradedQuasicoherentAlgebra.pullback g).obj A
    Epi ((gradedSymmetricAlgebraLift (𝟙 (GradedQuasicoherentAlgebra.degreeOne.obj B))).hom.hom.hom
      i) := by
  dsimp only; let B := (GradedQuasicoherentAlgebra.pullback g).obj A
  let φ := (gradedSymmetricAlgebraLift (𝟙 (GradedQuasicoherentAlgebra.degreeOne.obj B))).hom
  have hloc : Sheaf.IsLocallySurjective ((Scheme.Modules.toSheaf S').map (φ.hom.hom i)) := by
    constructor; intro W s y hyW
    obtain ⟨U, hU, hgyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (g y))
    obtain ⟨V, hV, hyV, hVle⟩ := exists_isAffineOpen_mem_and_subset (U := W ⊓ g ⁻¹ᵁ U) ⟨hyW, hgyU⟩
    have hgenV := adjoin_gradedSectionsGrading_zero_union_one_eq_top_pullback g A
      (hVle.trans inf_le_right) hU hV
      (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hA U hU)
    obtain ⟨t, ht⟩ := grade_subset_range_gradedSymmetricAlgebraLift B V hV hgenV i hi
      (DirectSum.mem_summand.mpr ⟨_, rfl⟩ : DirectSum.of (fun n ↦ Γ(B.obj.X n, V)) i
        ((B.obj.X i).presheaf.map (homOfLE (hVle.trans inf_le_left)).op s) ∈
          B.obj.gradedSectionsGrading V i)
    refine ⟨V, homOfLE (hVle.trans inf_le_left), ⟨t i, ?_⟩, hyV⟩
    have hti := congrArg (· i) ht
    simp only [CommMon.gradedSectionsGradedHom_apply, CommMon.gradedSectionsMap_apply] at hti
    exact hti.trans (DirectSum.of_eq_same (β := fun n ↦ Γ(B.obj.X n, V)) i _)
  exact (Scheme.Modules.toSheaf S').epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

end RelativeProjBaseChange

private lemma isProjective_pullback_snd_projectiveBundleToBase {S' S : Scheme.{u}}
    (g : S' ⟶ S) (E : QuasicoherentSheaf S) [E.obj.IsFiniteType] :
    IsProjective (pullback.snd (S.projectiveBundleToBase E) g) := by
  let A := (gradedSymmetricAlgebra S).obj E; let B := (GradedQuasicoherentAlgebra.pullback g).obj A
  let E' := (QuasicoherentSheaf.pullback g).obj E
  have hE' : E'.obj.IsFiniteType := by
    rw [QuasicoherentSheaf.pullback_obj_obj]; exact Scheme.Modules.isFiniteType_pullback g E.obj
  have hepi := epi_gradedSymmetricAlgebraLift_pullback g A
    (S.isGeneratedInDegreeOne_gradedSymmetricAlgebra E)
  let eDeg : GradedQuasicoherentAlgebra.degreeOne.obj B ≅ E' :=
    (GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).app A ≪≫
      (QuasicoherentSheaf.pullback g).mapIso ((gradedSymmetricAlgebraDegreeOneIso S).app E)
  let ιB : B.obj.relativeProj ⟶ S'.projectiveBundle E' :=
    CommMon.relativeProjMap (gradedSymmetricAlgebraLift (𝟙 _)).hom
      (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
        have := hepi i hi
        CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi _ U hU i) ≫
      (Scheme.projectiveBundleCongr eDeg.symm).hom
  have hclosedB : IsClosedImmersion ιB := @IsClosedImmersion.comp _ _ _ _ _
    (CommMon.isClosedImmersion_relativeProjMap_of_epi _ hepi)
    (Scheme.isClosedImmersion_projectiveBundleCongr_hom _)
  have hιB : ιB ≫ S'.projectiveBundleToBase E' = B.obj.relativeProjToBase :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Scheme.projectiveBundleCongr_hom_toBase eDeg.symm)).trans
        (CommMon.relativeProjMap_relativeProjToBase _ _))
  have hpb : IsPullback (pullProjHom g A) B.obj.relativeProjToBase
      (S.projectiveBundleToBase E) g := (isPullback_pullProjHom g A).flip
  have hclosedIso : IsClosedImmersion hpb.isoPullback.inv := inferInstance
  exact ⟨⟨E', hE', hpb.isoPullback.inv ≫ ιB, @IsClosedImmersion.comp _ _ _ _ _ hclosedIso hclosedB,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hιB).trans hpb.isoPullback_inv_snd)⟩⟩

/-- **Arbitrary base change of projective morphisms (`pullback.snd`)**: if `f : X ⟶ S` is
projective, then its pullback along any morphism `g : S' ⟶ S` is projective. -/
theorem isProjective_pullback_snd {X S' S : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) [hf : IsProjective f] :
    IsProjective (pullback.snd f g) := by
  obtain ⟨E, hE, i, hi, rfl⟩ := hf.exists_isClosedImmersion
  let p := S.projectiveBundleToBase E
  have : IsClosedImmersion (pullbackMapFst i p g) :=
    MorphismProperty.of_isPullback (isPullback_pullbackMapFst i p g) hi
  have : IsProjective (pullback.snd p g) :=
    isProjective_pullback_snd_projectiveBundleToBase g E
  exact pullbackMapFst_snd i p g ▸
    IsProjective.comp_closedImmersion (pullbackMapFst i p g) (pullback.snd p g)

/-- **Arbitrary base change of projective morphisms (`pullback.fst`)**. -/
theorem isProjective_pullback_fst {S' X S : Scheme.{u}}
    (g : S' ⟶ S) (f : X ⟶ S) [IsProjective f] :
    IsProjective (pullback.fst g f) :=
  have := isProjective_pullback_snd f g
  pullbackSymmetry_hom_comp_snd g f ▸
    IsProjective.comp_closedImmersion (pullbackSymmetry g f).hom (pullback.snd f g)

/-- `AlgebraicGeometry.IsProjective` is stable under arbitrary base change of schemes. -/
theorem isStableUnderBaseChange_isProjective :
    MorphismProperty.IsStableUnderBaseChange @IsProjective.{u} :=
  MorphismProperty.IsStableUnderBaseChange.mk' fun _ _ _ f g _ _ ↦ isProjective_pullback_fst f g

/-- The universal morphism `X ×_P Y ⟶ X ×_S Y` is a closed immersion when `P ⟶ S` is separated. -/
theorem isClosedImmersion_pullback_to_pullback_over {X Y P S : Scheme.{u}}
    (f : X ⟶ P) (g : Y ⟶ P) (p : P ⟶ S) [IsSeparated p]
    {f' : X ⟶ S} {g' : Y ⟶ S} (hf' : f ≫ p = f') (hg' : g ≫ p = g') :
    IsClosedImmersion (pullback.lift (pullback.fst f g) (pullback.snd f g)
      (by rw [← hf', ← hg', ← Category.assoc, pullback.condition, Category.assoc]) :
        pullback f g ⟶ pullback f' g') := by
  let ι : pullback f g ⟶ pullback f' g' := pullback.lift (pullback.fst f g) (pullback.snd f g)
    (by rw [← hf', ← hg', ← Category.assoc, pullback.condition, Category.assoc])
  let m : pullback f' g' ⟶ pullback p p :=
    pullback.map f' g' p p f g (𝟙 S) (by rw [Category.comp_id, hf']) (by rw [Category.comp_id, hg'])
  let h : pullback f g ⟶ P := pullback.fst f g ≫ f
  have hw : ι ≫ m = h ≫ pullback.diagonal p := by
    apply pullback.hom_ext <;> simp [ι, m, h, pullback.condition]
  have hpb : IsPullback ι h m (pullback.diagonal p) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk ι h hw) fun s ↦ ?_)
    have hsf : s.fst ≫ pullback.fst f' g' ≫ f = s.snd := by
      simpa only [m, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
        using congrArg (· ≫ pullback.fst p p) s.condition
    have hsg : s.fst ≫ pullback.snd f' g' ≫ g = s.snd := by
      simpa only [m, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id]
        using congrArg (· ≫ pullback.snd p p) s.condition
    refine ⟨pullback.lift (s.fst ≫ pullback.fst f' g') (s.fst ≫ pullback.snd f' g')
      (by rw [Category.assoc, hsf, Category.assoc, hsg]), by apply pullback.hom_ext <;> simp [ι],
      by simp [h, hsf], fun {l} hl1 _ ↦ ?_⟩
    have h1 : (l : s.pt ⟶ pullback f g) ≫ pullback.fst f g = s.fst ≫ pullback.fst f' g' := by
      simpa [ι] using congrArg (· ≫ pullback.fst f' g') hl1
    have h2 : (l : s.pt ⟶ pullback f g) ≫ pullback.snd f g = s.fst ≫ pullback.snd f' g' := by
      simpa [ι] using congrArg (· ≫ pullback.snd f' g') hl1
    exact @pullback.hom_ext _ _ _ _ _ f g _ _ l _ (h1.trans (pullback.lift_fst ..).symm)
      (h2.trans (pullback.lift_snd ..).symm)
  exact MorphismProperty.of_isPullback hpb.flip inferInstance

end ProjectiveBaseChange

/-! ### 2. Artin Elementary Fibrations and Stability -/

section ArtinElementaryFibration

/-- An **Artin elementary fibration** (`SGA 4, Exposé XI, Définition 3.1`) of `U` over `S`:
an open immersion `j : U ↪ X̄` into a smooth projective relative-dimension-1 morphism
`π̄ : X̄ ⟶ S` with geometrically irreducible curve fibers, such that the closed complement
`D = X̄ \ U` is finite étale and fiberwise nonempty over `S` and `π = π̄ ∘ j : U ⟶ S` is affine. -/
structure ArtinElementaryFibration (U S : Scheme.{u}) where
  /-- Smooth projective curve compactification `X̄` of `U` over `S`. -/
  compactification : Scheme.{u}
  /-- Open immersion `j : U ↪ X̄` into the compactification. -/
  openImm : U ⟶ compactification
  /-- Smooth projective relative-dimension-1 morphism `π̄ : X̄ ⟶ S`. -/
  compactHom : compactification ⟶ S
  /-- Finite étale boundary divisor `D = X̄ \ U` over `S`. -/
  boundary : Scheme.{u}
  /-- Closed immersion `D ↪ X̄` complementary to `openImm`. -/
  boundaryImm : boundary ⟶ compactification
  isOpenImmersion_openImm : IsOpenImmersion openImm
  isProjective_compactHom : IsProjective compactHom
  smoothOfRelativeDimension_compactHom : SmoothOfRelativeDimension 1 compactHom
  geometricallyIrreducible_compactHom : GeometricallyIrreducible compactHom
  isClosedImmersion_boundaryImm : IsClosedImmersion boundaryImm
  isCompl_range : IsCompl (Set.range openImm) (Set.range boundaryImm)
  isFinite_boundaryHom : IsFinite (boundaryImm ≫ compactHom)
  etale_boundaryHom : Etale (boundaryImm ≫ compactHom)
  surjective_boundaryHom : Surjective (boundaryImm ≫ compactHom)
  isAffineHom_hom : IsAffineHom (openImm ≫ compactHom)

namespace ArtinElementaryFibration

variable {U S : Scheme.{u}} (f : ArtinElementaryFibration U S)

/-- The structure morphism `π = π̄ ∘ j : U ⟶ S` of an Artin elementary fibration. -/
abbrev hom : U ⟶ S := f.openImm ≫ f.compactHom

/-- The finite étale boundary morphism `D ⟶ S` of an Artin elementary fibration. -/
abbrev boundaryHom : f.boundary ⟶ S := f.boundaryImm ≫ f.compactHom

@[expose] instance : IsOpenImmersion f.openImm := f.isOpenImmersion_openImm

@[expose] instance : IsProjective f.compactHom := f.isProjective_compactHom

@[expose] instance : SmoothOfRelativeDimension 1 f.compactHom :=
  f.smoothOfRelativeDimension_compactHom

@[expose] instance : GeometricallyIrreducible f.compactHom := f.geometricallyIrreducible_compactHom

@[expose] instance : IsClosedImmersion f.boundaryImm := f.isClosedImmersion_boundaryImm

@[expose] instance : IsFinite f.boundaryHom := f.isFinite_boundaryHom

@[expose] instance : Etale f.boundaryHom := f.etale_boundaryHom

@[expose] instance : Surjective f.boundaryHom := f.surjective_boundaryHom

@[expose] instance : IsAffineHom f.hom := f.isAffineHom_hom

theorem smoothOfRelativeDimension_hom : SmoothOfRelativeDimension 1 f.hom := by
  have : SmoothOfRelativeDimension 0 f.openImm := inferInstance
  change SmoothOfRelativeDimension 1 (f.openImm ≫ f.compactHom)
  simpa only [zero_add] using
    (inferInstance : SmoothOfRelativeDimension (0 + 1) (f.openImm ≫ f.compactHom))

theorem smooth_hom : Smooth f.hom :=
  have := f.smoothOfRelativeDimension_hom
  SmoothOfRelativeDimension.smooth 1 f.hom

theorem isProper_compactHom : IsProper f.compactHom := inferInstance

theorem geometricallyIntegral_compactHom : GeometricallyIntegral f.compactHom :=
  have : Smooth f.compactHom := SmoothOfRelativeDimension.smooth 1 f.compactHom
  GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f.compactHom

theorem surjective_compactHom : Surjective f.compactHom :=
  ⟨fun s ↦ by
    obtain ⟨d, hd⟩ := Surjective.surj (f := f.boundaryHom) s
    exact ⟨f.boundaryImm d, hd⟩⟩

theorem isEmpty_pullback_openImm_boundaryImm :
    IsEmpty (pullback f.openImm f.boundaryImm : Scheme.{u}) :=
  ⟨fun z ↦ Set.disjoint_left.mp f.isCompl_range.disjoint
    ⟨pullback.fst f.openImm f.boundaryImm z, rfl⟩
    ⟨pullback.snd f.openImm f.boundaryImm z,
      by rw [← Scheme.Hom.comp_apply, ← pullback.condition]; rfl⟩⟩

theorem nonempty_boundary_of_nonempty [Nonempty S] : Nonempty f.boundary :=
  let ⟨s⟩ := ‹Nonempty S›; let ⟨d, _⟩ := Surjective.surj (f := f.boundaryHom) s; ⟨d⟩

private lemma exists_fiber_mem_range_openImm {L : Type u} [Field L] (g : Spec (.of L) ⟶ S) :
    Nonempty (pullback f.hom g : Scheme.{u}) := by
  let XbarL := pullback f.compactHom g
  have hXbar_gi : GeometricallyIntegral (pullback.snd f.compactHom g) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.compactHom g)
      f.geometricallyIntegral_compactHom
  have : IsIntegral XbarL :=
    GeometricallyIntegral.isIntegral_of_subsingleton (f := pullback.snd f.compactHom g)
  have : SmoothOfRelativeDimension 1 (pullback.snd f.compactHom g) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.compactHom g) inferInstance
  let ξ : XbarL := genericPoint XbarL
  have hξ_not_D : pullback.fst f.compactHom g ξ ∉ Set.range f.boundaryImm := by
    rintro ⟨d, hd⟩
    let D_L := pullback f.boundaryHom g
    let iD_L : D_L ⟶ XbarL := pullback.map f.boundaryHom g f.compactHom g f.boundaryImm (𝟙 _) (𝟙 S)
      (Category.comp_id _) (by simp)
    have hpb_D : IsPullback (pullback.fst f.boundaryHom g) iD_L f.boundaryImm
        (pullback.fst f.compactHom g) := isPullback_pullbackMapFst f.boundaryImm f.compactHom g
    have : IsClosedImmersion iD_L := MorphismProperty.of_isPullback hpb_D inferInstance
    have : IsFinite (pullback.snd f.boundaryHom g) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.boundaryHom g) inferInstance
    obtain ⟨w, hw⟩ : ξ ∈ Set.range iD_L := by
      have hr : Set.range iD_L = pullback.fst f.compactHom g ⁻¹' Set.range f.boundaryImm := by
        let e := hpb_D.flip.isoPullback
        have he : Set.range e.hom = Set.univ := (Scheme.homeoOfIso e).surjective.range_eq
        rw [← hpb_D.flip.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
          Set.range_comp, he, Set.image_univ, Scheme.Pullback.range_fst]
      rw [hr]; exact ⟨d, hd⟩
    have hw_cl : IsClosed ({w} : Set D_L) := by
      have : IsAffine D_L := isAffine_of_isAffineHom (pullback.snd f.boundaryHom g)
      have hfin_alg :
          ((Scheme.ΓSpecIso (.of L)).inv ≫ (pullback.snd f.boundaryHom g).appTop).hom.Finite :=
        (Scheme.Hom.finite_appTop (pullback.snd f.boundaryHom g)).comp
          (RingHom.Finite.of_surjective _
            (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L)).inv).2)
      let _ : Algebra L Γ(D_L, ⊤) :=
        ((Scheme.ΓSpecIso (.of L)).inv ≫ (pullback.snd f.boundaryHom g).appTop).hom.toAlgebra
      have : Module.Finite L Γ(D_L, ⊤) := RingHom.finite_algebraMap.mp hfin_alg
      let q := D_L.isoSpec.hom w
      have : q.asIdeal.IsPrime := q.isPrime
      have hq_cl : IsClosed ({q} : Set (Spec (.of Γ(D_L, ⊤)))) :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr
          ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
            ((Algebra.IsIntegral.isField_iff_isField (R := L) (S := Γ(D_L, ⊤) ⧸ q.asIdeal)
              (RingHom.injective (algebraMap L (Γ(D_L, ⊤) ⧸ q.asIdeal)))).mp (Field.toIsField L)))
      rw [show ({w} : Set D_L) = D_L.isoSpec.hom ⁻¹' ({q} : Set _) by
        ext u; exact ⟨fun h ↦ h ▸ rfl, fun h ↦ (Scheme.homeoOfIso D_L.isoSpec).injective h⟩]
      exact hq_cl.preimage D_L.isoSpec.hom.continuous
    have hξ_cl : IsClosed ({ξ} : Set XbarL) := by
      rw [← hw, ← Set.image_singleton]
      exact ‹IsClosedImmersion iD_L›.isClosedEmbedding.isClosedMap _ hw_cl
    have hdim1 : ringKrullDim (XbarL.presheaf.stalk ξ) = 1 :=
      ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
        (pullback.snd f.compactHom g) 1).mp inferInstance).2 ξ hξ_cl
    have hdim0 : ringKrullDim (XbarL.presheaf.stalk ξ) ≤ 0 := by
      have : Ring.KrullDimLE 0 (XbarL.presheaf.stalk ξ) :=
        krullDimLE_of_coheight_le
          (Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint).le
      exact Ring.krullDimLE_iff.mp this
    rw [hdim1] at hdim0; exact absurd hdim0 (by decide)
  have hξ_U : pullback.fst f.compactHom g ξ ∈ Set.range f.openImm :=
    (f.isCompl_range.codisjoint.eq_top ▸ Set.mem_univ _ :
      pullback.fst f.compactHom g ξ ∈ Set.range f.openImm ∪ Set.range f.boundaryImm).resolve_right
      hξ_not_D
  obtain ⟨u, hu⟩ := hξ_U
  obtain ⟨z, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.hom) (g := g) u
    (pullback.snd f.compactHom g ξ) (by
      change f.compactHom (f.openImm u) = g (pullback.snd f.compactHom g ξ)
      rw [hu, ← Scheme.Hom.comp_apply, pullback.condition]; rfl)
  exact ⟨z⟩

theorem surjective_hom : Surjective f.hom := ⟨fun s ↦ by
  let g : Spec (.of (S.residueField s)) ⟶ S := S.fromSpecResidueField s
  obtain ⟨z⟩ := f.exists_fiber_mem_range_openImm g
  refine ⟨pullback.fst f.hom g z, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply s _⟩

theorem geometricallyIrreducible_hom : GeometricallyIrreducible f.hom := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun L _ g ↦ ?_⟩
  have : Nonempty (pullback f.hom g : Scheme.{u}) := f.exists_fiber_mem_range_openImm g
  let j_L := pullbackMapFst f.openImm f.compactHom g
  have : IsOpenImmersion j_L :=
    MorphismProperty.of_isPullback
      (isPullback_pullbackMapFst f.openImm f.compactHom g) inferInstance
  have : IrreducibleSpace (pullback f.compactHom g : Scheme.{u}) :=
    geometrically_iff_of_isClosedUnderIsomorphisms.mp
      (GeometricallyIrreducible.geometrically_irreducibleSpace (f := f.compactHom)) L g
  exact j_L.isOpenEmbedding.irreducibleSpace

theorem geometricallyIntegral_hom : GeometricallyIntegral f.hom :=
  have := f.smooth_hom; have := f.geometricallyIrreducible_hom
  GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f.hom

/-- Transport an Artin elementary fibration along an isomorphism `e : U' ≅ U` of the total space. -/
@[expose] noncomputable def precompIso {U' : Scheme.{u}} (e : U' ≅ U) :
    ArtinElementaryFibration U' S where
  compactification := f.compactification
  openImm := e.hom ≫ f.openImm
  compactHom := f.compactHom
  boundary := f.boundary
  boundaryImm := f.boundaryImm
  isOpenImmersion_openImm := inferInstance
  isProjective_compactHom := inferInstance
  smoothOfRelativeDimension_compactHom := inferInstance
  geometricallyIrreducible_compactHom := inferInstance
  isClosedImmersion_boundaryImm := inferInstance
  isCompl_range := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      show Set.range e.hom = Set.univ from (Scheme.homeoOfIso e).surjective.range_eq,
      Set.image_univ]
    exact f.isCompl_range
  isFinite_boundaryHom := f.isFinite_boundaryHom
  etale_boundaryHom := f.etale_boundaryHom
  surjective_boundaryHom := f.surjective_boundaryHom
  isAffineHom_hom := by rw [Category.assoc]; have := f.isAffineHom_hom; exact inferInstance

/-- Transport an Artin elementary fibration along an isomorphism `e : S ≅ S'` of the base. -/
@[expose] noncomputable def postcompIso {S' : Scheme.{u}} (e : S ≅ S') :
    ArtinElementaryFibration U S' where
  compactification := f.compactification
  openImm := f.openImm
  compactHom := f.compactHom ≫ e.hom
  boundary := f.boundary
  boundaryImm := f.boundaryImm
  isOpenImmersion_openImm := inferInstance
  isProjective_compactHom :=
    MorphismProperty.RespectsIso.postcomp (P := @IsProjective) e.hom f.compactHom inferInstance
  smoothOfRelativeDimension_compactHom := by
    have : SmoothOfRelativeDimension 0 e.hom := inferInstance
    simpa only [add_zero] using
      (inferInstance : SmoothOfRelativeDimension (1 + 0) (f.compactHom ≫ e.hom))
  geometricallyIrreducible_compactHom :=
    MorphismProperty.of_isPullback
      (IsPullback.of_horiz_isIso (fst := 𝟙 f.compactification) (snd := f.compactHom ≫ e.hom)
        (f := f.compactHom) (g := e.inv) ⟨by simp⟩)
      f.geometricallyIrreducible_compactHom
  isClosedImmersion_boundaryImm := inferInstance
  isCompl_range := f.isCompl_range
  isFinite_boundaryHom := by rw [← Category.assoc]; have := f.isFinite_boundaryHom; infer_instance
  etale_boundaryHom := by rw [← Category.assoc]; have := f.etale_boundaryHom; infer_instance
  surjective_boundaryHom := by
    rw [← Category.assoc]; have := f.surjective_boundaryHom; infer_instance
  isAffineHom_hom := by rw [← Category.assoc]; have := f.isAffineHom_hom; infer_instance

/-- **Stability under arbitrary base change**: pulling back an Artin elementary fibration along
any morphism `g : S' ⟶ S` yields an Artin elementary fibration `U ×_S S' ⟶ S'`. -/
@[expose] noncomputable def baseChange {S' : Scheme.{u}} (g : S' ⟶ S) :
    ArtinElementaryFibration (pullback f.hom g) S' where
  compactification := pullback f.compactHom g
  openImm := pullbackMapFst f.openImm f.compactHom g
  compactHom := pullback.snd f.compactHom g
  boundary := pullback f.boundaryHom g
  boundaryImm := pullbackMapFst f.boundaryImm f.compactHom g
  isOpenImmersion_openImm :=
    MorphismProperty.of_isPullback
      (isPullback_pullbackMapFst f.openImm f.compactHom g) inferInstance
  isProjective_compactHom := isProjective_pullback_snd f.compactHom g
  smoothOfRelativeDimension_compactHom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.compactHom g) inferInstance
  geometricallyIrreducible_compactHom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.compactHom g) inferInstance
  isClosedImmersion_boundaryImm :=
    MorphismProperty.of_isPullback (isPullback_pullbackMapFst f.boundaryImm f.compactHom g)
      inferInstance
  isCompl_range := by
    have hrange {W : Scheme.{u}} (i : W ⟶ f.compactification) :
        Set.range (pullbackMapFst i f.compactHom g) =
          pullback.fst f.compactHom g ⁻¹' Set.range i := by
      let hpb := (isPullback_pullbackMapFst i f.compactHom g).flip
      have he : Set.range hpb.isoPullback.hom = Set.univ :=
        (Scheme.homeoOfIso hpb.isoPullback).surjective.range_eq
      rw [← hpb.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        he, Set.image_univ, Scheme.Pullback.range_fst]
    rw [hrange f.openImm, hrange f.boundaryImm]
    exact ⟨Set.disjoint_left.mpr fun z h1 h2 ↦ Set.disjoint_left.mp f.isCompl_range.disjoint h1 h2,
      codisjoint_iff.mpr <| Set.eq_univ_iff_forall.mpr fun z ↦
        Set.eq_univ_iff_forall.mp f.isCompl_range.codisjoint.eq_top
          (pullback.fst f.compactHom g z)⟩
  isFinite_boundaryHom := pullbackMapFst_snd .. ▸
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.boundaryHom g) inferInstance
  etale_boundaryHom := pullbackMapFst_snd .. ▸
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.boundaryHom g) inferInstance
  surjective_boundaryHom := pullbackMapFst_snd .. ▸
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.boundaryHom g) inferInstance
  isAffineHom_hom := pullbackMapFst_snd .. ▸
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.hom g) inferInstance

/-- **Stability under open shrinking of the base**: restricting an Artin elementary fibration to
any Zariski open `V ⊆ S` yields an Artin elementary fibration `π⁻¹(V) ⟶ V`. -/
@[expose] noncomputable def restrict (V : S.Opens) :
    ArtinElementaryFibration (f.hom ⁻¹ᵁ V : Scheme.{u}) (V : Scheme.{u}) :=
  (f.baseChange V.ι).precompIso (isPullback_morphismRestrict f.hom V).flip.isoPullback

@[simp] theorem restrict_hom (V : S.Opens) : (f.restrict V).hom = f.hom ∣_ V := by
  change ((isPullback_morphismRestrict f.hom V).flip.isoPullback.hom ≫
    pullbackMapFst f.openImm f.compactHom V.ι) ≫ pullback.snd f.compactHom V.ι = f.hom ∣_ V
  rw [Category.assoc, pullbackMapFst_snd, IsPullback.isoPullback_hom_snd]

end ArtinElementaryFibration

/-- Disjoint union `coprod.desc i₁ i₂ : D₁ ⨿ D₂ ⟶ Xbar` of two disjoint closed immersions over an
affine base `S`: closed immersion, finite, étale, surjective, with range `range i₁ ∪ range i₂`. -/
theorem coprod_desc_closed_finite_etale {Xbar D₁ D₂ S : Scheme.{u}} [IsAffine S]
    (p : Xbar ⟶ S) [IsProper p] (i₁ : D₁ ⟶ Xbar) (i₂ : D₂ ⟶ Xbar)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] (hdisj : Disjoint (Set.range i₁) (Set.range i₂))
    [IsFinite (i₁ ≫ p)] [IsFinite (i₂ ≫ p)] [Etale (i₁ ≫ p)] [Etale (i₂ ≫ p)]
    [Surjective (i₁ ≫ p)] :
    let i : D₁ ⨿ D₂ ⟶ Xbar := coprod.desc i₁ i₂
    IsClosedImmersion i ∧ IsFinite (i ≫ p) ∧ Etale (i ≫ p) ∧ Surjective (i ≫ p) ∧
      Set.range i = Set.range i₁ ∪ Set.range i₂ := by
  dsimp only; let i : D₁ ⨿ D₂ ⟶ Xbar := coprod.desc i₁ i₂
  have hrange : Set.range i = Set.range i₁ ∪ Set.range i₂ := by
    ext x; constructor
    · rintro ⟨w, rfl⟩
      rcases (coprodMk D₁ D₂).surjective w with ⟨d₁ | d₂, rfl⟩
      · left; exact ⟨d₁, by rw [coprodMk_inl, ← Scheme.Hom.comp_apply, coprod.inl_desc]⟩
      · right; exact ⟨d₂, by rw [coprodMk_inr, ← Scheme.Hom.comp_apply, coprod.inr_desc]⟩
    · rintro (⟨d₁, rfl⟩ | ⟨d₂, rfl⟩)
      · exact ⟨(coprod.inl : D₁ ⟶ D₁ ⨿ D₂) d₁, by rw [← Scheme.Hom.comp_apply, coprod.inl_desc]⟩
      · exact ⟨(coprod.inr : D₂ ⟶ D₁ ⨿ D₂) d₂, by rw [← Scheme.Hom.comp_apply, coprod.inr_desc]⟩
  have hcl : IsClosedImmersion i := by
    let V₁ : Xbar.Opens :=
      ⟨(Set.range i₂)ᶜ, ‹IsClosedImmersion i₂›.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    let V₂ : Xbar.Opens :=
      ⟨(Set.range i₁)ᶜ, ‹IsClosedImmersion i₁›.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsClosedImmersion)
      fun x ↦ ?_
    by_cases hx : x ∈ Set.range i₂
    · refine ⟨V₂, fun h1 ↦ Set.disjoint_left.mp hdisj h1 hx, ?_⟩
      have hsub : Set.range (coprod.inr : D₂ ⟶ D₁ ⨿ D₂) =
          (i ⁻¹ᵁ V₂ : Set (D₁ ⨿ D₂ : Scheme.{u})) := by
        ext w; rcases (coprodMk D₁ D₂).surjective w with ⟨d₁ | d₂, rfl⟩
        · change coprodMk D₁ D₂ (Sum.inl d₁) ∈ Set.range (coprod.inr : D₂ ⟶ D₁ ⨿ D₂) ↔
            i (coprodMk D₁ D₂ (Sum.inl d₁)) ∉ Set.range i₁
          rw [coprodMk_inl]
          refine ⟨fun ⟨d₂, h⟩ ↦ absurd h (inr_ne_inl D₁ D₂ d₁ d₂), fun h ↦ absurd ⟨d₁, ?_⟩ h⟩
          rw [← Scheme.Hom.comp_apply, coprod.inl_desc]
        · change coprodMk D₁ D₂ (Sum.inr d₂) ∈ Set.range (coprod.inr : D₂ ⟶ D₁ ⨿ D₂) ↔
            i (coprodMk D₁ D₂ (Sum.inr d₂)) ∉ Set.range i₁
          rw [coprodMk_inr]
          refine ⟨fun _ h1 ↦ Set.disjoint_left.mp hdisj h1 ⟨d₂, ?_⟩, fun _ ↦ ⟨d₂, rfl⟩⟩
          rw [← Scheme.Hom.comp_apply, coprod.inr_desc]
      let e := IsOpenImmersion.isoOfRangeEq (coprod.inr : D₂ ⟶ D₁ ⨿ D₂) (i ⁻¹ᵁ V₂).ι
        (by rw [Scheme.Opens.range_ι, hsub])
      let i₂' : D₂ ⟶ (V₂ : Scheme.{u}) := IsOpenImmersion.lift V₂.ι i₂ (by
        rintro _ ⟨d₂, rfl⟩; rw [Scheme.Opens.range_ι]
        exact fun h1 ↦ Set.disjoint_left.mp hdisj h1 ⟨d₂, rfl⟩)
      have hi₂'_fac : i₂' ≫ V₂.ι = i₂ := IsOpenImmersion.lift_fac ..
      have hfac : e.hom ≫ (i ∣_ V₂) = i₂' := by
        rw [← cancel_mono V₂.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
          IsOpenImmersion.isoOfRangeEq_hom_fac, coprod.inr_desc, hi₂'_fac]
      have : IsClosedImmersion (e.hom ≫ (i ∣_ V₂)) := by
        rw [hfac]
        have : IsClosedImmersion (i₂' ≫ V₂.ι) := by rw [hi₂'_fac]; infer_instance
        exact IsClosedImmersion.of_comp i₂' V₂.ι
      exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.hom _).mp this
    · refine ⟨V₁, hx, ?_⟩
      have hsub : Set.range (coprod.inl : D₁ ⟶ D₁ ⨿ D₂) =
          (i ⁻¹ᵁ V₁ : Set (D₁ ⨿ D₂ : Scheme.{u})) := by
        ext w; rcases (coprodMk D₁ D₂).surjective w with ⟨d₁ | d₂, rfl⟩
        · change coprodMk D₁ D₂ (Sum.inl d₁) ∈ Set.range (coprod.inl : D₁ ⟶ D₁ ⨿ D₂) ↔
            i (coprodMk D₁ D₂ (Sum.inl d₁)) ∉ Set.range i₂
          rw [coprodMk_inl]
          refine ⟨fun _ h2 ↦ Set.disjoint_left.mp hdisj ⟨d₁, ?_⟩ h2, fun _ ↦ ⟨d₁, rfl⟩⟩
          rw [← Scheme.Hom.comp_apply, coprod.inl_desc]
        · change coprodMk D₁ D₂ (Sum.inr d₂) ∈ Set.range (coprod.inl : D₁ ⟶ D₁ ⨿ D₂) ↔
            i (coprodMk D₁ D₂ (Sum.inr d₂)) ∉ Set.range i₂
          rw [coprodMk_inr]
          refine ⟨fun ⟨d₁, h⟩ ↦ absurd h (inl_ne_inr D₁ D₂ d₁ d₂), fun h ↦ absurd ⟨d₂, ?_⟩ h⟩
          rw [← Scheme.Hom.comp_apply, coprod.inr_desc]
      let e := IsOpenImmersion.isoOfRangeEq (coprod.inl : D₁ ⟶ D₁ ⨿ D₂) (i ⁻¹ᵁ V₁).ι
        (by rw [Scheme.Opens.range_ι, hsub])
      let i₁' : D₁ ⟶ (V₁ : Scheme.{u}) := IsOpenImmersion.lift V₁.ι i₁ (by
        rintro _ ⟨d₁, rfl⟩; rw [Scheme.Opens.range_ι]
        exact fun h2 ↦ Set.disjoint_left.mp hdisj ⟨d₁, rfl⟩ h2)
      have hi₁'_fac : i₁' ≫ V₁.ι = i₁ := IsOpenImmersion.lift_fac ..
      have hfac : e.hom ≫ (i ∣_ V₁) = i₁' := by
        rw [← cancel_mono V₁.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
          IsOpenImmersion.isoOfRangeEq_hom_fac, coprod.inl_desc, hi₁'_fac]
      have : IsClosedImmersion (e.hom ≫ (i ∣_ V₁)) := by
        rw [hfac]
        have : IsClosedImmersion (i₁' ≫ V₁.ι) := by rw [hi₁'_fac]; infer_instance
        exact IsClosedImmersion.of_comp i₁' V₁.ι
      exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.hom _).mp this
  have hD₁_aff : IsAffine D₁ := isAffine_of_isAffineHom (i₁ ≫ p)
  have hD₂_aff : IsAffine D₂ := isAffine_of_isAffineHom (i₂ ≫ p)
  have het : Etale (i ≫ p) := by
    let Xj : ULift.{u} WalkingPair → Scheme.{u} := fun ⟨j⟩ ↦ WalkingPair.casesOn j D₁ D₂
    let fj : ∀ j : ULift.{u} WalkingPair, Xj j ⟶ D₁ ⨿ D₂ := fun ⟨j⟩ ↦
      WalkingPair.casesOn j coprod.inl coprod.inr
    have : ∀ j, IsOpenImmersion (fj j) := fun ⟨j⟩ ↦ by cases j <;> infer_instance
    let 𝒰 : (D₁ ⨿ D₂).OpenCover := Scheme.Cover.mkOfCovers (ULift.{u} WalkingPair) Xj fj fun x ↦ by
      rcases (coprodMk D₁ D₂).surjective x with ⟨d₁ | d₂, rfl⟩
      · exact ⟨⟨.left⟩, d₁, (coprodMk_inl D₁ D₂ d₁).symm⟩
      · exact ⟨⟨.right⟩, d₂, (coprodMk_inr D₁ D₂ d₂).symm⟩
    have : ∀ j, IsAffine (𝒰.X j) := fun ⟨j⟩ ↦ by cases j <;> assumption
    refine HasRingHomProperty.of_source_openCover (P := @Etale) 𝒰 fun ⟨j⟩ ↦ ?_
    cases j
    · change ((coprod.inl ≫ i ≫ p).appTop).hom.Etale
      rw [← Category.assoc, coprod.inl_desc]
      exact (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp inferInstance
    · change ((coprod.inr ≫ i ≫ p).appTop).hom.Etale
      rw [← Category.assoc, coprod.inr_desc]
      exact (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp inferInstance
  have hfin : IsFinite (i ≫ p) := by
    have : IsAffine (D₁ ⨿ D₂) := isAffine_of_isAffineHom
      (coprod.map D₁.isoSpec.hom D₂.isoSpec.hom ≫ coprodSpec Γ(D₁, ⊤) Γ(D₂, ⊤))
    exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hsurj : Surjective (i ≫ p) := ⟨fun s ↦ by
    obtain ⟨d₁, hd₁⟩ := Surjective.surj (f := i₁ ≫ p) s
    exact ⟨(coprod.inl : D₁ ⟶ D₁ ⨿ D₂) d₁, by
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, coprod.inl_desc]; exact hd₁⟩⟩
  exact ⟨hcl, hfin, het, hsurj, hrange⟩

end ArtinElementaryFibration

/-! ### 3. Concrete Realizations and Drop-One Sharpness Counterexamples -/

section RealizationsAndSharpness

/-- **Concrete realization (`𝔸¹`)**: the affine line `Spec Ω[X] ⟶ Spec Ω` admits a canonical
Artin elementary fibration with compactification `ℙ¹_Ω` and boundary `{∞} = Spec Ω`. -/
@[expose] noncomputable def ArtinElementaryFibration.affineLine (Ω : Type u) [Field Ω] :
    ArtinElementaryFibration (Spec (.of (Polynomial Ω))) (Spec (.of Ω)) where
  compactification := projectiveLine Ω
  openImm := projectiveLine.polynomialChartι Ω 0
  compactHom := projectiveLine Ω ↘ Spec (.of Ω)
  boundary := Spec (.of Ω)
  boundaryImm := projectiveLine.infinitySection Ω
  isOpenImmersion_openImm := inferInstance
  isProjective_compactHom :=
    (Scheme.isProjectiveOver_iff_isProjective Ω (projectiveLine Ω)).mp
      ⟨⟨Fin 2 → Ω, inferInstance, inferInstance, inferInstance, 𝟙 _, inferInstance, ⟨by
        rw [Category.id_comp, TauCeti.SymmetricAlgebra.over_eq_projToSpec]⟩⟩⟩
  smoothOfRelativeDimension_compactHom := inferInstance
  geometricallyIrreducible_compactHom := by
    have haff_gi : GeometricallyIrreducible (Spec (.of (Polynomial Ω)) ↘ Spec (.of Ω)) := by
      let e : Polynomial Ω ≃ₐ[Ω] MvPolynomial (Fin 1) Ω :=
        (MvPolynomial.uniqueAlgEquiv Ω (Fin 1)).symm
      let iso : Spec (.of (MvPolynomial (Fin 1) Ω)) ≅ Spec (.of (Polynomial Ω)) :=
        Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
      have hover : iso.hom ≫ (Spec (.of (Polynomial Ω)) ↘ Spec (.of Ω)) =
          Spec (.of (MvPolynomial (Fin 1) Ω)) ↘ Spec (.of Ω) := by
        change Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap Ω (Polynomial Ω))) =
          Spec.map (CommRingCat.ofHom (algebraMap Ω (MvPolynomial (Fin 1) Ω)))
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 1; ext1
        exact e.toAlgHom.comp_algebraMap
      exact MorphismProperty.of_isPullback
        (IsPullback.of_horiz_isIso (fst := iso.inv)
          (snd := Spec (.of (Polynomial Ω)) ↘ Spec (.of Ω))
          (f := Spec (.of (MvPolynomial (Fin 1) Ω)) ↘ Spec (.of Ω)) (g := 𝟙 _)
          ⟨by rw [← hover, Iso.inv_hom_id_assoc, Category.comp_id]⟩)
        (Spec.geometricallyIrreducible_mvPolynomial Ω 1)
    have : GeometricallyIrreducible
        (projectiveLine.polynomialChartι Ω 0 ≫ (projectiveLine Ω ↘ Spec (.of Ω))) := by
      rw [projectiveLine.polynomialChartι_over Ω 0]; exact haff_gi
    exact TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant
      (projectiveLine.polynomialChartι Ω 0) (projectiveLine Ω ↘ Spec (.of Ω))
  isClosedImmersion_boundaryImm := inferInstance
  isCompl_range := by
    rw [projectiveLine.range_infinitySection Ω]; exact isCompl_compl
  isFinite_boundaryHom := by rw [projectiveLine.infinitySection_over]; exact inferInstance
  etale_boundaryHom := by rw [projectiveLine.infinitySection_over]; exact inferInstance
  surjective_boundaryHom := by rw [projectiveLine.infinitySection_over]; exact inferInstance
  isAffineHom_hom := inferInstance

/-- **Concrete realization (`𝔸^d ⟶ 𝔸^{d-1}`)**: affine `d`-space (`d ≥ 1`) fibers over affine
`(d - 1)`-space as an Artin elementary fibration obtained by base change from `𝔸¹ ⟶ Spec Ω`. -/
@[expose] noncomputable def ArtinElementaryFibration.affineSpace (Ω : Type u) [Field Ω]
    (d : ℕ) (hd : 1 ≤ d) :
    ArtinElementaryFibration
      (pullback ((ArtinElementaryFibration.affineLine Ω).hom)
        (Spec (.of (MvPolynomial (Fin (d - 1)) Ω)) ↘ Spec (.of Ω)))
      (Spec (.of (MvPolynomial (Fin (d - 1)) Ω))) :=
  have _ := hd
  (ArtinElementaryFibration.affineLine Ω).baseChange
    (Spec (.of (MvPolynomial (Fin (d - 1)) Ω)) ↘ Spec (.of Ω))

/-- **Concrete realization (`𝔾_m`)**: the multiplicative group `Spec Ω[X, X⁻¹] ⟶ Spec Ω` admits a
canonical Artin elementary fibration with compactification `ℙ¹_Ω` and finite étale boundary
`{0, ∞} = Spec Ω ⨿ Spec Ω`. -/
@[expose] noncomputable def ArtinElementaryFibration.puncturedAffineLine (Ω : Type u) [Field Ω] :
    ArtinElementaryFibration (Spec (.of (Localization.Away (Polynomial.X : Polynomial Ω))))
      (Spec (.of Ω)) := by
  let j₀ : Spec (.of (Localization.Away (Polynomial.X : Polynomial Ω))) ⟶
      Spec (.of (Polynomial Ω)) :=
    Spec.map (CommRingCat.ofHom
      (algebraMap (Polynomial Ω) (Localization.Away (Polynomial.X : Polynomial Ω))))
  have : IsOpenImmersion j₀ := IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial Ω)
  let j_Gm := j₀ ≫ projectiveLine.polynomialChartι Ω 0
  let s₀ : Spec (.of Ω) ⟶ projectiveLine Ω :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω))) ≫
      projectiveLine.polynomialChartι Ω 0
  let s_inf : Spec (.of Ω) ⟶ projectiveLine Ω := projectiveLine.infinitySection Ω
  have hs₀_over : s₀ ≫ (projectiveLine Ω ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) := by
    dsimp only [s₀]
    rw [Category.assoc, projectiveLine.polynomialChartι_over Ω 0, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp,
      show (Polynomial.evalRingHom (0 : Ω)).comp (algebraMap Ω (Polynomial Ω)) = RingHom.id Ω from
        RingHom.ext fun c ↦ Polynomial.eval_C,
      CommRingCat.ofHom_id, Spec.map_id]
  have : IsClosedImmersion s₀ :=
    isClosedImmersion_of_comp_eq_id (projectiveLine Ω ↘ Spec (.of Ω)) s₀ hs₀_over
  have hs_inf_over : s_inf ≫ (projectiveLine Ω ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) :=
    projectiveLine.infinitySection_over Ω
  have : IsFinite (s₀ ≫ (projectiveLine Ω ↘ Spec (.of Ω))) := by rw [hs₀_over]; infer_instance
  have : Etale (s₀ ≫ (projectiveLine Ω ↘ Spec (.of Ω))) := by rw [hs₀_over]; infer_instance
  have : Surjective (s₀ ≫ (projectiveLine Ω ↘ Spec (.of Ω))) := by rw [hs₀_over]; infer_instance
  have : IsFinite (s_inf ≫ (projectiveLine Ω ↘ Spec (.of Ω))) := by rw [hs_inf_over]; infer_instance
  have : Etale (s_inf ≫ (projectiveLine Ω ↘ Spec (.of Ω))) := by rw [hs_inf_over]; infer_instance
  have hdisj : Disjoint (Set.range s₀) (Set.range s_inf) := Set.disjoint_left.mpr fun z h0 hi ↦ by
    rcases h0 with ⟨t, rfl⟩
    rw [projectiveLine.range_infinitySection Ω] at hi
    exact hi ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω))) t, rfl⟩
  have hbd := coprod_desc_closed_finite_etale (projectiveLine Ω ↘ Spec (.of Ω)) s₀ s_inf hdisj
  have hrange_j₀ : Set.range j₀ =
      (Set.range (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Ω)))))ᶜ := by
    have hj₀_r : Set.range j₀ = (PrimeSpectrum.zeroLocus {(Polynomial.X : Polynomial Ω)})ᶜ := by
      have h1 := PrimeSpectrum.localization_away_comap_range
        (Localization.Away (Polynomial.X : Polynomial Ω)) (Polynomial.X : Polynomial Ω)
      ext (p : PrimeSpectrum (Polynomial Ω))
      change p ∈ Set.range (PrimeSpectrum.comap (algebraMap (Polynomial Ω) _)) ↔
        p ∈ (PrimeSpectrum.zeroLocus {(Polynomial.X : Polynomial Ω)})ᶜ
      rw [h1]; simp only [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      rfl
    rw [hj₀_r]; congr 1; ext (p : PrimeSpectrum (Polynomial Ω)); constructor
    · intro hp
      have hX_mem : (Polynomial.X : Polynomial Ω) ∈ p.asIdeal :=
        (PrimeSpectrum.mem_zeroLocus _ _).mp hp (Set.mem_singleton _)
      have hker : RingHom.ker (Polynomial.evalRingHom (0 : Ω)) = Ideal.span {Polynomial.X} := by
        ext q; simp [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
          Polynomial.coeff_zero_eq_eval_zero]
      have hX_max : (Ideal.span {(Polynomial.X : Polynomial Ω)}).IsMaximal :=
        hker ▸ RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom (0 : Ω))
          fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩
      have hp_eq : p.asIdeal = RingHom.ker (Polynomial.evalRingHom (0 : Ω)) := by
        rw [hker]
        exact (hX_max.eq_of_le p.isPrime.ne_top
          (Ideal.span_singleton_le_iff_mem _ |>.mpr hX_mem)).symm
      refine ⟨IsLocalRing.closedPoint Ω, PrimeSpectrum.ext ?_⟩
      change (IsLocalRing.closedPoint Ω).asIdeal.comap (Polynomial.evalRingHom (0 : Ω)) = p.asIdeal
      rw [hp_eq, Subsingleton.elim (IsLocalRing.closedPoint Ω) ⟨⊥, Ideal.isPrime_bot⟩,
        ← RingHom.ker_eq_comap_bot]
    · rintro ⟨t, rfl⟩
      change PrimeSpectrum.comap (Polynomial.evalRingHom (0 : Ω)) t ∈
        PrimeSpectrum.zeroLocus {(Polynomial.X : Polynomial Ω)}
      rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      change Polynomial.eval (0 : Ω) Polynomial.X ∈ t.asIdeal
      rw [Polynomial.eval_X]; exact t.asIdeal.zero_mem
  refine
    { compactification := projectiveLine Ω, openImm := j_Gm,
      compactHom := projectiveLine Ω ↘ Spec (.of Ω),
      boundary := Spec (.of Ω) ⨿ Spec (.of Ω), boundaryImm := coprod.desc s₀ s_inf,
      isOpenImmersion_openImm := inferInstance,
      isProjective_compactHom := (ArtinElementaryFibration.affineLine Ω).isProjective_compactHom,
      smoothOfRelativeDimension_compactHom := inferInstance,
      geometricallyIrreducible_compactHom :=
        (ArtinElementaryFibration.affineLine Ω).geometricallyIrreducible_compactHom,
      isClosedImmersion_boundaryImm := hbd.1,
      isCompl_range := by
        rw [hbd.2.2.2.2]
        have hcomp_s : Set.range j_Gm = (Set.range s₀ ∪ Set.range s_inf)ᶜ := by
          ext z; rw [Set.mem_compl_iff, Set.mem_union, not_or]
          have hinf_iff : z ∉ Set.range s_inf ↔
              z ∈ Set.range (projectiveLine.polynomialChartι Ω 0) := by
            rw [projectiveLine.range_infinitySection Ω, Set.mem_compl_iff, not_not]
          constructor
          · rintro ⟨w, rfl⟩
            refine ⟨?_, hinf_iff.mpr ⟨j₀ w, rfl⟩⟩
            rintro ⟨t, ht⟩
            have hinj := (projectiveLine.polynomialChartι Ω 0).isOpenEmbedding.injective ht
            have hnot : j₀ w ∈ Set.range j₀ := ⟨w, rfl⟩
            rw [hrange_j₀] at hnot; exact hnot ⟨t, hinj⟩
          · rintro ⟨h0, hinf⟩
            obtain ⟨u, rfl⟩ := hinf_iff.mp hinf
            have hu_not : u ∉ Set.range (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))) :=
              fun ⟨t, ht⟩ ↦ h0 ⟨t, congrArg (projectiveLine.polynomialChartι Ω 0) ht⟩
            obtain ⟨w, hw⟩ : u ∈ Set.range j₀ := by rwa [hrange_j₀]
            exact ⟨w, by change projectiveLine.polynomialChartι Ω 0 (j₀ w) = _; rw [hw]⟩
        rw [hcomp_s]; exact isCompl_compl.symm
      isFinite_boundaryHom := hbd.2.1, etale_boundaryHom := hbd.2.2.1,
      surjective_boundaryHom := hbd.2.2.2.1, isAffineHom_hom := inferInstance }

/-- The structure morphism of `puncturedAffineLine Ω` is the canonical map `𝔾_{m,Ω} ⟶ Spec Ω`. -/
@[simp] theorem ArtinElementaryFibration.puncturedAffineLine_hom (Ω : Type u) [Field Ω] :
    (ArtinElementaryFibration.puncturedAffineLine Ω).hom =
      (Spec (.of (Localization.Away (Polynomial.X : Polynomial Ω))) ↘ Spec (.of Ω)) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ω) _)) ≫
    projectiveLine.polynomialChartι Ω 0) ≫ (projectiveLine Ω ↘ Spec (.of Ω)) = _
  rw [Category.assoc, projectiveLine.polynomialChartι_over Ω 0]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- **Concrete realization (`𝔾_m^d ⟶ 𝔾_m^{d-1}`)**: the `d`-dimensional algebraic torus (`d ≥ 1`)
fibers over `𝔾_m^{d-1}` as an Artin elementary fibration via base change from `𝔾_m ⟶ Spec Ω`. -/
@[expose] noncomputable def ArtinElementaryFibration.puncturedAffineSpace (Ω : Type u) [Field Ω]
    (d : ℕ) (hd : 1 ≤ d) :
    let T_base := Spec (.of (Localization.Away
      (∏ i : Fin (d - 1), (MvPolynomial.X i : MvPolynomial (Fin (d - 1)) Ω))))
    ArtinElementaryFibration
      (pullback ((ArtinElementaryFibration.puncturedAffineLine Ω).hom) (T_base ↘ Spec (.of Ω)))
      T_base :=
  have _ := hd
  (ArtinElementaryFibration.puncturedAffineLine Ω).baseChange _

/-- **Concrete realization (smooth affine hyperbola `{X Y = 1}`)**: the smooth hypersurface
`Spec (Ω[X₀, X₁] / (X₀ X₁ - 1)) ⟶ Spec Ω` admits an Artin elementary fibration transported from
`𝔾_m ⟶ Spec Ω`. -/
@[expose] noncomputable def ArtinElementaryFibration.smoothHypersurface (Ω : Type u) [Field Ω] :
    ArtinElementaryFibration
      (Spec (.of (MvPolynomial (Fin 2) Ω ⧸
        Ideal.span {(MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) Ω)})))
      (Spec (.of Ω)) := by
  let I : Ideal (MvPolynomial (Fin 2) Ω) := Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1}
  let L := Localization.Away (Polynomial.X : Polynomial Ω)
  let φ_poly : MvPolynomial (Fin 2) Ω →ₐ[Ω] L := MvPolynomial.aeval fun i : Fin 2 ↦
    Fin.cases (algebraMap (Polynomial Ω) L Polynomial.X)
      (fun _ ↦ IsLocalization.Away.invSelf (Polynomial.X : Polynomial Ω)) i
  let φ : (MvPolynomial (Fin 2) Ω ⧸ I) →ₐ[Ω] L := Ideal.Quotient.liftₐ I φ_poly fun p hp ↦ by
    have hmul : φ_poly (MvPolynomial.X 0 * MvPolynomial.X 1 - 1) = 0 := by
      simp only [map_sub, map_mul, map_one, φ_poly, MvPolynomial.aeval_X]
      exact sub_eq_zero.mpr (IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial Ω))
    rw [Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp; rw [map_mul, hmul, zero_mul]
  let ψ_poly : Polynomial Ω →ₐ[Ω] (MvPolynomial (Fin 2) Ω ⧸ I) :=
    Polynomial.aeval (Ideal.Quotient.mk I (MvPolynomial.X 0))
  have hrel : Ideal.Quotient.mk I (MvPolynomial.X 0) * Ideal.Quotient.mk I (MvPolynomial.X 1) =
      1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hunit : IsUnit (ψ_poly Polynomial.X) :=
    isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I (MvPolynomial.X 1), by
      simpa [ψ_poly] using hrel⟩
  let ψ : L →ₐ[Ω] (MvPolynomial (Fin 2) Ω ⧸ I) :=
    IsLocalization.Away.liftAlgHom (Polynomial.X : Polynomial Ω) hunit
  have hφ_mk0 : φ (Ideal.Quotient.mk I (MvPolynomial.X 0)) =
      algebraMap (Polynomial Ω) L Polynomial.X := by
    change Ideal.Quotient.lift I φ_poly.toRingHom _ (Ideal.Quotient.mk I (MvPolynomial.X 0)) = _
    rw [Ideal.Quotient.lift_mk]; simp [φ_poly]
  have hφ_mk1 : φ (Ideal.Quotient.mk I (MvPolynomial.X 1)) =
      IsLocalization.Away.invSelf (Polynomial.X : Polynomial Ω) := by
    change Ideal.Quotient.lift I φ_poly.toRingHom _ (Ideal.Quotient.mk I (MvPolynomial.X 1)) = _
    rw [Ideal.Quotient.lift_mk]; simp [φ_poly]; rfl
  have hφψ : φ.comp ψ = AlgHom.id Ω L := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial Ω))
    apply Polynomial.ringHom_ext
    · intro c; simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, AlgHom.comp_toRingHom,
        AlgHom.coe_toRingHom, AlgHom.coe_id, id_eq, IsLocalization.Away.coe_liftAlgHom,
        IsLocalization.Away.lift_eq, ψ, ψ_poly, Polynomial.aeval_C, AlgHom.commutes]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Ω (Polynomial Ω) L]
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, AlgHom.comp_toRingHom,
        AlgHom.coe_toRingHom, AlgHom.coe_id, id_eq, IsLocalization.Away.coe_liftAlgHom,
        IsLocalization.Away.lift_eq, ψ, ψ_poly, Polynomial.aeval_X, hφ_mk0]
  have hψφ : ψ.comp φ = AlgHom.id Ω (MvPolynomial (Fin 2) Ω ⧸ I) := by
    apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · change ψ (φ (Ideal.Quotient.mk I (MvPolynomial.X 0))) = Ideal.Quotient.mk I (MvPolynomial.X 0)
      rw [hφ_mk0, show ψ (algebraMap (Polynomial Ω) L Polynomial.X) = ψ_poly Polynomial.X from
        IsLocalization.Away.lift_eq (Polynomial.X : Polynomial Ω) hunit _, Polynomial.aeval_X]
    · change ψ (φ (Ideal.Quotient.mk I (MvPolynomial.X 1))) = Ideal.Quotient.mk I (MvPolynomial.X 1)
      have h1 : Ideal.Quotient.mk I (MvPolynomial.X 0) *
          ψ (IsLocalization.Away.invSelf (Polynomial.X : Polynomial Ω)) = 1 := by
        have h := congrArg ψ (IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial Ω))
        rw [map_mul, map_one, show ψ (algebraMap (Polynomial Ω) L Polynomial.X) =
          Ideal.Quotient.mk I (MvPolynomial.X 0) from
            (IsLocalization.Away.lift_eq (Polynomial.X : Polynomial Ω) hunit _).trans
              (Polynomial.aeval_X _)] at h
        exact h
      rw [hφ_mk1, ← one_mul (ψ _), ← hrel, mul_comm (Ideal.Quotient.mk I (MvPolynomial.X 0)),
        mul_assoc, h1, mul_one]
  let e : (MvPolynomial (Fin 2) Ω ⧸ I) ≃ₐ[Ω] L := AlgEquiv.ofAlgHom φ ψ hφψ hψφ
  exact (ArtinElementaryFibration.puncturedAffineLine Ω).precompIso
    (Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op)

/-- The structure morphism of `smoothHypersurface Ω` is the canonical morphism to `Spec Ω`. -/
@[simp] theorem ArtinElementaryFibration.smoothHypersurface_hom (Ω : Type u) [Field Ω] :
    (ArtinElementaryFibration.smoothHypersurface Ω).hom =
      (Spec (.of (MvPolynomial (Fin 2) Ω ⧸ Ideal.span
        {(MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) Ω)})) ↘
        Spec (.of Ω)) := by
  dsimp only [ArtinElementaryFibration.smoothHypersurface, ArtinElementaryFibration.precompIso,
    ArtinElementaryFibration.hom]
  rw [Category.assoc, show _ ≫ _ = (ArtinElementaryFibration.puncturedAffineLine Ω).hom from rfl,
    ArtinElementaryFibration.puncturedAffineLine_hom]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]; congr 1
  exact (fun (e : Localization.Away (Polynomial.X : Polynomial Ω) ≃ₐ[Ω] _) ↦
    (CommRingCat.hom_ext (RingHom.ext fun c ↦ e.commutes c) :
      CommRingCat.ofHom (algebraMap Ω _) ≫ e.toRingEquiv.toCommRingCatIso.op.hom.unop =
        CommRingCat.ofHom (algebraMap Ω _))) _

/-- **Drop-one sharpness (`d = 0` fails)**: a zero-dimensional point `Spec Ω` over `Spec Ω` admits
no Artin elementary fibration compatible with the structure morphism to `Spec Ω`. -/
theorem not_exists_artinElementaryFibration_dimZero (Ω : Type u) [Field Ω] {S : Scheme.{u}}
    [S.Over (Spec (.of Ω))] (f : ArtinElementaryFibration (Spec (.of Ω)) S)
    (hsec : f.hom ≫ (S ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω))) : False := by
  have : IsClosedImmersion f.hom := isClosedImmersion_of_comp_eq_id (S ↘ Spec (.of Ω)) f.hom hsec
  have : SmoothOfRelativeDimension 1 f.hom := f.smoothOfRelativeDimension_hom
  have hfib_sm1 : SmoothOfRelativeDimension 1 (f.hom.fiberToSpecResidueField
      (f.hom (IsLocalRing.closedPoint Ω))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.hom _) inferInstance
  have : IsClosedImmersion (f.hom.fiberToSpecResidueField (f.hom (IsLocalRing.closedPoint Ω))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f.hom _) inferInstance
  have hne : Nonempty (f.hom.fiber (f.hom (IsLocalRing.closedPoint Ω))) := by
    obtain ⟨z, _⟩ : IsLocalRing.closedPoint Ω ∈ Set.range (f.hom.fiberι _) := by
      rw [f.hom.range_fiberι]; rfl
    exact ⟨z⟩
  obtain ⟨z₀⟩ := hne
  have hsub : Subsingleton (f.hom.fiber (f.hom (IsLocalRing.closedPoint Ω))) :=
    (‹IsClosedImmersion (f.hom.fiberToSpecResidueField _)›.isClosedEmbedding.injective).subsingleton
  have hz₀_cl : IsClosed ({z₀} : Set _) := by
    rw [show ({z₀} : Set _) = Set.univ by
      ext w; exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim ..⟩]
    exact isClosed_univ
  have hdim1 : ringKrullDim ((f.hom.fiber _).presheaf.stalk z₀) = 1 :=
    ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ 1).mp
      hfib_sm1).2 z₀ hz₀_cl
  have hdim0 : ringKrullDim ((f.hom.fiber _).presheaf.stalk z₀) ≤ 0 := by
    have : Ring.KrullDimLE 0 ((f.hom.fiber _).presheaf.stalk z₀) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight]
      exact WithBot.coe_le_coe.mpr
        (by rw [Order.coheight_eq_zero.mpr (fun _ _ ↦ (Subsingleton.elim ..).le)]; rfl)
    exact Ring.krullDimLE_iff.mp this
  rw [hdim1] at hdim0; exact absurd hdim0 (by decide)

/-- **Drop-one sharpness (unblown base locus fails affineness)**: projecting `𝔸² \ {0}` without
blowing up the origin fails affineness. -/
theorem not_isAffine_unblown_puncturedAffinePlane (Ω : Type u) [Field Ω] :
    ¬ IsAffine (TauCeti.puncturedAffineSpace Ω (Fin 2)).left :=
  PuncturedAffineSpace.not_isAffine_left_of_two_le Ω le_rfl

/-- **Drop-one sharpness (unblown base locus fails properness)**: for every `d ≥ 1`, punctured
affine `d`-space is not proper over `Spec Ω`. -/
theorem not_isProper_unblown_puncturedAffineSpace (Ω : Type u) [Field Ω] (d : ℕ) [NeZero d] :
    ¬ IsProper ((TauCeti.puncturedAffineSpace Ω (Fin d)).left ↘ Spec (.of Ω)) :=
  PuncturedAffineSpace.not_isProper_hom Ω d

/-- **Drop-one sharpness (empty boundary `D = ∅` fails affineness)**: `ℙ¹_Ω ⟶ Spec Ω` is projective
smooth of relative dimension `1` with geometrically irreducible fibers, yet is not affine and
cannot be the structure morphism of any `ArtinElementaryFibration (projectiveLine Ω) (Spec Ω)`. -/
theorem not_isAffineHom_projectiveLine (Ω : Type u) [Field Ω] :
    ¬ IsAffineHom (projectiveLine Ω ↘ Spec (.of Ω)) := fun _ ↦
  have : IsAffine (projectiveLine Ω) := isAffine_of_isAffineHom (projectiveLine Ω ↘ Spec (.of Ω))
  have : Nontrivial (projectiveLine Ω) :=
    ⟨⟨projectiveLine.infinity Ω, projectiveLine.polynomialChartι Ω 0 ⟨⊥, Ideal.isPrime_bot⟩,
      fun h ↦ projectiveLine.infinity_notMem_range_polynomialChartι Ω
        ⟨⟨⊥, Ideal.isPrime_bot⟩, h.symm⟩⟩⟩
  Scheme.not_isAffine_of_isProper_of_nontrivial (K := Ω) inferInstance ‹IsAffine (projectiveLine Ω)›

theorem not_exists_artinElementaryFibration_projectiveLine_over (Ω : Type u) [Field Ω]
    (f : ArtinElementaryFibration (projectiveLine Ω) (Spec (.of Ω))) :
    f.hom ≠ (projectiveLine Ω ↘ Spec (.of Ω)) := fun h ↦
  not_isAffineHom_projectiveLine Ω (h ▸ f.isAffineHom_hom)

/-- Shrink a regular affine scheme around a point `x` to an integral basic affine open
`U.basicOpen f ∋ x`. -/
theorem exists_integral_basicOpen_mem {U : Scheme.{u}}
    [IsAffine U] [IsRegular U] (x : U) :
    ∃ f : Γ(U, ⊤), x ∈ U.basicOpen f ∧ IsIntegral (U.basicOpen f : Scheme.{u}) := by
  let A := Γ(U, ⊤)
  have : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U⟩
  let eU : ((⊤ : U.Opens) : Scheme.{u}) ≅ Spec (.of A) := (isAffineOpen_top U).isoSpec
  let xTop : ((⊤ : U.Opens) : Scheme.{u}) := ⟨x, trivial⟩
  let q : PrimeSpectrum A := eU.hom xTop
  have hst_dom : IsDomain (U.presheaf.stalk x) := inferInstance
  have he : Localization.AtPrime q.asIdeal ≃+* U.presheaf.stalk x :=
    ((Spec.stalkIso (.of A) q).symm ≪≫
      (@asIso _ _ _ _ (eU.hom.stalkMap xTop)
        (((IsOpenImmersion.iff_isIso_stalkMap (f := eU.hom)).mp inferInstance).2 xTop)) ≪≫
      (@asIso _ _ _ _ ((⊤ : U.Opens).ι.stalkMap xTop)
        (((IsOpenImmersion.iff_isIso_stalkMap (f := (⊤ : U.Opens).ι)).mp inferInstance).2
          xTop)).symm)
      |>.commRingCatIsoToRingEquiv
  have hAq_dom : IsDomain (Localization.AtPrime q.asIdeal) :=
    he.toMulEquiv.isDomain (U.presheaf.stalk x)
  let p₀ : Ideal A := (⊥ : Ideal (Localization.AtPrime q.asIdeal)).comap
    (algebraMap A (Localization.AtPrime q.asIdeal))
  have hp₀_prime : p₀.IsPrime := Ideal.IsPrime.comap _
  have hp₀_le_any (p : Ideal A) [p.IsPrime] (hple : p ≤ q.asIdeal) : p₀ ≤ p := fun a ha ↦ by
    have h0 : algebraMap A (Localization.AtPrime q.asIdeal) a = 0 := ha
    obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl _ _).mp h0
    exact (‹p.IsPrime›.mem_or_mem (hsa ▸ p.zero_mem)).resolve_left fun hsp ↦ hs (hple hsp)
  have hp₀_uniq (p : Ideal A) (hp : p ∈ minimalPrimes A) (hple : p ≤ q.asIdeal) : p = p₀ := by
    have := hp.1.1
    exact le_antisymm (hp.2 ⟨hp₀_prime, bot_le⟩ (hp₀_le_any p hple)) (hp₀_le_any p hple)
  let S_other := (minimalPrimes A) \ {p₀}
  have hS_fin : S_other.Finite :=
    (minimalPrimes.finite_of_isNoetherianRing A).subset Set.sdiff_subset
  let _ : Fintype S_other := hS_fin.fintype
  have hex : ∀ p : S_other, ∃ a : A, a ∈ p.1 ∧ a ∉ q.asIdeal := fun p ↦ by
    by_contra hall; push Not at hall
    exact p.2.2 (hp₀_uniq p.1 p.2.1 hall)
  choose a ha_mem ha_not using hex
  let f : A := ∏ p : S_other, a p
  have hf_not_q : f ∉ q.asIdeal := fun hmem ↦ by
    obtain ⟨p, -, hp⟩ := q.isPrime.prod_mem_iff.mp hmem; exact ha_not p hp
  have hf_not_p₀ : f ∉ p₀ := fun hmem ↦ hf_not_q (hp₀_le_any q.asIdeal le_rfl hmem)
  let U₀ : U.Opens := U.basicOpen f
  have hmem_bas (y : U) : y ∈ U₀ ↔ f ∉ (eU.hom ⟨y, trivial⟩).asIdeal :=
    (isAffineOpen_top U).mem_basicOpen_iff_notMem_primeIdealOf ⟨y, trivial⟩ f
  have hx_U₀ : x ∈ U₀ := (hmem_bas x).mpr hf_not_q
  have : IsRegular (U₀ : Scheme.{u}) := IsRegular.of_isOpenImmersion U₀.ι
  have : IsReduced (U₀ : Scheme.{u}) := inferInstance
  let η₀ : U := (eU.inv ⟨p₀, hp₀_prime⟩).1
  have hη₀_iso : eU.hom ⟨η₀, trivial⟩ = ⟨p₀, hp₀_prime⟩ := by
    change (eU.inv ≫ eU.hom) ⟨p₀, hp₀_prime⟩ = _; rw [Iso.inv_hom_id]; rfl
  have hη₀_U₀ : η₀ ∈ U₀ := (hmem_bas η₀).mpr (by rw [hη₀_iso]; exact hf_not_p₀)
  have hspec (y : (U₀ : Scheme.{u})) : Specializes (⟨η₀, hη₀_U₀⟩ : (U₀ : Scheme.{u})) y := by
    have : (eU.hom ⟨y.1, trivial⟩).asIdeal.IsPrime := (eU.hom ⟨y.1, trivial⟩).isPrime
    obtain ⟨m, hm_min, hm_le⟩ := Ideal.exists_minimalPrimes_le
      (J := (eU.hom ⟨y.1, trivial⟩).asIdeal) bot_le
    have hm_eq : m = p₀ := by
      by_contra hne
      have hf_m : f ∈ m := by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ (⟨m, hm_min, hne⟩ : S_other))
        change (∏ p : S_other, a p) ∈ m
        rw [hc]; exact Ideal.mul_mem_right c _ (ha_mem ⟨m, hm_min, hne⟩)
      exact (hmem_bas y.1).mp y.2 (hm_le hf_m)
    have hsp_U : Specializes (U₀.ι ⟨η₀, hη₀_U₀⟩) (U₀.ι y) := by
      change Specializes ((⊤ : U.Opens).ι ⟨η₀, trivial⟩) ((⊤ : U.Opens).ι ⟨y.1, trivial⟩)
      exact (⊤ : U.Opens).ι.isOpenEmbedding.isInducing.specializes_iff.mpr <|
        (Scheme.homeoOfIso eU).isInducing.specializes_iff.mp <| by
          change Specializes (eU.hom ⟨η₀, trivial⟩) (eU.hom ⟨y.1, trivial⟩)
          rw [hη₀_iso]
          exact (PrimeSpectrum.le_iff_specializes (⟨p₀, hp₀_prime⟩ : PrimeSpectrum A)
            (eU.hom ⟨y.1, trivial⟩)).mp (hm_eq ▸ hm_le)
    exact U₀.ι.isOpenEmbedding.isInducing.specializes_iff.mp hsp_U
  have hU₀_irr : IrreducibleSpace (U₀ : Scheme.{u}) :=
    { toPreirreducibleSpace := ⟨fun s t hs ht ⟨y₁, _, hy₁⟩ ⟨y₂, _, hy₂⟩ ↦
        ⟨⟨η₀, hη₀_U₀⟩, trivial, (hspec y₁).mem_open hs hy₁, (hspec y₂).mem_open ht hy₂⟩⟩,
      toNonempty := ⟨⟨x, hx_U₀⟩⟩ }
  exact ⟨f, hx_U₀, isIntegral_of_irreducibleSpace_of_isReduced _⟩

end RealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
