module

public import PaperLib.AlgebraicGeometry.ArithmeticSiuDifference.ArithmeticFiber
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Int.Interval
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.AlgebraicGeometry.IdealSheaf.Image
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Effective Cartier Exact Sequence, Norm Identities, and Small-Section Telescoping

Over a commutative ring `R`, a normed field `K` with `Algebra R K`, and a scheme `X` over
`Spec (.of R)`, this module builds on
`PaperLib.AlgebraicGeometry.ArithmeticSiuDifference.ArithmeticFiber`
to establish:

1. **Pullback-dual compatibility**: canonical isomorphisms
   `ArchContinuousMetric.pullbackDualIso` and `fiberTensorDualIso`.
2. **Effective Cartier multiplication sequence and norm identities**: sheaf morphisms
   `mulBySectionHom M B s` and `resToDivisorHom M I`, global-section linear maps
   `mulBySectionTop M B s` and `resToDivisorTop M I`, injectivity and exactness along
   `D = V(B.zeroLocusIdealSheaf s)` when `B.IsRegularSection s`, the exact pointwise norm
   identity `ArchContinuousMetric.norm_mulBySectionHom`, and fiber compatibility
   `fiberSection_mulBySectionTop` and `fiberMetric_norm_mulBySectionTop`.
3. **Small-section telescoping and witnesses**: `natCard_arithBoundedSections_le`,
   `natCard_arithBoundedSections_le_of_lower_bound`, `h0HatBounded_le_add`,
   `h0HatBounded_le_iterated`, and concrete non-degenerate witnesses on `Spec ℤ`
   (`trivialSpecSection 2`) and `projectiveSpace ℤ 1` (`Z₀`, `projFubiniStudyMetric`).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

/-! ### 1. Pullback-Dual Compatibility -/

section PullbackDual

/-- Canonical isomorphism `(InvertibleSheaf.pullback φ).obj L.dual ≅
((InvertibleSheaf.pullback φ).obj L).dual`. -/
noncomputable def ArchContinuousMetric.pullbackDualIso {X Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) :
    (InvertibleSheaf.pullback φ).obj L.dual ≅ ((InvertibleSheaf.pullback φ).obj L).dual :=
  have : L.obj.IsLocallyFree := TauCeti.AlgebraicGeometry.InvertibleSheaf.isLocallyFree_obj L
  have : L.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation.{u, u, u} (hM := L.property)
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨L.obj, ⟨‹_›, ‹_›⟩⟩
  have hIso : IsIso (TauCeti.AlgebraicGeometry.pullbackIhomComparison E.obj φ) :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isIso_pullbackIhomComparison E φ
  have hIsoApp : IsIso ((TauCeti.AlgebraicGeometry.pullbackIhomComparison E.obj φ).app
      (𝟙_ X.Modules)) :=
    inferInstance
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y)
    (eqToIso (InvertibleSheaf.pullback_obj_obj φ L.dual) ≪≫
      (Scheme.Modules.pullback φ).mapIso (eqToIso (InvertibleSheaf.dual_obj_eq_ihom L)) ≪≫
      @asIso _ _ _ _ ((TauCeti.AlgebraicGeometry.pullbackIhomComparison E.obj φ).app
        (𝟙_ X.Modules)) hIsoApp ≪≫
      (ihom ((Scheme.Modules.pullback φ).obj L.obj)).mapIso
        (Scheme.Modules.pullbackObjUnitIso φ) ≪≫
      eqToIso (congrArg (fun M : Y.Modules ↦ (ihom M).obj (𝟙_ Y.Modules))
        (InvertibleSheaf.pullback_obj_obj φ L).symm) ≪≫
      eqToIso (InvertibleSheaf.dual_obj_eq_ihom ((InvertibleSheaf.pullback φ).obj L)).symm)

private lemma invertiblePullbackSectionLE_eq_pullbackSectionsLE {A B : Scheme.{u}}
    (φ : A ⟶ B) (L : InvertibleSheaf B) (s : Γ(L.obj, ⊤)) :
    invertiblePullbackSectionLE φ L ⊤ ⊤ φ.preimage_top.ge s =
      (eqToIso (InvertibleSheaf.pullback_obj_obj φ L)).inv.app ⊤
        (φ.pullbackSectionsLE L.obj ⊤ ⊤ φ.preimage_top.ge s) := by
  rw [invertiblePullbackSectionLE_eq_res, invertiblePullbackSection_def,
    Scheme.Hom.pullbackSectionsLE_apply]
  have hnat :=
    ((eqToIso (InvertibleSheaf.pullback_obj_obj φ L)).inv).mapPresheaf.naturality_apply
      (homOfLE φ.preimage_top.ge).op (φ.pullbackSections L.obj ⊤ s)
  exact hnat.symm

private lemma pullbackDualIso_hom_dualEvaluationHom {X Y : Scheme.{u}} (φ : Y ⟶ X)
    (B : InvertibleSheaf X) (s : Γ(B.obj, ⊤)) :
    (ArchContinuousMetric.pullbackDualIso φ B).hom.hom ≫
        ((InvertibleSheaf.pullback φ).obj B).dualEvaluationHom
          (invertiblePullbackSectionLE φ B ⊤ ⊤ φ.preimage_top.ge s) =
      eqToHom (InvertibleSheaf.pullback_obj_obj φ B.dual) ≫
        (Scheme.Modules.pullback φ).map (B.dualEvaluationHom s) ≫
        (Scheme.Modules.pullbackObjUnitIso φ).hom := by
  let B' := (InvertibleSheaf.pullback φ).obj B
  let s' := invertiblePullbackSectionLE φ B ⊤ ⊤ φ.preimage_top.ge s
  have hs' : (show 𝟙_ Y.Modules ⟶ B'.obj from B'.obj.unitHomEquivTop.symm s') =
      (Scheme.Modules.pullbackObjUnitIso φ).inv ≫
        (Scheme.Modules.pullback φ).map
          (show 𝟙_ X.Modules ⟶ B.obj from B.obj.unitHomEquivTop.symm s) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj φ B).symm := by
    apply B'.obj.unitHomEquivTop.injective
    erw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_apply]
    change s' = ((Scheme.Modules.pullbackObjUnitIso φ).inv ≫
        (Scheme.Modules.pullback φ).map
          (show 𝟙_ X.Modules ⟶ B.obj from B.obj.unitHomEquivTop.symm s) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj φ B).symm).app ⊤ (1 : Γ(Y, ⊤))
    have h_app_eq : ((Scheme.Modules.pullbackObjUnitIso φ).inv ≫
          (Scheme.Modules.pullback φ).map
            (show 𝟙_ X.Modules ⟶ B.obj from B.obj.unitHomEquivTop.symm s) ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj φ B).symm).app ⊤ (1 : Γ(Y, ⊤)) =
        (eqToHom (InvertibleSheaf.pullback_obj_obj φ B).symm).app ⊤
          (((Scheme.Modules.pullback φ).map
              (show 𝟙_ X.Modules ⟶ B.obj from B.obj.unitHomEquivTop.symm s)).app ⊤
            (φ.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤)))) := by
      rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
      exact congrArg (fun z ↦ (eqToHom (InvertibleSheaf.pullback_obj_obj φ B).symm).app ⊤
        (((Scheme.Modules.pullback φ).map
            (show 𝟙_ X.Modules ⟶ B.obj from B.obj.unitHomEquivTop.symm s)).app ⊤ z))
        (Scheme.Hom.pullbackObjUnitIso_inv_app_one φ)
    rw [h_app_eq]
    have hnat := Scheme.Hom.pullbackSections_naturality φ (𝟙_ X.Modules) ⊤
      (show 𝟙_ X.Modules ⟶ B.obj from B.obj.unitHomEquivTop.symm s) (1 : Γ(X, ⊤))
    have hpre : ((Scheme.Modules.pullback φ).map
          (show 𝟙_ X.Modules ⟶ B.obj from B.obj.unitHomEquivTop.symm s)).app ⊤
        (φ.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤))) =
        φ.pullbackSections B.obj ⊤ s := by
      erw [hnat]
      congr 1
      exact (Scheme.Modules.unitHomEquivTop_apply B.obj _).symm.trans
        (B.obj.unitHomEquivTop.apply_symm_apply s)
    rw [hpre]
    dsimp only [s', B']
    rw [invertiblePullbackSectionLE_eq_pullbackSectionsLE]
    simp only [eqToIso.inv]
    congr 1
    rw [← Scheme.Hom.pullbackSectionsLE_self φ B.obj ⊤ s]
    rfl
  rw [InvertibleSheaf.dualEvaluationHom_def B' s',
    InvertibleSheaf.dualEvaluationHom_def B s, Scheme.Modules.dualHomUnitEquiv_symm_apply,
    Scheme.Modules.dualHomUnitEquiv_symm_apply]
  erw [hs']
  have hev := Scheme.Hom.pullback_map_evaluation_comp_pullbackObjUnitIso_hom φ B.obj
    (show 𝟙_ X.Modules ⟶ B.obj from B.obj.unitHomEquivTop.symm s)
  dsimp only [ArchContinuousMetric.pullbackDualIso]
  simp only [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom, eqToIso.hom,
    Functor.mapIso_hom, asIso_hom, Functor.map_comp, Category.assoc]
  refine congrArg (eqToHom (InvertibleSheaf.pullback_obj_obj φ B.dual) ≫ ·) ?_
  rw [← Category.assoc
      (eqToHom (InvertibleSheaf.dual_obj_eq_ihom ((InvertibleSheaf.pullback φ).obj B)).symm)
      (eqToHom (InvertibleSheaf.dual_obj_eq_ihom B')) _,
    eqToHom_trans, eqToHom_refl, Category.id_comp]
  have h_subst : ∀ {M₁ M₂ : Y.Modules} (heq : M₁ = M₂) (f : 𝟙_ Y.Modules ⟶ M₁),
      eqToHom (congrArg (fun M : Y.Modules ↦ (ihom M).obj (𝟙_ Y.Modules)) heq) ≫
          (λ_ ((ihom M₂).obj (𝟙_ Y.Modules))).inv ≫
          (f ≫ eqToHom heq) ▷ (ihom M₂).obj (𝟙_ Y.Modules) ≫
          (ihom.ev M₂).app (𝟙_ Y.Modules) =
        (λ_ ((ihom M₁).obj (𝟙_ Y.Modules))).inv ≫
          f ▷ (ihom M₁).obj (𝟙_ Y.Modules) ≫ (ihom.ev M₁).app (𝟙_ Y.Modules) := by
    rintro M₁ _ rfl f; simp
  rw [← Category.assoc (Scheme.Modules.pullbackObjUnitIso φ).inv _
      (eqToHom (InvertibleSheaf.pullback_obj_obj φ B).symm),
    h_subst (InvertibleSheaf.pullback_obj_obj φ B).symm
      ((Scheme.Modules.pullbackObjUnitIso φ).inv ≫
        (Scheme.Modules.pullback φ).map
          (show 𝟙_ X.Modules ⟶ B.obj from B.obj.unitHomEquivTop.symm s))]
  erw [← hev]
  simp only [Functor.map_comp, Category.assoc]

private noncomputable def tensorProductCongrRightViaObjIso {Y : Scheme.{u}}
    (M K K' : InvertibleSheaf Y) (e : K ≅ K') :
    M.tensorProduct K ≅ M.tensorProduct K' :=
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y)
    (InvertibleSheaf.tensorProductObjIso M K ≪≫
      whiskerLeftIso M.obj ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y).ι.mapIso e) ≪≫
      (InvertibleSheaf.tensorProductObjIso M K').symm)

/-- Canonical isomorphism `fiberLineBundle R K (M ⊗ B⁻¹) ≅ (fiberLineBundle R K M) ⊗
(fiberLineBundle R K B)⁻¹`. -/
noncomputable def fiberTensorDualIso (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (M B : InvertibleSheaf X) :
    fiberLineBundle R K (M.tensorProduct B.dual) ≅
      (fiberLineBundle R K M).tensorProduct (fiberLineBundle R K B).dual :=
  ArchContinuousMetric.pullbackTensorProductIso (fiberProjection X R K) M B.dual ≪≫
    tensorProductCongrRightViaObjIso (fiberLineBundle R K M)
      ((InvertibleSheaf.pullback (fiberProjection X R K)).obj B.dual)
      (fiberLineBundle R K B).dual
      (ArchContinuousMetric.pullbackDualIso (fiberProjection X R K) B)

end PullbackDual

/-! ### 2. Cartier Exact Sequence and Pointwise Norm Identities -/

section CartierSequence

variable {X : Scheme.{u}}

/-- Canonical `Spec (.of R)`-scheme structure on the closed subscheme `I.subscheme` induced by
`I.subschemeι : I.subscheme ⟶ X`. -/
@[instance_reducible] noncomputable def idealSubschemeOver {R : Type u} [CommRing R]
    [Scheme.Over X (Spec (.of R))] (I : X.IdealSheafData) :
    Scheme.Over I.subscheme (Spec (.of R)) :=
  ⟨I.subschemeι ≫ (X ↘ Spec (.of R))⟩

/-- With `idealSubschemeOver`, `I.subschemeι` is a morphism over `Spec (.of R)`. -/
theorem isOver_idealSubschemeι {R : Type u} [CommRing R] [Scheme.Over X (Spec (.of R))]
    (I : X.IdealSheafData) :
    let _ : Scheme.Over I.subscheme (Spec (.of R)) := idealSubschemeOver I
    Scheme.Hom.IsOver I.subschemeι (Spec (.of R)) := by
  let _ : Scheme.Over I.subscheme (Spec (.of R)) := idealSubschemeOver I
  exact ⟨rfl⟩

/-- Multiplication-by-`s` sheaf morphism `(M ⊗ B⁻¹) ⟶ M` induced by `B.dualEvaluationHom s`. -/
@[expose] noncomputable def mulBySectionHom (M B : InvertibleSheaf X) (s : Γ(B.obj, ⊤)) :
    (M.tensorProduct B.dual).obj ⟶ M.obj :=
  (InvertibleSheaf.tensorProductObjIso M B.dual).hom ≫
    (M.obj ◁ B.dualEvaluationHom s) ≫ (ρ_ M.obj).hom

/-- Canonical restriction morphism `M ⟶ i_* i^* M` along a closed subscheme `I`. -/
@[expose] noncomputable def resToDivisorHom (M : InvertibleSheaf X) (I : X.IdealSheafData) :
    M.obj ⟶ (Scheme.Modules.pushforward I.subschemeι).obj
      ((InvertibleSheaf.pullback I.subschemeι).obj M).obj :=
  (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app M.obj

/-- Global-section multiplication-by-`s` linear map `Γ(X, M ⊗ B⁻¹) →ₗ[Γ(X, ⊤)] Γ(X, M)`. -/
@[expose] noncomputable def mulBySectionTop (M B : InvertibleSheaf X) (s : Γ(B.obj, ⊤)) :
    Γ((M.tensorProduct B.dual).obj, ⊤) →ₗ[Γ(X, ⊤)] Γ(M.obj, ⊤) :=
  ((Scheme.Modules.sectionsFunctor ⊤).map (mulBySectionHom M B s)).hom

/-- Global-section restriction semilinear map `Γ(X, M) →ₛₗ[i^#] Γ(D, M|_D)`. -/
@[expose] noncomputable def resToDivisorTop (M : InvertibleSheaf X) (I : X.IdealSheafData) :
    Γ(M.obj, ⊤) →ₛₗ[(I.subschemeι.appLE ⊤ ⊤ I.subschemeι.preimage_top.ge).hom]
      Γ(((InvertibleSheaf.pullback I.subschemeι).obj M).obj, ⊤) where
  toFun u := invertiblePullbackSectionLE I.subschemeι M ⊤ ⊤ I.subschemeι.preimage_top.ge u
  map_add' := invertiblePullbackSectionLE_add I.subschemeι M ⊤ ⊤ _
  map_smul' r u := by
    rw [invertiblePullbackSectionLE_smul]

/-- Evaluation of `mulBySectionTop` on a global section `t`. -/
@[simp] theorem mulBySectionTop_apply (M B : InvertibleSheaf X) (s : Γ(B.obj, ⊤))
    (t : Γ((M.tensorProduct B.dual).obj, ⊤)) :
    mulBySectionTop M B s t = (mulBySectionHom M B s).app ⊤ t := by
  dsimp only [mulBySectionTop]
  rw [Scheme.Modules.sectionsFunctor_map]
  rfl

/-- Evaluation of `resToDivisorTop` on a global section `u`. -/
@[simp] theorem resToDivisorTop_apply (M : InvertibleSheaf X) (I : X.IdealSheafData)
    (u : Γ(M.obj, ⊤)) :
    resToDivisorTop M I u =
      invertiblePullbackSectionLE I.subschemeι M ⊤ ⊤ I.subschemeι.preimage_top.ge u := rfl

/-- Evaluation of `mulBySectionHom M B s` on pure tensors `tmulSection M B.dual U u β`. -/
theorem mulBySectionHom_app_tmulSection (M B : InvertibleSheaf X) (s : Γ(B.obj, ⊤))
    (U : X.Opens) (u : Γ(M.obj, U)) (β : Γ(B.dual.obj, U)) :
    (mulBySectionHom M B s).app U (InvertibleSheaf.tmulSection M B.dual U u β) =
      (show Γ(X, U) from (B.dualEvaluationHom s).app U β) • u := by
  dsimp only [mulBySectionHom]
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
    CategoryTheory.comp_apply, InvertibleSheaf.tensorProductObjIso_hom_app_tmulSection,
    ← Scheme.Modules.tmulRight_apply, Scheme.Modules.whiskerLeft_app_tmulRight]
  erw [Scheme.Modules.rightUnitor_hom_app_tmulRight]

private theorem dualEvaluationHom_app_injective (B : InvertibleSheaf X) {s : Γ(B.obj, ⊤)}
    (hs : B.IsRegularSection s) (U : X.Opens) :
    Function.Injective ((B.dualEvaluationHom s).app U) := by
  have : Mono (B.dualEvaluationHom s) := B.isRegularSection_iff.mp hs
  intro β₁ β₂ h
  have h_fac (β : Γ(B.dual.obj, U)) : (B.dualEvaluationHom s).app U β =
      (B.dualEvaluationHom s).imageIdealSheaf.sheafι.app U
        ((B.dualEvaluationHom s).imageIdealSheafIso.hom.app U β) := by
    change _ = ((B.dualEvaluationHom s).imageIdealSheafIso.hom ≫
      (B.dualEvaluationHom s).imageIdealSheaf.sheafι).app U β
    rw [Scheme.Modules.Hom.imageIdealSheafIso_hom_ι]
  rw [h_fac β₁, h_fac β₂] at h
  have hinj1 := ((B.dualEvaluationHom s).imageIdealSheaf.sheafι_app_injective U) h
  exact (ConcreteCategory.bijective_of_isIso
    ((B.dualEvaluationHom s).imageIdealSheafIso.hom.app U)).1 hinj1

private lemma local_pure_tensor_of_trivialization (M B : InvertibleSheaf X) {U : X.Opens}
    (t : Γ((M.tensorProduct B.dual).obj, U)) {x : X} (hx : x ∈ U) :
    ∃ (W : X.Opens) (_ : x ∈ W) (hWU : W ≤ U) (e : Γ(M.obj, W)) (β : Γ(B.dual.obj, W)),
      W ≤ M.obj.nonvanishingLocus e ∧
        (M.tensorProduct B.dual).obj.presheaf.map (homOfLE hWU).op t =
          InvertibleSheaf.tmulSection M B.dual W e β := by
  obtain ⟨V₁, e₁, hx₁, he₁⟩ := ArchContinuousMetric.exists_local_nonvanishing_section M x
  obtain ⟨V₂, f₂, hx₂, hf₂⟩ := ArchContinuousMetric.exists_local_nonvanishing_section B.dual x
  let W : X.Opens := U ⊓ V₁ ⊓ V₂
  have hWU : W ≤ U := inf_le_left.trans inf_le_left
  let e : Γ(M.obj, W) := M.obj.presheaf.map (homOfLE (inf_le_left.trans inf_le_right)).op e₁
  let f : Γ(B.dual.obj, W) := B.dual.obj.presheaf.map (homOfLE inf_le_right).op f₂
  have he : W ≤ M.obj.nonvanishingLocus e := by
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact le_inf le_rfl ((inf_le_left.trans inf_le_right).trans he₁)
  have hf : W ≤ B.dual.obj.nonvanishingLocus f := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl (inf_le_right.trans hf₂)
  have hef : W ≤ (M.tensorProduct B.dual).obj.nonvanishingLocus
      (InvertibleSheaf.tmulSection M B.dual W e f) := by
    rw [InvertibleSheaf.nonvanishingLocus_tmulSection]; exact le_inf he hf
  obtain ⟨a, ha⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hef
    ((M.tensorProduct B.dual).obj.presheaf.map (homOfLE hWU).op t)
  refine ⟨W, ⟨⟨hx, hx₁⟩, hx₂⟩, hWU, e, a • f, he, ?_⟩
  rw [← ha, InvertibleSheaf.tmulSection_smul_right]

/-- When `B.IsRegularSection s`, multiplication by `s` is injective on sections over any open
`U`. -/
theorem injective_mulBySectionHom_app (M B : InvertibleSheaf X) {s : Γ(B.obj, ⊤)}
    (hs : B.IsRegularSection s) (U : X.Opens) :
    Function.Injective ((mulBySectionHom M B s).app U) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let F := (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).obj (M.tensorProduct B.dual).obj
  apply TopCat.Presheaf.section_ext F U t 0
  intro x hx
  obtain ⟨W, hxW, hWU, e, β, he, hres⟩ := local_pure_tensor_of_trivialization M B t hx
  have hmul : (show Γ(X, W) from (B.dualEvaluationHom s).app W β) • e = 0 := by
    have hnat := (mulBySectionHom M B s).mapPresheaf.naturality_apply (homOfLE hWU).op t
    simp only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op] at hnat
    rw [← mulBySectionHom_app_tmulSection M B s W e β, ← hres, hnat, ht, map_zero]
  have h0 : (B.dualEvaluationHom s).app W β = 0 :=
    Scheme.Modules.injective_smul_of_le_nonvanishingLocus he (hmul.trans (zero_smul _ _).symm)
  have hβ : β = 0 := dualEvaluationHom_app_injective B hs W (h0.trans (map_zero _).symm)
  rw [hβ, InvertibleSheaf.tmulSection_zero_right] at hres
  refine TopCat.Presheaf.germ_ext F.obj W hxW (homOfLE hWU) (homOfLE hWU) ?_
  change (M.tensorProduct B.dual).obj.presheaf.map (homOfLE hWU).op t =
    (M.tensorProduct B.dual).obj.presheaf.map (homOfLE hWU).op 0
  rw [hres, map_zero]

/-- When `B.IsRegularSection s`, `mulBySectionHom M B s` is a monomorphism. -/
theorem mono_mulBySectionHom (M B : InvertibleSheaf X) {s : Γ(B.obj, ⊤)}
    (hs : B.IsRegularSection s) : Mono (mulBySectionHom M B s) := by
  have : Mono (B.dualEvaluationHom s) := B.isRegularSection_iff.mp hs
  have h_fac : mulBySectionHom M B s =
      (InvertibleSheaf.tensorProductObjIso M B.dual).hom ≫
        (M.obj ◁ (B.dualEvaluationHom s).imageIdealSheafIso.hom) ≫
        (M.obj ◁ (B.dualEvaluationHom s).imageIdealSheaf.sheafι) ≫ (ρ_ M.obj).hom := by
    dsimp only [mulBySectionHom]
    refine (congrArg (fun k ↦ (InvertibleSheaf.tensorProductObjIso M B.dual).hom ≫
        (M.obj ◁ k) ≫ (ρ_ M.obj).hom)
      (Scheme.Modules.Hom.imageIdealSheafIso_hom_ι (B.dualEvaluationHom s)).symm).trans ?_
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h_fac]
  have : Mono (M.obj ◁ (B.dualEvaluationHom s).imageIdealSheaf.sheafι) :=
    ((B.dualEvaluationHom s).imageIdealSheaf.shortExact_tensor_toPushforwardSubscheme M.obj).mono_f
  exact mono_comp _ _

/-- When `B.IsRegularSection s`, `mulBySectionTop M B s` is injective on global sections. -/
theorem injective_mulBySectionTop (M B : InvertibleSheaf X) {s : Γ(B.obj, ⊤)}
    (hs : B.IsRegularSection s) : Function.Injective (mulBySectionTop M B s) :=
  injective_mulBySectionHom_app M B hs ⊤

/-- Composition `resToDivisorTop ∘ mulBySectionTop = 0` along `D = V(B.zeroLocusIdealSheaf s)`. -/
theorem resToDivisorTop_comp_mulBySectionTop (M B : InvertibleSheaf X) (s : Γ(B.obj, ⊤))
    (t : Γ((M.tensorProduct B.dual).obj, ⊤)) :
    resToDivisorTop M (B.zeroLocusIdealSheaf s) (mulBySectionTop M B s t) = 0 := by
  let I := B.zeroLocusIdealSheaf s
  let F := (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf I.subscheme).obj
    ((InvertibleSheaf.pullback I.subschemeι).obj M).obj
  apply TopCat.Presheaf.section_ext F ⊤ _ 0
  intro y _
  obtain ⟨W, hyW, hWtop, e, β, _, hres⟩ :=
    local_pure_tensor_of_trivialization M B t (Opens.mem_top (I.subschemeι y))
  let r : Γ(X, W) := (B.dualEvaluationHom s).app W β
  have hres_mul : M.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (mulBySectionTop M B s t) =
      r • e := by
    have hnat := (mulBySectionHom M B s).mapPresheaf.naturality_apply (homOfLE hWtop).op t
    refine Eq.trans hnat.symm ?_
    change (mulBySectionHom M B s).app W
        ((M.tensorProduct B.dual).obj.presheaf.map (homOfLE hWtop).op t) = _
    rw [hres]
    exact mulBySectionHom_app_tmulSection M B s W e β
  have hr_mem : r ∈ I.sections W := by
    dsimp only [I]
    rw [B.zeroLocusIdealSheaf_def s]
    exact (B.dualEvaluationHom s).app_mem_imageIdealSheaf_sections W β
  have hr_zero : I.subschemeι.app W r = 0 := I.mem_sections_iff.mp hr_mem
  refine TopCat.Presheaf.germ_ext F.obj (I.subschemeι ⁻¹ᵁ W) hyW
    (homOfLE le_top) (homOfLE le_top) ?_
  change ((InvertibleSheaf.pullback I.subschemeι).obj M).obj.presheaf.map
      (homOfLE (le_top : I.subschemeι ⁻¹ᵁ W ≤ ⊤)).op
      (resToDivisorTop M I (mulBySectionTop M B s t)) =
    ((InvertibleSheaf.pullback I.subschemeι).obj M).obj.presheaf.map
      (homOfLE (le_top : I.subschemeι ⁻¹ᵁ W ≤ ⊤)).op 0
  rw [map_zero, resToDivisorTop, LinearMap.coe_mk, AddHom.coe_mk,
    invertiblePullbackSectionLE_eq_res, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← op_comp, homOfLE_comp, ← invertiblePullbackSectionLE_eq_res]
  change invertiblePullbackSectionLE I.subschemeι M ⊤ (I.subschemeι ⁻¹ᵁ W)
      ((Opens.map I.subschemeι.base).monotone (le_top : W ≤ ⊤)) (mulBySectionTop M B s t) = 0
  have h1 : invertiblePullbackSectionLE I.subschemeι M ⊤ (I.subschemeι ⁻¹ᵁ W)
      ((Opens.map I.subschemeι.base).monotone (le_top : W ≤ ⊤)) (mulBySectionTop M B s t) =
      invertiblePullbackSectionLE I.subschemeι M W (I.subschemeι ⁻¹ᵁ W) le_rfl
        (M.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (mulBySectionTop M B s t)) :=
    (invertiblePullbackSectionLE_map I.subschemeι M ⊤ (I.subschemeι ⁻¹ᵁ W) _
      (homOfLE (le_top : W ≤ ⊤)) le_rfl _).symm
  rw [h1, hres_mul, invertiblePullbackSectionLE_smul]
  have hzero_app : I.subschemeι.appLE W (I.subschemeι ⁻¹ᵁ W) le_rfl r = 0 := by
    simpa [Scheme.Hom.appLE] using hr_zero
  rw [hzero_app, zero_smul]

/-- Exactness in the middle of the Cartier multiplication sequence on global sections: for any
regular section `s`, a global section `u : Γ(M.obj, ⊤)` is divisible by `s` iff its restriction to
`D = V(B.zeroLocusIdealSheaf s)` vanishes. -/
theorem mem_range_mulBySectionTop_iff_resToDivisorTop_eq_zero (M B : InvertibleSheaf X)
    {s : Γ(B.obj, ⊤)} (hs : B.IsRegularSection s) (u : Γ(M.obj, ⊤)) :
    u ∈ Set.range (mulBySectionTop M B s) ↔
      resToDivisorTop M (B.zeroLocusIdealSheaf s) u = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    exact resToDivisorTop_comp_mulBySectionTop M B s t
  · intro hu
    let I := B.zeroLocusIdealSheaf s
    have : Mono (B.dualEvaluationHom s) := B.isRegularSection_iff.mp hs
    have hex : ∀ x : X, ∃ (V : X.Opens) (_ : x ∈ V) (t_V : Γ((M.tensorProduct B.dual).obj, V)),
        (mulBySectionHom M B s).app V t_V = M.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op u := by
      intro x
      obtain ⟨V, e, hxV, he⟩ := ArchContinuousMetric.exists_local_nonvanishing_section M x
      obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus he
        (M.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op u)
      dsimp only at hr
      have hres_u : invertiblePullbackSectionLE I.subschemeι M V (I.subschemeι ⁻¹ᵁ V) le_rfl
          (r • e) = 0 := by
        rw [hr, invertiblePullbackSectionLE_map I.subschemeι M ⊤ (I.subschemeι ⁻¹ᵁ V)
          ((Opens.map I.subschemeι.base).monotone (le_top : V ≤ ⊤))
          (homOfLE (le_top : V ≤ ⊤)) le_rfl u,
          invertiblePullbackSectionLE_eq_res]
        have hu_le : invertiblePullbackSectionLE I.subschemeι M ⊤ ⊤
            I.subschemeι.preimage_top.ge u = 0 := hu
        rw [invertiblePullbackSectionLE_eq_res] at hu_le
        have hu_res := congrArg (((InvertibleSheaf.pullback I.subschemeι).obj M).obj.presheaf.map
          (homOfLE (le_top : I.subschemeι ⁻¹ᵁ V ≤ ⊤)).op) hu_le
        rw [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at hu_res
        exact hu_res
      rw [invertiblePullbackSectionLE_smul] at hres_u
      have hnv : I.subschemeι ⁻¹ᵁ V ≤
          ((InvertibleSheaf.pullback I.subschemeι).obj M).obj.nonvanishingLocus
            (invertiblePullbackSectionLE I.subschemeι M V (I.subschemeι ⁻¹ᵁ V) le_rfl e) := by
        rw [nonvanishingLocus_invertiblePullbackSectionLE]
        exact le_inf le_rfl ((Opens.map I.subschemeι.base).monotone he)
      have hr0 : I.subschemeι.appLE V (I.subschemeι ⁻¹ᵁ V) le_rfl r = 0 :=
        Scheme.Modules.injective_smul_of_le_nonvanishingLocus hnv
          (hres_u.trans (zero_smul _ _).symm)
      have hr_sec : r ∈ I.sections V :=
        I.mem_sections_iff.mpr (by simpa [Scheme.Hom.appLE] using hr0)
      rw [show I = (B.dualEvaluationHom s).imageIdealSheaf from B.zeroLocusIdealSheaf_def s,
        Scheme.Modules.Hom.imageIdealSheaf_sections, Scheme.Modules.Hom.mem_imageIdeal] at hr_sec
      obtain ⟨β, hβ⟩ := hr_sec
      refine ⟨V, hxV, InvertibleSheaf.tmulSection M B.dual V e β, ?_⟩
      rw [mulBySectionHom_app_tmulSection, hβ, hr]
    choose V hxV t_V ht_V using hex
    have hcov : ⨆ x : X, V x = ⊤ := eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxV x⟩
    let F := (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).obj (M.tensorProduct B.dual).obj
    have hcompat : TopCat.Presheaf.IsCompatible F.obj V t_V := by
      intro x y
      apply injective_mulBySectionHom_app M B hs (V x ⊓ V y)
      have hnx := (mulBySectionHom M B s).mapPresheaf.naturality_apply
        (Opens.infLELeft (V x) (V y)).op (t_V x)
      have hny := (mulBySectionHom M B s).mapPresheaf.naturality_apply
        (Opens.infLERight (V x) (V y)).op (t_V y)
      simp only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op] at hnx hny
      change (mulBySectionHom M B s).app (V x ⊓ V y) (F.obj.map _ (t_V x)) =
        (mulBySectionHom M B s).app (V x ⊓ V y) (F.obj.map _ (t_V y))
      change (mulBySectionHom M B s).app (V x ⊓ V y)
          ((M.tensorProduct B.dual).obj.presheaf.map (Opens.infLELeft (V x) (V y)).op (t_V x)) =
        (mulBySectionHom M B s).app (V x ⊓ V y)
          ((M.tensorProduct B.dual).obj.presheaf.map (Opens.infLERight (V x) (V y)).op (t_V y))
      rw [hnx, hny]
      rw [ht_V x, ht_V y, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
        ← op_comp, ← op_comp]
      rfl
    obtain ⟨t, ht_glue, _⟩ := TopCat.Sheaf.existsUnique_gluing' F V ⊤
      (fun x ↦ homOfLE (le_top : V x ≤ ⊤)) hcov.ge t_V hcompat
    refine ⟨t, ?_⟩
    let FM := (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).obj M.obj
    apply TopCat.Presheaf.section_ext FM ⊤ _ u
    intro x _
    refine TopCat.Presheaf.germ_ext FM.obj (V x) (hxV x)
      (homOfLE (le_top : V x ≤ ⊤)) (homOfLE (le_top : V x ≤ ⊤)) ?_
    have hnat := (mulBySectionHom M B s).mapPresheaf.naturality_apply
      (homOfLE (le_top : V x ≤ ⊤)).op t
    simp only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op] at hnat
    change M.obj.presheaf.map (homOfLE (le_top : V x ≤ ⊤)).op ((mulBySectionHom M B s).app ⊤ t) =
      M.obj.presheaf.map (homOfLE (le_top : V x ≤ ⊤)).op u
    have hglue_x : (M.tensorProduct B.dual).obj.presheaf.map
        (homOfLE (le_top : V x ≤ ⊤)).op t = t_V x := ht_glue x
    rw [← hnat, hglue_x, ht_V x]

private lemma dualPairScalar_eq_dualEvaluationHom_top (B : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(B.obj, ⊤)) (β : Γ(B.dual.obj, U)) :
    (show Γ(X, U) from (B.dualEvaluationHom s).app U β) =
      ArchContinuousMetric.dualPairScalar B U
        (B.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) β := by
  rw [ArchContinuousMetric.dualPairScalar_def]
  change (B.dualEvaluationHom s).app U β =
    ((InvertibleSheaf.tensorProductObjIso B B.dual).hom ≫
      (B.obj ◁ eqToHom (InvertibleSheaf.dual_obj B)) ≫
      (ihom.ev B.obj).app (𝟙_ X.Modules)).app U _
  rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
    InvertibleSheaf.tensorProductObjIso_hom_app_tmulSection]
  have hev : ((B.obj ◁ eqToHom (InvertibleSheaf.dual_obj B)) ≫
        (ihom.ev B.obj).app (𝟙_ X.Modules)).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) B.obj B.dual.obj
          (B.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s ⊗ₜ β)) =
      ((ihom.ev B.obj).app (𝟙_ X.Modules)).app U
        (Scheme.Modules.tmulRight B.obj ((eqToHom (InvertibleSheaf.dual_obj_eq_ihom B)).app U β)
          (B.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s)) := by
    have heq : (B.obj ◁ eqToHom (InvertibleSheaf.dual_obj B)) ≫
          (ihom.ev B.obj).app (𝟙_ X.Modules) =
        (B.obj ◁ eqToHom (InvertibleSheaf.dual_obj_eq_ihom B)) ≫
          (ihom.ev B.obj).app (𝟙_ X.Modules) := rfl
    rw [heq, ← Scheme.Modules.tmulRight_apply]
    erw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
    exact congrArg (((ihom.ev B.obj).app (𝟙_ X.Modules)).app U)
      (Scheme.Modules.whiskerLeft_app_tmulRight B.obj
        (eqToHom (InvertibleSheaf.dual_obj_eq_ihom B)) β
        (B.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s))
  rw [hev, InvertibleSheaf.dualEvaluationHom_def, Scheme.Modules.dualHomUnitEquiv_symm_apply]
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
  rw [Scheme.Modules.tmulRight_apply]
  let β' : Γ((ihom B.obj).obj (𝟙_ X.Modules), U) :=
    (eqToHom (InvertibleSheaf.dual_obj_eq_ihom B)).app U β
  let sHom : 𝟙_ X.Modules ⟶ B.obj := B.obj.unitHomEquivTop.symm s
  change ((ihom.ev B.obj).app (𝟙_ X.Modules)).app U
      (Scheme.Modules.Hom.app (sHom ▷ (ihom B.obj).obj (𝟙_ X.Modules)) U
        (((λ_ ((ihom B.obj).obj (𝟙_ X.Modules))).inv).app U β')) =
      ((ihom.ev B.obj).app (𝟙_ X.Modules)).app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) B.obj
          ((ihom B.obj).obj (𝟙_ X.Modules))
          (B.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s ⊗ₜ β'))
  congr 1
  have hlu := Functor.LaxMonoidal.left_unitality (Scheme.Modules.sectionsFunctor U)
    ((ihom B.obj).obj (𝟙_ X.Modules))
  have hlu_inv : (Scheme.Modules.sectionsFunctor U).map (λ_ ((ihom B.obj).obj (𝟙_ X.Modules))).inv =
      (λ_ _).inv ≫ (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) ▷ _) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (𝟙_ X.Modules) _ := by
    rw [Iso.eq_inv_comp, hlu]
    simp only [Category.assoc]
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have hlinv_app := congrArg (fun f ↦ f.hom β') hlu_inv
  simp only [ModuleCat.hom_comp, Scheme.Modules.sectionsFunctor_ε] at hlinv_app
  have hnat := Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.sectionsFunctor U)
    sHom ((ihom B.obj).obj (𝟙_ X.Modules))
  let oneU : ((Scheme.Modules.sectionsFunctor U).obj (𝟙_ X.Modules)) := (1 : Γ(X, U))
  let βU : ((Scheme.Modules.sectionsFunctor U).obj ((ihom B.obj).obj (𝟙_ X.Modules))) := β'
  have hnat_app := congrArg (fun f ↦ f.hom (oneU ⊗ₜ βU)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_app
  have h_s_one : sHom.app U (1 : Γ(X, U)) =
      B.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s := by
    change (B.obj.unitHomEquivTop.symm s).val.app (op U) (1 : Γ(X, U)) = _
    rw [B.obj.unitHomEquivTop_symm_val_app s U (1 : Γ(X, U)), one_smul]
    rfl
  change ((Scheme.Modules.sectionsFunctor U).map
      (sHom ▷ (ihom B.obj).obj (𝟙_ X.Modules))).hom
      (((Scheme.Modules.sectionsFunctor U).map (λ_ ((ihom B.obj).obj (𝟙_ X.Modules))).inv).hom β')
      = _
  rw [hlinv_app]
  change ((Scheme.Modules.sectionsFunctor U).map (sHom ▷ _)).hom
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (𝟙_ X.Modules) _
        (oneU ⊗ₜ βU)) = _
  rw [← hnat_app]
  congr 1
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply]
  exact congrArg (· ⊗ₜ βU) h_s_one

/-- Exact pointwise norm identity for `mulBySectionHom M B s` at every `p : X.Analytification K`:
`‖(mulBySectionHom M B s) t‖_M(p) = ‖t‖_{M ⊗ B⁻¹}(p) * ‖s‖_B(p)`. -/
theorem ArchContinuousMetric.norm_mulBySectionHom {K : Type u} [NormedField K]
    [Scheme.Over X (Spec (.of K))] (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K M) (m_B : ArchContinuousMetric K B)
    (U : X.Opens) (s : Γ(B.obj, ⊤)) (t : Γ((M.tensorProduct B.dual).obj, U))
    (p : X.Analytification K) :
    m_M.norm U ((mulBySectionHom M B s).app U t) p =
      (m_M.tensorProduct m_B.dual).norm U t p * m_B.norm ⊤ s p := by
  by_cases hpU : p.toScheme ∈ U
  · obtain ⟨W, hpW, hWU, e, β, _, hres⟩ := local_pure_tensor_of_trivialization M B t hpU
    have hmul_res : M.obj.presheaf.map (homOfLE hWU).op ((mulBySectionHom M B s).app U t) =
        (show Γ(X, W) from (B.dualEvaluationHom s).app W β) • e := by
      have hnat := (mulBySectionHom M B s).mapPresheaf.naturality_apply (homOfLE hWU).op t
      refine Eq.trans hnat.symm ?_
      change ((mulBySectionHom M B s).app W
          ((M.tensorProduct B.dual).obj.presheaf.map (homOfLE hWU).op t)) = _
      rw [hres]
      exact mulBySectionHom_app_tmulSection M B s W e β
    have hpair_eq : p.evalNorm W (show Γ(X, W) from (B.dualEvaluationHom s).app W β) =
        m_B.norm ⊤ s p * m_B.dual.norm W β p := by
      rw [dualPairScalar_eq_dualEvaluationHom_top,
        ← m_B.tensorProduct_dual_norm_tmulSection W
          (B.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s) β p,
        ArchContinuousMetric.tensorProduct_norm_tmulSection,
        m_B.norm_res (le_top : W ≤ ⊤) s p hpW]
    rw [← m_M.norm_res hWU _ p hpW, hmul_res, m_M.norm_smul, hpair_eq,
      ← (m_M.tensorProduct m_B.dual).norm_res hWU t p hpW, hres,
      ArchContinuousMetric.tensorProduct_norm_tmulSection]
    ring
  · rw [m_M.norm_of_notMem U _ p hpU, (m_M.tensorProduct m_B.dual).norm_of_notMem U t p hpU,
      zero_mul]

section FiberMultiplication

variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
  [Scheme.Over X (Spec (.of R))]

private lemma tensorProductCongrRight_hom_comp_tensorProductObjIso {Y : Scheme.{u}}
    (M K K' : InvertibleSheaf Y) (e : K ≅ K') :
    (tensorProductCongrRightViaObjIso M K K' e).hom.hom ≫
        (InvertibleSheaf.tensorProductObjIso M K').hom =
      (InvertibleSheaf.tensorProductObjIso M K).hom ≫ (M.obj ◁ e.hom.hom) := by
  change (InvertibleSheaf.tensorProductObjIso M K ≪≫
      whiskerLeftIso M.obj ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y).ι.mapIso e) ≪≫
      (InvertibleSheaf.tensorProductObjIso M K').symm).hom ≫
      (InvertibleSheaf.tensorProductObjIso M K').hom = _
  rw [Iso.trans_hom, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private lemma pullback_map_mulBySectionHom (M B : InvertibleSheaf X) (s : Γ(B.obj, ⊤))
    {Y : Scheme.{u}} (φ : Y ⟶ X) :
    (ArchContinuousMetric.pullbackTensorProductIso φ M B.dual).hom.hom ≫
      (tensorProductCongrRightViaObjIso ((InvertibleSheaf.pullback φ).obj M)
        ((InvertibleSheaf.pullback φ).obj B.dual) ((InvertibleSheaf.pullback φ).obj B).dual
        (ArchContinuousMetric.pullbackDualIso φ B)).hom.hom ≫
      mulBySectionHom ((InvertibleSheaf.pullback φ).obj M) ((InvertibleSheaf.pullback φ).obj B)
        (invertiblePullbackSectionLE φ B ⊤ ⊤ φ.preimage_top.ge s) =
      eqToHom (InvertibleSheaf.pullback_obj_obj φ (M.tensorProduct B.dual)) ≫
        (Scheme.Modules.pullback φ).map (mulBySectionHom M B s) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj φ M).symm := by
  have hcongr := tensorProductCongrRight_hom_comp_tensorProductObjIso
    ((InvertibleSheaf.pullback φ).obj M) ((InvertibleSheaf.pullback φ).obj B.dual)
    ((InvertibleSheaf.pullback φ).obj B).dual (ArchContinuousMetric.pullbackDualIso φ B)
  have hpb := ArchContinuousMetric.pullbackTensorProductIso_hom_hom φ M B.dual
  rw [Scheme.Modules.pullbackTensorLeftIso_hom_app] at hpb
  dsimp only [mulBySectionHom]
  rw [← Category.assoc (tensorProductCongrRightViaObjIso _ _ _ _).hom.hom
    (InvertibleSheaf.tensorProductObjIso _ _).hom _, hcongr, hpb]
  simp only [Category.assoc]
  refine congrArg (eqToHom (InvertibleSheaf.pullback_obj_obj φ (M.tensorProduct B.dual)) ≫ ·) ?_
  rw [← Category.assoc _ _ (ρ_ ((InvertibleSheaf.pullback φ).obj M).obj).hom]
  rw [← Category.assoc (InvertibleSheaf.tensorProductObjIso _ _).inv _ _, Iso.inv_hom_id,
    Category.id_comp, Category.assoc]
  rw [← Category.assoc (((InvertibleSheaf.pullback φ).obj M).obj ◁ _)
      (((InvertibleSheaf.pullback φ).obj M).obj ◁ _) _,
    ← MonoidalCategory.whiskerLeft_comp, pullbackDualIso_hom_dualEvaluationHom]
  rw [← Category.assoc (eqToHom _ ⊗ₘ eqToHom _) _ _]
  have h_ten : ∀ {M₁ M₂ B₁ B₂ : Y.Modules} (hM : M₁ = M₂) (hB : B₁ = B₂)
      (g : B₂ ⟶ 𝟙_ Y.Modules),
      (eqToHom hM.symm ⊗ₘ eqToHom hB.symm) ≫ (M₁ ◁ (eqToHom hB ≫ g)) =
        (M₂ ◁ g) ≫ (eqToHom hM.symm ▷ 𝟙_ Y.Modules) := by
    rintro M₁ _ B₁ _ rfl rfl g
    simp
  rw [h_ten (InvertibleSheaf.pullback_obj_obj φ M) (InvertibleSheaf.pullback_obj_obj φ B.dual)
      ((Scheme.Modules.pullback φ).map (B.dualEvaluationHom s) ≫
        (Scheme.Modules.pullbackObjUnitIso φ).hom), Category.assoc]
  have h_ru_eq : ∀ {M₁ M₂ : Y.Modules} (hM : M₁ = M₂),
      (eqToHom hM.symm ▷ 𝟙_ Y.Modules) ≫ (ρ_ M₁).hom = (ρ_ M₂).hom ≫ eqToHom hM.symm := by
    rintro M₁ _ rfl; simp
  rw [h_ru_eq (InvertibleSheaf.pullback_obj_obj φ M)]
  have hmid :
      (Scheme.Modules.pullback φ).map (InvertibleSheaf.tensorProductObjIso M B.dual).hom ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback φ) M.obj B.dual.obj ≫
        ((Scheme.Modules.pullback φ).obj M.obj ◁
          ((Scheme.Modules.pullback φ).map (B.dualEvaluationHom s) ≫
            (Scheme.Modules.pullbackObjUnitIso φ).hom)) ≫
        (ρ_ ((Scheme.Modules.pullback φ).obj M.obj)).hom =
      (Scheme.Modules.pullback φ).map
        ((InvertibleSheaf.tensorProductObjIso M B.dual).hom ≫
          (M.obj ◁ B.dualEvaluationHom s) ≫ (ρ_ M.obj).hom) := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [Functor.OplaxMonoidal.δ_natural_right_assoc]
    have hru := Functor.OplaxMonoidal.right_unitality (Scheme.Modules.pullback φ) M.obj
    have hru' : Functor.OplaxMonoidal.δ (Scheme.Modules.pullback φ) M.obj (𝟙_ X.Modules) ≫
        ((Scheme.Modules.pullback φ).obj M.obj ◁ (Scheme.Modules.pullbackObjUnitIso φ).hom) ≫
          (ρ_ ((Scheme.Modules.pullback φ).obj M.obj)).hom =
        (Scheme.Modules.pullback φ).map (ρ_ M.obj).hom := by
      have hη := Scheme.Modules.pullback_η φ
      have hru2 := congrArg ((Scheme.Modules.pullback φ).map (ρ_ M.obj).hom ≫ ·) hru
      simp only [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp] at hru2
      have hru3 := congrArg (· ≫ (ρ_ ((Scheme.Modules.pullback φ).obj M.obj)).hom) hru2.symm
      simpa only [← hη, Category.assoc, Iso.inv_hom_id, Category.comp_id] using hru3
    rw [hru', ← Functor.map_comp, ← Functor.map_comp]
  simp only [← Category.assoc] at hmid ⊢
  exact congrArg (· ≫ eqToHom (InvertibleSheaf.pullback_obj_obj φ M).symm) hmid

/-- `fiberSection` intertwines `mulBySectionTop` over `X` with `mulBySectionTop` on the fiber
`baseChangeScheme X R K` via `fiberTensorDualIso`. -/
theorem fiberSection_mulBySectionTop (M B : InvertibleSheaf X) (s : Γ(B.obj, ⊤))
    (a : Γ((M.tensorProduct B.dual).obj, ⊤)) :
    fiberSection R K M (mulBySectionTop M B s a) =
      mulBySectionTop (fiberLineBundle R K M) (fiberLineBundle R K B) (fiberSection R K B s)
        ((fiberTensorDualIso R K M B).hom.hom.app ⊤
          (fiberSection R K (M.tensorProduct B.dual) a)) := by
  let φ := fiberProjection X R K
  have hmor := pullback_map_mulBySectionHom M B s φ
  have happ := congrArg (fun f ↦ f.app ⊤ (invertiblePullbackSectionLE φ (M.tensorProduct B.dual)
    ⊤ ⊤ φ.preimage_top.ge a)) hmor
  have harg : (eqToHom (InvertibleSheaf.pullback_obj_obj φ (M.tensorProduct B.dual))).app ⊤
      (invertiblePullbackSectionLE φ (M.tensorProduct B.dual) ⊤ ⊤ φ.preimage_top.ge a) =
      φ.pullbackSectionsLE (M.tensorProduct B.dual).obj ⊤ ⊤ φ.preimage_top.ge a := by
    rw [invertiblePullbackSectionLE_eq_pullbackSectionsLE]
    simp only [eqToIso.inv]
    change (eqToHom (InvertibleSheaf.pullback_obj_obj φ (M.tensorProduct B.dual)).symm ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj φ (M.tensorProduct B.dual))).app ⊤ _ = _
    rw [eqToHom_trans, eqToHom_refl, Scheme.Modules.Hom.id_app]
    rfl
  have hnat := Scheme.Hom.pullbackSectionsLE_naturality φ (M.tensorProduct B.dual).obj ⊤ ⊤
    φ.preimage_top.ge (mulBySectionHom M B s) a
  rw [fiberSection_def, fiberSection_def, fiberSection_def]
  dsimp only [fiberTensorDualIso]
  change invertiblePullbackSectionLE φ M ⊤ ⊤ φ.preimage_top.ge (mulBySectionTop M B s a) =
    mulBySectionTop ((InvertibleSheaf.pullback φ).obj M) ((InvertibleSheaf.pullback φ).obj B)
      (invertiblePullbackSectionLE φ B ⊤ ⊤ φ.preimage_top.ge s)
      ((ArchContinuousMetric.pullbackTensorProductIso φ M B.dual ≪≫
        tensorProductCongrRightViaObjIso ((InvertibleSheaf.pullback φ).obj M)
          ((InvertibleSheaf.pullback φ).obj B.dual)
          ((InvertibleSheaf.pullback φ).obj B).dual
          (ArchContinuousMetric.pullbackDualIso φ B)).hom.hom.app ⊤
        (invertiblePullbackSectionLE φ (M.tensorProduct B.dual) ⊤ ⊤ φ.preimage_top.ge a))
  rw [mulBySectionTop_apply, mulBySectionTop_apply]
  rw [invertiblePullbackSectionLE_eq_pullbackSectionsLE]
  simp only [eqToIso.inv]
  change (eqToHom (InvertibleSheaf.pullback_obj_obj φ M).symm).app ⊤
      (φ.pullbackSectionsLE M.obj ⊤ ⊤ φ.preimage_top.ge
        ((mulBySectionHom M B s).app ⊤ a)) =
    (mulBySectionHom ((InvertibleSheaf.pullback φ).obj M) ((InvertibleSheaf.pullback φ).obj B)
      (invertiblePullbackSectionLE φ B ⊤ ⊤ φ.preimage_top.ge s)).app ⊤
      ((ArchContinuousMetric.pullbackTensorProductIso φ M B.dual ≪≫
        tensorProductCongrRightViaObjIso ((InvertibleSheaf.pullback φ).obj M)
          ((InvertibleSheaf.pullback φ).obj B.dual)
          ((InvertibleSheaf.pullback φ).obj B).dual
          (ArchContinuousMetric.pullbackDualIso φ B)).hom.hom.app ⊤
        (invertiblePullbackSectionLE φ (M.tensorProduct B.dual) ⊤ ⊤ φ.preimage_top.ge a))
  rw [← hnat, ← harg]
  have happ' : (mulBySectionHom ((InvertibleSheaf.pullback φ).obj M)
      ((InvertibleSheaf.pullback φ).obj B)
      (invertiblePullbackSectionLE φ B ⊤ ⊤ φ.preimage_top.ge s)).app ⊤
      ((tensorProductCongrRightViaObjIso ((InvertibleSheaf.pullback φ).obj M)
        ((InvertibleSheaf.pullback φ).obj B.dual) ((InvertibleSheaf.pullback φ).obj B).dual
        (ArchContinuousMetric.pullbackDualIso φ B)).hom.hom.app ⊤
        ((ArchContinuousMetric.pullbackTensorProductIso φ M B.dual).hom.hom.app ⊤
          (invertiblePullbackSectionLE φ (M.tensorProduct B.dual) ⊤ ⊤ φ.preimage_top.ge a))) =
      (eqToHom (InvertibleSheaf.pullback_obj_obj φ M).symm).app ⊤
        (((Scheme.Modules.pullback φ).map (mulBySectionHom M B s)).app ⊤
          ((eqToHom (InvertibleSheaf.pullback_obj_obj φ (M.tensorProduct B.dual))).app ⊤
            (invertiblePullbackSectionLE φ (M.tensorProduct B.dual) ⊤ ⊤ φ.preimage_top.ge a))) := by
    simpa only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply] using happ
  exact happ'.symm

end FiberMultiplication

/-- Exact pointwise norm identity for `mulBySectionTop` on the arithmetic fiber. -/
theorem fiberMetric_norm_mulBySectionTop {R K : Type u} [CommRing R] [NormedField K] [Algebra R K]
    [Scheme.Over X (Spec (.of R))] (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B))
    (s : Γ(B.obj, ⊤)) (a : Γ((M.tensorProduct B.dual).obj, ⊤))
    (p : (baseChangeScheme X R K).Analytification K) :
    m_M.norm ⊤ (fiberSection R K M (mulBySectionTop M B s a)) p =
      ((m_M.tensorProduct m_B.dual).ofIso (fiberTensorDualIso R K M B).symm).norm ⊤
          (fiberSection R K (M.tensorProduct B.dual) a) p *
        m_B.norm ⊤ (fiberSection R K B s) p := by
  rw [fiberSection_mulBySectionTop]
  exact ArchContinuousMetric.norm_mulBySectionHom (fiberLineBundle R K M)
    (fiberLineBundle R K B) m_M m_B ⊤ (fiberSection R K B s) _ p

end CartierSequence

/-! ### 3. Small-Section Telescoping Bounds -/

section Telescoping

variable {R K : Type u} [CommRing R] [NormedField K] [Algebra R K]
  {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

private lemma bddAbove_range_fiberNorm_local {L : InvertibleSheaf X}
    [CompactSpace ((baseChangeScheme X R K).Analytification K)]
    (m : ArchContinuousMetric K (fiberLineBundle R K L)) (s : Γ(L.obj, ⊤)) :
    BddAbove (Set.range fun p : (baseChangeScheme X R K).Analytification K ↦
      m.norm ⊤ (fiberSection R K L s) p) := by
  simpa only [Set.image_univ] using isCompact_univ.bddAbove_image (m.continuousOn_norm ⊤ _)

/-- Multiplicative upper bound on `archSupNorm` under multiplication by a global section `s`. -/
theorem archSupNorm_mulBySectionTop_le
    [CompactSpace ((baseChangeScheme X R K).Analytification K)]
    (M B : InvertibleSheaf X) (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B))
    (s : Γ(B.obj, ⊤)) (a : Γ((M.tensorProduct B.dual).obj, ⊤)) :
    archSupNorm m_M (mulBySectionTop M B s a) ≤
      archSupNorm ((m_M.tensorProduct m_B.dual).ofIso (fiberTensorDualIso R K M B).symm) a *
        archSupNorm m_B s := by
  let m_tw := (m_M.tensorProduct m_B.dual).ofIso (fiberTensorDualIso R K M B).symm
  refine Real.iSup_le (fun p ↦ ?_)
    (mul_nonneg (archSupNorm_nonneg m_tw a) (archSupNorm_nonneg m_B s))
  rw [fiberMetric_norm_mulBySectionTop M B m_M m_B]
  exact mul_le_mul
    (le_ciSup (bddAbove_range_fiberNorm_local m_tw a) p)
    (le_ciSup (bddAbove_range_fiberNorm_local m_B s) p)
    (m_B.norm_nonneg _ _ _) (archSupNorm_nonneg m_tw a)

/-- Multiplying a `C`-bounded section by a small section `s ∈ arithSmallSections m_B` stays
`C`-bounded. -/
theorem mulBySectionTop_mem_arithBoundedSections (M B : InvertibleSheaf X)
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B))
    {s : Γ(B.obj, ⊤)} (hs : s ∈ arithSmallSections m_B)
    {C : ℝ} {a : Γ((M.tensorProduct B.dual).obj, ⊤)}
    (ha : a ∈ arithBoundedSections
      ((m_M.tensorProduct m_B.dual).ofIso (fiberTensorDualIso R K M B).symm) C) :
    mulBySectionTop M B s a ∈ arithBoundedSections m_M C := fun p ↦ by
  let m_tw := (m_M.tensorProduct m_B.dual).ofIso (fiberTensorDualIso R K M B).symm
  rw [fiberMetric_norm_mulBySectionTop M B m_M m_B]
  have hC : 0 ≤ C := (m_tw.norm_nonneg ⊤ _ p).trans (ha p)
  exact (mul_le_mul (ha p) (hs p) (m_B.norm_nonneg _ _ _) hC).trans_eq (mul_one C)

/-- Restriction to `D` preserves `C`-boundedness with respect to the pulled-back metric. -/
theorem resToDivisorTop_mem_arithBoundedSections (M : InvertibleSheaf X) (I : X.IdealSheafData)
    [Scheme.Over I.subscheme (Spec (.of R))] [Scheme.Hom.IsOver I.subschemeι (Spec (.of R))]
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M)) {C : ℝ} {u : Γ(M.obj, ⊤)}
    (hu : u ∈ arithBoundedSections m_M C) :
    resToDivisorTop M I u ∈ arithBoundedSections
      ((m_M.pullback (fiberMap R K I.subschemeι)).ofIso
        (fiberLineBundlePullbackIso R K I.subschemeι M)) C := fun q ↦ by
  let iso := fiberLineBundlePullbackIso R K I.subschemeι M
  rw [ArchContinuousMetric.ofIso_norm]
  have hid := congrArg (iso.inv.hom.app ⊤)
    (fiberLineBundlePullbackIso_hom_app_fiberSection R K I.subschemeι M u)
  have hcancel : iso.inv.hom.app ⊤ (iso.hom.hom.app ⊤
      (invertiblePullbackSectionLE (fiberMap R K I.subschemeι) (fiberLineBundle R K M)
        ⊤ ⊤ (fiberMap R K I.subschemeι).preimage_top.ge (fiberSection R K M u))) =
      invertiblePullbackSectionLE (fiberMap R K I.subschemeι) (fiberLineBundle R K M)
        ⊤ ⊤ (fiberMap R K I.subschemeι).preimage_top.ge (fiberSection R K M u) := by
    change (iso.hom.hom ≫ iso.inv.hom).app ⊤ _ = _
    rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]; rfl
  rw [hcancel] at hid
  erw [← hid, ArchContinuousMetric.pullback_norm_invertiblePullbackSectionLE_top]
  exact hu _

/-- Restriction to `D` does not increase `archSupNorm` on compact analytifications. -/
theorem archSupNorm_resToDivisorTop_le [CompactSpace ((baseChangeScheme X R K).Analytification K)]
    (M : InvertibleSheaf X) (I : X.IdealSheafData)
    [Scheme.Over I.subscheme (Spec (.of R))] [Scheme.Hom.IsOver I.subschemeι (Spec (.of R))]
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M)) (u : Γ(M.obj, ⊤)) :
    archSupNorm ((m_M.pullback (fiberMap R K I.subschemeι)).ofIso
        (fiberLineBundlePullbackIso R K I.subschemeι M))
      (resToDivisorTop M I u) ≤ archSupNorm m_M u := by
  refine Real.iSup_le (fun q ↦ ?_) (archSupNorm_nonneg m_M u)
  exact resToDivisorTop_mem_arithBoundedSections M I m_M
    ((archSupNorm_le_iff m_M (archSupNorm_nonneg m_M u)).mp le_rfl) q

/-- General small-section telescoping cardinality bound along an effective Cartier divisor. -/
theorem natCard_arithBoundedSections_le (M B : InvertibleSheaf X)
    {s : Γ(B.obj, ⊤)} (hs : B.IsRegularSection s)
    [Scheme.Over (B.zeroLocusIdealSheaf s).subscheme (Spec (.of R))]
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_tw : ArchContinuousMetric K (fiberLineBundle R K (M.tensorProduct B.dual)))
    (m_D : ArchContinuousMetric K
      (fiberLineBundle R K ((InvertibleSheaf.pullback (B.zeroLocusIdealSheaf s).subschemeι).obj M)))
    {C C' C_D : ℝ}
    (hdiv : ∀ a, mulBySectionTop M B s a ∈ arithBoundedSections m_M (2 * C) →
      a ∈ arithBoundedSections m_tw C')
    (hres : ∀ u, u ∈ arithBoundedSections m_M C →
      resToDivisorTop M (B.zeroLocusIdealSheaf s) u ∈ arithBoundedSections m_D C_D)
    [Finite (arithBoundedSections m_tw C')] [Finite (arithBoundedSections m_D C_D)] :
    Finite (arithBoundedSections m_M C) ∧
      Nat.card (arithBoundedSections m_M C) ≤
        Nat.card (arithBoundedSections m_tw C') * Nat.card (arithBoundedSections m_D C_D) := by
  classical
  let I := B.zeroLocusIdealSheaf s
  let S := arithBoundedSections m_M C
  have hrep : ∀ w : (resToDivisorTop M I '' S), ∃ u ∈ S, resToDivisorTop M I u = w.1 := fun w ↦ w.2
  choose u₀ hu₀S hu₀eq using hrep
  have ha_ex : ∀ u : S, ∃ a : arithBoundedSections m_tw C',
      mulBySectionTop M B s a.1 = u.1 - u₀ ⟨resToDivisorTop M I u.1, u.1, u.2, rfl⟩ := by
    intro u
    let w : (resToDivisorTop M I '' S) := ⟨resToDivisorTop M I u.1, u.1, u.2, rfl⟩
    have hker : resToDivisorTop M I (u.1 - u₀ w) = 0 := by rw [map_sub, hu₀eq w, sub_self]
    obtain ⟨a, ha⟩ := (mem_range_mulBySectionTop_iff_resToDivisorTop_eq_zero M B hs _).mpr hker
    have ha_bd : mulBySectionTop M B s a ∈ arithBoundedSections m_M (2 * C) := fun p ↦ by
      rw [ha, sub_eq_add_neg, fiberSection_add, fiberSection_neg]
      have hle := m_M.norm_sub_le ⊤ (fiberSection R K M u.1) (fiberSection R K M (u₀ w)) p
      rw [sub_eq_add_neg] at hle
      exact hle.trans (by linarith [u.2 p, hu₀S w p])
    exact ⟨⟨a, hdiv a ha_bd⟩, ha⟩
  choose a_of ha_of using ha_ex
  let f : S → arithBoundedSections m_tw C' × arithBoundedSections m_D C_D :=
    fun u ↦ (a_of u, ⟨resToDivisorTop M I u.1, hres u.1 u.2⟩)
  have hf : Function.Injective f := by
    intro u₁ u₂ h
    have hw_eq : resToDivisorTop M I u₁.1 = resToDivisorTop M I u₂.1 := congrArg (·.2.1) h
    have hu₀_eq : u₀ ⟨resToDivisorTop M I u₁.1, u₁.1, u₁.2, rfl⟩ =
        u₀ ⟨resToDivisorTop M I u₂.1, u₂.1, u₂.2, rfl⟩ := by
      congr 1; exact Subtype.ext hw_eq
    have hsub : u₁.1 - u₀ ⟨resToDivisorTop M I u₁.1, u₁.1, u₁.2, rfl⟩ =
        u₂.1 - u₀ ⟨resToDivisorTop M I u₂.1, u₂.1, u₂.2, rfl⟩ := by
      rw [← ha_of u₁, ← ha_of u₂, congrArg (fun p ↦ (p.1 : Γ((M.tensorProduct B.dual).obj, ⊤))) h]
    rw [hu₀_eq] at hsub
    exact Subtype.ext (sub_left_inj.mp hsub)
  have : Finite S := Finite.of_injective f hf
  exact ⟨‹_›, by simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f hf⟩

/-- Quantitative small-section telescoping cardinality bound when `s` is bounded below by `c > 0`
on the fiber analytification. -/
theorem natCard_arithBoundedSections_le_of_lower_bound (M B : InvertibleSheaf X)
    {s : Γ(B.obj, ⊤)} (hs : B.IsRegularSection s)
    [Scheme.Over (B.zeroLocusIdealSheaf s).subscheme (Spec (.of R))]
    [Scheme.Hom.IsOver (B.zeroLocusIdealSheaf s).subschemeι (Spec (.of R))]
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_B : ArchContinuousMetric K (fiberLineBundle R K B))
    {c C : ℝ} (hc : 0 < c) (hs_lb : ∀ p, c ≤ m_B.norm ⊤ (fiberSection R K B s) p)
    [Finite (arithBoundedSections
      ((m_M.tensorProduct m_B.dual).ofIso (fiberTensorDualIso R K M B).symm) (2 * C / c))]
    [Finite (arithBoundedSections
      ((m_M.pullback (fiberMap R K (B.zeroLocusIdealSheaf s).subschemeι)).ofIso
        (fiberLineBundlePullbackIso R K (B.zeroLocusIdealSheaf s).subschemeι M)) C)] :
    Finite (arithBoundedSections m_M C) ∧
      Nat.card (arithBoundedSections m_M C) ≤
        Nat.card (arithBoundedSections
          ((m_M.tensorProduct m_B.dual).ofIso (fiberTensorDualIso R K M B).symm) (2 * C / c)) *
          Nat.card (arithBoundedSections
            ((m_M.pullback (fiberMap R K (B.zeroLocusIdealSheaf s).subschemeι)).ofIso
              (fiberLineBundlePullbackIso R K (B.zeroLocusIdealSheaf s).subschemeι M)) C) :=
  natCard_arithBoundedSections_le M B hs m_M _ _
    (fun a ha p ↦ by
      have hp := ha p
      rw [fiberMetric_norm_mulBySectionTop M B m_M m_B] at hp
      exact (le_div_iff₀ hc).mpr
        ((mul_le_mul_of_nonneg_left (hs_lb p)
          (ArchContinuousMetric.norm_nonneg _ _ _ _)).trans hp))
    (fun _ hu ↦ resToDivisorTop_mem_arithBoundedSections M _ m_M hu)

/-- Single-step logarithmic section count bound
`h0HatBounded ≤ h0HatBounded_tw + h0HatBounded_D`. -/
theorem h0HatBounded_le_add (M B : InvertibleSheaf X)
    {s : Γ(B.obj, ⊤)} (hs : B.IsRegularSection s)
    [Scheme.Over (B.zeroLocusIdealSheaf s).subscheme (Spec (.of R))]
    (m_M : ArchContinuousMetric K (fiberLineBundle R K M))
    (m_tw : ArchContinuousMetric K (fiberLineBundle R K (M.tensorProduct B.dual)))
    (m_D : ArchContinuousMetric K
      (fiberLineBundle R K ((InvertibleSheaf.pullback (B.zeroLocusIdealSheaf s).subschemeι).obj M)))
    {C C' C_D : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hCD : 0 ≤ C_D)
    (hdiv : ∀ a, mulBySectionTop M B s a ∈ arithBoundedSections m_M (2 * C) →
      a ∈ arithBoundedSections m_tw C')
    (hres : ∀ u, u ∈ arithBoundedSections m_M C →
      resToDivisorTop M (B.zeroLocusIdealSheaf s) u ∈ arithBoundedSections m_D C_D)
    [Finite (arithBoundedSections m_tw C')] [Finite (arithBoundedSections m_D C_D)] :
    h0HatBounded m_M C ≤ h0HatBounded m_tw C' + h0HatBounded m_D C_D := by
  obtain ⟨hfin, hcard⟩ := natCard_arithBoundedSections_le M B hs m_M m_tw m_D hdiv hres
  have h1 : 0 < Nat.card (arithBoundedSections m_M C) := by
    have := hfin; have : Nonempty (arithBoundedSections m_M C) :=
      ⟨⟨0, zero_mem_arithBoundedSections m_M hC⟩⟩; exact Nat.card_pos
  have h2 : 0 < Nat.card (arithBoundedSections m_tw C') := by
    have : Nonempty (arithBoundedSections m_tw C') :=
      ⟨⟨0, zero_mem_arithBoundedSections m_tw hC'⟩⟩; exact Nat.card_pos
  have h3 : 0 < Nat.card (arithBoundedSections m_D C_D) := by
    have : Nonempty (arithBoundedSections m_D C_D) :=
      ⟨⟨0, zero_mem_arithBoundedSections m_D hCD⟩⟩; exact Nat.card_pos
  rw [h0HatBounded_def, h0HatBounded_def, h0HatBounded_def]
  rw [← Real.log_mul (Nat.cast_ne_zero.mpr h2.ne') (Nat.cast_ne_zero.mpr h3.ne')]
  exact Real.log_le_log (Nat.cast_pos.mpr h1) (by exact_mod_cast hcard)

/-- Iterated `k`-step logarithmic section-count telescoping bound along a filtration of
invertible sheaves `(M j)` with `e j : M (j + 1) ≅ (M j).tensorProduct (B j).dual`. -/
theorem h0HatBounded_le_iterated (M B : ℕ → InvertibleSheaf X)
    (e : ∀ j, M (j + 1) ≅ (M j).tensorProduct (B j).dual)
    (s : ∀ j, Γ((B j).obj, ⊤)) (hs : ∀ j, (B j).IsRegularSection (s j))
    [∀ j, Scheme.Over ((B j).zeroLocusIdealSheaf (s j)).subscheme (Spec (.of R))]
    (m : ∀ j, ArchContinuousMetric K (fiberLineBundle R K (M j)))
    (m_D : ∀ j, ArchContinuousMetric K (fiberLineBundle R K
      ((InvertibleSheaf.pullback ((B j).zeroLocusIdealSheaf (s j)).subschemeι).obj (M j))))
    (C C_D : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) (hCD : ∀ j, 0 ≤ C_D j)
    (hdiv : ∀ j a, mulBySectionTop (M j) (B j) (s j) a ∈ arithBoundedSections (m j) (2 * C j) →
      (e j).inv.hom.app ⊤ a ∈ arithBoundedSections (m (j + 1)) (C (j + 1)))
    (hres : ∀ j u, u ∈ arithBoundedSections (m j) (C j) →
      resToDivisorTop (M j) ((B j).zeroLocusIdealSheaf (s j)) u ∈
        arithBoundedSections (m_D j) (C_D j))
    (hfin_m : ∀ j, Finite (arithBoundedSections (m j) (C j)))
    (hfin_D : ∀ j, Finite (arithBoundedSections (m_D j) (C_D j))) :
    ∀ k : ℕ, h0HatBounded (m 0) (C 0) ≤
      h0HatBounded (m k) (C k) + ∑ j ∈ Finset.range k, h0HatBounded (m_D j) (C_D j) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let φ := fiberProjection X R K
    let e_K : fiberLineBundle R K (M (k + 1)) ≅
        fiberLineBundle R K ((M k).tensorProduct (B k).dual) :=
      (InvertibleSheaf.pullback φ).mapIso (e k)
    let m_tw : ArchContinuousMetric K (fiberLineBundle R K ((M k).tensorProduct (B k).dual)) :=
      (m (k + 1)).ofIso e_K
    have he_eq : ∀ a : Γ(((M k).tensorProduct (B k).dual).obj, ⊤),
        e_K.inv.hom.app ⊤ (fiberSection R K ((M k).tensorProduct (B k).dual) a) =
          fiberSection R K (M (k + 1)) ((e k).inv.hom.app ⊤ a) := fun a ↦ by
      simp only [e_K, Functor.mapIso_inv, InvertibleSheaf.pullback_map]
      rw [fiberSection_def, fiberSection_def]
      change (eqToHom (InvertibleSheaf.pullback_obj_obj φ ((M k).tensorProduct (B k).dual)) ≫
          (Scheme.Modules.pullback φ).map (e k).inv.hom ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj φ (M (k + 1))).symm).app ⊤
          (invertiblePullbackSectionLE φ ((M k).tensorProduct (B k).dual) ⊤ ⊤
            φ.preimage_top.ge a) =
        invertiblePullbackSectionLE φ (M (k + 1)) ⊤ ⊤ φ.preimage_top.ge ((e k).inv.hom.app ⊤ a)
      rw [invertiblePullbackSectionLE_eq_pullbackSectionsLE,
        invertiblePullbackSectionLE_eq_pullbackSectionsLE]
      simp only [eqToIso.inv, Scheme.Modules.Hom.comp_app]
      exact Scheme.Hom.pullbackSectionsLE_naturality φ ((M k).tensorProduct (B k).dual).obj
        ⊤ ⊤ φ.preimage_top.ge (e k).inv.hom a
    have hcard_eq : Nat.card (arithBoundedSections m_tw (C (k + 1))) =
        Nat.card (arithBoundedSections (m (k + 1)) (C (k + 1))) := by
      refine Nat.card_congr
        { toFun := fun ⟨a, ha⟩ ↦ ⟨(e k).inv.hom.app ⊤ a, fun p ↦ by
            have hp := ha p; dsimp only [m_tw, ArchContinuousMetric.ofIso_norm] at hp
            rwa [← he_eq a]⟩
          invFun := fun ⟨b, hb⟩ ↦ ⟨(e k).hom.hom.app ⊤ b, fun p ↦ by
            have hid : (e k).inv.hom.app ⊤ ((e k).hom.hom.app ⊤ b) = b := by
              change ((e k).hom.hom ≫ (e k).inv.hom).app ⊤ b = b
              rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]; rfl
            dsimp only [m_tw, ArchContinuousMetric.ofIso_norm]; rw [he_eq, hid]; exact hb p⟩
          left_inv := fun ⟨a, _⟩ ↦ Subtype.ext <| by
            change ((e k).inv.hom ≫ (e k).hom.hom).app ⊤ a = a
            rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id]; rfl
          right_inv := fun ⟨b, _⟩ ↦ Subtype.ext <| by
            change ((e k).hom.hom ≫ (e k).inv.hom).app ⊤ b = b
            rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]; rfl }
    have : Finite (arithBoundedSections m_tw (C (k + 1))) := by
      have := hfin_m (k + 1)
      have : Nonempty (arithBoundedSections (m (k + 1)) (C (k + 1))) :=
        ⟨⟨0, zero_mem_arithBoundedSections (m (k + 1)) (hC (k + 1))⟩⟩
      exact Nat.finite_of_card_ne_zero (by rw [hcard_eq]; exact Nat.card_pos.ne')
    have := hfin_D k
    have hstep := h0HatBounded_le_add (M k) (B k) (hs k) (m k) m_tw (m_D k)
      (hC k) (hC (k + 1)) (hCD k)
      (fun a ha p ↦ by
        dsimp only [m_tw, ArchContinuousMetric.ofIso_norm]
        rw [he_eq]; exact hdiv k a ha p)
      (hres k)
    have hh_eq : h0HatBounded m_tw (C (k + 1)) = h0HatBounded (m (k + 1)) (C (k + 1)) := by
      rw [h0HatBounded_def, h0HatBounded_def, hcard_eq]
    rw [hh_eq] at hstep; rw [Finset.sum_range_succ]; linarith

end Telescoping

/-! ### 4. Concrete Non-Degenerate Witnesses (`Spec ℤ` and `ℙ¹_ℤ`) -/

section Witnesses

private lemma pullback_map_injective_of_isIso {X Y : Scheme.{u}} (e : Y ⟶ X) [IsIso e]
    {M N : X.Modules} {u₁ u₂ : M ⟶ N}
    (h : (Scheme.Modules.pullback e).map u₁ = (Scheme.Modules.pullback e).map u₂) : u₁ = u₂ := by
  let α : Scheme.Modules.pullback e ⋙ Scheme.Modules.pullback (inv e) ≅ 𝟭 X.Modules :=
    Scheme.Modules.pullbackComp (inv e) e ≪≫
      Scheme.Modules.pullbackCongr (IsIso.inv_hom_id e) ≪≫ Scheme.Modules.pullbackId X
  have h1 := congrArg (Scheme.Modules.pullback (inv e)).map h
  have h2 : α.hom.app M ≫ u₁ = α.hom.app M ≫ u₂ := by
    have hn1 := α.hom.naturality u₁
    have hn2 := α.hom.naturality u₂
    simp only [Functor.comp_map, Functor.id_map] at hn1 hn2
    rw [← hn1, ← hn2]; exact congrArg (· ≫ α.hom.app N) h1
  exact (cancel_epi (α.hom.app M)).mp h2

private lemma mono_pullback_map_of_isIso {X Y : Scheme.{u}} (e : Y ⟶ X) [IsIso e]
    {M N : X.Modules} (f : M ⟶ N) [Mono f] : Mono ((Scheme.Modules.pullback e).map f) := by
  constructor
  intro Z g₁ g₂ hg
  let α : Scheme.Modules.pullback e ⋙ Scheme.Modules.pullback (inv e) ≅ 𝟭 X.Modules :=
    Scheme.Modules.pullbackComp (inv e) e ≪≫
      Scheme.Modules.pullbackCongr (IsIso.inv_hom_id e) ≪≫ Scheme.Modules.pullbackId X
  let β : Scheme.Modules.pullback (inv e) ⋙ Scheme.Modules.pullback e ≅ 𝟭 Y.Modules :=
    Scheme.Modules.pullbackComp e (inv e) ≪≫
      Scheme.Modules.pullbackCongr (IsIso.hom_inv_id e) ≪≫ Scheme.Modules.pullbackId Y
  have h1 : (Scheme.Modules.pullback (inv e)).map g₁ ≫
      (Scheme.Modules.pullback (inv e)).map ((Scheme.Modules.pullback e).map f) =
      (Scheme.Modules.pullback (inv e)).map g₂ ≫
      (Scheme.Modules.pullback (inv e)).map ((Scheme.Modules.pullback e).map f) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hg]
  have h2 : (Scheme.Modules.pullback (inv e)).map g₁ ≫ α.hom.app M ≫ f =
      (Scheme.Modules.pullback (inv e)).map g₂ ≫ α.hom.app M ≫ f := by
    have hn := α.hom.naturality f
    simp only [Functor.comp_map, Functor.id_map] at hn
    rw [← hn]; simpa only [Category.assoc] using congrArg (· ≫ α.hom.app N) h1
  have h3 : (Scheme.Modules.pullback (inv e)).map g₁ =
      (Scheme.Modules.pullback (inv e)).map g₂ :=
    (cancel_mono (α.hom.app M)).mp ((cancel_mono f).mp h2)
  have h4 := congrArg (Scheme.Modules.pullback e).map h3
  have h5 : β.hom.app Z ≫ g₁ = β.hom.app Z ≫ g₂ := by
    have hn1 := β.hom.naturality g₁
    have hn2 := β.hom.naturality g₂
    simp only [Functor.comp_map, Functor.id_map] at hn1 hn2
    rw [← hn1, ← hn2]
    exact congrArg (· ≫ β.hom.app ((Scheme.Modules.pullback e).obj M)) h4
  exact (cancel_epi (β.hom.app Z)).mp h5

private theorem isRegularSection_pullback_of_isIso {X Y : Scheme.{u}} (e : Y ⟶ X) [IsIso e]
    {L : InvertibleSheaf X} {s : Γ(L.obj, ⊤)} (hs : L.IsRegularSection s) :
    ((InvertibleSheaf.pullback e).obj L).IsRegularSection
      (invertiblePullbackSectionLE e L ⊤ ⊤ e.preimage_top.ge s) := by
  rw [InvertibleSheaf.isRegularSection_iff] at hs ⊢
  have : Mono (L.dualEvaluationHom s) := hs
  have : Mono ((Scheme.Modules.pullback e).map (L.dualEvaluationHom s)) :=
    mono_pullback_map_of_isIso e (L.dualEvaluationHom s)
  have hfac := pullbackDualIso_hom_dualEvaluationHom e L s
  have : Mono ((ArchContinuousMetric.pullbackDualIso e L).hom.hom ≫
      ((InvertibleSheaf.pullback e).obj L).dualEvaluationHom
        (invertiblePullbackSectionLE e L ⊤ ⊤ e.preimage_top.ge s)) := by
    rw [hfac]; exact mono_comp _ _
  refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
  have hg' : (g₁ ≫ (ArchContinuousMetric.pullbackDualIso e L).inv.hom) ≫
      ((ArchContinuousMetric.pullbackDualIso e L).hom.hom ≫
        ((InvertibleSheaf.pullback e).obj L).dualEvaluationHom
          (invertiblePullbackSectionLE e L ⊤ ⊤ e.preimage_top.ge s)) =
      (g₂ ≫ (ArchContinuousMetric.pullbackDualIso e L).inv.hom) ≫
      ((ArchContinuousMetric.pullbackDualIso e L).hom.hom ≫
        ((InvertibleSheaf.pullback e).obj L).dualEvaluationHom
          (invertiblePullbackSectionLE e L ⊤ ⊤ e.preimage_top.ge s)) := by
    have hcomp : (ArchContinuousMetric.pullbackDualIso e L).inv.hom ≫
        (ArchContinuousMetric.pullbackDualIso e L).hom.hom = 𝟙 _ := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id]; rfl
    rw [Category.assoc, Category.assoc,
      ← Category.assoc _ _ (((InvertibleSheaf.pullback e).obj L).dualEvaluationHom _),
      hcomp, Category.id_comp, hg]
  exact (cancel_mono (ArchContinuousMetric.pullbackDualIso e L).inv.hom).mp
    ((cancel_mono _).mp hg')

private theorem injective_invertiblePullbackSectionLE_of_isIso {X Y : Scheme.{u}} (e : Y ⟶ X)
    [IsIso e] (L : InvertibleSheaf X) :
    Function.Injective (invertiblePullbackSectionLE e L ⊤ ⊤ e.preimage_top.ge) := by
  intro s₁ s₂ hs
  let L' := (InvertibleSheaf.pullback e).obj L
  have h_eq : ∀ s : Γ(L.obj, ⊤),
      (show 𝟙_ Y.Modules ⟶ L'.obj from
        L'.obj.unitHomEquivTop.symm (invertiblePullbackSectionLE e L ⊤ ⊤ e.preimage_top.ge s)) =
        (Scheme.Modules.pullbackObjUnitIso e).inv ≫
          (Scheme.Modules.pullback e).map
            (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s) ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj e L).symm := fun s ↦ by
    apply L'.obj.unitHomEquivTop.injective
    erw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_apply]
    change invertiblePullbackSectionLE e L ⊤ ⊤ e.preimage_top.ge s =
      ((Scheme.Modules.pullbackObjUnitIso e).inv ≫
        (Scheme.Modules.pullback e).map
          (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj e L).symm).app ⊤ (1 : Γ(Y, ⊤))
    have h_app_eq : ((Scheme.Modules.pullbackObjUnitIso e).inv ≫
          (Scheme.Modules.pullback e).map
            (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s) ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj e L).symm).app ⊤ (1 : Γ(Y, ⊤)) =
        (eqToHom (InvertibleSheaf.pullback_obj_obj e L).symm).app ⊤
          (((Scheme.Modules.pullback e).map
              (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s)).app ⊤
            (e.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤)))) := by
      rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
      exact congrArg (fun z ↦ (eqToHom (InvertibleSheaf.pullback_obj_obj e L).symm).app ⊤
        (((Scheme.Modules.pullback e).map
            (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s)).app ⊤ z))
        (Scheme.Hom.pullbackObjUnitIso_inv_app_one e)
    rw [h_app_eq]
    have hnat := Scheme.Hom.pullbackSections_naturality e (𝟙_ X.Modules) ⊤
      (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s) (1 : Γ(X, ⊤))
    have hpre : ((Scheme.Modules.pullback e).map
          (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s)).app ⊤
        (e.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤))) =
        e.pullbackSections L.obj ⊤ s := by
      erw [hnat]
      congr 1
      exact (Scheme.Modules.unitHomEquivTop_apply L.obj _).symm.trans
        (L.obj.unitHomEquivTop.apply_symm_apply s)
    rw [hpre, invertiblePullbackSectionLE_eq_pullbackSectionsLE]
    simp only [eqToIso.inv]
    congr 1
    rw [← Scheme.Hom.pullbackSectionsLE_self e L.obj ⊤ s]
    rfl
  have h1 := congrArg (fun x ↦ (show 𝟙_ Y.Modules ⟶ L'.obj from L'.obj.unitHomEquivTop.symm x)) hs
  rw [h_eq s₁, h_eq s₂] at h1
  have h1' : (Scheme.Modules.pullbackObjUnitIso e).inv ≫
      (Scheme.Modules.pullback e).map
        (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s₁) =
      (Scheme.Modules.pullbackObjUnitIso e).inv ≫
      (Scheme.Modules.pullback e).map
        (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s₂) := by
    have h1'' := congrArg (· ≫ eqToHom (InvertibleSheaf.pullback_obj_obj e L)) h1
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h1''
  exact L.obj.unitHomEquivTop.symm.injective
    (pullback_map_injective_of_isIso e
      ((cancel_epi (Scheme.Modules.pullbackObjUnitIso e).inv).mp h1'))

/-- On `Spec (.of ℤ)`, `trivialSpecSection 2` is a regular global section of the trivial bundle. -/
theorem isRegularSection_trivialSpecSection_two_int :
    (InvertibleSheaf.trivial (Spec (.of ℤ))).IsRegularSection
      (InvertibleSheaf.trivialSpecSection (2 : ℤ)) := by
  rw [InvertibleSheaf.isRegularSection_iff_ne_zero]
  intro h0
  have h20 : (2 : ℤ) = 0 := InvertibleSheaf.trivialSpecSection_injective (R := ℤ)
    (h0.trans (InvertibleSheaf.trivialSpecSection_zero ℤ).symm)
  omega

/-- Exact count of bounded sections of `𝒪_{Spec ℤ}` with trivial Archimedean metric over `ℝ`:
`Nat.card = 2 * ⌊C⌋₊ + 1` for `0 ≤ C`. -/
theorem natCard_arithBoundedSections_specInt {C : ℝ} (hC : 0 ≤ C) :
    let m : ArchContinuousMetric ℝ (fiberLineBundle ℤ ℝ (InvertibleSheaf.trivial (Spec (.of ℤ)))) :=
      (ArchContinuousMetric.trivialMetric ℝ
        (baseChangeScheme (Spec (.of ℤ)) ℤ ℝ)).ofIso
        (ArchContinuousMetric.pullbackTrivialIso (fiberProjection (Spec (.of ℤ)) ℤ ℝ)).symm
    Finite (arithBoundedSections m C) ∧
      Nat.card (arithBoundedSections m C) = 2 * Nat.floor C + 1 := by
  intro m
  let X := Spec (.of ℤ)
  let φ := fiberProjection X ℤ ℝ
  have hX : (X ↘ Spec (.of ℤ)) = 𝟙 (Spec (.of ℤ)) := by
    rw [specOverSpec_over]; erw [Algebra.algebraMap_self]; exact Spec.map_id _
  let p₀ : (baseChangeScheme X ℤ ℝ).Analytification ℝ :=
    ⟨Limits.pullback.lift (fiberBaseChangeMor ℤ ℝ) (𝟙 (Spec (.of ℝ)))
        (by rw [hX, Category.comp_id, Category.id_comp]),
      by rw [baseChangeScheme_over]; erw [Limits.pullback.lift_snd]⟩
  have hnorm_eq : ∀ (n : ℤ) (p : (baseChangeScheme X ℤ ℝ).Analytification ℝ),
      m.norm ⊤ (fiberSection ℤ ℝ (InvertibleSheaf.trivial X)
        (InvertibleSheaf.trivialSpecSection n)) p = |(n : ℝ)| := fun n p ↦ by
    dsimp only [m]
    erw [ArchContinuousMetric.ofIso_norm, Iso.symm_inv, ArchContinuousMetric.trivialMetric_norm]
    dsimp only
    have htriv : (InvertibleSheaf.trivialObjIsoUnit (baseChangeScheme X ℤ ℝ)).hom.app ⊤
        ((ArchContinuousMetric.pullbackTrivialIso φ).hom.hom.app ⊤
          (fiberSection ℤ ℝ (InvertibleSheaf.trivial X)
            (InvertibleSheaf.trivialSpecSection n))) =
        (show Γ(𝟙_ (baseChangeScheme X ℤ ℝ).Modules, ⊤) from
          ((baseChangeScheme X ℤ ℝ).baseRingToStructurePresheaf ℝ).app (op ⊤) (n : ℝ)) := by
      rw [fiberSection_def, ArchContinuousMetric.pullbackTrivialIso_hom_hom]
      simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
      have h_id : ∀ z, ((InvertibleSheaf.trivialObjIsoUnit (baseChangeScheme X ℤ ℝ)).hom.app ⊤)
          (((InvertibleSheaf.trivialObjIsoUnit (baseChangeScheme X ℤ ℝ)).inv.app ⊤) z) = z := by
        intro z
        let e := InvertibleSheaf.trivialObjIsoUnit (baseChangeScheme X ℤ ℝ)
        change (e.inv.app ⊤ ≫ e.hom.app ⊤) z = z
        rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
      rw [h_id]
      have hcancel_triv :
          (eqToHom (InvertibleSheaf.pullback_obj_obj φ (InvertibleSheaf.trivial X))).app ⊤
            (invertiblePullbackSectionLE φ (InvertibleSheaf.trivial X) ⊤ ⊤ φ.preimage_top.ge
              (InvertibleSheaf.trivialSpecSection n)) =
            φ.pullbackSectionsLE (InvertibleSheaf.trivial X).obj ⊤ ⊤ φ.preimage_top.ge
              (InvertibleSheaf.trivialSpecSection n) := by
        rw [invertiblePullbackSectionLE_eq_pullbackSectionsLE]
        simp only [eqToIso.inv]
        change (eqToHom (InvertibleSheaf.pullback_obj_obj φ (InvertibleSheaf.trivial X)).symm ≫
            eqToHom (InvertibleSheaf.pullback_obj_obj φ (InvertibleSheaf.trivial X))).app ⊤ _ = _
        rw [eqToHom_trans, eqToHom_refl, Scheme.Modules.Hom.id_app]; rfl
      erw [hcancel_triv]
      rw [Scheme.Hom.pullbackSectionsLE_naturality φ (InvertibleSheaf.trivial X).obj ⊤ ⊤
        φ.preimage_top.ge (InvertibleSheaf.trivialObjIsoUnit X).hom
        (InvertibleSheaf.trivialSpecSection n)]
      have hspec : (InvertibleSheaf.trivialObjIsoUnit X).hom.app ⊤
          (InvertibleSheaf.trivialSpecSection n) = (Scheme.ΓSpecIso (.of ℤ)).inv n := by
        rw [← Scheme.Modules.sectionsTopLinearEquivOfIsoUnit_apply,
          InvertibleSheaf.trivialSpecSection_def, LinearEquiv.apply_symm_apply]
      rw [hspec]
      have hunit : (Scheme.Modules.pullbackObjUnitIso φ).hom.app ⊤
          (φ.pullbackSectionsLE (𝟙_ X.Modules) ⊤ ⊤ φ.preimage_top.ge
            ((Scheme.ΓSpecIso (.of ℤ)).inv n)) =
          φ.appLE ⊤ ⊤ φ.preimage_top.ge ((Scheme.ΓSpecIso (.of ℤ)).inv n) := by
        let r : Γ(X, ⊤) := (Scheme.ΓSpecIso (.of ℤ)).inv n
        let r₀ : Γ(𝟙_ X.Modules, ⊤) := r
        change (Scheme.Modules.pullbackObjUnitIso φ).hom.app ⊤
            (φ.pullbackSectionsLE (𝟙_ X.Modules) ⊤ ⊤ φ.preimage_top.ge r₀) =
          φ.appLE ⊤ ⊤ φ.preimage_top.ge r
        rw [Scheme.Hom.pullbackSectionsLE_apply]
        have hnat := ((Scheme.Modules.pullbackObjUnitIso φ).hom).mapPresheaf.naturality_apply
          (homOfLE φ.preimage_top.ge).op (φ.pullbackSections (𝟙_ X.Modules) ⊤ r₀)
        simp only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op] at hnat
        change (Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso φ).hom ⊤) _ = _
        rw [hnat]
        have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε (g := φ) (U := ⊤) r
        have hε' : (Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso φ).hom (φ ⁻¹ᵁ ⊤))
            (φ.pullbackSections (𝟙_ X.Modules) ⊤ r₀) = φ.app ⊤ r := by
          have hl : (ConcreteCategory.hom (Functor.LaxMonoidal.ε
              (Scheme.Modules.sectionsFunctor ⊤))) r = r₀ := by
            simp only [Scheme.Modules.sectionsFunctor_ε]; rfl
          have hr : (ConcreteCategory.hom (Functor.LaxMonoidal.ε
              (Scheme.Modules.sectionsFunctor (φ ⁻¹ᵁ ⊤)))) (φ.app ⊤ r) = φ.app ⊤ r := by
            simp only [Scheme.Modules.sectionsFunctor_ε]; rfl
          rw [hl, hr] at hε
          exact hε
        change (𝟙_ (baseChangeScheme X ℤ ℝ).Modules).presheaf.map (homOfLE φ.preimage_top.ge).op
            ((Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso φ).hom (φ ⁻¹ᵁ ⊤))
              (φ.pullbackSections (𝟙_ X.Modules) ⊤ r₀)) = _
        rw [hε']
        change (baseChangeScheme X ℤ ℝ).presheaf.map (homOfLE φ.preimage_top.ge).op
            (φ.app ⊤ r) = _
        rw [← Scheme.Hom.appLE_eq_app]
        have happ_map := congrArg (· r)
          (φ.appLE_map (U := ⊤) (V := φ ⁻¹ᵁ ⊤) (V' := ⊤) le_rfl (homOfLE φ.preimage_top.ge).op)
        simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using happ_map
      rw [hunit]
      have h1 : (Scheme.ΓSpecIso (.of ℤ)).inv n =
          (X.baseRingToStructurePresheaf ℤ).app (op ⊤) n := by
        rw [Scheme.baseRingToStructurePresheaf_app_top]
        change _ = Scheme.Modules.baseRingToGlobalSections ℤ X n
        rw [Scheme.Modules.baseRingToGlobalSections_apply, hX]
        rfl
      rw [h1]
      have hpb : IsPullback φ (baseChangeScheme X ℤ ℝ ↘ Spec (.of ℝ))
          (X ↘ Spec (.of ℤ)) (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℝ))) := by
        rw [baseChangeScheme_over]
        exact IsPullback.of_hasPullback (X ↘ Spec (.of ℤ)) (fiberBaseChangeMor ℤ ℝ)
      have hnat_pb :=
        TauCeti.AlgebraicGeometry.baseRingToStructurePresheaf_app_comp_appLE_of_isPullback
        (g := φ) (R := ℤ) (R' := ℝ) (W := ⊤) (W' := ⊤) hpb φ.preimage_top.ge
      erw [congrArg (· n) hnat_pb]
      rfl
    erw [htriv, Scheme.Analytification.evalNorm_baseRingToStructurePresheaf (n : ℝ)
      (Opens.mem_top _), Real.norm_eq_abs]
  let e_sec : ℤ ≃ Γ((InvertibleSheaf.trivial X).obj, ⊤) :=
    (Scheme.ΓSpecIso (.of ℤ)).symm.commRingCatIsoToRingEquiv.toEquiv.trans
      (Scheme.Modules.sectionsTopLinearEquivOfIsoUnit
        (InvertibleSheaf.trivialObjIsoUnit X)).symm.toEquiv
  have he_sec_apply : ∀ n : ℤ, e_sec n = InvertibleSheaf.trivialSpecSection n := fun n ↦ by
    rw [InvertibleSheaf.trivialSpecSection_def]; rfl
  let S_int : Finset ℤ := Finset.Icc (-(Nat.floor C : ℤ)) (Nat.floor C : ℤ)
  have hmem : ∀ n : ℤ, InvertibleSheaf.trivialSpecSection n ∈ arithBoundedSections m C ↔
      n ∈ S_int := fun n ↦ by
    rw [mem_arithBoundedSections_iff, Finset.mem_Icc]
    refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ p ↦ ?_⟩
    · have hp₀ := h p₀; rw [hnorm_eq n p₀, abs_le] at hp₀
      rw [Int.natCast_floor_eq_floor hC]
      exact ⟨neg_le.mp (Int.le_floor.mpr (by exact_mod_cast neg_le.mp hp₀.1)),
        Int.le_floor.mpr hp₀.2⟩
    · rw [hnorm_eq n p, abs_le]
      have hfl : ((Nat.floor C : ℤ) : ℝ) ≤ C := by exact_mod_cast Nat.floor_le hC
      have hlo' : -((Nat.floor C : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
      have hhi' : (n : ℝ) ≤ ((Nat.floor C : ℤ) : ℝ) := by exact_mod_cast hhi
      exact ⟨by linarith, by linarith⟩
  let eqv : S_int ≃ arithBoundedSections m C :=
    { toFun := fun ⟨n, hn⟩ ↦ ⟨InvertibleSheaf.trivialSpecSection n, (hmem n).mpr hn⟩
      invFun := fun ⟨s, hs⟩ ↦ ⟨e_sec.symm s, (hmem (e_sec.symm s)).mp (by
        rw [← he_sec_apply, Equiv.apply_symm_apply]; exact hs)⟩
      left_inv := fun ⟨n, _⟩ ↦ Subtype.ext (by dsimp only; rw [← he_sec_apply,
        Equiv.symm_apply_apply])
      right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by dsimp only; rw [← he_sec_apply,
        Equiv.apply_symm_apply]) }
  have : Finite (arithBoundedSections m C) := Finite.of_equiv _ eqv
  refine ⟨‹_›, ?_⟩
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  dsimp only [S_int]; rw [Int.card_Icc]; omega

/-- The coordinate section `Z₀` on `projectiveSpace ℤ 1` is regular, nonzero, distinct from `Z₁`,
and both `Z₀, Z₁` lie in `arithSmallSections (projFubiniStudyMetric ℂ ℤ 1)`. -/
theorem projOne_int_coord_witness :
    (projTwistingSheaf ℤ 1 1).IsRegularSection (projCoordSection ℤ 1 0) ∧
      projCoordSection ℤ 1 0 ≠ 0 ∧
      projCoordSection ℤ 1 0 ≠ projCoordSection ℤ 1 1 ∧
      projCoordSection ℤ 1 0 ∈ arithSmallSections (projFubiniStudyMetric ℂ ℤ 1) ∧
      projCoordSection ℤ 1 1 ∈ arithSmallSections (projFubiniStudyMetric ℂ ℤ 1) := by
  let φ := (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun ℤ (Fin 2))).inv
  let L₀ : InvertibleSheaf (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℤ (Fin 2 → ℤ))) :=
    ⟨Proj.twistingSheaf _ 1, TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf ℤ _ 1⟩
  let z₀ : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℤ (Fin 2 → ℤ) 1 :=
    ⟨SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.basisFun ℤ (Fin 2) 0),
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℤ _ _⟩
  let z₁ : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℤ (Fin 2 → ℤ) 1 :=
    ⟨SymmetricAlgebra.ι ℤ (Fin 2 → ℤ) (Pi.basisFun ℤ (Fin 2) 1),
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℤ _ _⟩
  let s₀ := Proj.toTwistingSheaf _ (rfl : (1 : ℤ) = 1) ⊤ z₀
  let s₁ := Proj.toTwistingSheaf _ (rfl : (1 : ℤ) = 1) ⊤ z₁
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by
    have h' := congrArg (fun x ↦ SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℤ (Fin 2)) x.1) h
    simp only [z₀, SymmetricAlgebra.equivMvPolynomial_ι, Module.Basis.constr_basis,
      ZeroMemClass.coe_zero, map_zero] at h'
    exact MvPolynomial.X_ne_zero (R := ℤ) 0 h'
  have hz₀₁ : z₀ ≠ z₁ := fun h ↦ by
    have h' := congrArg (fun x ↦ SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℤ (Fin 2)) x.1) h
    simp only [z₀, z₁, SymmetricAlgebra.equivMvPolynomial_ι, Module.Basis.constr_basis] at h'
    have h1 := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else 0)) h'
    simp at h1
  have hinj_eq := (TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop
    (R := ℤ) 1 (Pi.basisFun ℤ (Fin 2))).injective
  have heq_apply : ∀ z, TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop
      (R := ℤ) 1 (Pi.basisFun ℤ (Fin 2)) z = Proj.toTwistingSheaf _ (rfl : (1 : ℤ) = 1) ⊤ z :=
    TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop_apply
      (R := ℤ) 1 (Pi.basisFun ℤ (Fin 2))
  have hs₀_ne : s₀ ≠ 0 := fun h ↦
    hz₀_ne (hinj_eq (by rw [heq_apply, heq_apply, map_zero]; exact h))
  have hs₀₁ : s₀ ≠ s₁ := fun h ↦ hz₀₁ (hinj_eq (by rw [heq_apply, heq_apply]; exact h))
  have hreg₀ : L₀.IsRegularSection s₀ := (InvertibleSheaf.isRegularSection_iff_ne_zero).mpr hs₀_ne
  have hinj := injective_invertiblePullbackSectionLE_of_isIso φ L₀
  refine ⟨?_, ?_, ?_,
    projCoordSection_mem_arithSmallSections ℂ ℤ 1 0,
    projCoordSection_mem_arithSmallSections ℂ ℤ 1 1⟩
  · rw [projCoordSection_def]
    change ((InvertibleSheaf.pullback φ).obj L₀).IsRegularSection
      (invertiblePullbackSectionLE φ L₀ ⊤ ⊤ φ.preimage_top.ge s₀)
    exact isRegularSection_pullback_of_isIso φ hreg₀
  · intro h0
    rw [projCoordSection_def] at h0
    exact hs₀_ne (hinj (h0.trans (invertiblePullbackSectionLE_zero φ L₀ ⊤ ⊤ _).symm))
  · intro h
    rw [projCoordSection_def, projCoordSection_def] at h
    exact hs₀₁ (hinj h)

end Witnesses

end AlgebraicGeometry
