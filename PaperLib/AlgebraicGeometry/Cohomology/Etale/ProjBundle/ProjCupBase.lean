/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjDerivedBase

import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleSheafExcision
import TauCeti.CategoryTheory.Abelian.Injective.Ext
/-!
# Strictly Henselian Stalk Comparison, Base-Change Map, and Tate-Twist Pullback

Building on `ProjDerivedBase`, we establish:
1. Strictly Henselian stalk comparison (`isIso_toPresheafFiber_of_strictHenselian`,
   `strictHenselianGammaIsoStalk`, `strictHenselianGammaIsoStalk_hom_app`,
   `strictHenselianPullbackGammaIsoStalk`).
2. The degree-`q` base-change morphism `projBaseChangeMap` and its strict-Henselization
   isomorphism (`isIso_projBaseChangeMap_of_strictHenselization`).
3. Small étale pullback compatibility with forgetting `Λ`-module structure
   (`smallEtalePullbackForgetHom`, `smallEtalePullbackForgetHom_app`,
   `isIso_smallEtalePullbackForgetHom`), Tate-twist small étale pullback
   (`smallEtaleTateTwistPullbackHom`, `smallEtaleTateTwistPullbackHom_eq_forget`,
   `isIso_smallEtaleTateTwistPullbackHom`), projective-space sections and split-monomorphism of
   Tate-twist pushforward (`projSpaceSection`, `projSpaceSection_proj`,
   `splitMono_smallEtaleTateTwistPushforwardHom_projSpace`,
   `finite_H0_tateTwist_of_strictHenselian`), and exact-functor pullback compatibility of
   `projSpaceHyperplaneExtClass` (`projSpaceHyperplaneExtClass_pullback_exact`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme TauCeti.StrictHenselization
open PaperLib PaperLib.EtaleCohomology
open scoped TensorProduct PaperLib

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private abbrev sb {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleBaseChange

private abbrev eF {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtalePushforward f AddCommGrpCat.{u}

private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f

private abbrev eA {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private lemma instAdditive_eF {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (PaperLib.EtaleCohomology.smallEtalePushforward f AddCommGrpCat.{u}).Additive :=
  (eA f).right_adjoint_additive

private lemma instPresLim_eF {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (PaperLib.EtaleCohomology.smallEtalePushforward f AddCommGrpCat.{u}) :=
  have := (eA f).rightAdjoint_preservesLimits
  inferInstance

attribute [local instance] instAdditive_eF instPresLim_eF

/-! ### 1. Strictly Henselian Stalk Comparison and `projBaseChangeMap` -/

section StrictlyHenselianStalkAndMap

/-- For strictly Henselian local `A`, taking the germ at the closed point `i₀` is an isomorphism
on global sections `F(Spec A) ⟶ stalk_{i₀}(F)` for any small étale sheaf `F`. -/
lemma isIso_toPresheafFiber_of_strictHenselian (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {C : Type*} [Category.{u} C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory.{u} C FC] [HasColimits C]
    [PreservesFilteredColimitsOfSize.{u, u} (forget C)] [(forget C).ReflectsIsomorphisms]
    (F : Sheaf (Spec (.of A)).smallEtaleTopology C) (T₀ : (Spec (.of A)).Etale)
    (hT₀ : IsTerminal T₀)
    (pt₀ : (Scheme.pointSmallEtale
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))).fiber.obj T₀) :
    IsIso ((Scheme.pointSmallEtale
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))).toPresheafFiber T₀ pt₀ F.obj) := by
  let T := Spec (.of A); let i₀ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let Φ := Scheme.pointSmallEtale i₀; let eTop := (Scheme.Etale.mkIdTerminal T).uniqueUpToIso hT₀
  refine (isIso_iff_of_reflects_iso _ (forget C)).mp ((isIso_iff_bijective _).mpr
    ⟨fun x₁ x₂ hx ↦ ?_, fun p ↦ ?_⟩)
  · obtain ⟨V, g, v, _, hgv⟩ := (Φ.toPresheafFiber_eq_iff' T₀ pt₀ x₁ x₂).mp hx
    obtain ⟨sec, hsec, _⟩ := exists_section_of_strictHenselian A V v.left (Over.w v)
    let f : T₀ ⟶ V := eTop.inv ≫
      MorphismProperty.Over.homMk sec (hsec.trans (Category.comp_id _).symm)
    have hfg : f ≫ g = 𝟙 T₀ := hT₀.hom_ext (f ≫ g) (𝟙 T₀)
    have h1 : F.obj.map (f ≫ g).op x₁ = F.obj.map (f ≫ g).op x₂ := by
      rw [op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hgv]
    simpa only [hfg, op_id, F.obj.map_id, ConcreteCategory.id_apply] using h1
  · obtain ⟨V, v, z, rfl⟩ := Φ.toPresheafFiber_jointly_surjective p
    obtain ⟨sec, hsec, hsecv⟩ := exists_section_of_strictHenselian A V v.left (Over.w v)
    let f₀ : Scheme.Etale.mk (𝟙 T) ⟶ V :=
      MorphismProperty.Over.homMk sec (hsec.trans (Category.comp_id _).symm)
    have hpt0 : Φ.fiber.map eTop.inv pt₀ = Over.homMk i₀ (Category.comp_id i₀) :=
      Over.OverMorphism.ext ((Category.comp_id _).symm.trans (Over.w (Φ.fiber.map eTop.inv pt₀)))
    have hfv : Φ.fiber.map (eTop.inv ≫ f₀) pt₀ = v := by
      change (Φ.fiber.map eTop.inv ≫ Φ.fiber.map f₀) pt₀ = v
      rw [ConcreteCategory.comp_apply, hpt0]; exact Over.OverMorphism.ext hsecv
    refine ⟨F.obj.map (eTop.inv ≫ f₀).op z, ?_⟩
    rw [← hfv, ← Φ.toPresheafFiber_w_apply (eTop.inv ≫ f₀) pt₀ F.obj z]; rfl

/-- Canonical natural isomorphism `Γ(Spec A, -) ≅ stalk_{i₀}` for any strictly Henselian local
ring `A` with closed-point morphism `i₀ : Spec (ResidueField A) ⟶ Spec A`. -/
def strictHenselianGammaIsoStalk (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] :
    Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u} ≅
      (Scheme.pointSmallEtale
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))).sheafFiber := by
  let T := Spec (.of A); let i₀ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let Φ := Scheme.pointSmallEtale i₀; let T₀ := Scheme.Etale.mk (𝟙 T)
  let hT₀ := Scheme.Etale.mkIdTerminal T
  let pt₀ : Φ.fiber.obj T₀ := Over.homMk i₀ (Category.comp_id i₀)
  let τ : sheafToPresheaf T.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation T.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op T₀) ⟶ Φ.sheafFiber :=
    Functor.whiskerLeft _ (Φ.toPresheafFiberNatTrans T₀ pt₀)
  have _ (F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) : IsIso (τ.app F) :=
    isIso_toPresheafFiber_of_strictHenselian A F T₀ hT₀ pt₀
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact Sheaf.ΓNatIsoSheafSections T.smallEtaleTopology AddCommGrpCat.{u} hT₀ ≪≫ asIso τ

/-- Explicit germ formula for the forward component of `strictHenselianGammaIsoStalk`. -/
lemma strictHenselianGammaIsoStalk_hom_app (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)]
    (F : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) :
    let T := Spec (.of A); let i₀ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
    let T₀ := Scheme.Etale.mk (𝟙 T); let hT₀ := Scheme.Etale.mkIdTerminal T
    let pt₀ : (Scheme.pointSmallEtale i₀).fiber.obj T₀ := Over.homMk i₀ (Category.comp_id i₀)
    (strictHenselianGammaIsoStalk A).hom.app F =
      (Sheaf.ΓNatIsoSheafSections T.smallEtaleTopology AddCommGrpCat.{u} hT₀).hom.app F ≫
        (Scheme.pointSmallEtale i₀).toPresheafFiber T₀ pt₀ F.obj := by
  rfl

/-- Natural isomorphism `f^*_ét ⋙ Γ(Spec A, -) ≅ stalk_{i₀ ≫ f}` for any morphism
`f : Spec A ⟶ S` from a strictly Henselian local scheme `Spec A`. -/
@[expose] def strictHenselianPullbackGammaIsoStalk {S : Scheme.{u}} (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] (f : Spec (.of A) ⟶ S) :
    PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f ⋙
        Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u} ≅
      (Scheme.pointSmallEtale
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ f)).sheafFiber :=
  Functor.isoWhiskerLeft _ (strictHenselianGammaIsoStalk A) ≪≫
    PaperLib.EtaleCohomology.smallEtalePullbackStalkIso AddCommGrpCat.{u} f
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))

/-- Degree-`q` base-change morphism
`Γ(Spec A, f^* R^q π_{S*} E) ⟶ H^q(RΓ(ℙ^{N-1}_A, (f_P^* E)[0]))`. -/
@[expose] def projBaseChangeMap {S : Scheme.{u}} (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] (f : Spec (.of A) ⟶ S) (N : ℕ)
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver (Spec (.of A)) N).smallEtaleTopology
      AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}] (q : ℤ)
    (E : Sheaf (projSpaceOver S N).smallEtaleTopology AddCommGrpCat.{u}) :
    let πS := projSpaceProj S N; let fP := projSpaceBaseChangeMap f N
    let ΓA := Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}
    let ΓPA := Sheaf.Γ (projSpaceOver (Spec (.of A)) N).smallEtaleTopology AddCommGrpCat.{u}
    (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f ⋙ ΓA).obj
        ((DerivedCategory.Plus.homologyFunctor _ q).obj
          (((πS.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj E))) ⟶
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} q).obj
        (ΓPA.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} fP).obj E))) :=
  let _ := preservesFiniteColimits_Gamma_of_strictHenselian A
  let fP := projSpaceBaseChangeMap f N
  let ΓA := Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}
  let ΓPA := Sheaf.Γ (projSpaceOver (Spec (.of A)) N).smallEtaleTopology AddCommGrpCat.{u}
  (mapDPlusHomologyIso
      (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f ⋙ ΓA) q).inv.app _ ≫
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} q).map
      ((projBaseChangeDerived A f N).app ((DerivedCategory.Plus.singleFunctor _ 0).obj E)) ≫
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} q).map
      (ΓPA.rightDerivedFunctorPlus.map
        ((mapDPlusSingleIso
          (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} fP) 0).hom.app E))

/-- Right-exact five-lemma variant for a morphism of right-exact sequences in `AddCommGrpCat`. -/
lemma bijective_of_rightExactSquare {A₁ B₁ C₁ A₂ B₂ C₂ : AddCommGrpCat.{u}} {f₁ : A₁ ⟶ B₁}
    {g₁ : B₁ ⟶ C₁} {f₂ : A₂ ⟶ B₂} {g₂ : B₂ ⟶ C₂} {α : A₁ ⟶ A₂} {β : B₁ ⟶ B₂} {γ : C₁ ⟶ C₂}
    (h1 : f₁ ≫ β = α ≫ f₂) (h2 : g₁ ≫ γ = β ≫ g₂) (hfg1 : f₁ ≫ g₁ = 0)
    (hg1 : Function.Surjective g₁) (hg2 : Function.Surjective g₂)
    (hEx2 : ∀ b, g₂ b = 0 → ∃ a, f₂ a = b) (hα : Function.Surjective α)
    (hβ : Function.Bijective β) : Function.Bijective γ := by
  refine ⟨(injective_iff_map_eq_zero γ.hom).2 fun c₁ hc₁ ↦ ?_, fun c₂ ↦ ?_⟩
  · obtain ⟨b₁, rfl⟩ := hg1 c₁
    obtain ⟨a₂, ha₂⟩ := hEx2 (β b₁) ((cH h2 b₁).symm.trans hc₁)
    obtain ⟨a₁, rfl⟩ := hα a₂; rw [← hβ.1 ((cH h1 a₁).trans ha₂)]; exact cH hfg1 a₁
  · obtain ⟨b₂, rfl⟩ := hg2 c₂; obtain ⟨b₁, rfl⟩ := hβ.2 b₂; exact ⟨g₁ b₁, cH h2 b₁⟩

private lemma subsingleton_H_succ_strictHens_proj_injective (R Ω₀ : Type u) [CommRing R] [Field Ω₀]
    [Algebra R Ω₀] (N : ℕ)
    (I : Sheaf (projSpaceOver (Spec (.of R)) N).smallEtaleTopology AddCommGrpCat.{u}) [Injective I]
    (m : ℕ) :
    let A := TauCeti.StrictHenselization.algebra R Ω₀
    let fP := projSpaceBaseChangeMap (Spec.map (CommRingCat.ofHom (algebraMap R A))) N
    Subsingleton (((eB fP).obj I).H (m + 1)) := by
  intro A fP
  let _ := IsFiltered.of_equivalence (equivSmallModel (Neighbourhood R Ω₀))
  let D := strictHenselizationBaseDiagram R Ω₀; let c := strictHenselizationBaseCone R Ω₀
  let hc := isLimitStrictHenselizationBaseCone R Ω₀
  let DP := projSpaceDiagram D N; let cP := projSpaceCone c N
  let hcP := isLimitProjSpaceCone c hc N
  have _ : ∀ {j i} (u : j ⟶ i), IsAffineHom (D.map u) := fun _ ↦ by
    change IsAffineHom (Spec.map _); infer_instance
  have _ : ∀ {j i} (u : j ⟶ i), IsAffineHom (DP.map u) := fun u ↦
    MorphismProperty.of_isPullback (isPullback_projSpaceBaseChange (D.map u) N).flip inferInstance
  have : ∀ i, CompactSpace (DP.obj i) := fun i ↦
    have : CompactSpace (D.obj i) := by change CompactSpace (Spec _); infer_instance
    compactSpace_projSpaceOver (D.obj i) N
  have : ∀ i, QuasiSeparatedSpace (DP.obj i) := fun i ↦
    have : QuasiSeparatedSpace (D.obj i) := by change QuasiSeparatedSpace (Spec _); infer_instance
    quasiSeparatedSpace_projSpaceOver (D.obj i) N
  let p := shStageMap R Ω₀; let pP (i) := projSpaceBaseChangeMap (p i) N
  have hpP {j i} (u : j ⟶ i) : DP.map u ≫ pP i = pP j :=
    (projSpaceBaseChangeMap_comp (D.map u) (p i) N).symm.trans
      (cA (projSpaceBaseChangeMap · N) (shStageMap_comp R Ω₀ u))
  have hpPLim (i) : cP.π.app i ≫ pP i = fP :=
    (projSpaceBaseChangeMap_comp (c.π.app i) (p i) N).symm.trans
      (cA (projSpaceBaseChangeMap · N) (shStageMap_lim R Ω₀ i))
  have hInjStage (i) : Injective ((eB (pP i)).obj I) :=
    have := shStageMap_etale R Ω₀ i
    have : Etale (pP i) :=
      MorphismProperty.of_isPullback (isPullback_projSpaceBaseChange (p i) N).flip inferInstance
    etalePullback_injective (pP i) I
  exact subsingleton_H_succ_pullback_injective pP hpP I cP hcP fP hpPLim hInjStage m

/-- **Derived base-change isomorphism over strict Henselizations**: for `A` the strict
Henselization of `(R, Ω₀)` and any abelian étale sheaf `E` on `ℙ^{N-1}_{Spec R}`,
`projBaseChangeMap` is an isomorphism in every degree `q : ℕ`. -/
theorem isIso_projBaseChangeMap_of_strictHenselization (R Ω₀ : Type u) [CommRing R] [Field Ω₀]
    [Algebra R Ω₀]
    [IsSepClosed (IsLocalRing.ResidueField (TauCeti.StrictHenselization.algebra R Ω₀))] (N : ℕ)
    [HasDerivedCategory (Sheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver (Spec (.of R)) N).smallEtaleTopology
      AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf (projSpaceOver
      (Spec (.of (TauCeti.StrictHenselization.algebra R Ω₀))) N).smallEtaleTopology
      AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}] (q : ℕ)
    (E : Sheaf (projSpaceOver (Spec (.of R)) N).smallEtaleTopology AddCommGrpCat.{u}) :
    let A := TauCeti.StrictHenselization.algebra R Ω₀
    let f : Spec (.of A) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))
    IsIso (projBaseChangeMap A f N (q : ℤ) E) := by
  intro A f
  let _ := preservesFiniteColimits_Gamma_of_strictHenselian A
  let πR := projSpaceProj (Spec (.of R)) N; let fP := projSpaceBaseChangeMap f N
  let ΓA := Sheaf.Γ (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}
  let ΓPA := Sheaf.Γ (projSpaceOver (Spec (.of A)) N).smallEtaleTopology AddCommGrpCat.{u}
  let L := (πR.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
    mapDPlus (eB f ⋙ ΓA)
  let R_F := mapDPlus (eB fP) ⋙ ΓPA.rightDerivedFunctorPlus
  suffices hMain : ∀ (m : ℕ) (G : EtSh (projSpaceOver (Spec (.of R)) N)),
      IsIso ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} (m : ℤ)).map
        ((projBaseChangeDerived A f N).app ((DerivedCategory.Plus.singleFunctor _ 0).obj G))) by
    dsimp only [projBaseChangeMap]; have _ := hMain q E; infer_instance
  intro m
  induction m with
  | zero =>
    intro G
    let H0 := DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 0
    let pf := πR.smallEtalePushforward AddCommGrpCat.{u}; let G₁ := eB f ⋙ ΓA
    let cS := singlePlusRightDerivedComparison pf 0 G
    have hCmp : H0.map ((mapDPlusSingleIso G₁ 0).inv.app (pf.obj G)) ≫
        H0.map ((mapDPlus G₁).map cS) ≫ H0.map ((projBaseChangeDerived A f N).app
          ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) =
        H0.map ((DerivedCategory.Plus.singleFunctor AddCommGrpCat.{u} 0).map
            ((projBaseChangeNat A f N).app G)) ≫
        H0.map (singlePlusRightDerivedComparison ΓPA 0 ((eB fP).obj G)) ≫
        H0.map (ΓPA.rightDerivedFunctorPlus.map
          ((mapDPlusSingleIso (eB fP) 0).inv.app G)) := by
      simpa only [Functor.map_comp] using
        cA H0.map (projBaseChangeDerived_singlePlusComparison A f N 0 G)
    have : IsIso ((projBaseChangeNat A f N).app G) :=
      isIso_projBaseChangeNat_of_strictHenselization R Ω₀ N G
    have : IsIso ((DerivedCategory.Plus.homologyFunctor _ 0).map cS) := by
      dsimp only [cS]; rw [singlePlusRightDerivedComparison_zero]
      exact isIso_homology_zero_singleZeroComparison pf G
    have : IsIso (H0.map ((mapDPlus G₁).map cS)) := by
      have hN := (mapDPlusHomologyIso G₁ 0).hom.naturality cS
      dsimp only [Functor.comp_map] at hN
      have : IsIso (H0.map ((mapDPlus G₁).map cS) ≫ (mapDPlusHomologyIso G₁ 0).hom.app _) := by
        rw [hN]; infer_instance
      exact IsIso.of_isIso_comp_right _ ((mapDPlusHomologyIso G₁ 0).hom.app _)
    have hIsoB : IsIso (H0.map (singlePlusRightDerivedComparison ΓPA 0 ((eB fP).obj G))) := by
      rw [singlePlusRightDerivedComparison_zero]
      exact isIso_homology_zero_singleZeroComparison ΓPA ((eB fP).obj G)
    have hIsoRHS : IsIso (H0.map ((mapDPlusSingleIso G₁ 0).inv.app (pf.obj G)) ≫
        H0.map ((mapDPlus G₁).map cS) ≫ H0.map ((projBaseChangeDerived A f N).app
          ((DerivedCategory.Plus.singleFunctor _ 0).obj G))) :=
      hCmp.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ (H0.map_isIso _)
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hIsoB (H0.map_isIso _))
    have := IsIso.of_isIso_comp_left (H0.map ((mapDPlusSingleIso G₁ 0).inv.app (pf.obj G)))
      (H0.map ((mapDPlus G₁).map cS) ≫ H0.map ((projBaseChangeDerived A f N).app
        ((DerivedCategory.Plus.singleFunctor _ 0).obj G)))
    exact IsIso.of_isIso_comp_left (H0.map ((mapDPlus G₁).map cS))
      (H0.map ((projBaseChangeDerived A f N).app ((DerivedCategory.Plus.singleFunctor _ 0).obj G)))
  | succ m ih =>
    intro G
    let I := Injective.under G; let Q := cokernel (Injective.ι G)
    let S : ShortComplex (EtSh (projSpaceOver (Spec (.of R)) N)) :=
      ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)
    have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact (Injective.ι G)
    let T := singleTrianglePlus hS
    have hT : T ∈ Pretriangulated.distinguishedTriangles := singleTrianglePlus_distinguished hS
    have hTL : L.mapTriangle.obj T ∈ Pretriangulated.distinguishedTriangles :=
      L.map_distinguished T hT
    have hTR : R_F.mapTriangle.obj T ∈ Pretriangulated.distinguishedTriangles :=
      R_F.map_distinguished T hT
    let H0 := DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 0
    let τ : L ⟶ R_F := projBaseChangeDerived A f N
    have : NatTrans.CommShift τ ℤ := instCommShiftProjBaseChangeDerived A f N
    have hsh : (L.commShiftIso (1 : ℤ)).hom.app T.obj₁ ≫
        (shiftFunctor _ (1 : ℤ)).map (τ.app T.obj₁) =
        τ.app ((shiftFunctor _ (1 : ℤ)).obj T.obj₁) ≫ (R_F.commShiftIso (1 : ℤ)).hom.app T.obj₁ :=
      NatTrans.shift_app_comm τ (1 : ℤ) T.obj₁
    let φT : L.mapTriangle.obj T ⟶ R_F.mapTriangle.obj T :=
      Pretriangulated.Triangle.homMk _ _ (τ.app T.obj₁) (τ.app T.obj₂) (τ.app T.obj₃)
        (τ.naturality T.mor₁) (τ.naturality T.mor₂) (by
          change (L.map T.mor₃ ≫ (L.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
              (shiftFunctor _ (1 : ℤ)).map (τ.app T.obj₁) =
            τ.app T.obj₃ ≫ R_F.map T.mor₃ ≫ (R_F.commShiftIso (1 : ℤ)).hom.app T.obj₁
          rw [Category.assoc, hsh, ← τ.naturality_assoc T.mor₃])
    have hLI_zero : IsZero ((H0.shift ((m + 1 : ℕ) : ℤ)).obj (L.mapTriangle.obj T).obj₂) := by
      have hPI : IsZero (((πR.smallEtalePushforward AddCommGrpCat.{u}).rightDerived (m + 1)).obj
          I) :=
        (πR.smallEtalePushforward AddCommGrpCat.{u}).isZero_rightDerived_obj_injective_succ m I
      have hH_PI : IsZero ((DerivedCategory.Plus.homologyFunctor _ ((m + 1 : ℕ) : ℤ)).obj
          ((πR.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj I))) :=
        hPI.of_iso
          (((πR.smallEtalePushforward AddCommGrpCat.{u}).singleZeroCompRightDerivedPlusCohomologyIso
            (m + 1)).app I)
      exact ((eB f ⋙ ΓA).map_isZero hH_PI).of_iso
        ((mapDPlusHomologyIso (eB f ⋙ ΓA) ((m + 1 : ℕ) : ℤ)).app _)
    have hRI_zero : IsZero ((H0.shift ((m + 1 : ℕ) : ℤ)).obj (R_F.mapTriangle.obj T).obj₂) := by
      have _ : Subsingleton (((eB fP).obj I).H (m + 1)) :=
        subsingleton_H_succ_strictHens_proj_injective R Ω₀ N I m
      have hZeroH : IsZero ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u}
          ((m + 1 : ℕ) : ℤ)).obj (ΓPA.rightDerivedFunctorPlus.obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj ((eB fP).obj I)))) :=
        AddCommGrpCat.isZero_iff_subsingleton.mpr
          ((smallEtaleHypercohomologyPushforwardIso (𝟙 _)
              ((DerivedCategory.Plus.singleFunctor _ 0).obj ((eB fP).obj I))
              ((m + 1 : ℕ) : ℤ)).addCommGroupIsoToAddEquiv.trans
            (smallEtaleHypercohomologyPushforwardSingleZeroAddEquiv (𝟙 _)
              ((eB fP).obj I) (m + 1))).subsingleton
      exact hZeroH.of_iso
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} ((m + 1 : ℕ) : ℤ)).mapIso
          (ΓPA.rightDerivedFunctorPlus.mapIso ((mapDPlusSingleIso (eB fP) 0).app I)))
    have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hExL3 := H0.homologySequence_exact₃ (L.mapTriangle.obj T) hTL (m : ℤ) _ hm1
    have hExL1 := H0.homologySequence_exact₁ (L.mapTriangle.obj T) hTL (m : ℤ) _ hm1
    have hExR3 := H0.homologySequence_exact₃ (R_F.mapTriangle.obj T) hTR (m : ℤ) _ hm1
    have hExR1 := H0.homologySequence_exact₁ (R_F.mapTriangle.obj T) hTR (m : ℤ) _ hm1
    have hEpiL : Epi (H0.homologySequenceδ (L.mapTriangle.obj T) (m : ℤ) _ hm1) :=
      hExL1.epi_f (hLI_zero.eq_of_tgt _ _)
    have hEpiR : Epi (H0.homologySequenceδ (R_F.mapTriangle.obj T) (m : ℤ) _ hm1) :=
      hExR1.epi_f (hRI_zero.eq_of_tgt _ _)
    have hBij : Function.Bijective ((H0.shift ((m + 1 : ℕ) : ℤ)).map φT.hom₁) :=
      bijective_of_rightExactSquare
        ((H0.shift (m : ℤ)).map_comp _ _ |>.symm.trans <|
          (cA (H0.shift (m : ℤ)).map φT.comm₂).trans ((H0.shift (m : ℤ)).map_comp _ _))
        (H0.homologySequenceδ_naturality φT (m : ℤ) _ hm1).symm
        (H0.comp_homologySequenceδ (L.mapTriangle.obj T) hTL (m : ℤ) _ hm1)
        ((AddCommGrpCat.epi_iff_surjective _).mp hEpiL)
        ((AddCommGrpCat.epi_iff_surjective _).mp hEpiR)
        ((ShortComplex.ab_exact_iff _).mp hExR3)
        ((ConcreteCategory.isIso_iff_bijective _).mp (ih I)).2
        ((ConcreteCategory.isIso_iff_bijective _).mp (ih Q))
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hBij

end StrictlyHenselianStalkAndMap

/-! ### 2. Tate-Twist Small Étale Pullback and Hyperplane Ext Naturality -/

section TatePullbackAndHyperplaneExt

private def elementsEquivOfFiberIso {C : Type*} [Category* C] {F G : C ⥤ Type u} (e : F ≅ G) :
    F.Elements ≌ G.Elements where
  functor := NatTrans.mapElements e.hom
  inverse := NatTrans.mapElements e.inv
  unitIso := NatIso.ofComponents (fun a ↦ Functor.Elements.isoMk (.refl a.1) (by simp))
  counitIso := NatIso.ofComponents (fun b ↦ Functor.Elements.isoMk (.refl b.1) (by simp))

private lemma initiallySmall_baseChangeFiber {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    InitiallySmall.{u} (f.smallEtaleBaseChange ⋙ (Scheme.pointSmallEtale s).fiber).Elements :=
  let eqv := elementsEquivOfFiberIso (smallEtaleBaseChangeFiberIso f s).symm
  have : eqv.functor.IsLeftAdjoint := eqv.toAdjunction.isLeftAdjoint
  initiallySmall_of_initial_of_initiallySmall eqv.functor

private def smallEtalePullbackStalkIsoAb {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    f.smallEtalePullback AddCommGrpCat.{u} ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
      (Scheme.pointSmallEtale (s ≫ f)).sheafFiber :=
  have := initiallySmall_baseChangeFiber f s
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  let hcp := f.coverPreserving_smallEtaleBaseChange_etale
  let pIso := smallEtaleBaseChangeFiberIso f s
  let ptIso : Scheme.pointSmallEtale (s ≫ f) ≅
      (Scheme.pointSmallEtale s).comap f.smallEtaleBaseChange hcp :=
    ⟨⟨pIso.hom⟩, ⟨pIso.inv⟩, GrothendieckTopology.Point.hom_ext pIso.inv_hom_id,
      GrothendieckTopology.Point.hom_ext pIso.hom_inv_id⟩
  ((Scheme.pointSmallEtale s).sheafFiberComapIso f.smallEtaleBaseChange hcp
      AddCommGrpCat.{u}).symm ≪≫
    ⟨ptIso.hom.sheafFiber, ptIso.inv.sheafFiber,
      by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.inv_hom_id]; simp,
      by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.hom_inv_id]; simp⟩

private lemma toPresheafFiber_smallEtalePullbackStalkIsoAb_inv_comp_map {X Y : Scheme.{u}}
    (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    {G : EtSh Y} {H : EtSh X} (α : G ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj H)
    (U : Y.Etale) (u : (Scheme.pointSmallEtale (s ≫ f)).fiber.obj U) :
    (Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber U u G.obj ≫
      (smallEtalePullbackStalkIsoAb f s).inv.app G ≫
      (Scheme.pointSmallEtale s).sheafFiber.map
        (((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv G H).symm α) =
    α.hom.app (op U) ≫
      (Scheme.pointSmallEtale s).toPresheafFiber (f.smallEtaleBaseChange.obj U)
        ((smallEtaleBaseChangeFiberIso f s).inv.app U u) H.obj := by
  have := initiallySmall_baseChangeFiber f s
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  let hcp := f.coverPreserving_smallEtaleBaseChange_etale
  let ΦX := Scheme.pointSmallEtale s; let ΦY := Scheme.pointSmallEtale (s ≫ f)
  let ΦC := ΦX.comap f.smallEtaleBaseChange hcp
  rw [f.smallEtaleAdjunction_def AddCommGrpCat.{u}]
  let pf := f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology
  let adjF := f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology
  let adjX := ΦX.skyscraperSheafAdjunction (A := AddCommGrpCat.{u})
  let adjC := ΦC.skyscraperSheafAdjunction (A := AddCommGrpCat.{u})
  let v := (smallEtaleBaseChangeFiberIso f s).inv.app U u
  let αb := (adjF.homEquiv G H).symm α
  let θ := (ΦX.sheafFiberComapIso f.smallEtaleBaseChange hcp AddCommGrpCat.{u}).hom.app G ≫
    ΦX.sheafFiber.map αb
  have h1 : ΦY.toPresheafFiber U u G.obj ≫ (smallEtalePullbackStalkIsoAb f s).inv.app G ≫
      ΦX.sheafFiber.map αb = ΦC.toPresheafFiber U v G.obj ≫ θ := by
    have hdesc : ΦY.toPresheafFiber U u G.obj ≫
        (⟨(smallEtaleBaseChangeFiberIso f s).inv⟩ : ΦC ⟶ ΦY).sheafFiber.app G =
        ΦC.toPresheafFiber U v G.obj :=
      ΦY.toPresheafFiber_presheafFiberDesc (P := G.obj)
        (fun W w ↦ ΦC.toPresheafFiber W ((smallEtaleBaseChangeFiberIso f s).inv.app W w) G.obj)
        (fun _ _ g w ↦ (ΦC.toPresheafFiber_w g _ G.obj).trans (cA
          (fun z ↦ ΦC.toPresheafFiber _ z G.obj)
          (cA (fun k : (ΦY.fiber.obj _ ⟶ ΦC.fiber.obj _) ↦ ConcreteCategory.hom k w)
            ((smallEtaleBaseChangeFiberIso f s).inv.naturality g)).symm)) U u
    exact (Category.assoc _ _ _).symm.trans ((cA (· ≫ ΦX.sheafFiber.map αb)
      ((Category.assoc _ _ _).symm.trans (cA (· ≫ _) hdesc))).trans (Category.assoc _ _ _))
  have hπ : ΦC.toPresheafFiber U v G.obj ≫ θ =
      (adjC.homEquiv G _ θ).hom.app (op U) ≫ Pi.π (fun _ ↦ ΦX.sheafFiber.obj H) v := by
    change ΦC.toPresheafFiber U v ((sheafToPresheaf Y.smallEtaleTopology _).obj G) ≫ θ = _
    rw [← ΦC.skyscraperPresheafHomEquiv_app_π θ U v]; congr 1
    exact (cA (fun τ ↦ τ.app (op U)) (ΦC.skyscraperSheafAdjunction_homEquiv_apply_hom θ)).symm
  have hmate : adjC.homEquiv G _ θ = α ≫ pf.map (adjX.unit.app H) := by
    have hu' : adjF.unit.app G ≫ pf.map (adjX.unit.app ((f.smallEtaleBaseChange.sheafPullback
          AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology).obj G)) =
        adjC.unit.app G ≫ ΦC.skyscraperSheafFunctor.map
          ((ΦX.sheafFiberComapIso f.smallEtaleBaseChange hcp AddCommGrpCat.{u}).hom.app G) :=
      (Category.comp_id _).symm.trans (unit_conjugateEquiv_symm (adjF.comp adjX) adjC
        (ΦX.skyscraperSheafFunctorCompSheafPushforwardContinuous f.smallEtaleBaseChange hcp
          AddCommGrpCat.{u}).hom G)
    rw [Adjunction.homEquiv_unit, ΦC.skyscraperSheafFunctor.map_comp, ← Category.assoc, ← hu']
    have hnatX : αb ≫ adjX.unit.app H =
        adjX.unit.app _ ≫ ΦX.skyscraperSheafFunctor.map (ΦX.sheafFiber.map αb) :=
      adjX.unit.naturality αb
    change (adjF.unit.app G ≫ pf.map (adjX.unit.app _)) ≫
        pf.map (ΦX.skyscraperSheafFunctor.map (ΦX.sheafFiber.map αb)) = _
    rw [Category.assoc, ← pf.map_comp, ← hnatX, pf.map_comp, ← Category.assoc]
    exact cA (· ≫ pf.map (adjX.unit.app H))
      ((adjF.homEquiv_unit G H αb).symm.trans (Equiv.apply_symm_apply _ α))
  have hX : (adjX.unit.app H).hom.app (op (f.smallEtaleBaseChange.obj U)) ≫
      Pi.π (fun _ ↦ ΦX.sheafFiber.obj H) v =
      ΦX.toPresheafFiber (f.smallEtaleBaseChange.obj U) v H.obj := by
    have hunitX : (adjX.unit.app H).hom = ΦX.skyscraperPresheafHomEquiv (𝟙 _) := by
      rw [← Adjunction.homEquiv_id]; exact ΦX.skyscraperSheafAdjunction_homEquiv_apply_hom _
    exact (cA (· ≫ Pi.π _ v) (cA (fun τ ↦ τ.app (op (f.smallEtaleBaseChange.obj U))) hunitX)).trans
      ((ΦX.skyscraperPresheafHomEquiv_app_π (𝟙 _) (f.smallEtaleBaseChange.obj U) v).trans
        (Category.comp_id _))
  exact h1.trans (hπ.trans ((cA (fun m : G ⟶ ΦC.skyscraperSheafFunctor.obj _ ↦
      m.hom.app (op U) ≫ Pi.π _ v) hmate).trans
    ((Category.assoc _ _ _).trans (cA (α.hom.app (op U) ≫ ·) hX))))

/-- Canonical comparison `forgetModSheaf ⋙ f^*_ét ⟶ f^*_{ét, Λ} ⋙ forgetModSheaf` for
`PaperLib.EtaleCohomology.smallEtalePullback`. -/
def smallEtalePullbackForgetHom {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ] :
    forgetModSheaf Y Λ ⋙ PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f ⟶
      f.smallEtalePullback (ModuleCat.{u} Λ) ⋙ forgetModSheaf X Λ where
  app F :=
    ((PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f).homEquiv
      ((forgetModSheaf Y Λ).obj F)
      ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F))).symm
        ((forgetModSheaf Y Λ).map ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F) ≫
          (forgetModSheafPushforwardIso f Λ).hom.app _)
  naturality {F G} g := by
    let adjMod := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
    let ePF := forgetModSheafPushforwardIso f Λ
    apply ((eA f).homEquiv ((forgetModSheaf Y Λ).obj F)
      ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj G))).injective
    change (eA f).homEquiv _ _ ((eB f).map ((forgetModSheaf Y Λ).map g) ≫
        ((eA f).homEquiv _ _).symm ((forgetModSheaf Y Λ).map (adjMod.unit.app G) ≫
          ePF.hom.app _)) =
      (eA f).homEquiv _ _ (((eA f).homEquiv _ _).symm
          ((forgetModSheaf Y Λ).map (adjMod.unit.app F) ≫ ePF.hom.app _) ≫
        (forgetModSheaf X Λ).map ((f.smallEtalePullback (ModuleCat.{u} Λ)).map g))
    have hn : (forgetModSheaf Y Λ).map ((f.smallEtalePushforward (ModuleCat.{u} Λ)).map
          ((f.smallEtalePullback (ModuleCat.{u} Λ)).map g)) ≫ ePF.hom.app _ =
        ePF.hom.app _ ≫ (eF f).map ((forgetModSheaf X Λ).map
          ((f.smallEtalePullback (ModuleCat.{u} Λ)).map g)) :=
      ePF.hom.naturality ((f.smallEtalePullback (ModuleCat.{u} Λ)).map g)
    have hnu : g ≫ adjMod.unit.app G = adjMod.unit.app F ≫
        (f.smallEtalePushforward (ModuleCat.{u} Λ)).map
          ((f.smallEtalePullback (ModuleCat.{u} Λ)).map g) := adjMod.unit.naturality g
    rw [← (eA f).homEquiv_naturality_left_symm, ← (eA f).homEquiv_naturality_right_symm,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (Category.assoc _ _ _).symm.trans <|
      (cA (· ≫ _) (((forgetModSheaf Y Λ).map_comp _ _).symm.trans <|
        (cA (forgetModSheaf Y Λ).map hnu).trans ((forgetModSheaf Y Λ).map_comp _ _))).trans <|
      (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) hn).trans (Category.assoc _ _ _).symm

/-- Explicit component formula for `smallEtalePullbackForgetHom`. -/
lemma smallEtalePullbackForgetHom_app {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (smallEtalePullbackForgetHom f Λ).app F =
      ((PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f).homEquiv
        ((forgetModSheaf Y Λ).obj F)
        ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F))).symm
          ((forgetModSheaf Y Λ).map ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F) ≫
            (forgetModSheafPushforwardIso f Λ).hom.app _) := by rfl

/-- `smallEtalePullbackForgetHom` is an isomorphism on every `Λ`-module étale sheaf. -/
lemma isIso_smallEtalePullbackForgetHom {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsIso ((smallEtalePullbackForgetHom f Λ).app F) := by
  let adjMod := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let adjAb := f.smallEtaleAdjunction AddCommGrpCat.{u}
  let U := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  let αAb : (forgetModSheaf Y Λ).obj F ⟶
      (f.smallEtalePushforward AddCommGrpCat.{u}).obj
        ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F)) :=
    (forgetModSheaf Y Λ).map (adjMod.unit.app F) ≫
      (forgetModSheafPushforwardIso f Λ).hom.app ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F)
  let τ' := (adjAb.homEquiv ((forgetModSheaf Y Λ).obj F)
    ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F))).symm αAb
  let ePB : eB f ≅ f.smallEtalePullback AddCommGrpCat.{u} := (eA f).leftAdjointUniq adjAb
  have hEq : (smallEtalePullbackForgetHom f Λ).app F =
      ePB.hom.app ((forgetModSheaf Y Λ).obj F) ≫ τ' := by
    apply ((eA f).homEquiv ((forgetModSheaf Y Λ).obj F)
      ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F))).injective
    have hL : (eA f).homEquiv ((forgetModSheaf Y Λ).obj F)
        ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F))
        ((smallEtalePullbackForgetHom f Λ).app F) = αAb :=
      Equiv.apply_symm_apply ((eA f).homEquiv _ _) αAb
    have hR : (eA f).homEquiv ((forgetModSheaf Y Λ).obj F)
        ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F))
        (ePB.hom.app ((forgetModSheaf Y Λ).obj F) ≫ τ') = αAb := by
      rw [Adjunction.homEquiv_unit, (eF f).map_comp, ← Category.assoc]
      have hu : (eA f).unit.app ((forgetModSheaf Y Λ).obj F) ≫
          (eF f).map (ePB.hom.app ((forgetModSheaf Y Λ).obj F)) =
          adjAb.unit.app ((forgetModSheaf Y Λ).obj F) :=
        Adjunction.unit_leftAdjointUniq_hom_app (eA f) adjAb ((forgetModSheaf Y Λ).obj F)
      rw [hu]
      exact (adjAb.homEquiv_unit _ _ τ').symm.trans
        (Equiv.apply_symm_apply (adjAb.homEquiv _ _) αAb)
    exact hL.trans hR.symm
  suffices hτ' : IsIso τ' by rw [hEq]; infer_instance
  refine (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}).isIso_iff τ').mpr fun ⟨_, ⟨x⟩⟩ ↦ ?_
  let Ω := SeparableClosure (X.residueField x)
  let s := (Scheme.SpecToEquivOfField Ω X).symm
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩
  let ΦX := Scheme.pointSmallEtale s; let ΦY := Scheme.pointSmallEtale (s ≫ f)
  let pbF := (f.smallEtalePullback (ModuleCat.{u} Λ)).obj F
  have hStalk : (smallEtalePullbackStalkIsoAb f s).inv.app ((forgetModSheaf Y Λ).obj F) ≫
      ΦX.sheafFiber.map τ' ≫ (ΦX.sheafFiberCompIso U).hom.app pbF =
      (ΦY.sheafFiberCompIso U).hom.app F ≫
        U.map ((smallEtalePullbackStalkIsoMod f Λ s).inv.app F) := by
    apply ΦY.presheafFiber_hom_ext; intro V v
    let w := (smallEtaleBaseChangeFiberIso f s).inv.app V v
    have hAb := toPresheafFiber_smallEtalePullbackStalkIsoAb_inv_comp_map f s αAb V v
    have hMod := toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map f Λ s
      (G := F) (H := pbF) (adjMod.unit.app F) V v
    have hMod' : ΦY.toPresheafFiber V v F.obj ≫ (smallEtalePullbackStalkIsoMod f Λ s).inv.app F =
        (adjMod.unit.app F).hom.app (op V) ≫ ΦX.toPresheafFiber ((sb f).obj V) w pbF.obj := by
      have hid : (((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv F pbF).symm
            (adjMod.unit.app F)) = 𝟙 pbF := by
        apply ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv _ _).injective
        rw [Equiv.apply_symm_apply]; exact (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv_id _
      have hStep : ΦY.toPresheafFiber V v F.obj ≫ (smallEtalePullbackStalkIsoMod f Λ s).inv.app F =
          ΦY.toPresheafFiber V v F.obj ≫ (smallEtalePullbackStalkIsoMod f Λ s).inv.app F ≫
            (etaleStalk Λ s).map (((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv F pbF).symm
              (adjMod.unit.app F)) := by
        rw [hid]
        exact (cA (ΦY.toPresheafFiber V v F.obj ≫ ·)
          ((cA (_ ≫ ·) ((etaleStalk Λ s).map_id pbF)).trans (Category.comp_id _))).symm
      exact hStep.trans hMod
    have hUMod : U.map (ΦY.toPresheafFiber V v F.obj) ≫
        U.map ((smallEtalePullbackStalkIsoMod f Λ s).inv.app F) =
        U.map ((adjMod.unit.app F).hom.app (op V)) ≫
          U.map (ΦX.toPresheafFiber ((sb f).obj V) w pbF.obj) :=
      (U.map_comp _ _).symm.trans ((cA U.map hMod').trans (U.map_comp _ _))
    have hFX : ΦX.toPresheafFiber ((sb f).obj V) w ((forgetModSheaf X Λ).obj pbF).obj ≫
        (ΦX.sheafFiberCompIso U).hom.app pbF =
        U.map (ΦX.toPresheafFiber ((sb f).obj V) w pbF.obj) :=
      (cA (_ ≫ ·) (Category.comp_id _)).trans
        (ΦX.toPresheafFiber_presheafFiberCompIso_hom_app U ((sb f).obj V) w pbF.obj)
    have hFY : ΦY.toPresheafFiber V v ((forgetModSheaf Y Λ).obj F).obj ≫
        (ΦY.sheafFiberCompIso U).hom.app F = U.map (ΦY.toPresheafFiber V v F.obj) :=
      (cA (_ ≫ ·) (Category.comp_id _)).trans
        (ΦY.toPresheafFiber_presheafFiberCompIso_hom_app U V v F.obj)
    have hα : αAb.hom.app (op V) = U.map ((adjMod.unit.app F).hom.app (op V)) := Category.comp_id _
    have hL1 : ΦY.toPresheafFiber V v ((forgetModSheaf Y Λ).obj F).obj ≫
          (smallEtalePullbackStalkIsoAb f s).inv.app ((forgetModSheaf Y Λ).obj F) ≫
          ΦX.sheafFiber.map τ' ≫ (ΦX.sheafFiberCompIso U).hom.app pbF =
        U.map ((adjMod.unit.app F).hom.app (op V)) ≫
          U.map (ΦX.toPresheafFiber ((sb f).obj V) w pbF.obj) :=
      (Category.assoc _ _ _).symm.trans <| (cA (· ≫ _) (Category.assoc _ _ _)).symm.trans <|
        (Category.assoc _ _ _).symm.trans <|
        (cA (· ≫ (ΦX.sheafFiberCompIso U).hom.app pbF) hAb).trans <|
        (Category.assoc _ _ _).trans <| (cA (· ≫ _) hα).trans (cA (_ ≫ ·) hFX)
    exact hL1.trans (hUMod.symm.trans ((cA (· ≫ _) hFY.symm).trans (Category.assoc _ _ _)))
  have hR : IsIso ((smallEtalePullbackStalkIsoAb f s).inv.app ((forgetModSheaf Y Λ).obj F) ≫
      ΦX.sheafFiber.map τ' ≫ (ΦX.sheafFiberCompIso U).hom.app pbF) := hStalk.symm ▸ inferInstance
  have _ : IsIso (ΦX.sheafFiber.map τ' ≫ (ΦX.sheafFiberCompIso U).hom.app pbF) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _
      ((smallEtalePullbackStalkIsoAb f s).inv.app ((forgetModSheaf Y Λ).obj F)) _ _ hR
  exact IsIso.of_isIso_comp_right (ΦX.sheafFiber.map τ') ((ΦX.sheafFiberCompIso U).hom.app pbF)

/-- Canonical small étale pullback morphism `f^*_ét (μ_n^{⊗ i}) ⟶ μ_n^{⊗ i}` as abelian
sheaves, defined as the adjunction mate of `smallEtaleTateTwistPushforwardHom`. -/
@[expose] def smallEtaleTateTwistPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) :
    (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} f).obj
        (smallEtaleTateTwist Y n i) ⟶
      smallEtaleTateTwist X n i :=
  ((PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} f).homEquiv _ _).symm
    (smallEtaleTateTwistPushforwardHom f n hnY i)

/-- `smallEtaleTateTwistPullbackHom` factors through `smallEtalePullbackForgetHom` and the
forgotten `ZModLift n`-module pullback isomorphism `smallEtaleTateTwistModPullbackIso`. -/
lemma smallEtaleTateTwistPullbackHom_eq_forget {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) :
    smallEtaleTateTwistPullbackHom f n hnY i =
      (smallEtalePullbackForgetHom f (ZModLift n)).app (smallEtaleTateTwistMod Y n i) ≫
        (forgetModSheaf X (ZModLift n)).map (smallEtaleTateTwistModPullbackIso f n hnY i).hom := by
  let Λ := ZModLift.{u} n; let adjMod := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let ePF := forgetModSheafPushforwardIso f Λ
  let φ := (smallEtaleTateTwistModPullbackIso f n hnY i).hom
  apply ((eA f).homEquiv _ _).injective
  have hL : (eA f).homEquiv _ _ (smallEtaleTateTwistPullbackHom f n hnY i) =
      smallEtaleTateTwistPushforwardHom f n hnY i :=
    Equiv.apply_symm_apply ((eA f).homEquiv _ _) _
  have hR : (eA f).homEquiv _ _ ((smallEtalePullbackForgetHom f Λ).app
        (smallEtaleTateTwistMod Y n i) ≫ (forgetModSheaf X Λ).map φ) =
      smallEtaleTateTwistPushforwardHom f n hnY i := by
    rw [(eA f).homEquiv_naturality_right]
    have h1 : (eA f).homEquiv _ _ ((smallEtalePullbackForgetHom f Λ).app
        (smallEtaleTateTwistMod Y n i)) =
        (forgetModSheaf Y Λ).map (adjMod.unit.app (smallEtaleTateTwistMod Y n i)) ≫
          ePF.hom.app _ :=
      Equiv.apply_symm_apply ((eA f).homEquiv _ _) _
    have hn : (forgetModSheaf Y Λ).map ((f.smallEtalePushforward (ModuleCat.{u} Λ)).map φ) ≫
          ePF.hom.app (smallEtaleTateTwistMod X n i) =
        ePF.hom.app _ ≫ (eF f).map ((forgetModSheaf X Λ).map φ) := ePF.hom.naturality φ
    exact (cA (· ≫ _) h1).trans <| (Category.assoc _ _ _).trans <| (cA (_ ≫ ·) hn.symm).trans <|
      (Category.assoc _ _ _).symm.trans <| cA (· ≫ _) <|
        ((forgetModSheaf Y Λ).map_comp _ _).symm.trans <|
          cA (forgetModSheaf Y Λ).map (adjMod.homEquiv_unit _ _ φ).symm
  exact hL.trans hR.symm

/-- `smallEtaleTateTwistPullbackHom f n hnY i` is an isomorphism of abelian étale sheaves. -/
instance isIso_smallEtaleTateTwistPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (hnY : IsUnit (n : Γ(Y, ⊤))) (i : ℤ) :
    IsIso (smallEtaleTateTwistPullbackHom f n hnY i) := by
  rw [smallEtaleTateTwistPullbackHom_eq_forget]
  have h1 := isIso_smallEtalePullbackForgetHom f (ZModLift n) (smallEtaleTateTwistMod Y n i)
  have h2 : IsIso ((forgetModSheaf X (ZModLift n)).map
      (smallEtaleTateTwistModPullbackIso f n hnY i).hom) :=
    ((forgetModSheaf X (ZModLift n)).mapIso (smallEtaleTateTwistModPullbackIso f n hnY i)).isIso_hom
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

/-- Standard section `S ⟶ ℙ^{N-1}_S` of `projSpaceProj S N` for `1 ≤ N`, built inductively via
`projSpaceZeroIso` and the closed hyperplane immersions `projSpaceHyperplaneIncl`. -/
@[expose] def projSpaceSection (S : Scheme.{u}) : ∀ (N : ℕ), 1 ≤ N → (S ⟶ projSpaceOver S N)
  | 0, hN => absurd hN (by omega)
  | 1, _ => (projSpaceZeroIso S).inv
  | d + 2, _ => projSpaceSection S (d + 1) (by omega) ≫ projSpaceHyperplaneIncl S (d + 1)

/-- `projSpaceSection S N hN` is a section of `projSpaceProj S N`. -/
@[simp] lemma projSpaceSection_proj (S : Scheme.{u}) :
    ∀ (N : ℕ) (hN : 1 ≤ N), projSpaceSection S N hN ≫ projSpaceProj S N = 𝟙 S
  | 0, hN => absurd hN (by omega)
  | 1, _ => (projSpaceZeroIso S).inv_hom_id
  | d + 2, _ => by
    change (projSpaceSection S (d + 1) (by omega) ≫ projSpaceHyperplaneIncl S (d + 1)) ≫
      projSpaceProj S (d + 2) = 𝟙 S
    rw [Category.assoc, projSpaceHyperplaneIncl_proj, projSpaceSection_proj S (d + 1) (by omega)]

/-- For `1 ≤ N`, `smallEtaleTateTwistPushforwardHom (projSpaceProj S N) n hnS i` is a split
monomorphism of abelian étale sheaves on `S`. -/
lemma splitMono_smallEtaleTateTwistPushforwardHom_projSpace {S : Scheme.{u}} {N : ℕ} (hN : 1 ≤ N)
    (n : ℕ) [NeZero n] (hnS : IsUnit (n : Γ(S, ⊤))) (i : ℤ) :
    ∃ r : ((projSpaceProj S N).smallEtalePushforward AddCommGrpCat.{u}).obj
        (smallEtaleTateTwist (projSpaceOver S N) n i) ⟶ smallEtaleTateTwist S n i,
      smallEtaleTateTwistPushforwardHom (projSpaceProj S N) n hnS i ≫ r = 𝟙 _ := by
  let π := projSpaceProj S N; let s₀ := projSpaceSection S N hN
  let hnP := isUnit_natCast_of_hom π hnS
  have hsπ : s₀ ≫ π = 𝟙 S := projSpaceSection_proj S N hN
  let Λ := ZModLift.{u} n
  have hIsoId : IsIso (smallEtaleTateTwistPushforwardHom (𝟙 S) n hnS i) := by
    have : IsIso ((Scheme.Hom.smallEtaleAdjunction (𝟙 S) (ModuleCat.{u} Λ)).unit.app
        (smallEtaleTateTwistMod S n i)) :=
      ((Scheme.Hom.smallEtaleAdjunction (𝟙 S) (ModuleCat.{u} Λ)).toEquivalence.unitIso.app
        _).isIso_hom
    change IsIso ((forgetModSheaf S Λ).map
        (((Scheme.Hom.smallEtaleAdjunction (𝟙 S) (ModuleCat.{u} Λ)).homEquiv _ _)
          (smallEtaleTateTwistModPullbackIso (𝟙 S) n hnS i).hom) ≫
      (forgetModSheafPushforwardIso (𝟙 S) Λ).hom.app (smallEtaleTateTwistMod S n i))
    rw [(Scheme.Hom.smallEtaleAdjunction (𝟙 S) (ModuleCat.{u} Λ)).homEquiv_unit]; infer_instance
  have hEq : ∀ {f₁ f₂ : S ⟶ S} (hf : f₁ = f₂),
      smallEtaleTateTwistPushforwardHom f₁ n hnS i ≫
        (eqToIso (cA (fun g : S ⟶ S ↦ (g.smallEtalePushforward AddCommGrpCat.{u}).obj
          (smallEtaleTateTwist S n i)) hf)).hom =
      smallEtaleTateTwistPushforwardHom f₂ n hnS i := by
    rintro _ _ rfl; exact Category.comp_id _
  let r : ((π.smallEtalePushforward AddCommGrpCat.{u}).obj
        (smallEtaleTateTwist (projSpaceOver S N) n i)) ⟶ smallEtaleTateTwist S n i :=
    (π.smallEtalePushforward AddCommGrpCat.{u}).map
        (smallEtaleTateTwistPushforwardHom s₀ n hnP i) ≫
      (smallEtalePushforwardCompIso s₀ π AddCommGrpCat.{u}).hom.app (smallEtaleTateTwist S n i) ≫
      (eqToIso (cA (fun g : S ⟶ S ↦ (g.smallEtalePushforward AddCommGrpCat.{u}).obj
        (smallEtaleTateTwist S n i)) hsπ)).hom ≫
      (@asIso _ _ _ _ (smallEtaleTateTwistPushforwardHom (𝟙 S) n hnS i) hIsoId).inv
  refine ⟨r, ?_⟩
  dsimp only [r]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc _ ((π.smallEtalePushforward AddCommGrpCat.{u}).map _),
    smallEtaleTateTwistPushforwardHom_comp s₀ π n hnS i, hEq hsπ]
  exact (@asIso _ _ _ _ (smallEtaleTateTwistPushforwardHom (𝟙 S) n hnS i) hIsoId).hom_inv_id

private lemma finite_tensorProduct_of_finite {Λ : Type u} [CommRing Λ] [Finite Λ]
    {M N : Type u} [AddCommGroup M] [Module Λ M] [Finite M]
    [AddCommGroup N] [Module Λ N] [Finite N] : Finite (M ⊗[Λ] N) := by
  classical
  have := Fintype.ofFinite Λ; have := Fintype.ofFinite M; have := Fintype.ofFinite N
  refine Finite.of_surjective
    (fun f : M × N → Λ ↦ ∑ p : M × N, f p • (p.1 ⊗ₜ[Λ] p.2)) fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
    refine ⟨Pi.single (m, n) (1 : Λ), ?_⟩
    dsimp only
    rw [Finset.sum_eq_single (m, n)]
    · simp
    · intro p _ hp; simp [Pi.single_eq_of_ne hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  | add x y hx hy =>
    obtain ⟨fx, rfl⟩ := hx; obtain ⟨fy, rfl⟩ := hy
    exact ⟨fx + fy, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩

private lemma finite_moduleTensorPower {Λ : Type u} [CommRing Λ] [Finite Λ]
    (M : ModuleCat.{u} Λ) [Finite M] : ∀ k : ℕ, Finite (moduleTensorPower M k)
  | 0 => inferInstanceAs (Finite Λ)
  | k + 1 =>
    have := finite_moduleTensorPower M k
    finite_tensorProduct_of_finite (Λ := Λ) (M := moduleTensorPower M k) (N := M)

/-- For every strictly Henselian local ring `A` with `n ≠ 0` and `n ∈ Aˣ`,
`H⁰_ét(Spec A, μ_n^{⊗ i})` is finite. -/
lemma finite_H0_tateTwist_of_strictHenselian (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] (n : ℕ) [NeZero n] (hnA : IsUnit (n : A)) (i : ℤ) :
    Finite ((smallEtaleTateTwist (Spec (.of A)) n i).H 0) := by
  let S := Spec (.of A); let i₀ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let T₀ := Scheme.Etale.mk (𝟙 S); let hT₀ := Scheme.Etale.mkIdTerminal S
  let Λ := ZModLift.{u} n; let M := smallEtaleTateTwistMod S n i
  let pt₀ : (Scheme.pointSmallEtale i₀).fiber.obj T₀ := Over.homMk i₀ (Category.comp_id i₀)
  let hnS : IsUnit (n : Γ(S, ⊤)) := by
    simpa only [map_natCast] using hnA.map (Scheme.ΓSpecIso (.of A)).inv.hom
  have _ : IsIso ((Scheme.pointSmallEtale i₀).toPresheafFiber T₀ pt₀ M.obj) :=
    isIso_toPresheafFiber_of_strictHenselian A M T₀ hT₀ pt₀
  let _ := rootsOfUnityZModModule (IsLocalRing.ResidueField A) n
  let RMod : ModuleCat.{u} Λ :=
    ModuleCat.of Λ (Additive (rootsOfUnity n (IsLocalRing.ResidueField A)))
  let eStalk : M.obj.obj (op T₀) ≅ moduleTensorPower RMod (tateTwistExponent n i) :=
    asIso ((Scheme.pointSmallEtale i₀).toPresheafFiber T₀ pt₀ M.obj) ≪≫
      etaleStalkSheafTensorPowerIso i₀ (smallEtaleMuMod S n) (tateTwistExponent n i) ≪≫
      moduleTensorPowerMapIso (etaleStalkMuIso i₀ n hnS) (tateTwistExponent n i)
  have _ : Finite Λ := Finite.of_equiv (ZMod n) Equiv.ulift.symm
  have _ : Finite RMod := Finite.of_equiv (rootsOfUnity n (IsLocalRing.ResidueField A))
    Additive.ofMul
  have _ : Finite (moduleTensorPower RMod (tateTwistExponent n i)) :=
    finite_moduleTensorPower RMod (tateTwistExponent n i)
  let e0 : (smallEtaleTateTwist S n i).H 0 ≃ moduleTensorPower RMod (tateTwistExponent n i) :=
    (Sheaf.H.equiv₀ (smallEtaleTateTwist S n i) hT₀).toEquiv.trans
      (Equiv.ofBijective eStalk.hom ((ConcreteCategory.isIso_iff_bijective eStalk.hom).mp
        inferInstance))
  exact Finite.of_equiv _ e0.symm

private lemma extPullbackCore {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁]
    [Abelian C₂] [HasExt.{u} C₁] [HasExt.{u} C₂] (pb : C₁ ⥤ C₂) [pb.Additive]
    [PreservesFiniteLimits pb] [PreservesFiniteColimits pb] (T₁ : C₁ ⥤ C₁) (T₂ : C₂ ⥤ C₂)
    [T₁.Additive] [PreservesFiniteLimits T₁] [PreservesFiniteColimits T₁] [T₂.Additive]
    [PreservesFiniteLimits T₂] [PreservesFiniteColimits T₂] {M_a₁ M_b₁ M_i₁ I₁ : C₁}
    {M_a₂ M_b₂ M_i₂ I₂ : C₂} (ρ₁ : M_a₁ ⟶ T₁.obj I₁) (ρ₂ : M_a₂ ⟶ T₂.obj I₂)
    (add₁ : T₁.obj M_b₁ ⟶ M_i₁) (add₂ : T₂.obj M_b₂ ⟶ M_i₂) (ε : I₂ ⟶ pb.obj I₁)
    (φ_a : pb.obj M_a₁ ⟶ M_a₂) (φ_b : pb.obj M_b₁ ⟶ M_b₂) (φ_i : pb.obj M_i₁ ⟶ M_i₂)
    (σ : T₁ ⋙ pb ⟶ pb ⋙ T₂) (hadd : pb.map add₁ ≫ φ_i = σ.app M_b₁ ≫ T₂.map φ_b ≫ add₂)
    (hru : pb.map ρ₁ ≫ σ.app I₁ = φ_a ≫ ρ₂ ≫ T₂.map ε) {k : ℕ} (β₁ : Ext.{u} I₁ M_b₁ k)
    (β₂ : Ext.{u} I₂ M_b₂ k)
    (hβ : (Ext.mk₀ ε).comp ((β₁.mapExactFunctor pb).comp (Ext.mk₀ φ_b) (add_zero k)) (zero_add k) =
      β₂) :
    let α₁ : Ext.{u} M_a₁ M_i₁ k :=
      ((Ext.mk₀ ρ₁).comp (β₁.mapExactFunctor T₁) (zero_add k)).comp (Ext.mk₀ add₁) (add_zero k)
    let α₂ : Ext.{u} M_a₂ M_i₂ k :=
      ((Ext.mk₀ ρ₂).comp (β₂.mapExactFunctor T₂) (zero_add k)).comp (Ext.mk₀ add₂) (add_zero k)
    (α₁.mapExactFunctor pb).comp (Ext.mk₀ φ_i) (add_zero k) =
      (Ext.mk₀ φ_a).comp α₂ (zero_add k) := by
  intro α₁ α₂
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp β₁ σ
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hnat; dsimp only [α₁, α₂]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hadd,
    ← Ext.mk₀_comp_mk₀ (σ.app M_b₁), ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (σ.app M_b₁)),
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (pb.map ρ₁)), hnat,
    ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (pb.map ρ₁)), Ext.mk₀_comp_mk₀, hru,
    ← Ext.mk₀_comp_mk₀ φ_a, ← Ext.mk₀_comp_mk₀ ρ₂,
    Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ φ_a),
    Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ ρ₂),
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ φ_a),
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ ρ₂),
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (T₂.map ε))]
  conv_rhs => rw [← hβ]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ ρ₂),
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (T₂.map ε)),
    Ext.comp_assoc_of_third_deg_zero ((β₁.mapExactFunctor pb).mapExactFunctor T₂), Ext.mk₀_comp_mk₀]

/-- Base-change pullback compatibility of `projSpaceHyperplaneExtClass` along any `f : T ⟶ S`. -/
lemma projSpaceHyperplaneExtClass_pullback_exact {T S : Scheme.{u}} (f : T ⟶ S) (N n : ℕ) [NeZero n]
    (hnS : IsUnit (n : Γ(S, ⊤))) (i : ℤ) (j : ℕ) :
    let fP := projSpaceBaseChangeMap f N; let hnPS := isUnit_natCast_of_hom (projSpaceProj S N) hnS
    let hnT := isUnit_natCast_of_hom f hnS
    ((projSpaceHyperplaneExtClass S N n hnS i j).mapExactFunctor
          (PaperLib.EtaleCohomology.smallEtalePullback AddCommGrpCat.{u} fP)).comp
        (Ext.mk₀ (smallEtaleTateTwistPullbackHom fP n hnPS i)) (add_zero (2 * j)) =
      (Ext.mk₀ (smallEtaleTateTwistPullbackHom fP n hnPS (i - j))).comp
        (projSpaceHyperplaneExtClass T N n hnT i j) (zero_add (2 * j)) := by
  intro fP hnPS hnT
  cases j with
  | zero =>
    rw [projSpaceHyperplaneExtClass_zero, projSpaceHyperplaneExtClass_zero,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 1
    have hEq : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂),
        (eB fP).map (eqToHom (by rw [hk]) : smallEtaleTateTwist (projSpaceOver S N) n k₁ ⟶ _) ≫
          smallEtaleTateTwistPullbackHom fP n hnPS k₂ =
        smallEtaleTateTwistPullbackHom fP n hnPS k₁ ≫ eqToHom (by rw [hk]) := by
      rintro k₁ _ rfl; simp
    exact hEq (by omega)
  | succ k =>
    let PS := projSpaceOver S N; let PT := projSpaceOver T N; let Λ := ZModLift.{u} n
    let hnPT := isUnit_natCast_of_hom (projSpaceProj T N) hnT
    let pb := fP.smallEtalePullback (ModuleCat.{u} Λ); let m : ℤ := (k + 1 : ℕ)
    let M_aS := smallEtaleTateTwistMod PS n (i - m); let M_bS := smallEtaleTateTwistMod PS n m
    let M_iS := smallEtaleTateTwistMod PS n i
    let M_aT := smallEtaleTateTwistMod PT n (i - m); let M_bT := smallEtaleTateTwistMod PT n m
    let M_iT := smallEtaleTateTwistMod PT n i
    let _ := preservesFiniteLimits_tensorLeft_tateTwist PS n hnPS (i - m)
    let _ := preservesFiniteColimits_tensorLeft_tateTwist PS n hnPS (i - m)
    let _ : (tensorLeft M_aS).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _
      ((ObjectProperty.preservesFiniteLimits_iff _).mpr inferInstance)
    let _ := preservesFiniteLimits_tensorLeft_tateTwist PT n hnPT (i - m)
    let _ := preservesFiniteColimits_tensorLeft_tateTwist PT n hnPT (i - m)
    let _ : (tensorLeft M_aT).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _
      ((ObjectProperty.preservesFiniteLimits_iff _).mpr inferInstance)
    let φ_a := (smallEtaleTateTwistModPullbackIso fP n hnPS (i - m)).hom
    let φ_b := (smallEtaleTateTwistModPullbackIso fP n hnPS m).hom
    let φ_i := (smallEtaleTateTwistModPullbackIso fP n hnPS i).hom
    let addS : M_aS ⊗ M_bS ⟶ M_iS :=
      (smallEtaleTateTwistModAddIso PS n hnPS (i - m) m).hom ≫ eqToHom (by congr 1; omega)
    let addT : M_aT ⊗ M_bT ⟶ M_iT :=
      (smallEtaleTateTwistModAddIso PT n hnPT (i - m) m).hom ≫ eqToHom (by congr 1; omega)
    let σ : tensorLeft M_aS ⋙ pb ⟶ pb ⋙ tensorLeft M_aT :=
      { app := fun G ↦ (Functor.Monoidal.μIso pb M_aS G).inv ≫ (φ_a ▷ pb.obj G)
        naturality := fun {G₁ G₂} g ↦ by
          change pb.map (M_aS ◁ g) ≫ (Functor.Monoidal.μIso pb M_aS G₂).inv ≫ (φ_a ▷ pb.obj G₂) =
            (Functor.Monoidal.μIso pb M_aS G₁).inv ≫ (φ_a ▷ pb.obj G₁) ≫ (M_aT ◁ pb.map g)
          rw [← MonoidalCategory.whisker_exchange, ← Category.assoc, ← Category.assoc]
          congr 1; exact (Functor.OplaxMonoidal.δ_natural_right pb M_aS g).symm }
    have hadd : pb.map addS ≫ φ_i = σ.app M_bS ≫ ((M_aT ◁ φ_b) ≫ addT) := by
      dsimp only [σ, addS, addT]; rw [Functor.map_comp, Category.assoc, Category.assoc]
      have heq_pb : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂),
          pb.map (eqToHom (by rw [hk])) ≫ (smallEtaleTateTwistModPullbackIso fP n hnPS k₂).hom =
            (smallEtaleTateTwistModPullbackIso fP n hnPS k₁).hom ≫ eqToHom (by rw [hk]) := by
        rintro k₁ _ rfl; simp
      rw [heq_pb (show (i - m) + m = i by omega),
        ← Category.assoc _ (smallEtaleTateTwistModPullbackIso fP n hnPS _).hom,
        ← cancel_epi (Functor.Monoidal.μIso pb M_aS M_bS).hom, Iso.hom_inv_id_assoc,
        ← Category.assoc _ (M_aT ◁ φ_b), ← MonoidalCategory.tensorHom_def,
        ← Category.assoc (Functor.Monoidal.μIso pb M_aS M_bS).hom]
      exact cA (· ≫ eqToHom (by congr 1; omega))
        (smallEtaleTateTwistModPullbackIso_add fP n hnPS (i - m) m)
    have hru : pb.map (ρ_ M_aS).inv ≫ σ.app (𝟙_ _) =
        φ_a ≫ (ρ_ M_aT).inv ≫ (M_aT ◁ (Functor.Monoidal.εIso pb).hom) := by
      dsimp only [σ]
      have h1 := Functor.OplaxMonoidal.oplax_right_unitality pb M_aS
      have h2 : pb.map (ρ_ M_aS).inv ≫ (Functor.Monoidal.μIso pb M_aS (𝟙_ _)).inv =
          (ρ_ (pb.obj M_aS)).inv ≫ (pb.obj M_aS ◁ (Functor.Monoidal.εIso pb).hom) := by
        rw [h1, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
          Functor.Monoidal.εIso_hom, Functor.Monoidal.η_ε, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]; rfl
      rw [← Category.assoc, h2, Category.assoc, MonoidalCategory.whisker_exchange,
        ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]
    let βS := (forgetModuleExtAddEquiv PS Λ M_bS (2 * (k + 1))).symm
      (projSpaceHyperplanePow S N n hnS (k + 1))
    let βT := (forgetModuleExtAddEquiv PT Λ M_bT (2 * (k + 1))).symm
      (projSpaceHyperplanePow T N n hnT (k + 1))
    have hβ : (Ext.mk₀ (Functor.Monoidal.εIso pb).hom).comp
        ((βS.mapExactFunctor pb).comp (Ext.mk₀ φ_b) (add_zero (2 * (k + 1))))
        (zero_add (2 * (k + 1))) = βT := by
      have hpb := forgetModuleExtAddEquiv_smallEtaleTateTwistPullback fP n hnPS m
        (2 * (k + 1)) (projSpaceHyperplanePow S N n hnS (k + 1))
      rw [projSpaceHyperplanePow_baseChange f N n hnS (k + 1)] at hpb; exact hpb.symm
    let αS : Ext.{u} M_aS M_iS (2 * (k + 1)) :=
      ((Ext.mk₀ (ρ_ M_aS).inv).comp (βS.mapExactFunctor (tensorLeft M_aS)) (zero_add _)).comp
        (Ext.mk₀ addS) (add_zero _)
    let αT : Ext.{u} M_aT M_iT (2 * (k + 1)) :=
      ((Ext.mk₀ (ρ_ M_aT).inv).comp (βT.mapExactFunctor (tensorLeft M_aT)) (zero_add _)).comp
        (Ext.mk₀ addT) (add_zero _)
    have hModPb : (αS.mapExactFunctor pb).comp (Ext.mk₀ φ_i) (add_zero (2 * (k + 1))) =
        (Ext.mk₀ φ_a).comp αT (zero_add (2 * (k + 1))) :=
      extPullbackCore pb (tensorLeft M_aS) (tensorLeft M_aT) (ρ_ M_aS).inv (ρ_ M_aT).inv
        addS addT (Functor.Monoidal.εIso pb).hom φ_a φ_b φ_i σ hadd hru βS βT hβ
    let τ := smallEtalePullbackForgetHom fP Λ; let UT := forgetModSheaf PT Λ
    have hnatτ := Ext.mapExactFunctor_comp_mk₀_natTransApp αS τ
    rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hnatτ
    have hUT : ((αS.mapExactFunctor pb).mapExactFunctor UT).comp (Ext.mk₀ (UT.map φ_i))
        (add_zero (2 * (k + 1))) =
        (Ext.mk₀ (UT.map φ_a)).comp (αT.mapExactFunctor UT) (zero_add (2 * (k + 1))) := by
      have h := cA (fun x ↦ x.mapExactFunctor UT) hModPb
      simpa only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] using h
    let t_i : (eB fP).obj ((forgetModSheaf PS Λ).obj M_iS) ⟶ UT.obj (pb.obj M_iS) := τ.app M_iS
    let t_a : (eB fP).obj ((forgetModSheaf PS Λ).obj M_aS) ⟶ UT.obj (pb.obj M_aS) := τ.app M_aS
    have hτi : (smallEtaleTateTwistPullbackHom fP n hnPS i :
        (eB fP).obj ((forgetModSheaf PS Λ).obj M_iS) ⟶ UT.obj M_iT) = t_i ≫ UT.map φ_i :=
      smallEtaleTateTwistPullbackHom_eq_forget fP n hnPS i
    have hτa : (smallEtaleTateTwistPullbackHom fP n hnPS (i - m) :
        (eB fP).obj ((forgetModSheaf PS Λ).obj M_aS) ⟶ UT.obj M_aT) = t_a ≫ UT.map φ_a :=
      smallEtaleTateTwistPullbackHom_eq_forget fP n hnPS (i - m)
    let γS' : Ext.{u} ((eB fP).obj ((forgetModSheaf PS Λ).obj M_aS))
        ((eB fP).obj ((forgetModSheaf PS Λ).obj M_iS)) (2 * (k + 1)) :=
      (αS.mapExactFunctor (forgetModSheaf PS Λ)).mapExactFunctor (eB fP)
    let γT' : Ext.{u} (UT.obj M_aT) (UT.obj M_iT) (2 * (k + 1)) := αT.mapExactFunctor UT
    have hnatτ' : γS'.comp (Ext.mk₀ t_i) (add_zero _) =
        (Ext.mk₀ t_a).comp ((αS.mapExactFunctor pb).mapExactFunctor UT) (zero_add _) := hnatτ
    have hChain : γS'.comp (Ext.mk₀ (t_i ≫ UT.map φ_i)) (add_zero _) =
        (Ext.mk₀ (t_a ≫ UT.map φ_a)).comp γT' (zero_add _) := by
      rw [← Ext.mk₀_comp_mk₀ t_i (UT.map φ_i), ← Ext.comp_assoc_of_third_deg_zero, hnatτ',
        Ext.comp_assoc_of_third_deg_zero, hUT, ← Ext.comp_assoc_of_second_deg_zero,
        Ext.mk₀_comp_mk₀]
    exact (cA (fun z ↦ γS'.comp (Ext.mk₀ z) (add_zero _)) hτi).trans <|
      hChain.trans (cA (fun z ↦ (Ext.mk₀ z).comp γT' (zero_add _)) hτa.symm)

end TatePullbackAndHyperplaneExt

end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
