/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.AffineComplement
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Chart Vanishing and Diagonal Trivialization on `ℙ¹_A ×_A ℙ¹_A`

For any commutative ring `A` and `n ∈ Aˣ`, this module proves two geometric vanishing results for
the tautological hyperplane first Chern class `ξ = c₁(𝒪(1)) ∈ H²_ét(ℙ¹_A, μ_n)`:

1. **Affine-chart vanishing**: `ξ` restricts to `0` on each standard affine chart
   `polynomialChartι A i : Spec A[X] ↪ ℙ¹_A` (`i : Fin 2`).
2. **Diagonal trivialization**: on the relative self-product `X := ℙ¹_A ×_A ℙ¹_A` with diagonal
   closed immersion `Δ : ℙ¹_A ↪ X` and open complement `V_Δ := X \ Δ(ℙ¹_A)`, the explicit global
   section `s_Δ := u₀ ⊗ v₁ - u₁ ⊗ v₀` of `p₁^* 𝒪(1) ⊗ p₂^* 𝒪(1)` vanishes nowhere on `V_Δ`, whence
   `p₁^* ξ + p₂^* ξ` restricts to `0` on `V_Δ`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 3, LNM 305, Springer, 1973.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. VI §5.1.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open Category (assoc id_comp comp_id)
open scoped TensorProduct PaperLib Polynomial

universe u

namespace PaperLib

/-! ### Section 1: Global-Section Trivializations and Chart Vanishing -/

section ChartVanishing

/-- If an invertible sheaf `L` on `X` admits a nowhere-vanishing global section, then `L` is
trivial in `Pic(X)` and its étale first Chern class vanishes. -/
theorem etaleFirstChernClass_eq_zero_of_nonvanishing_top {X : Scheme.{u}} (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) (hs : L.obj.nonvanishingLocus s = ⊤) (n : ℕ) (hnX : IsUnit (n : Γ(X, ⊤))) :
    etaleFirstChernClass X n hnX (Additive.ofMul (LineBundleClass.mk L)) = 0 := by
  let σ : 𝟙_ X.Modules ⟶ L.obj :=
    (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimage
      { app W := ModuleCat.ofHom
          { toFun := fun r : Γ(X, W.unop) ↦ r • L.obj.presheaf.map (homOfLE le_top).op s
            map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ _
            map_smul' := fun r₁ r₂ ↦ mul_smul r₁ r₂ _ }
        naturality {W₁ W₂} i := ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
          let r' : Γ(X, W₁.unop) := r; let r₂ : Γ(X, W₂.unop) := X.presheaf.map i r'
          change r₂ • L.obj.presheaf.map (homOfLE (le_top : W₂.unop ≤ ⊤)).op s =
            L.obj.presheaf.map i (r' • L.obj.presheaf.map (homOfLE (le_top : W₁.unop ≤ ⊤)).op s)
          rw [← Quiver.Hom.op_unop i, L.obj.map_smul, ← L.obj.presheaf.map_comp_apply]; rfl }
  have : IsIso σ := Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun W ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr <| by
      change Function.Bijective (fun r : Γ(X, W) ↦
        r • L.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s)
      simpa [comp_id] using (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 ⊤)).mp hs.symm.le W
        (homOfLE le_top)
  have h1 : LineBundleClass.mk L = 1 :=
    LineBundleClass.mk_eq_one_iff.mpr ⟨(asIso σ).symm⟩
  rw [h1]; exact map_zero _

/-- Pullback of a global section `s : Γ(M, ⊤)` along `f : X ⟶ Y` via the adjunction unit. -/
@[expose] def pullbackGlobalSection {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (s : Γ(M, ⊤)) : Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app ⊤ s

/-- Pulling back a global section preserves nonvanishing: `f⁻¹(Y_s) ≤ X_{f^* s}`. -/
theorem preimage_nonvanishingLocus_le_pullbackGlobalSection {X Y : Scheme.{u}} (f : X ⟶ Y)
    (L : InvertibleSheaf Y) (s : Γ(L.obj, ⊤)) :
    f ⁻¹ᵁ L.obj.nonvanishingLocus s ≤
      ((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus
        (pullbackGlobalSection f L.obj s) := by
  let V := L.obj.nonvanishingLocus s; let W := f ⁻¹ᵁ V
  let pbL := (InvertibleSheaf.pullback f).obj L
  let σ : 𝟙_ Y.Modules ⟶ L.obj :=
    (SheafOfModules.fullyFaithfulForget Y.ringCatSheaf).preimage
      { app U := ModuleCat.ofHom
          { toFun := fun r : Γ(Y, U.unop) ↦ r • L.obj.presheaf.map (homOfLE le_top).op s
            map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ _
            map_smul' := fun r₁ r₂ ↦ mul_smul r₁ r₂ _ }
        naturality {U₁ U₂} i := ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
          let r' : Γ(Y, U₁.unop) := r; let r₂ : Γ(Y, U₂.unop) := Y.presheaf.map i r'
          change r₂ • L.obj.presheaf.map (homOfLE (le_top : U₂.unop ≤ ⊤)).op s =
            L.obj.presheaf.map i (r' • L.obj.presheaf.map (homOfLE (le_top : U₁.unop ≤ ⊤)).op s)
          rw [← Quiver.Hom.op_unop i, L.obj.map_smul, ← L.obj.presheaf.map_comp_apply]; rfl }
  have hσV : IsIso ((Scheme.Modules.restrictFunctor V.ι).map σ) :=
    Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦
      (ConcreteCategory.isIso_iff_bijective _).mpr <| by
        change Function.Bijective (fun r : Γ(Y, V.ι ''ᵁ U) ↦
          r • L.obj.presheaf.map (homOfLE (le_top : V.ι ''ᵁ U ≤ ⊤)).op s)
        exact (Scheme.Modules.le_nonvanishingLocus_iff s (homOfLE le_top : V ⟶ ⊤)).mp le_rfl
          (V.ι ''ᵁ U) (homOfLE (V.ι_image_le U))
  let σX : 𝟙_ X.Modules ⟶ pbL.obj :=
    (Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map σ
  have hσX_one : σX.app ⊤ (1 : Γ(X, ⊤)) = pullbackGlobalSection f L.obj s := by
    have hunit : ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (𝟙_ Y.Modules)).app ⊤
        (1 : Γ(Y, ⊤)) = (Scheme.Modules.pullbackObjUnitIso f).inv.app ⊤ (1 : Γ(X, ⊤)) := by
      have hhe := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom f
      rw [Adjunction.homEquiv_unit] at hhe
      have happ := congrArg (fun τ : 𝟙_ Y.Modules ⟶
          (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) ↦ τ.app ⊤ (1 : Γ(Y, ⊤))) hhe
      have h1 : (Scheme.Modules.pullbackObjUnitIso f).hom.app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (𝟙_ Y.Modules)).app ⊤
            (1 : Γ(Y, ⊤))) = (1 : Γ(X, ⊤)) :=
        happ.trans (map_one f.appTop.hom)
      have h2 := congrArg ((Scheme.Modules.pullbackObjUnitIso f).inv.app ⊤) h1
      change ((Scheme.Modules.pullbackObjUnitIso f).hom ≫
          (Scheme.Modules.pullbackObjUnitIso f).inv).app ⊤ _ = _ at h2
      rw [Iso.hom_inv_id] at h2
      exact h2
    have hnat := congrArg (fun τ : 𝟙_ Y.Modules ⟶
        (Scheme.Modules.pushforward f).obj pbL.obj ↦ τ.app ⊤ (1 : Γ(Y, ⊤)))
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality σ)
    have hσ1 : σ.app ⊤ (1 : Γ(Y, ⊤)) = s := by
      change (1 : Γ(Y, ⊤)) • L.obj.presheaf.map (𝟙 ⊤).op s = s; simp
    change ((Scheme.Modules.pullback f).map σ).app ⊤
        ((Scheme.Modules.pullbackObjUnitIso f).inv.app ⊤ (1 : Γ(X, ⊤))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.obj).app ⊤ s
    rw [← hunit, ← hσ1]; exact hnat.symm
  have hσX_iso : IsIso ((Scheme.Modules.restrictFunctor W.ι).map σX) := by
    have h1 : IsIso ((Scheme.Modules.restrictFunctor W.ι).map
        ((Scheme.Modules.pullback f).map σ)) := by
      have hnat := (Scheme.Modules.restrictPullbackIso f V W le_rfl).hom.naturality σ
      have hpb : IsIso ((Scheme.Modules.restrictFunctor V.ι ⋙
          Scheme.Modules.pullback (f.resLE V W le_rfl)).map σ) :=
        (inferInstance : IsIso ((Scheme.Modules.pullback (f.resLE V W le_rfl)).map
          ((Scheme.Modules.restrictFunctor V.ι).map σ)))
      have hcomp : IsIso ((Scheme.Modules.restrictFunctor W.ι).map
            ((Scheme.Modules.pullback f).map σ) ≫
          (Scheme.Modules.restrictPullbackIso f V W le_rfl).hom.app L.obj) := by
        change IsIso ((Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor W.ι).map σ ≫ _)
        rw [hnat]; exact IsIso.comp_isIso
      exact IsIso.of_isIso_comp_right _
        ((Scheme.Modules.restrictPullbackIso f V W le_rfl).hom.app L.obj)
    change IsIso ((Scheme.Modules.restrictFunctor W.ι).map
      ((Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map σ))
    rw [Functor.map_comp]; exact IsIso.comp_isIso
  refine (Scheme.Modules.le_nonvanishingLocus_iff (pullbackGlobalSection f L.obj s)
      (homOfLE le_top)).mpr fun W' j ↦ ?_
  let U' : W.toScheme.Opens := W.ι ⁻¹ᵁ W'
  have hU' : W.ι ''ᵁ U' = W' := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr j.le]
  have hbij : Function.Bijective (σX.app W') := by
    have hIsoU := Scheme.Modules.Hom.isIso_iff_isIso_app.mp hσX_iso U'
    have hbijU := (ConcreteCategory.isIso_iff_bijective _).mp hIsoU
    have hfun : (σX.app W' : Γ(X, W') → Γ(pbL.obj, W')) =
        (pbL.obj.presheaf.map (eqToHom hU'.symm).op) ∘
          (((Scheme.Modules.restrictFunctor W.ι).map σX).app U') ∘
          ((𝟙_ X.Modules).presheaf.map (eqToHom hU').op) := funext fun r ↦ by
      change σX.app W' r = pbL.obj.presheaf.map (eqToHom hU'.symm).op
        (σX.mapPresheaf.app (op (W.ι ''ᵁ U')) ((𝟙_ X.Modules).presheaf.map (eqToHom hU').op r))
      have hnat2 := σX.mapPresheaf.naturality_apply (eqToHom hU'.symm).op
        ((𝟙_ X.Modules).presheaf.map (eqToHom hU').op r)
      rw [← hnat2, ← (𝟙_ X.Modules).presheaf.map_comp_apply, ← op_comp, eqToHom_trans,
        eqToHom_refl, op_id, (𝟙_ X.Modules).presheaf.map_id]; rfl
    rw [hfun]
    exact ((ConcreteCategory.isIso_iff_bijective (pbL.obj.presheaf.map _)).mp inferInstance).comp
      (hbijU.comp ((ConcreteCategory.isIso_iff_bijective ((𝟙_ X.Modules).presheaf.map _)).mp
        inferInstance))
  have hact : (fun r : Γ(X, W') ↦ r • pbL.obj.presheaf.map (j ≫ homOfLE le_top).op
      (pullbackGlobalSection f L.obj s)) = σX.app W' := funext fun r ↦ by
    rw [← hσX_one]
    have hnat := σX.mapPresheaf.naturality_apply (j ≫ homOfLE (le_top : W ≤ ⊤)).op (1 : Γ(X, ⊤))
    have h1 : σX.app W' (1 : Γ(X, W')) = pbL.obj.presheaf.map (j ≫ homOfLE le_top).op
        (σX.app ⊤ (1 : Γ(X, ⊤))) := by
      have h1map : (𝟙_ X.Modules).presheaf.map (j ≫ homOfLE (le_top : W ≤ ⊤)).op (1 : Γ(X, ⊤)) =
          (1 : Γ(X, W')) := map_one (X.presheaf.map _).hom
      rw [← h1map]; exact hnat
    rw [← h1]
    let oneW : Γ(𝟙_ X.Modules, W') := (1 : Γ(X, W'))
    exact (Scheme.Modules.Hom.app_smul σX r oneW).symm.trans (congrArg (σX.app W') (mul_one r))
  exact hact ▸ hbij

/-- On every standard affine chart `D₊(X_i) ≅ 𝔸¹_R`, the hyperplane class `c₁(𝒪(1))` vanishes. -/
theorem projSpaceHyperplaneClassScheme_pullback_chart_eq_zero (R : Type u) [CommRing R]
    (i : Fin 2) (n : ℕ) (hn : IsUnit (n : R)) :
    smallEtaleMuCohomologyPullback (projectiveLine.polynomialChartι R i) n 2
        (projSpaceHyperplaneClassScheme R 2 n hn) = 0 := by
  let f := projectiveLine.polynomialChartι R i
  let L := projSpaceO1Scheme R 2
  let x_i : Γ(L.obj, ⊤) := Proj.toTwistingSheaf (projSpaceGrading R 2) rfl ⊤
    ⟨projectiveLine.coord R i, projectiveLine.coord_mem R i⟩
  have hnv : L.obj.nonvanishingLocus x_i = f.opensRange := by
    rw [projectiveLine.opensRange_polynomialChartι]
    exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun j : ULift.{u} (Fin 2) ↦ projectiveLine.coord R j.down)
      (fun j ↦ projectiveLine.coord_mem R j.down)
      (by rw [iSup_ulift]; exact projectiveLine.iSup_basicOpen_coord_eq_top R) 1
      ⟨projectiveLine.coord R i, projectiveLine.coord_mem R i⟩
  have htop : ((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus
      (pullbackGlobalSection f L.obj x_i) = ⊤ :=
    top_unique <| (by
      rw [← hnv]; exact preimage_nonvanishingLocus_le_pullbackGlobalSection f L x_i :
      f ⁻¹ᵁ f.opensRange ≤ _).trans' (fun z _ ↦ ⟨z, rfl⟩)
  change smallEtaleMuCohomologyPullback f n 2
      (etaleFirstChernClass (projectiveLine R) n _ (Additive.ofMul (LineBundleClass.mk L))) = 0
  rw [etaleFirstChernClass_pullback, toMul_ofMul, LineBundleClass.pullback_mk]
  exact etaleFirstChernClass_eq_zero_of_nonvanishing_top _ _ htop n _

end ChartVanishing

/-! ### Section 2: Diagonal Trivialization on `ℙ¹_A ×_A ℙ¹_A` -/

section DiagonalTrivialization

/-- The relative self-product `ℙ¹_A ×_A ℙ¹_A := projSpaceOver (ℙ¹_A) 2`. -/
abbrev projLineSelfProd (A : Type u) [CommRing A] : Scheme.{u} :=
  projSpaceOver (projectiveLine A) 2

/-- Second projection `p₂ : ℙ¹_A ×_A ℙ¹_A ⟶ ℙ¹_A`. -/
abbrev projLineSelfProdSnd (A : Type u) [CommRing A] :
    projLineSelfProd A ⟶ projectiveLine A :=
  projSpaceProj (projectiveLine A) 2

/-- First projection `p₁ : ℙ¹_A ×_A ℙ¹_A ⟶ ℙ¹_A`. -/
@[expose] def projLineSelfProdFst (A : Type u) [CommRing A] :
    projLineSelfProd A ⟶ projectiveLine A :=
  projSpaceBaseChangeMap (projectiveLine A ↘ Spec (.of A)) 2 ≫ (projSpaceSchemeIsoOver A 2).inv

/-- Diagonal closed immersion `Δ : ℙ¹_A ↪ ℙ¹_A ×_A ℙ¹_A`. -/
@[expose] def projLineDiag (A : Type u) [CommRing A] :
    projectiveLine A ⟶ projLineSelfProd A :=
  pullback.lift ((projSpaceSchemeIsoOver A 2).hom ≫ projSpaceToZ (Spec (.of A)) 2)
    (𝟙 (projectiveLine A)) (by
      rw [assoc, pullback.condition, comp_schemeToSpecULiftZ, comp_schemeToSpecULiftZ, id_comp])

/-- `Δ ≫ p₂ = 𝟙`. -/
@[reassoc (attr := simp)] theorem projLineDiag_snd (A : Type u) [CommRing A] :
    projLineDiag A ≫ projLineSelfProdSnd A = 𝟙 (projectiveLine A) :=
  pullback.lift_snd ..

/-- `Δ ≫ p₁ = 𝟙`. -/
@[reassoc (attr := simp)] theorem projLineDiag_fst (A : Type u) [CommRing A] :
    projLineDiag A ≫ projLineSelfProdFst A = 𝟙 (projectiveLine A) := by
  dsimp only [projLineSelfProdFst]
  have h1 : projLineDiag A ≫ projSpaceBaseChangeMap (projectiveLine A ↘ Spec (.of A)) 2 =
      (projSpaceSchemeIsoOver A 2).hom :=
    pullback.hom_ext
      (by rw [assoc, projSpaceBaseChangeMap_toZ]; exact pullback.lift_fst ..)
      (by rw [assoc, projSpaceBaseChangeMap_proj, projLineDiag_snd_assoc,
            projSpaceSchemeIsoOver_hom_proj]
          exact TauCeti.SymmetricAlgebra.over_eq_projToSpec _ _)
  rw [← assoc, h1, Iso.hom_inv_id]

/-- The diagonal `Δ : ℙ¹_A ↪ ℙ¹_A ×_A ℙ¹_A` is a closed immersion (section of a proper map). -/
instance instIsClosedImmersionProjLineDiag (A : Type u) [CommRing A] :
    IsClosedImmersion (projLineDiag A) :=
  (projLineDiag A).isClosedImmersion_of_comp_eq_id (projLineDiag_snd A)

/-- Open complement `V_Δ := (ℙ¹_A ×_A ℙ¹_A) \ Δ(ℙ¹_A)`. -/
@[expose] def projLineDiagOpenCompl (A : Type u) [CommRing A] : (projLineSelfProd A).Opens :=
  ⟨(Set.range (projLineDiag A))ᶜ, (projLineDiag A).isClosedEmbedding.isClosed_range.isOpen_compl⟩

private theorem tmulRight_le_nonvanishingLocus {X : Scheme.{u}} {L K : InvertibleSheaf X}
    [SheafOfModules.isInvertible X (L.obj ⊗ K.obj)]
    {U : X.Opens} (s₁ : Γ(L.obj, U)) (s₂ : Γ(K.obj, U))
    (h₁ : U ≤ L.obj.nonvanishingLocus s₁) (h₂ : U ≤ K.obj.nonvanishingLocus s₂) :
    U ≤ (L.obj ⊗ K.obj).nonvanishingLocus (Scheme.Modules.tmulRight L.obj s₂ s₁) := by
  refine (Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 U)).mpr fun W j ↦ ?_
  have hW1 : Function.Bijective fun r : Γ(X, W) ↦ r • L.obj.presheaf.map j.op s₁ := by
    simpa using (Scheme.Modules.le_nonvanishingLocus_iff s₁ (𝟙 U)).mp h₁ W j
  have hW2 := Scheme.Modules.bijective_tmulRight L.obj (K.obj.presheaf.map j.op s₂) fun W' k ↦ by
    simpa [comp_id, Functor.map_comp] using
      (Scheme.Modules.le_nonvanishingLocus_iff s₂ (𝟙 U)).mp h₂ W' (k ≫ j)
  have hEq : (fun r : Γ(X, W) ↦ r • (L.obj ⊗ K.obj).presheaf.map (j ≫ 𝟙 U).op
      (Scheme.Modules.tmulRight L.obj s₂ s₁)) =
      Scheme.Modules.tmulRight L.obj (K.obj.presheaf.map j.op s₂) ∘
        (fun r : Γ(X, W) ↦ r • L.obj.presheaf.map j.op s₁) := funext fun r ↦ by
    rw [comp_id, Scheme.Modules.map_tmulRight]; simp
  exact hEq ▸ hW2.comp hW1

private theorem projLineZ_coord_ratio (a : Fin 2) :
    let R := ULift.{u} ℤ
    let 𝒜 := projSpaceGrading R 2
    let Da := Proj.basicOpen 𝒜 (projectiveLine.coord R a)
    let ta : Γ(projectiveLine R, Da) := Proj.awayToSection 𝒜 (projectiveLine.coord R a)
      (HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem R a) 1
        (projectiveLine.coord R a.rev)
        (by rw [smul_eq_mul, mul_one]; exact projectiveLine.coord_mem R a.rev))
    Proj.toTwistingSheaf 𝒜 rfl Da
        ⟨projectiveLine.coord R a.rev, projectiveLine.coord_mem R a.rev⟩ =
      ta • Proj.toTwistingSheaf 𝒜 rfl Da
        ⟨projectiveLine.coord R a, projectiveLine.coord_mem R a⟩ := by
  intro R 𝒜 Da ta
  rw [Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1
      ⟨projectiveLine.coord R a.rev, projectiveLine.coord_mem R a.rev⟩
      (projectiveLine.coord_mem R a),
    Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1
      ⟨projectiveLine.coord R a, projectiveLine.coord_mem R a⟩ (projectiveLine.coord_mem R a)]
  have h1 : HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem R a) 1
      (projectiveLine.coord R a)
      (by rw [smul_eq_mul, mul_one]; exact projectiveLine.coord_mem R a) = 1 :=
    HomogeneousLocalization.val_injective _ (by
      simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one, pow_one]
      exact Localization.mk_self
        (⟨projectiveLine.coord R a, 1, pow_one _⟩ : Submonoid.powers (projectiveLine.coord R a)))
  rw [h1, map_one, one_smul]

private theorem projLineZ_chart_ratio_appTop (a : Fin 2) :
    let R := ULift.{u} ℤ
    let 𝒜 := projSpaceGrading R 2
    let Da := Proj.basicOpen 𝒜 (projectiveLine.coord R a)
    let ta : Γ(projectiveLine R, Da) := Proj.awayToSection 𝒜 (projectiveLine.coord R a)
      (HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem R a) 1
        (projectiveLine.coord R a.rev)
        (by rw [smul_eq_mul, mul_one]; exact projectiveLine.coord_mem R a.rev))
    (Scheme.ΓSpecIso (.of R[X])).hom
      ((projectiveLine.polynomialChartι R a).appLE Da ⊤
        (by
          dsimp only [Da]; rw [← projectiveLine.opensRange_polynomialChartι]
          exact (Scheme.Hom.preimage_opensRange _).ge)
        ta) = Polynomial.X := by
  intro R 𝒜 Da ta
  let aRev := HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem R a) 1
    (projectiveLine.coord R a.rev)
    (by rw [smul_eq_mul, mul_one]; exact projectiveLine.coord_mem R a.rev)
  have hchart := projectiveLine.chartSectionsEquiv_awayToSection R a aRev
  have hX : projectiveLine.awayEquivPolynomial R a aRev = Polynomial.X := by
    dsimp only [aRev]; rw [projectiveLine.awayEquivPolynomial_mk]
    exact projectiveLine.dehomogenize_coord_rev R a
  rw [← hX, ← hchart, projectiveLine.chartSectionsEquiv_apply, Scheme.Hom.appIso_hom']
  have hmap : (projectiveLine.awayι R a).appLE (projectiveLine.awayι R a ''ᵁ ⊤) ⊤
      (Scheme.Hom.preimage_image_eq _ _).ge
      ((projectiveLine R).presheaf.map (eqToHom (projectiveLine.image_awayι_top R a)).op ta) =
      (projectiveLine.awayι R a).appLE Da ⊤
        (by
          dsimp only [Da]; rw [← projectiveLine.image_awayι_top]
          exact (Scheme.Hom.preimage_image_eq _ _).ge) ta := by
    change (((projectiveLine R).presheaf.map
      (homOfLE (projectiveLine.image_awayι_top R a).le).op) ≫
      (projectiveLine.awayι R a).appLE (projectiveLine.awayι R a ''ᵁ ⊤) ⊤ _) ta = _
    rw [Scheme.Hom.map_appLE]
  rw [hmap]
  let eAw := (projectiveLine.awayEquivPolynomial R a).toRingEquiv.toCommRingCatIso
  have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality eAw.hom)
    ((projectiveLine.awayι R a).appLE Da ⊤
      (by
        dsimp only [Da]; rw [← projectiveLine.image_awayι_top]
        exact (Scheme.Hom.preimage_image_eq _ _).ge) ta)
  have h1 : (projectiveLine.polynomialChartι R a).appLE Da ⊤
        (by
          dsimp only [Da]; rw [← projectiveLine.opensRange_polynomialChartι]
          exact (Scheme.Hom.preimage_opensRange _).ge) =
      (projectiveLine.awayι R a).appLE Da ⊤
        (by
          dsimp only [Da]; rw [← projectiveLine.image_awayι_top]
          exact (Scheme.Hom.preimage_image_eq _ _).ge) ≫
      (Spec.map eAw.hom).appTop := by
    have ht : (Spec.map eAw.hom).appLE ⊤ ⊤ le_top = (Spec.map eAw.hom).appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; simp
    rw [← ht, Scheme.Hom.appLE_comp_appLE (Spec.map eAw.hom) (projectiveLine.awayι R a) Da ⊤ ⊤ _
      le_top]
    simp_rw [projectiveLine.polynomialChartι_def]; rfl
  rw [h1, ConcreteCategory.comp_apply]
  exact hnat

/-- **Diagonal Trivialization**: `p₁^* ξ + p₂^* ξ` restricts to `0` on `V_Δ = (ℙ¹_A ×_A ℙ¹_A) \ Δ`
for every commutative ring `A` and `n ∈ Aˣ`. -/
theorem projLineDiagOpenCompl_pullback_sum_hyperplaneClass_eq_zero (A : Type u) [CommRing A]
    (n : ℕ) (hn : IsUnit (n : A)) :
    smallEtaleMuCohomologyPullback (projLineDiagOpenCompl A).ι n 2
      (smallEtaleMuCohomologyPullback (projLineSelfProdFst A) n 2
          (projSpaceHyperplaneClassScheme A 2 n hn) +
        smallEtaleMuCohomologyPullback (projLineSelfProdSnd A) n 2
          (projSpaceHyperplaneClassScheme A 2 n hn)) = 0 := by
  let R := ULift.{u} ℤ; let 𝒜 := projSpaceGrading R 2
  let P := projectiveLine A; let X := projLineSelfProd A
  let p₁ := projLineSelfProdFst A; let p₂ := projLineSelfProdSnd A
  let Δ := projLineDiag A; let V := projLineDiagOpenCompl A
  let q₁ : X ⟶ projectiveLine R := projSpaceToZ P 2
  let q₂ : X ⟶ projectiveLine R :=
    p₂ ≫ (projSpaceSchemeIsoOver A 2).hom ≫ projSpaceToZ (Spec (.of A)) 2
  let O1Z := projSpaceO1Scheme R 2
  let L₁ : InvertibleSheaf X := (InvertibleSheaf.pullback q₁).obj O1Z
  let L₂ : InvertibleSheaf X := (InvertibleSheaf.pullback q₂).obj O1Z
  let L12 : InvertibleSheaf X := InvertibleSheaf.tensorProduct L₁ L₂
  have hL₁_iso : (InvertibleSheaf.pullback p₁).obj (projSpaceO1Scheme A 2) ≅ L₁ := by
    have hcomp : p₁ ≫ (projSpaceSchemeIsoOver A 2).hom =
        projSpaceBaseChangeMap (P ↘ Spec (.of A)) 2 := by
      dsimp only [p₁, projLineSelfProdFst]; rw [assoc, Iso.inv_hom_id, comp_id]
    exact (InvertibleSheaf.pullback p₁).mapIso (projSpaceSchemeIsoOverO1Iso A 2).symm ≪≫
      (InvertibleSheaf.pullbackComp p₁ (projSpaceSchemeIsoOver A 2).hom).app _ ≪≫
      invertibleSheafPullbackCongr hcomp _ ≪≫
      projSpaceBaseChangeO1Iso (P ↘ Spec (.of A)) 2
  have hL₂_iso : (InvertibleSheaf.pullback p₂).obj (projSpaceO1Scheme A 2) ≅ L₂ :=
    (InvertibleSheaf.pullback p₂).mapIso (projSpaceSchemeIsoOverO1Iso A 2).symm ≪≫
      (InvertibleSheaf.pullbackComp p₂ (projSpaceSchemeIsoOver A 2).hom).app _ ≪≫
      (InvertibleSheaf.pullbackComp (p₂ ≫ (projSpaceSchemeIsoOver A 2).hom)
        (projSpaceToZ (Spec (.of A)) 2)).app _ ≪≫
      invertibleSheafPullbackCongr (assoc p₂ _ _) _
  let xZ (i : Fin 2) : Γ(O1Z.obj, ⊤) := Proj.toTwistingSheaf 𝒜 rfl ⊤
    ⟨projectiveLine.coord R i, projectiveLine.coord_mem R i⟩
  let u (i : Fin 2) : Γ(L₁.obj, ⊤) := pullbackGlobalSection q₁ O1Z.obj (xZ i)
  let v (i : Fin 2) : Γ(L₂.obj, ⊤) := pullbackGlobalSection q₂ O1Z.obj (xZ i)
  let sΔ : Γ(L₁.obj ⊗ L₂.obj, ⊤) :=
    Scheme.Modules.tmulRight L₁.obj (v 1) (u 0) - Scheme.Modules.tmulRight L₁.obj (v 0) (u 1)
  let sΔ' : Γ(L12.obj, ⊤) := (InvertibleSheaf.tensorProductObjIso L₁ L₂).inv.app ⊤ sΔ
  have hD (a : Fin 2) :
      O1Z.obj.nonvanishingLocus (xZ a) = Proj.basicOpen 𝒜 (projectiveLine.coord R a) :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun j : ULift.{u} (Fin 2) ↦ projectiveLine.coord R j.down)
      (fun j ↦ projectiveLine.coord_mem R j.down)
      (by rw [iSup_ulift]; exact projectiveLine.iSup_basicOpen_coord_eq_top R) 1
      ⟨projectiveLine.coord R a, projectiveLine.coord_mem R a⟩
  let D (a : Fin 2) := Proj.basicOpen 𝒜 (projectiveLine.coord R a)
  let ta (a : Fin 2) : Γ(projectiveLine R, D a) := Proj.awayToSection 𝒜 (projectiveLine.coord R a)
    (HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem R a) 1
      (projectiveLine.coord R a.rev)
      (by rw [smul_eq_mul, mul_one]; exact projectiveLine.coord_mem R a.rev))
  have hrel (f : X ⟶ projectiveLine R) (a : Fin 2) :
      ((InvertibleSheaf.pullback f).obj O1Z).obj.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ D a ≤ ⊤)).op
          (pullbackGlobalSection f O1Z.obj (xZ a.rev)) =
        f.app (D a) (ta a) • ((InvertibleSheaf.pullback f).obj O1Z).obj.presheaf.map
          (homOfLE (le_top : f ⁻¹ᵁ D a ≤ ⊤)).op (pullbackGlobalSection f O1Z.obj (xZ a)) := by
    let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app O1Z.obj
    have hnat (i : Fin 2) :
        ((InvertibleSheaf.pullback f).obj O1Z).obj.presheaf.map
            (homOfLE (le_top : f ⁻¹ᵁ D a ≤ ⊤)).op (pullbackGlobalSection f O1Z.obj (xZ i)) =
        η.app (D a) (O1Z.obj.presheaf.map (homOfLE (le_top : D a ≤ ⊤)).op (xZ i)) := by
      exact (η.mapPresheaf.naturality_apply (homOfLE (le_top : D a ≤ ⊤)).op (xZ i)).symm
    rw [hnat a.rev, hnat a]
    have hrat : O1Z.obj.presheaf.map (homOfLE (le_top : D a ≤ ⊤)).op (xZ a.rev) =
        ta a • O1Z.obj.presheaf.map (homOfLE (le_top : D a ≤ ⊤)).op (xZ a) :=
      projLineZ_coord_ratio a
    rw [hrat, Scheme.Modules.Hom.app_smul]; rfl
  let _ : SheafOfModules.isInvertible X (L₁.obj ⊗ L₂.obj) :=
    (SheafOfModules.isInvertible X).prop_of_iso (InvertibleSheaf.tensorProductObjIso L₁ L₂)
      L12.property
  have hV_le : V ≤ L12.obj.nonvanishingLocus sΔ' := by
    rw [show L12.obj.nonvanishingLocus sΔ' = (L₁.obj ⊗ L₂.obj).nonvanishingLocus sΔ from
      Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.tensorProductObjIso L₁ L₂).symm sΔ]
    intro z hzV; by_contra hznv; apply hzV
    have hcov (w : projectiveLine R) : w ∈ D 0 ∨ w ∈ D 1 :=
      show w ∈ (D 0 : Set _) ∪ (D 1 : Set _) from
        (projectiveLine.basicOpen_coord_sup_eq_top R ▸ trivial : w ∈ D 0 ⊔ D 1)
    have hloc (a b : Fin 2) (hza : q₁ z ∈ D a) (hzb : q₂ z ∈ D b) :
        let W : X.Opens := q₁ ⁻¹ᵁ D a ⊓ q₂ ⁻¹ᵁ D b
        let r₁ : Γ(X, W) := X.presheaf.map (homOfLE inf_le_left).op (q₁.app (D a) (ta a))
        let r₂ : Γ(X, W) := X.presheaf.map (homOfLE inf_le_right).op (q₂.app (D b) (ta b))
        ∀ f0 : Γ(X, W),
          (L₁.obj ⊗ L₂.obj).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op sΔ =
            f0 • Scheme.Modules.tmulRight L₁.obj
              (L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v b))
              (L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u a)) →
          X.evaluation W z ⟨hza, hzb⟩ f0 = 0 := by
      intro W r₁ r₂ f0 hsW
      let uaW := L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u a)
      let vbW := L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v b)
      let gW := Scheme.Modules.tmulRight L₁.obj vbW uaW
      have hua : W ≤ L₁.obj.nonvanishingLocus uaW := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl (inf_le_left.trans (by
          dsimp only [D]; rw [← hD a]
          exact preimage_nonvanishingLocus_le_pullbackGlobalSection q₁ O1Z (xZ a)))
      have hvb : W ≤ L₂.obj.nonvanishingLocus vbW := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl (inf_le_right.trans (by
          dsimp only [D]; rw [← hD b]
          exact preimage_nonvanishingLocus_le_pullbackGlobalSection q₂ O1Z (xZ b)))
      have hgW : W ≤ (L₁.obj ⊗ L₂.obj).nonvanishingLocus gW :=
        tmulRight_le_nonvanishingLocus uaW vbW hua hvb
      have hznot : z ∉ X.basicOpen f0 := by
        intro hzb0
        have hmem : z ∈ (L₁.obj ⊗ L₂.obj).nonvanishingLocus
            ((L₁.obj ⊗ L₂.obj).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op sΔ) := by
          rw [hsW, Scheme.Modules.nonvanishingLocus_smul]
          exact ⟨hzb0, hgW ⟨hza, hzb⟩⟩
        rw [Scheme.Modules.nonvanishingLocus_map] at hmem
        exact hznv hmem.2
      exact (X.evaluation_eq_zero_iff_notMem_basicOpen (U := W) z ⟨hza, hzb⟩ f0).mpr hznot
    have huRev (a : Fin 2) (W : X.Opens) (hW : W ≤ q₁ ⁻¹ᵁ D a) :
        L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u a.rev) =
          X.presheaf.map (homOfLE hW).op (q₁.app (D a) (ta a)) •
            L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u a) := by
      have h := congrArg (L₁.obj.presheaf.map (homOfLE hW).op) (hrel q₁ a)
      change L₁.obj.presheaf.map (homOfLE hW).op
          (L₁.obj.presheaf.map (homOfLE (le_top : q₁ ⁻¹ᵁ D a ≤ ⊤)).op (u a.rev)) =
        L₁.obj.presheaf.map (homOfLE hW).op (q₁.app (D a) (ta a) •
          L₁.obj.presheaf.map (homOfLE (le_top : q₁ ⁻¹ᵁ D a ≤ ⊤)).op (u a)) at h
      rw [L₁.obj.map_smul, ← L₁.obj.presheaf.map_comp_apply,
        ← L₁.obj.presheaf.map_comp_apply] at h
      exact h
    have hvRev (b : Fin 2) (W : X.Opens) (hW : W ≤ q₂ ⁻¹ᵁ D b) :
        L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v b.rev) =
          X.presheaf.map (homOfLE hW).op (q₂.app (D b) (ta b)) •
            L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v b) := by
      have h := congrArg (L₂.obj.presheaf.map (homOfLE hW).op) (hrel q₂ b)
      change L₂.obj.presheaf.map (homOfLE hW).op
          (L₂.obj.presheaf.map (homOfLE (le_top : q₂ ⁻¹ᵁ D b ≤ ⊤)).op (v b.rev)) =
        L₂.obj.presheaf.map (homOfLE hW).op (q₂.app (D b) (ta b) •
          L₂.obj.presheaf.map (homOfLE (le_top : q₂ ⁻¹ᵁ D b ≤ ⊤)).op (v b)) at h
      rw [L₂.obj.map_smul, ← L₂.obj.presheaf.map_comp_apply,
        ← L₂.obj.presheaf.map_comp_apply] at h
      exact h
    have hsame : ∃ a : Fin 2, q₁ z ∈ D a ∧ q₂ z ∈ D a := by
      rcases hcov (q₁ z) with h10 | h11 <;> rcases hcov (q₂ z) with h20 | h21
      · exact ⟨0, h10, h20⟩
      · by_cases h11' : q₁ z ∈ D 1
        · exact ⟨1, h11', h21⟩
        · exfalso
          let W := q₁ ⁻¹ᵁ D 0 ⊓ q₂ ⁻¹ᵁ D 1
          let r₁ := X.presheaf.map (homOfLE (inf_le_left : W ≤ q₁ ⁻¹ᵁ D 0)).op (q₁.app (D 0) (ta 0))
          let r₂ := X.presheaf.map
            (homOfLE (inf_le_right : W ≤ q₂ ⁻¹ᵁ D 1)).op (q₂.app (D 1) (ta 1))
          have h01 : X.evaluation W z ⟨h10, h21⟩ (1 - r₁ * r₂) = 0 := hloc 0 1 h10 h21 _ <| by
            dsimp only [sΔ]
            rw [map_sub, Scheme.Modules.map_tmulRight, Scheme.Modules.map_tmulRight]
            have hu1 : L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u 1) =
                r₁ • L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u 0) :=
              huRev 0 W inf_le_left
            have hv0 : L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v 0) =
                r₂ • L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v 1) :=
              hvRev 1 W inf_le_right
            rw [hu1, hv0, Scheme.Modules.tmulRight_smul, LinearMap.map_smul, smul_smul, sub_smul,
              one_smul, mul_comm]
          have hr1_zero : X.evaluation W z ⟨h10, h21⟩ r₁ = 0 := by
            have hnot : z ∉ X.basicOpen r₁ := fun hb ↦ h11' <| by
              have hpre : X.basicOpen r₁ = W ⊓ q₁ ⁻¹ᵁ ((projectiveLine R).basicOpen (ta 0)) := by
                rw [Scheme.basicOpen_res, Scheme.Hom.preimage_basicOpen]
              have hta_bo : (projectiveLine R).basicOpen (ta 0) = D 0 ⊓ D 1 := by
                dsimp only [ta, D]
                rw [Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]; rfl
              rw [hpre, hta_bo] at hb; exact hb.2.2
            exact (X.evaluation_eq_zero_iff_notMem_basicOpen (U := W) z ⟨h10, h21⟩ r₁).mpr hnot
          rw [map_sub, map_one, map_mul, hr1_zero, zero_mul, sub_zero] at h01
          exact one_ne_zero h01
      · by_cases h21' : q₂ z ∈ D 1
        · exact ⟨1, h11, h21'⟩
        · exfalso
          let W := q₁ ⁻¹ᵁ D 1 ⊓ q₂ ⁻¹ᵁ D 0
          let r₁ := X.presheaf.map (homOfLE (inf_le_left : W ≤ q₁ ⁻¹ᵁ D 1)).op (q₁.app (D 1) (ta 1))
          let r₂ := X.presheaf.map
            (homOfLE (inf_le_right : W ≤ q₂ ⁻¹ᵁ D 0)).op (q₂.app (D 0) (ta 0))
          have h10' : X.evaluation W z ⟨h11, h20⟩ (r₁ * r₂ - 1) = 0 := hloc 1 0 h11 h20 _ <| by
            dsimp only [sΔ]
            rw [map_sub, Scheme.Modules.map_tmulRight, Scheme.Modules.map_tmulRight]
            have hu0 : L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u 0) =
                r₁ • L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u 1) :=
              huRev 1 W inf_le_left
            have hv1 : L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v 1) =
                r₂ • L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v 0) :=
              hvRev 0 W inf_le_right
            rw [hu0, hv1, Scheme.Modules.tmulRight_smul, LinearMap.map_smul, smul_smul, sub_smul,
              one_smul, mul_comm]
          have hr2_zero : X.evaluation W z ⟨h11, h20⟩ r₂ = 0 := by
            have hnot : z ∉ X.basicOpen r₂ := fun hb ↦ h21' <| by
              have hpre : X.basicOpen r₂ = W ⊓ q₂ ⁻¹ᵁ ((projectiveLine R).basicOpen (ta 0)) := by
                rw [Scheme.basicOpen_res, Scheme.Hom.preimage_basicOpen]
              have hta_bo : (projectiveLine R).basicOpen (ta 0) = D 0 ⊓ D 1 := by
                dsimp only [ta, D]
                rw [Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]; rfl
              rw [hpre, hta_bo] at hb; exact hb.2.2
            exact (X.evaluation_eq_zero_iff_notMem_basicOpen (U := W) z ⟨h11, h20⟩ r₂).mpr hnot
          rw [map_sub, map_one, map_mul, hr2_zero, mul_zero, zero_sub, neg_eq_zero] at h10'
          exact one_ne_zero h10'
      · exact ⟨1, h11, h21⟩
    obtain ⟨a, hza, hzb⟩ := hsame
    let zPt : Spec (X.residueField z) ⟶ X := X.fromSpecResidueField z
    let ιa := projectiveLine.polynomialChartι R a
    have hfac (f : X ⟶ projectiveLine R) (hfz : f z ∈ D a) :
        Set.range (zPt ≫ f) ⊆ Set.range ιa := by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Hom.comp_apply, X.fromSpecResidueField_apply z t, ← Scheme.Hom.coe_opensRange,
        projectiveLine.opensRange_polynomialChartι]
      exact hfz
    let h₁ : Spec (X.residueField z) ⟶ Spec (.of R[X]) :=
      IsOpenImmersion.lift ιa (zPt ≫ q₁) (hfac q₁ hza)
    let h₂ : Spec (X.residueField z) ⟶ Spec (.of R[X]) :=
      IsOpenImmersion.lift ιa (zPt ≫ q₂) (hfac q₂ hzb)
    have hh_eq : h₁ = h₂ := by
      have hev_eq : X.evaluation (q₁ ⁻¹ᵁ D a ⊓ q₂ ⁻¹ᵁ D a) z ⟨hza, hzb⟩
          (X.presheaf.map (homOfLE inf_le_left).op (q₁.app (D a) (ta a))) =
        X.evaluation (q₁ ⁻¹ᵁ D a ⊓ q₂ ⁻¹ᵁ D a) z ⟨hza, hzb⟩
          (X.presheaf.map (homOfLE inf_le_right).op (q₂.app (D a) (ta a))) := by
        let W := q₁ ⁻¹ᵁ D a ⊓ q₂ ⁻¹ᵁ D a
        let r₁ := X.presheaf.map (homOfLE (inf_le_left : W ≤ q₁ ⁻¹ᵁ D a)).op (q₁.app (D a) (ta a))
        let r₂ := X.presheaf.map (homOfLE (inf_le_right : W ≤ q₂ ⁻¹ᵁ D a)).op (q₂.app (D a) (ta a))
        have hcases : a = 0 ∨ a = 1 := by omega
        rcases hcases with rfl | rfl
        · have h0 : X.evaluation W z ⟨hza, hzb⟩ (r₂ - r₁) = 0 := hloc 0 0 hza hzb _ <| by
            dsimp only [sΔ]
            rw [map_sub, Scheme.Modules.map_tmulRight, Scheme.Modules.map_tmulRight]
            have hu1 : L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u 1) =
                r₁ • L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u 0) :=
              huRev 0 W inf_le_left
            have hv1 : L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v 1) =
                r₂ • L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v 0) :=
              hvRev 0 W inf_le_right
            rw [hu1, hv1, Scheme.Modules.tmulRight_smul, LinearMap.map_smul, sub_smul]
          rw [map_sub, sub_eq_zero] at h0; exact h0.symm
        · have h0 : X.evaluation W z ⟨hza, hzb⟩ (r₁ - r₂) = 0 := hloc 1 1 hza hzb _ <| by
            dsimp only [sΔ]
            rw [map_sub, Scheme.Modules.map_tmulRight, Scheme.Modules.map_tmulRight]
            have hu0 : L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u 0) =
                r₁ • L₁.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (u 1) :=
              huRev 1 W inf_le_left
            have hv0 : L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v 0) =
                r₂ • L₂.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (v 1) :=
              hvRev 1 W inf_le_right
            rw [hu0, hv0, Scheme.Modules.tmulRight_smul, LinearMap.map_smul, sub_smul]
          rw [map_sub, sub_eq_zero] at h0; exact h0
      have hfev (U : X.Opens) (hzU : z ∈ U) (hU : ⊤ ≤ zPt ⁻¹ᵁ U) (s : Γ(X, U)) :
          (Scheme.ΓSpecIso (X.residueField z)).hom (zPt.appLE U ⊤ hU s) =
            X.evaluation U z hzU s := by
        have hcomp : zPt.appLE U ⊤ hU ≫ (Scheme.ΓSpecIso (X.residueField z)).hom =
            X.evaluation U z hzU := by
          have h1 : zPt.appLE U ⊤ hU = (X.fromSpecStalk z).app U ≫
              (Spec.map (X.residue z)).appLE ((X.fromSpecStalk z) ⁻¹ᵁ U) ⊤ (by
                rw [← Scheme.Hom.comp_preimage]; exact hU) := by
            rw [← Scheme.Hom.appLE_eq_app (X.fromSpecStalk z),
              Scheme.Hom.appLE_comp_appLE (Spec.map (X.residue z)) (X.fromSpecStalk z) U _ ⊤
                le_rfl]
            rfl
          have ht : (Spec.map (X.residue z)).appLE ⊤ ⊤ le_top =
              (Spec.map (X.residue z)).appTop := by
            rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; simp
          rw [h1, Scheme.fromSpecStalk_app hzU, assoc, assoc, assoc, Scheme.Hom.map_appLE_assoc,
            ht, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
          rfl
        exact ConcreteCategory.congr_hom hcomp s
      have hX_val (f : X ⟶ projectiveLine R) (hfz : f z ∈ D a)
          (hf : Spec (X.residueField z) ⟶ Spec (.of R[X])) (hfacf : hf ≫ ιa = zPt ≫ f) :
          (Scheme.ΓSpecIso (X.residueField z)).hom
            (hf.appTop ((Scheme.ΓSpecIso (.of R[X])).inv Polynomial.X)) =
          X.evaluation (f ⁻¹ᵁ D a) z hfz (f.app (D a) (ta a)) := by
        rw [← projLineZ_chart_ratio_appTop a, Iso.hom_inv_id_apply]
        have h1 : hf.appTop (ιa.appLE (D a) ⊤ (by
              dsimp only [ιa, D]; rw [← projectiveLine.opensRange_polynomialChartι]
              exact (Scheme.Hom.preimage_opensRange _).ge) (ta a)) =
            (zPt ≫ f).appLE (D a) ⊤ (by
              rw [Scheme.Hom.comp_preimage]; intro t _; change f (zPt t) ∈ D a
              rw [X.fromSpecResidueField_apply z t]; exact hfz) (ta a) := by
          have ht : hf.appLE ⊤ ⊤ le_top = hf.appTop := by
            rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; simp
          rw [← ConcreteCategory.comp_apply, ← ht,
            Scheme.Hom.appLE_comp_appLE hf ιa (D a) ⊤ ⊤ _ le_top]
          simp_rw [hfacf]
        have h2 : (zPt ≫ f).appLE (D a) ⊤ (by
              rw [Scheme.Hom.comp_preimage]; intro t _; change f (zPt t) ∈ D a
              rw [X.fromSpecResidueField_apply z t]; exact hfz) (ta a) =
            zPt.appLE (f ⁻¹ᵁ D a) ⊤ (by
              intro t _; change zPt t ∈ f ⁻¹ᵁ D a
              rw [X.fromSpecResidueField_apply z t]; exact hfz) (f.app (D a) (ta a)) := by
          symm
          rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.appLE_eq_app f,
            Scheme.Hom.appLE_comp_appLE zPt f (D a) (f ⁻¹ᵁ D a) ⊤ le_rfl]
        rw [h1, h2]
        exact hfev (f ⁻¹ᵁ D a) hfz _ (f.app (D a) (ta a))
      have hev_res (f : X ⟶ projectiveLine R) (hfz : f z ∈ D a) (W' : X.Opens)
          (hW' : W' ≤ f ⁻¹ᵁ D a) (hzW' : z ∈ W') :
          X.evaluation W' z hzW' (X.presheaf.map (homOfLE hW').op (f.app (D a) (ta a))) =
          X.evaluation (f ⁻¹ᵁ D a) z hfz (f.app (D a) (ta a)) := by
        rw [Scheme.evaluation, ConcreteCategory.comp_apply, X.presheaf.germ_res_apply]; rfl
      have hXeq : (Scheme.ΓSpecIso (X.residueField z)).hom
            (h₁.appTop ((Scheme.ΓSpecIso (.of R[X])).inv Polynomial.X)) =
          (Scheme.ΓSpecIso (X.residueField z)).hom
            (h₂.appTop ((Scheme.ΓSpecIso (.of R[X])).inv Polynomial.X)) := by
        let W := q₁ ⁻¹ᵁ D a ⊓ q₂ ⁻¹ᵁ D a
        rw [hX_val q₁ hza h₁ (IsOpenImmersion.lift_fac _ _ _),
          hX_val q₂ hzb h₂ (IsOpenImmersion.lift_fac _ _ _),
          ← hev_res q₁ hza W inf_le_left ⟨hza, hzb⟩,
          ← hev_res q₂ hzb W inf_le_right ⟨hza, hzb⟩]
        exact hev_eq
      rw [← Spec.map_preimage h₁, ← Spec.map_preimage h₂]; congr 1
      apply CommRingCat.hom_ext
      refine Polynomial.ringHom_ext' ?_ ?_
      · ext ⟨m⟩
        have hm : ULift.up m = (m : R) := rfl
        rw [RingHom.comp_apply, RingHom.comp_apply, hm, map_intCast, map_intCast, map_intCast]
      · have hpre (h : Spec (X.residueField z) ⟶ Spec (.of R[X])) :
            (Spec.preimage h).hom Polynomial.X =
              (Scheme.ΓSpecIso (X.residueField z)).hom
                (h.appTop ((Scheme.ΓSpecIso (.of R[X])).inv Polynomial.X)) := by
          have hnat := ConcreteCategory.congr_hom
            (Scheme.ΓSpecIso_inv_naturality (Spec.preimage h)) Polynomial.X
          rw [Spec.map_preimage, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
          exact (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (X.residueField z)) _).symm.trans
            (congrArg (Scheme.ΓSpecIso (X.residueField z)).hom hnat)
        rw [hpre h₁, hpre h₂]; exact hXeq
    have hq_eq : zPt ≫ q₁ = zPt ≫ q₂ := by
      rw [← IsOpenImmersion.lift_fac ιa (zPt ≫ q₁) (hfac q₁ hza),
        ← IsOpenImmersion.lift_fac ιa (zPt ≫ q₂) (hfac q₂ hzb)]
      exact congrArg (· ≫ ιa) hh_eq
    have hz_eq : zPt = (zPt ≫ p₂) ≫ Δ :=
      pullback.hom_ext
        (by dsimp only [Δ, projLineDiag]; rw [assoc, pullback.lift_fst]; exact hq_eq)
        (by rw [assoc, projLineDiag_snd, comp_id])
    let t0 : Spec (X.residueField z) := ⟨⊥, inferInstance⟩
    exact ⟨p₂ z, by
      change Δ (p₂ z) = z
      rw [← X.fromSpecResidueField_apply z t0, ← Scheme.Hom.comp_apply zPt p₂,
        ← Scheme.Hom.comp_apply (zPt ≫ p₂) Δ, ← hz_eq]⟩
  have htop : ((InvertibleSheaf.pullback V.ι).obj L12).obj.nonvanishingLocus
      (pullbackGlobalSection V.ι L12.obj sΔ') = ⊤ :=
    top_unique <| (preimage_nonvanishingLocus_le_pullbackGlobalSection V.ι L12 sΔ').trans'
      fun z _ ↦ hV_le z.2
  have hLsum : LineBundleClass.pullback p₁ (LineBundleClass.mk (projSpaceO1Scheme A 2)) *
      LineBundleClass.pullback p₂ (LineBundleClass.mk (projSpaceO1Scheme A 2)) =
      LineBundleClass.mk L12 := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
    have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback p₁).obj (projSpaceO1Scheme A 2)) =
        LineBundleClass.mk L₁ :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨((SheafOfModules.isInvertible X).ι).mapIso hL₁_iso⟩
    have h2 : LineBundleClass.mk ((InvertibleSheaf.pullback p₂).obj (projSpaceO1Scheme A 2)) =
        LineBundleClass.mk L₂ :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨((SheafOfModules.isInvertible X).ι).mapIso hL₂_iso⟩
    rw [h1, h2]; exact (LineBundleClass.mk_tensorProduct L₁ L₂).symm
  change smallEtaleMuCohomologyPullback V.ι n 2
      (smallEtaleMuCohomologyPullback p₁ n 2
          (etaleFirstChernClass P n _
            (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme A 2)))) +
        smallEtaleMuCohomologyPullback p₂ n 2
          (etaleFirstChernClass P n _
            (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme A 2))))) = 0
  rw [etaleFirstChernClass_pullback, etaleFirstChernClass_pullback, toMul_ofMul,
    ← map_add, ← ofMul_mul, hLsum, etaleFirstChernClass_pullback, toMul_ofMul,
    LineBundleClass.pullback_mk]
  exact etaleFirstChernClass_eq_zero_of_nonvanishing_top _ _ htop n _

end DiagonalTrivialization

end PaperLib
