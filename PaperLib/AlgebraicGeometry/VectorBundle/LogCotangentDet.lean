module

public import PaperLib.AlgebraicGeometry.Differential.LogarithmicArrangement
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BundleExactness
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.LocallyConstant
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.RingTheory.Kaehler.FormallyEtale

/-!
# Determinant Formula for Logarithmic Cotangent Sheaves

This module proves Deligne's logarithmic cotangent determinant formula for normal crossings
divisors and simple normal crossings arrangements on smooth schemes over a field `K`, under
standard Lean axioms.

## Main results

* `PaperLib.AlgebraicGeometry.lineBundleClass_det_logCotangent_of_isNormalCrossings`:
  for a normal crossings ideal sheaf `D` on a smooth `K`-scheme `X`,
  `[det Ω¹_X(log D)] = [det Ω¹_{X/K}] · [ℐ_D]⁻¹` in `LineBundleClass X`.
* `PaperLib.AlgebraicGeometry.lineBundleClass_det_logCotangent_snc`:
  for a finite simple normal crossings arrangement `𝒟` on a smooth `K`-scheme `X`,
  `[det Ω¹_X(log D)] = [det Ω¹_{X/K}] · ∏_{D ∈ 𝒟} [𝒪_X(D)]` in `LineBundleClass X`.

## References

* P. Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in Math.
  163, Springer, 1970, Ch. II, §3.
* H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992,
  §2.3.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TopologicalSpace TauCeti.AlgebraicGeometry TauCeti.SmoothPair
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Internal-Hom Evaluation and Affine Rank Helpers -/

section PrivateHelpers

private noncomputable def ihomEvalUnitLin {X : Scheme.{u}} (M : X.Modules) (V : X.Opens) :
    Γ((ihom M).obj (𝟙_ X.Modules), V) →ₗ[Γ(X, V)] (Γ(M, V) →ₗ[Γ(X, V)] Γ(X, V)) where
  toFun δ :=
    { toFun := fun m ↦
        (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app (𝟙_ X.Modules)).hom
          δ).hom m
      map_add' := fun m₁ m₂ ↦ map_add _ m₁ m₂
      map_smul' := fun r m ↦ map_smul _ r m }
  map_add' δ₁ δ₂ := by
    ext m
    change ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app
      (𝟙_ X.Modules)).hom (δ₁ + δ₂)).hom m) = _
    erw [map_add, ModuleCat.hom_add, LinearMap.add_apply]
  map_smul' r δ := by
    ext m
    change ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app
      (𝟙_ X.Modules)).hom (r • δ)).hom m) = _
    erw [map_smul, ModuleCat.hom_smul, LinearMap.smul_apply]

private noncomputable def ihomEvalUnitApp {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (δ : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) : Γ(X, V) :=
  ihomEvalUnitLin M V δ m

private lemma ihomEvalUnitApp_eq_ev {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (δ : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomEvalUnitApp M V δ m =
      ((ihom.ev M).app (𝟙_ X.Modules)).app V
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) M
          ((ihom M).obj (𝟙_ X.Modules))).hom (m ⊗ₜ[Γ(X, V)] δ)) := by
  have h0 := ConcreteCategory.congr_hom
    (Functor.ihomComparison_ev (Scheme.Modules.sectionsFunctor V) M (𝟙_ X.Modules))
    (m ⊗ₜ[Γ(X, V)] δ)
  simp only [ModuleCat.hom_comp, ModuleCat.ihom_ev_app, ModuleCat.hom_ofHom] at h0
  exact h0

private lemma ihomEvalUnitApp_doubleDualMap {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (m : Γ(M, V)) (δ : Γ((ihom M).obj (𝟙_ X.Modules), V)) :
    ihomEvalUnitApp ((ihom M).obj (𝟙_ X.Modules)) V
        ((TauCeti.doubleDualMap M).app V m) δ =
      ihomEvalUnitApp M V δ m := by
  let F := Scheme.Modules.sectionsFunctor V
  let Mdual := (ihom M).obj (𝟙_ X.Modules)
  have h1 := ihomEvalUnitApp_eq_ev Mdual V ((TauCeti.doubleDualMap M).app V m) δ
  have hnat_mor : (𝟙 (F.obj Mdual) ⊗ₘ F.map (TauCeti.doubleDualMap M)) ≫
      Functor.LaxMonoidal.μ F Mdual ((ihom Mdual).obj (𝟙_ X.Modules)) =
      Functor.LaxMonoidal.μ F Mdual M ≫ F.map (Mdual ◁ TauCeti.doubleDualMap M) := by
    rw [← F.map_id, Functor.LaxMonoidal.μ_natural, ← MonoidalCategory.id_tensorHom]
  let δ' : F.obj Mdual := δ
  let m' : F.obj M := m
  have hnat' : (Functor.LaxMonoidal.μ F Mdual ((ihom Mdual).obj (𝟙_ X.Modules))).hom
      (δ ⊗ₜ[Γ(X, V)] (TauCeti.doubleDualMap M).app V m) =
      (F.map (Mdual ◁ TauCeti.doubleDualMap M)).hom
        ((Functor.LaxMonoidal.μ F Mdual M).hom (δ ⊗ₜ[Γ(X, V)] m)) := by
    have h0 := congrArg (fun f ↦ ModuleCat.Hom.hom f (δ' ⊗ₜ[Γ(X, V)] m')) hnat_mor
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, CategoryTheory.id_apply] at h0
    exact h0
  have hbr' : (F.map (β_ Mdual M).hom).hom ((Functor.LaxMonoidal.μ F Mdual M).hom
      (δ ⊗ₜ[Γ(X, V)] m)) =
      (Functor.LaxMonoidal.μ F M Mdual).hom (m ⊗ₜ[Γ(X, V)] δ) := by
    have h0 := congrArg (fun f ↦ ModuleCat.Hom.hom f (δ' ⊗ₜ[Γ(X, V)] m'))
      (Functor.LaxBraided.braided (F := F) Mdual M)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.braiding_hom_apply] at h0
    exact h0
  rw [h1]
  change (F.map ((ihom.ev Mdual).app (𝟙_ X.Modules))).hom
      ((Functor.LaxMonoidal.μ F Mdual ((ihom Mdual).obj (𝟙_ X.Modules))).hom
        (δ ⊗ₜ[Γ(X, V)] (TauCeti.doubleDualMap M).app V m)) = _
  rw [hnat', ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp,
    TauCeti.whiskerLeft_doubleDualMap_comp_ev, F.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, hbr', ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ihomEvalUnitApp_eq_ev]
  rfl

private lemma ihomEvalUnitApp_pre {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (U : X.Opens) (φ : Γ((ihom N).obj (𝟙_ X.Modules), U)) (m : Γ(M, U)) :
    ihomEvalUnitApp M U (((Scheme.Modules.sectionsFunctor U).map
        ((MonoidalClosed.pre f).app (𝟙_ X.Modules))).hom φ) m =
      ihomEvalUnitApp N U φ (Scheme.Modules.Hom.app f U m) := by
  let F := Scheme.Modules.sectionsFunctor U
  have hc := congrArg (fun S ↦ S.app (𝟙_ X.Modules)) (Functor.ihomComparison_whiskerLeft (F := F) f)
  change ((F.ihomComparison N).app (𝟙_ X.Modules) ≫
      (MonoidalClosed.pre (F.map f)).app (F.obj (𝟙_ X.Modules))) =
    (F.map ((MonoidalClosed.pre f).app (𝟙_ X.Modules)) ≫
      (F.ihomComparison M).app (𝟙_ X.Modules)) at hc
  have hφ := congrArg (fun l : _ ⟶ _ ↦ (l.hom φ).hom m) hc
  simp only [ModuleCat.hom_comp] at hφ
  exact hφ.symm

private lemma isIso_ihomComparison_sectionsFunctor_unit {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) {U : X.Opens} (hU : IsAffineOpen U) :
    IsIso (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor U) E.obj).app
      (𝟙_ X.Modules))) := by
  let P : ObjectProperty X.Modules := _root_.SheafOfModules.isQuasicoherent X.ringCatSheaf
  let _ : P.IsMonoidal := Scheme.Modules.isMonoidal_isQuasicoherent X
  let ι : P.FullSubcategory ⥤ X.Modules := P.ι
  let F : X.Modules ⥤ ModuleCat Γ(X, U) := Scheme.Modules.sectionsFunctor U
  let F_qc : P.FullSubcategory ⥤ ModuleCat Γ(X, U) := ι ⋙ F
  let _ : ι.LaxMonoidal :=
    { ε := 𝟙 _, μ := fun _ _ ↦ 𝟙 _, μ_natural_left := fun _ _ ↦ rfl,
      μ_natural_right := fun _ _ ↦ rfl,
      associativity := fun _ _ _ ↦ by
        dsimp
        rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.id_comp, Category.id_comp]
        erw [Category.comp_id]
        rfl
      left_unitality := fun _ ↦ by
        dsimp; rw [MonoidalCategory.id_whiskerRight, Category.id_comp]; rfl
      right_unitality := fun _ ↦ by
        dsimp; rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; rfl }
  let _ : F_qc.LaxMonoidal := Functor.LaxMonoidal.comp ι F
  have : IsIso (Functor.LaxMonoidal.ε F) := by
    rw [Scheme.Modules.sectionsFunctor_ε]; exact IsIso.id _
  have : IsIso (Functor.LaxMonoidal.ε F_qc) := by
    change IsIso (Functor.LaxMonoidal.ε (ι ⋙ F)); rw [Functor.LaxMonoidal.comp_ε]; infer_instance
  have (A B : P.FullSubcategory) : IsIso (Functor.LaxMonoidal.μ F_qc A B) := by
    have : A.obj.IsQuasicoherent := A.2; have : B.obj.IsQuasicoherent := B.2
    have : IsIso (Functor.LaxMonoidal.μ F A.obj B.obj) := isIso_sectionsFunctor_μ hU A.obj B.obj
    change IsIso (Functor.LaxMonoidal.μ F A.obj B.obj ≫ F.map (𝟙 (A.obj ⊗ B.obj)))
    rw [F.map_id, Category.comp_id]; infer_instance
  let _ : F_qc.Monoidal := Functor.Monoidal.ofLaxMonoidal F_qc
  let D_qc : P.FullSubcategory :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj
      (FiniteLocallyFreeSheaf.dual E)
  let Y_qc : P.FullSubcategory :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj E
  let _ : ExactPairing D_qc.obj Y_qc.obj := FiniteLocallyFreeSheaf.exactPairingDualObj E
  let _ : ExactPairing D_qc Y_qc := ObjectProperty.exactPairingFullSubcategory D_qc Y_qc
  let _ : ExactPairing (F_qc.obj D_qc) (F_qc.obj Y_qc) := F_qc.mapExactPairing D_qc Y_qc
  have hev : ε_ (F_qc.obj D_qc) (F_qc.obj Y_qc) =
      Functor.LaxMonoidal.μ F Y_qc.obj D_qc.obj ≫
        F.map ((ihom.ev Y_qc.obj).app (𝟙_ X.Modules)) ≫ inv (Functor.LaxMonoidal.ε F) := by
    rw [F_qc.mapExactPairing_evaluation D_qc Y_qc]
    have hε : ι.map (ε_ D_qc Y_qc) = (ihom.ev Y_qc.obj).app (𝟙_ X.Modules) := by
      have h1 : (ε_ D_qc Y_qc).hom = ε_ D_qc.obj Y_qc.obj :=
        ObjectProperty.exactPairingFullSubcategory_evaluation_hom D_qc Y_qc
      have h2 : (ε_ (FiniteLocallyFreeSheaf.dual E) E).hom = ε_ D_qc.obj Y_qc.obj := by
        rw [ObjectProperty.exactPairingFullSubcategory_evaluation_hom]; rfl
      exact h1.trans (h2.symm.trans (FiniteLocallyFreeSheaf.evaluation_leftDual_hom E))
    have hμ : Functor.LaxMonoidal.μ ι Y_qc D_qc = 𝟙 _ := rfl
    have hε0 : Functor.LaxMonoidal.ε ι = 𝟙 _ := rfl
    have hη : inv (Functor.LaxMonoidal.ε F_qc) = inv (Functor.LaxMonoidal.ε F) := by
      refine IsIso.inv_eq_of_hom_inv_id ?_
      change Functor.LaxMonoidal.ε (ι ⋙ F) ≫ inv (Functor.LaxMonoidal.ε F) = 𝟙 _
      rw [Functor.LaxMonoidal.comp_ε, hε0, F.map_id, Category.comp_id, IsIso.hom_inv_id]
    change Functor.LaxMonoidal.μ F_qc Y_qc D_qc ≫ F_qc.map (ε_ D_qc Y_qc) ≫
        inv (Functor.LaxMonoidal.ε F_qc) = _
    rw [Functor.LaxMonoidal.comp_μ, hμ, F.map_id, Category.comp_id]
    change Functor.LaxMonoidal.μ F Y_qc.obj D_qc.obj ≫
        F.map (ι.map (ε_ D_qc Y_qc)) ≫ inv (Functor.LaxMonoidal.ε F_qc) = _
    rw [hε, hη]
  have hcomp : (F.ihomComparison Y_qc.obj).app (𝟙_ X.Modules) ≫
      (ihom (F_qc.obj Y_qc)).map (inv (Functor.LaxMonoidal.ε F)) =
      (TauCeti.ihomUnitIso (F_qc.obj D_qc) (F_qc.obj Y_qc)).inv := by
    apply MonoidalClosed.uncurry_injective
    rw [TauCeti.ihomUnitIso_inv, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq,
      MonoidalCategory.whiskerLeft_comp_assoc, ihom.ev_naturality]
    change F.obj Y_qc.obj ◁ (F.ihomComparison Y_qc.obj).app (𝟙_ X.Modules) ≫
      (ihom.ev (F.obj Y_qc.obj)).app (F.obj (𝟙_ X.Modules)) ≫
        inv (Functor.LaxMonoidal.ε F) = _
    rw [Functor.ihomComparison_ev_assoc]
    exact hev.symm
  let _ : IsIso (((Scheme.Modules.sectionsFunctor U).ihomComparison E.obj).app (𝟙_ X.Modules) ≫
      (ihom (F.obj E.obj)).map (inv (Functor.LaxMonoidal.ε F))) := hcomp ▸ inferInstance
  exact IsIso.of_isIso_comp_right
    (((Scheme.Modules.sectionsFunctor U).ihomComparison E.obj).app (𝟙_ X.Modules))
    ((ihom (F.obj E.obj)).map (inv (Functor.LaxMonoidal.ε F)))

private noncomputable def pullbackSectionsEquiv {Y : Scheme.{u}} {U : Y.Opens}
    (hU : IsAffineOpen U) (E : FiniteLocallyFreeSheaf Y) :
    (moduleSpecΓFunctor (R := Γ(Y, U))).obj
        ((FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E).obj ≃ₗ[Γ(Y, U)]
      Γ(E.obj, U) :=
  let _ := hU.isOpenImmersion_fromSpec
  let e1 := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec E) ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app E.obj).symm
  ((moduleSpecΓFunctor (R := Γ(Y, U))).mapIso e1 ≪≫
    hU.restrictFromSpecCompModuleSpecΓFunctorIso.app E.obj).toLinearEquiv

private lemma rank_eq_of_sectionsBasis {Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf Y)
    {U : Y.Opens} (hU : IsAffineOpen U) {x : Y} (hxU : x ∈ U) {n : ℕ}
    (b : Module.Basis (Fin n) Γ(Y, U) Γ(E.obj, U)) :
    E.rank x = n := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  obtain ⟨p, hp⟩ : x ∈ Set.range hU.fromSpec :=
    Scheme.Hom.mem_opensRange.mp (hU.opensRange_fromSpec.symm ▸ hxU)
  let ePull := FiniteLocallyFreeSheaf.isoFreeOfBasis
    ((FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E)
    ((b.map (pullbackSectionsEquiv hU E).symm).reindex Equiv.ulift.symm)
  have hrank := DFunLike.congr_fun
    (FiniteLocallyFreeSheaf.rank_eq_of_iso ((ObjectProperty.ι _).mapIso ePull)) p
  rw [FiniteLocallyFreeSheaf.rank_pullback_apply, FiniteLocallyFreeSheaf.rank_free_apply, hp,
    Nat.card_ulift, Nat.card_fin] at hrank
  exact hrank

private lemma zero_of_forall_sectionsFunctor {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      (Scheme.Modules.sectionsFunctor U).map f = 0) :
    f = 0 := by
  have : (kernel f).IsQuasicoherent := Scheme.Modules.isQuasicoherent_kernel f
  have : (cokernel (kernel.ι f)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_cokernel (kernel.ι f)
  let p : M ⟶ cokernel (kernel.ι f) := cokernel.π (kernel.ι f)
  let g : cokernel (kernel.ι f) ⟶ N := Abelian.coimageImageComparison f ≫ kernel.ι (cokernel.π f)
  have hfac : p ≫ g = f := Abelian.coimage_image_factorisation f
  have : Epi p := inferInstance
  have : Mono g := mono_comp (Abelian.coimageImageComparison f) (kernel.ι (cokernel.π f))
  have hz : IsZero (cokernel (kernel.ι f)) := by
    refine isZero_of_forall_sectionsFunctor fun x ↦ ?_
    obtain ⟨U, hxU, hU, hfU⟩ := h x
    refine ⟨U, hxU, hU, ?_⟩
    have : Epi ((Scheme.Modules.sectionsFunctor U).map p) :=
      epi_sectionsFunctor_of_epi hU p
    have : Mono ((Scheme.Modules.sectionsFunctor U).map g) :=
      mono_sectionsFunctor_of_mono hU g
    have hcomp : (Scheme.Modules.sectionsFunctor U).map p ≫
        (Scheme.Modules.sectionsFunctor U).map g = 0 := by
      rw [← Functor.map_comp, hfac, hfU]
    have hp0 : (Scheme.Modules.sectionsFunctor U).map p = 0 :=
      (cancel_mono ((Scheme.Modules.sectionsFunctor U).map g)).mp
        (hcomp.trans (Limits.zero_comp).symm)
    have hid0 : 𝟙 ((Scheme.Modules.sectionsFunctor U).obj (cokernel (kernel.ι f))) = 0 :=
      (cancel_epi ((Scheme.Modules.sectionsFunctor U).map p)).mp
        (by rw [Category.comp_id, hp0, Limits.zero_comp])
    rw [IsZero.iff_id_eq_zero]
    exact hid0
  rw [← hfac, hz.eq_zero_of_tgt p, Limits.zero_comp]

end PrivateHelpers

/-! ### 2. Affine Comparison for Locally Constant Exterior Powers -/

section LocalExteriorPower

private noncomputable def restrictFromSpecLocallyConstantExteriorPowerIso {X : Scheme.{u}}
    (r : LocallyConstant X ℕ) {n : ℕ} {U : X.Opens} (hU : IsAffineOpen U)
    (hUr : ∀ y ∈ U, r y = n) :
    have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    locallyConstantExteriorPower r ⋙ Scheme.Modules.restrictFunctor hU.fromSpec ≅
      Scheme.Modules.restrictFunctor hU.fromSpec ⋙
        _root_.SheafOfModules.exteriorPower (Spec Γ(X, U)).sheaf n := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let eFrom : Scheme.Modules.restrictFunctor hU.fromSpec ≅
      Scheme.Modules.restrictFunctor U.ι ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.inv :=
    Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι
  exact Functor.isoWhiskerLeft (locallyConstantExteriorPower r) eFrom ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictLocallyConstantExteriorPowerIso r U hUr)
      (Scheme.Modules.restrictFunctor hU.isoSpec.inv) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (_root_.SheafOfModules.exteriorPower X.sheaf n) eFrom.symm ≪≫
    (restrictExteriorPowerIso hU.fromSpec n).symm

private noncomputable def sectionsLocallyConstantExteriorPowerIso {X : Scheme.{u}}
    (r : LocallyConstant X ℕ) {n : ℕ} {U : X.Opens} (hU : IsAffineOpen U)
    (hUr : ∀ y ∈ U, r y = n) (M : X.Modules) [M.IsQuasicoherent] :
    (Scheme.Modules.sectionsFunctor U).obj ((locallyConstantExteriorPower r).obj M) ≅
      (ModuleCat.exteriorPower.functor Γ(X, U) n).obj
        ((Scheme.Modules.sectionsFunctor U).obj M) :=
  let _ : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let R := Γ(X, U)
  let M' : (Spec R).Modules := (Scheme.Modules.restrictFunctor hU.fromSpec).obj M
  let _ : M'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec M
  let _ : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := R)).app M') :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'
  (hU.restrictFromSpecCompModuleSpecΓFunctorIso.app
      ((locallyConstantExteriorPower r).obj M)).symm ≪≫
    (moduleSpecΓFunctor (R := R)).mapIso
      ((restrictFromSpecLocallyConstantExteriorPowerIso r hU hUr).app M) ≪≫
    (moduleSpecΓFunctor (R := R)).mapIso
      ((_root_.SheafOfModules.exteriorPower (Spec R).sheaf n).mapIso
        (asIso ((Scheme.Modules.fromTildeΓNatTrans (R := R)).app M')).symm) ≪≫
    (moduleSpecΓFunctor (R := R)).mapIso
      (((tildeExteriorPowerNatIso (R := R) n).app ((moduleSpecΓFunctor (R := R)).obj M')).symm) ≪≫
    ((tilde.toTildeΓNatIso (R := R)).app
      ((ModuleCat.exteriorPower.functor R n).obj ((moduleSpecΓFunctor (R := R)).obj M'))).symm ≪≫
    (ModuleCat.exteriorPower.functor R n).mapIso
      (hU.restrictFromSpecCompModuleSpecΓFunctorIso.app M)

private lemma comp_iso_trans_hom {C : Type*} [Category C] {A B D A' B' D' : C}
    {f : A ⟶ A'} {g : B ⟶ B'} {h : D ⟶ D'} {e₁ : A ≅ B} {e₂ : B ≅ D} {e₁' : A' ≅ B'}
    {e₂' : B' ≅ D'} (h₁ : f ≫ e₁'.hom = e₁.hom ≫ g) (h₂ : g ≫ e₂'.hom = e₂.hom ≫ h) :
    f ≫ (e₁' ≪≫ e₂').hom = (e₁ ≪≫ e₂).hom ≫ h := by
  simp only [Iso.trans_hom, reassoc_of% h₁, h₂, Category.assoc]

private lemma sectionsLocallyConstantExteriorPowerIso_naturality {X : Scheme.{u}}
    (r : LocallyConstant X ℕ) {n : ℕ} {U : X.Opens} (hU : IsAffineOpen U)
    (hUr : ∀ y ∈ U, r y = n) {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (φ : M ⟶ N) :
    (Scheme.Modules.sectionsFunctor U).map ((locallyConstantExteriorPower r).map φ) ≫
        (sectionsLocallyConstantExteriorPowerIso r hU hUr N).hom =
      (sectionsLocallyConstantExteriorPowerIso r hU hUr M).hom ≫
        (ModuleCat.exteriorPower.functor Γ(X, U) n).map
          ((Scheme.Modules.sectionsFunctor U).map φ) := by
  let _ : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let R := Γ(X, U)
  let F : X.Modules ⥤ (Spec R).Modules := Scheme.Modules.restrictFunctor hU.fromSpec
  let G : (Spec R).Modules ⥤ ModuleCat R := moduleSpecΓFunctor (R := R)
  let P : (Spec R).Modules ⥤ (Spec R).Modules :=
    _root_.SheafOfModules.exteriorPower (Spec R).sheaf n
  let E : ModuleCat R ⥤ ModuleCat R := ModuleCat.exteriorPower.functor R n
  let T : ModuleCat R ⥤ (Spec R).Modules := tilde.functor R
  let ρ := hU.restrictFromSpecCompModuleSpecΓFunctorIso
  let η := restrictFromSpecLocallyConstantExteriorPowerIso r hU hUr
  let _ : (F.obj M).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec M
  let _ : (F.obj N).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec N
  let _ : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := R)).app (F.obj M)) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (F.obj M)
  let _ : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := R)).app (F.obj N)) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (F.obj N)
  let φ' : F.obj M ⟶ F.obj N := F.map φ
  have h1 : (Scheme.Modules.sectionsFunctor U).map ((locallyConstantExteriorPower r).map φ) ≫
      (ρ.app ((locallyConstantExteriorPower r).obj N)).symm.hom =
      (ρ.app ((locallyConstantExteriorPower r).obj M)).symm.hom ≫
        G.map (F.map ((locallyConstantExteriorPower r).map φ)) :=
    ρ.inv.naturality ((locallyConstantExteriorPower r).map φ)
  have h2 : G.map (F.map ((locallyConstantExteriorPower r).map φ)) ≫
      (G.mapIso (η.app N)).hom =
      (G.mapIso (η.app M)).hom ≫ G.map (P.map φ') := by
    simp only [Functor.mapIso_hom, Iso.app_hom, ← G.map_comp]
    exact congrArg G.map (η.hom.naturality φ)
  have h3_inner : φ' ≫ inv ((Scheme.Modules.fromTildeΓNatTrans (R := R)).app (F.obj N)) =
      inv ((Scheme.Modules.fromTildeΓNatTrans (R := R)).app (F.obj M)) ≫ T.map (G.map φ') := by
    rw [IsIso.comp_inv_eq, Category.assoc]
    exact (IsIso.eq_inv_comp _).mpr
      ((Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality φ').symm
  have h3 : G.map (P.map φ') ≫
      (G.mapIso (P.mapIso
        (asIso ((Scheme.Modules.fromTildeΓNatTrans (R := R)).app (F.obj N))).symm)).hom =
      (G.mapIso (P.mapIso
        (asIso ((Scheme.Modules.fromTildeΓNatTrans (R := R)).app (F.obj M))).symm)).hom ≫
        G.map (P.map (T.map (G.map φ'))) := by
    simp only [Functor.mapIso_hom, Iso.symm_hom, asIso_inv, ← G.map_comp, ← P.map_comp, h3_inner]
  have h4 : G.map (P.map (T.map (G.map φ'))) ≫
      (G.mapIso (((tildeExteriorPowerNatIso (R := R) n).app (G.obj (F.obj N))).symm)).hom =
      (G.mapIso (((tildeExteriorPowerNatIso (R := R) n).app (G.obj (F.obj M))).symm)).hom ≫
        G.map (T.map (E.map (G.map φ'))) := by
    simp only [Functor.mapIso_hom, Iso.symm_hom, ← G.map_comp]
    exact congrArg G.map ((tildeExteriorPowerNatIso (R := R) n).inv.naturality (G.map φ'))
  have h5 : G.map (T.map (E.map (G.map φ'))) ≫
      ((tilde.toTildeΓNatIso (R := R)).app (E.obj (G.obj (F.obj N)))).symm.hom =
      ((tilde.toTildeΓNatIso (R := R)).app (E.obj (G.obj (F.obj M)))).symm.hom ≫
        E.map (G.map φ') :=
    (tilde.toTildeΓNatIso (R := R)).inv.naturality (E.map (G.map φ'))
  have h6 : E.map (G.map φ') ≫ (E.mapIso (ρ.app N)).hom =
      (E.mapIso (ρ.app M)).hom ≫ E.map ((Scheme.Modules.sectionsFunctor U).map φ) := by
    simp only [Functor.mapIso_hom, Iso.app_hom, ← E.map_comp]
    exact congrArg E.map (ρ.hom.naturality φ)
  exact comp_iso_trans_hom h1 (comp_iso_trans_hom h2 (comp_iso_trans_hom h3
    (comp_iso_trans_hom h4 (comp_iso_trans_hom h5 h6))))

end LocalExteriorPower

/-! ### 3. Local Determinant Calculation on Normal Crossings Charts -/

section LocalChartDet

private lemma prod_ite_coord_eq_generator {K : Type u} [Field K] {R : Type u} [CommRing R]
    {σ : K →+* R} {I : Ideal R} (c : AlgebraicChart K σ I) :
    (∏ i : Fin c.n, if (i : ℕ) < c.r then c.coord (MvPolynomial.X i) else (1 : R)) =
      c.generator := by
  rw [c.generator_eq_prod]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin c.n ↦ (i : ℕ) < c.r)]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin c.n ↦ (i : ℕ) < c.r),
      if (i : ℕ) < c.r then c.coord (MvPolynomial.X i) else (1 : R)) =
      ∏ j : Fin c.r, c.coord (MvPolynomial.X (Fin.castLE c.le j)) := by
    refine Finset.prod_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin c.r)) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      refine ⟨Fin.castLE c.le j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, ?_⟩
      ext; rfl
    · intro i hi
      have hir : (i : ℕ) < c.r := (Finset.mem_filter.mp hi).2
      simp only [hir, ↓reduceIte]
      rfl
  have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin c.n ↦ ¬ (i : ℕ) < c.r),
      if (i : ℕ) < c.r then c.coord (MvPolynomial.X i) else (1 : R)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hir : ¬ (i : ℕ) < c.r := (Finset.mem_filter.mp hi).2
      simp [hir]
  rw [h1, h2, mul_one]

private noncomputable def detCotangentToLogCotangent (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings K) :
    (FiniteLocallyFreeSheaf.relativeDifferentials K X).det.obj ⟶
      (FiniteLocallyFreeSheaf.logCotangent K hD).det.obj :=
  let E₁ := FiniteLocallyFreeSheaf.relativeDifferentials K X
  let E₂ := FiniteLocallyFreeSheaf.logCotangent K hD
  let hrank : E₁.rank = E₂.rank :=
    LocallyConstant.ext fun x ↦ (rank_logCotangent_apply K hD x).symm
  let φ : E₁.obj ⟶ E₂.obj :=
    eqToHom (FiniteLocallyFreeSheaf.relativeDifferentials_obj K X) ≫
      cotangentToLogCotangent K X D ≫
      eqToHom (FiniteLocallyFreeSheaf.logCotangent_obj K hD).symm
  eqToHom (FiniteLocallyFreeSheaf.det_obj E₁) ≫
    (locallyConstantExteriorPower E₁.rank).map φ ≫
    eqToHom (by rw [hrank, FiniteLocallyFreeSheaf.det_obj])

private noncomputable def sectionsDualEquivOfIso {X : Scheme.{u}} {M N : X.Modules}
    (e : N ≅ (ihom M).obj (𝟙_ X.Modules)) (V : X.Opens)
    [IsIso ((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app (𝟙_ X.Modules))] :
    ((Scheme.Modules.sectionsFunctor V).obj N) ≃ₗ[Γ(X, V)]
      Module.Dual Γ(X, V) ((Scheme.Modules.sectionsFunctor V).obj M) :=
  let F := Scheme.Modules.sectionsFunctor V
  let eDual := F.mapIso e ≪≫ asIso ((Functor.ihomComparison F M).app (𝟙_ X.Modules))
  { toFun := fun η ↦ (eDual.hom.hom η).hom
    invFun := fun f ↦ eDual.inv.hom
      (ModuleCat.ofHom (X := F.obj M) (Y := F.obj (𝟙_ X.Modules)) f)
    left_inv := fun η ↦ ConcreteCategory.congr_hom eDual.hom_inv_id η
    right_inv := fun f ↦ by
      ext δ
      have h := ConcreteCategory.congr_hom eDual.inv_hom_id
        (ModuleCat.ofHom (X := F.obj M) (Y := F.obj (𝟙_ X.Modules)) f)
      exact ConcreteCategory.congr_hom h δ
    map_add' := fun η₁ η₂ ↦ by
      ext δ
      have h := LinearMap.map_add eDual.hom.hom η₁ η₂
      exact congrArg (fun g : F.obj M ⟶ F.obj (𝟙_ X.Modules) ↦ g.hom δ) h
    map_smul' := fun r η ↦ by
      ext δ
      have h := LinearMap.map_smul eDual.hom.hom r η
      exact congrArg (fun g : F.obj M ⟶ F.obj (𝟙_ X.Modules) ↦ g.hom δ) h }

private lemma sectionsDualEquivOfIso_apply {X : Scheme.{u}} {M N : X.Modules}
    (e : N ≅ (ihom M).obj (𝟙_ X.Modules)) (V : X.Opens)
    [IsIso ((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app (𝟙_ X.Modules))]
    (η : (Scheme.Modules.sectionsFunctor V).obj N)
    (δ : (Scheme.Modules.sectionsFunctor V).obj M) :
    sectionsDualEquivOfIso e V η δ = ihomEvalUnitApp M V (e.hom.app V η) δ := rfl

private lemma exists_local_cotangent_basis_diag_raw (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings K) (U : X.affineOpens)
    (c : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom) (D.ideal U)) :
    ∃ (bΩ : Module.Basis (Fin c.n) Γ(X, U.1)
        ((Scheme.Modules.sectionsFunctor U.1).obj (X.relativeDifferentials K)))
      (bLog : Module.Basis (Fin c.n) Γ(X, U.1)
        ((Scheme.Modules.sectionsFunctor U.1).obj (logCotangentSheaf K X D))),
      ∀ i : Fin c.n,
        ((Scheme.Modules.sectionsFunctor U.1).map (cotangentToLogCotangent K X D)).hom (bΩ i) =
          (if (i : ℕ) < c.r then c.coord (MvPolynomial.X i) else (1 : Γ(X, U.1))) • bLog i := by
  let R := Γ(X, U.1)
  let F := Scheme.Modules.sectionsFunctor U.1
  let : Algebra K R := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let : Algebra (MvPolynomial (Fin c.n) K) R := c.coord.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin c.n) K) R :=
    IsScalarTower.of_algebraMap_eq' c.coord_comp_C.symm
  have : Algebra.Etale (MvPolynomial (Fin c.n) K) R := c.etale
  let eDiff := TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv K X U
  let bK : Module.Basis (Fin c.n) R Ω[R⁄K] :=
    TauCeti.kaehlerBasisOfFormallyEtale K (MvPolynomial (Fin c.n) K) R
      (KaehlerDifferential.mvPolynomialBasis K (Fin c.n))
  have hbK : ∀ i : Fin c.n, eDiff (bK i) =
      (X.universalDerivation K).d (c.coord (MvPolynomial.X i)) := fun i ↦ by
    have hb0 : bK i = KaehlerDifferential.D K R (c.coord (MvPolynomial.X i)) := by
      rw [TauCeti.kaehlerBasisOfFormallyEtale_apply, KaehlerDifferential.mvPolynomialBasis_apply,
        KaehlerDifferential.map_D]
      rfl
    rw [hb0, TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D]
  let bΩ : Module.Basis (Fin c.n) R (F.obj (X.relativeDifferentials K)) := bK.map eDiff
  have hIsoComp : IsIso ((Functor.ihomComparison F (logTangentSheaf K X D)).app (𝟙_ X.Modules)) :=
    FiniteLocallyFreeSheaf.logTangent_obj K hD ▸
      isIso_ihomComparison_sectionsFunctor_unit (FiniteLocallyFreeSheaf.logTangent K hD) U.2
  let eLogIhom : logCotangentSheaf K X D ≅ (ihom (logTangentSheaf K X D)).obj (𝟙_ X.Modules) :=
    eqToIso (logCotangentSheaf_def K X D)
  let eLogDual := sectionsDualEquivOfIso eLogIhom U.1
  let bT : Module.Basis (Fin c.n) R (F.obj (logTangentSheaf K X D)) :=
    (logDerivationBasis c rfl).map (logTangentSectionsEquiv K U).symm
  let bLog : Module.Basis (Fin c.n) R (F.obj (logCotangentSheaf K X D)) :=
    bT.dualBasis.map eLogDual.symm
  let a : Fin c.n → R := fun i ↦ if (i : ℕ) < c.r then c.coord (MvPolynomial.X i) else 1
  have hcomp_eq : cotangentToLogCotangent K X D ≫ eLogIhom.hom =
      TauCeti.doubleDualMap (X.relativeDifferentials K) ≫
        (MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules) := by
    rw [cotangentToLogCotangent_def]
    simp only [eLogIhom, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine ⟨bΩ, bLog, fun i ↦ ?_⟩
  apply eLogDual.injective
  apply bT.ext
  intro j
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  simp only [bLog, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.dualBasis_apply_self]
  have hRHS : a i * (if j = i then (1 : R) else 0) = if j = i then a i else 0 := by
    split_ifs <;> simp
  rw [hRHS, sectionsDualEquivOfIso_apply]
  have h1 : eLogIhom.hom.app U.1
      (((Scheme.Modules.sectionsFunctor U.1).map (cotangentToLogCotangent K X D)).hom (bΩ i)) =
      ((Scheme.Modules.sectionsFunctor U.1).map
        ((MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules))).hom
        ((TauCeti.doubleDualMap (X.relativeDifferentials K)).app U.1 (eDiff (bK i))) := by
    have hstep := ConcreteCategory.congr_hom
      (congrArg (Scheme.Modules.sectionsFunctor U.1).map hcomp_eq) (bΩ i)
    simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hstep
    exact hstep
  rw [h1, ihomEvalUnitApp_pre (logTangentι K X D) U.1
    ((TauCeti.doubleDualMap (X.relativeDifferentials K)).app U.1 (eDiff (bK i))) (bT j),
    ihomEvalUnitApp_doubleDualMap, hbK i]
  let δj : Γ(logTangentSheaf K X D, U.1) := bT j
  have happ : (tangentSectionsEquiv K U
        (Scheme.Modules.Hom.app (logTangentι K X D) U.1 δj)) (c.coord (MvPolynomial.X i)) =
      ihomEvalUnitApp (X.relativeDifferentials K) U.1
        (Scheme.Modules.Hom.app (logTangentι K X D) U.1 δj)
        ((X.universalDerivation K).d (c.coord (MvPolynomial.X i))) :=
    tangentSectionsEquiv_apply K U
      (Scheme.Modules.Hom.app (logTangentι K X D) U.1 δj) (c.coord (MvPolynomial.X i))
  have hδj : (logTangentSectionsEquiv K U) δj = logDerivationBasis c rfl j :=
    (logTangentSectionsEquiv K U).apply_symm_apply _
  rw [show bT j = δj from rfl, ← happ, ← logTangentSectionsEquiv_apply, hδj,
    logDerivationBasis_apply, coe_logDerivElem, smul_apply, smul_eq_mul, coordDeriv_coord_X]
  rcases eq_or_ne j i with rfl | hji
  · simp [a]
  · simp [hji, hji.symm]

private lemma exists_local_cotangent_basis_diag (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings K) (U : X.affineOpens)
    (c : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom) (D.ideal U)) :
    let E₁ := FiniteLocallyFreeSheaf.relativeDifferentials K X
    let E₂ := FiniteLocallyFreeSheaf.logCotangent K hD
    let φ : E₁.obj ⟶ E₂.obj :=
      eqToHom (FiniteLocallyFreeSheaf.relativeDifferentials_obj K X) ≫
        cotangentToLogCotangent K X D ≫
        eqToHom (FiniteLocallyFreeSheaf.logCotangent_obj K hD).symm
    ∃ (bΩ : Module.Basis (Fin c.n) Γ(X, U.1) ((Scheme.Modules.sectionsFunctor U.1).obj E₁.obj))
      (bLog : Module.Basis (Fin c.n) Γ(X, U.1) ((Scheme.Modules.sectionsFunctor U.1).obj E₂.obj)),
      ∀ i : Fin c.n,
        ((Scheme.Modules.sectionsFunctor U.1).map φ).hom (bΩ i) =
          (if (i : ℕ) < c.r then c.coord (MvPolynomial.X i) else (1 : Γ(X, U.1))) • bLog i := by
  obtain ⟨bΩ₀, bLog₀, hdiag⟩ := exists_local_cotangent_basis_diag_raw K hD U c
  let F := Scheme.Modules.sectionsFunctor U.1
  let eE₁ := eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj K X)
  let eE₂ := eqToIso (FiniteLocallyFreeSheaf.logCotangent_obj K hD)
  refine ⟨bΩ₀.map (F.mapIso eE₁.symm).toLinearEquiv,
    bLog₀.map (F.mapIso eE₂.symm).toLinearEquiv, fun i ↦ ?_⟩
  simp only [Module.Basis.map_apply, Iso.toLinearEquiv_apply, Functor.mapIso_hom, Iso.symm_hom,
    Functor.map_comp, ConcreteCategory.comp_apply]
  have h1 : (F.map eE₁.hom).hom ((F.map eE₁.inv).hom (bΩ₀ i)) = bΩ₀ i :=
    ConcreteCategory.congr_hom
      (show F.map eE₁.inv ≫ F.map eE₁.hom = 𝟙 _ by rw [← F.map_comp, eE₁.inv_hom_id, F.map_id])
      (bΩ₀ i)
  rw [show eqToHom (FiniteLocallyFreeSheaf.relativeDifferentials_obj K X) = eE₁.hom from rfl, h1,
    hdiag i, map_smul]
  rfl

private lemma exteriorPowerTopEquiv_diag_apply {R : Type u} [CommRing R] {M₁ M₂ : Type u}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] {n : ℕ}
    (b₁ : Module.Basis (Fin n) R M₁) (b₂ : Module.Basis (Fin n) R M₂)
    (f : M₁ →ₗ[R] M₂) (a : Fin n → R) (hf : ∀ i, f (b₁ i) = a i • b₂ i)
    (x : ⋀[R]^n M₁) :
    b₂.exteriorPowerTopEquiv (exteriorPower.map n f x) =
      (∏ i, a i) * b₁.exteriorPowerTopEquiv x := by
  have hx : x = (b₁.exteriorPowerTopEquiv x) • exteriorPower.ιMulti R n b₁ := by
    have h := b₁.exteriorPowerTopEquiv.symm_apply_apply x
    rw [b₁.exteriorPowerTopEquiv_symm_apply] at h
    exact h.symm
  have hmap : exteriorPower.map n f (exteriorPower.ιMulti R n b₁) =
      (∏ i, a i) • exteriorPower.ιMulti R n b₂ := by
    rw [exteriorPower.map_apply_ιMulti,
      show (⇑f ∘ ⇑b₁) = fun i ↦ a i • b₂ i from funext hf,
      (exteriorPower.ιMulti R n).map_smul_univ]
  conv_lhs => rw [hx]
  rw [map_smul, hmap, smul_smul, map_smul, b₂.exteriorPowerTopEquiv_apply_ιMulti,
    Module.Basis.det_self, smul_eq_mul, mul_one, mul_comm]

private lemma exists_local_det_trivializations (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings K) (U : X.affineOpens)
    (c : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op U.1)).hom) (D.ideal U)) :
    ∃ (t₁ : ((Scheme.Modules.sectionsFunctor U.1).obj
          (FiniteLocallyFreeSheaf.relativeDifferentials K X).det.obj) ≃ₗ[Γ(X, U.1)] Γ(X, U.1))
      (t₂ : ((Scheme.Modules.sectionsFunctor U.1).obj
          (FiniteLocallyFreeSheaf.logCotangent K hD).det.obj) ≃ₗ[Γ(X, U.1)] Γ(X, U.1)),
      ∀ s, t₂ (((Scheme.Modules.sectionsFunctor U.1).map
          (detCotangentToLogCotangent K hD)).hom s) = c.generator * t₁ s := by
  let R := Γ(X, U.1)
  let F := Scheme.Modules.sectionsFunctor U.1
  let E₁ := FiniteLocallyFreeSheaf.relativeDifferentials K X
  let E₂ := FiniteLocallyFreeSheaf.logCotangent K hD
  let φ : E₁.obj ⟶ E₂.obj :=
    eqToHom (FiniteLocallyFreeSheaf.relativeDifferentials_obj K X) ≫
      cotangentToLogCotangent K X D ≫
      eqToHom (FiniteLocallyFreeSheaf.logCotangent_obj K hD).symm
  let φU : F.obj E₁.obj ⟶ F.obj E₂.obj := F.map φ
  let a : Fin c.n → R := fun i ↦ if (i : ℕ) < c.r then c.coord (MvPolynomial.X i) else 1
  obtain ⟨bΩ, bLog, hφ_basis⟩ := exists_local_cotangent_basis_diag K hD U c
  have hU_rank : ∀ y ∈ U.1, E₁.rank y = c.n := fun y hy ↦
    rank_eq_of_sectionsBasis E₁ U.2 hy bΩ
  have hrank : E₁.rank = E₂.rank :=
    LocallyConstant.ext fun x ↦ (rank_logCotangent_apply K hD x).symm
  have : E₁.obj.IsQuasicoherent :=
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj E₁).2
  have : E₂.obj.IsQuasicoherent :=
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj E₂).2
  have heq₂ : (locallyConstantExteriorPower E₁.rank).obj E₂.obj = E₂.det.obj := by
    rw [hrank, FiniteLocallyFreeSheaf.det_obj]
  let e1_det : F.obj E₁.det.obj ≅
      (ModuleCat.exteriorPower.functor R c.n).obj (F.obj E₁.obj) :=
    F.mapIso (eqToIso (FiniteLocallyFreeSheaf.det_obj E₁)) ≪≫
      sectionsLocallyConstantExteriorPowerIso E₁.rank U.2 hU_rank E₁.obj
  let e2_det : F.obj E₂.det.obj ≅
      (ModuleCat.exteriorPower.functor R c.n).obj (F.obj E₂.obj) :=
    F.mapIso (eqToIso heq₂.symm) ≪≫
      sectionsLocallyConstantExteriorPowerIso E₁.rank U.2 hU_rank E₂.obj
  have hnat_det : F.map (detCotangentToLogCotangent K hD) ≫ e2_det.hom =
      e1_det.hom ≫ (ModuleCat.exteriorPower.functor R c.n).map φU := by
    have hdet : detCotangentToLogCotangent K hD =
        eqToHom (FiniteLocallyFreeSheaf.det_obj E₁) ≫
          (locallyConstantExteriorPower E₁.rank).map φ ≫ eqToHom heq₂ := rfl
    have hcancel : F.map (eqToHom heq₂) ≫ F.map (eqToHom heq₂.symm) = 𝟙 _ := by
      rw [← F.map_comp, eqToHom_trans, eqToHom_refl]
      exact F.map_id _
    rw [hdet]
    dsimp only [e1_det, e2_det, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, reassoc_of% hcancel,
      sectionsLocallyConstantExteriorPowerIso_naturality E₁.rank U.2 hU_rank φ]
    exact (Category.assoc _ _ _).symm
  have hcomm : ∀ s, e2_det.hom.hom ((F.map (detCotangentToLogCotangent K hD)).hom s) =
      exteriorPower.map c.n φU.hom (e1_det.hom.hom s) := fun s ↦
    ConcreteCategory.congr_hom hnat_det s
  have h1 : ∃ (e1 : F.obj E₁.det.obj ≃ₗ[R] ⋀[R]^c.n (F.obj E₁.obj))
      (e2 : F.obj E₂.det.obj ≃ₗ[R] ⋀[R]^c.n (F.obj E₂.obj)),
      ∀ s, e2 ((F.map (detCotangentToLogCotangent K hD)).hom s) =
        exteriorPower.map c.n φU.hom (e1 s) :=
    ⟨e1_det.toLinearEquiv, e2_det.toLinearEquiv, hcomm⟩
  obtain ⟨e1, e2, he12⟩ := h1
  refine ⟨e1.trans bΩ.exteriorPowerTopEquiv, e2.trans bLog.exteriorPowerTopEquiv, fun s ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he12 s,
    exteriorPowerTopEquiv_diag_apply bΩ bLog φU.hom a hφ_basis (e1 s),
    prod_ite_coord_eq_generator c]

end LocalChartDet

/-! ### 4. Global Determinant Isomorphism -/

section GlobalIsomorphism

private lemma sectionsFunctor_ε_apply {X : Scheme.{u}} (U : X.Opens) (r : Γ(X, U)) :
    (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U)).hom r = r := by
  have h := congrArg (fun f ↦ f.hom r) (Scheme.Modules.sectionsFunctor_ε U)
  exact h

private lemma sectionsFunctor_inv_ε_apply {X : Scheme.{u}} (U : X.Opens)
    [IsIso (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U))]
    (r : (Scheme.Modules.sectionsFunctor U).obj (𝟙_ X.Modules)) :
    (inv (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U))).hom r = r := by
  have h1 : (inv (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U))).hom
      ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U)).hom r) = r :=
    ConcreteCategory.congr_hom
      (IsIso.hom_inv_id (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U))) r
  have h2 := sectionsFunctor_ε_apply U r
  rwa [h2] at h1

private lemma sectionsFunctor_map_rightUnitor_inv {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) :
    (Scheme.Modules.sectionsFunctor U).map (ρ_ M).inv =
      (ρ_ ((Scheme.Modules.sectionsFunctor U).obj M)).inv ≫
        ((Scheme.Modules.sectionsFunctor U).obj M ◁
          Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U)) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M (𝟙_ X.Modules) := by
  let F := Scheme.Modules.sectionsFunctor U
  have h := Functor.LaxMonoidal.right_unitality F M
  calc F.map (ρ_ M).inv
      = (ρ_ (F.obj M)).inv ≫ (ρ_ (F.obj M)).hom ≫ F.map (ρ_ M).inv := by
        rw [Iso.inv_hom_id_assoc]
    _ = (ρ_ (F.obj M)).inv ≫
          ((F.obj M ◁ Functor.LaxMonoidal.ε F) ≫
            Functor.LaxMonoidal.μ F M (𝟙_ X.Modules) ≫ F.map (ρ_ M).hom) ≫
          F.map (ρ_ M).inv := by rw [h]
    _ = (ρ_ (F.obj M)).inv ≫ (F.obj M ◁ Functor.LaxMonoidal.ε F) ≫
          Functor.LaxMonoidal.μ F M (𝟙_ X.Modules) := by
        rw [Category.assoc, Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
          Category.comp_id]

private lemma exists_det_iso_tensor_idealSheaf (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings K) :
    Nonempty ((FiniteLocallyFreeSheaf.relativeDifferentials K X).det.obj ≅
      (FiniteLocallyFreeSheaf.logCotangent K hD).det.obj ⊗ D.sheaf) := by
  let E₁ := FiniteLocallyFreeSheaf.relativeDifferentials K X
  let E₂ := FiniteLocallyFreeSheaf.logCotangent K hD
  let M₁ : X.Modules := E₁.det.obj
  let M₂ : X.Modules := E₂.det.obj
  let Q : X.Modules :=
    (Scheme.Modules.pushforward D.subschemeι).obj (SheafOfModules.unit D.subscheme.ringCatSheaf)
  let ιD : D.sheaf ⟶ 𝟙_ X.Modules := D.sheafι
  let πD : 𝟙_ X.Modules ⟶ Q :=
    SheafOfModules.unitToPushforwardObjUnit D.subschemeι.toRingCatSheafHom
  have hιπD : ιD ≫ πD = 0 := D.sheafι_toPushforwardSubscheme
  have : M₂.IsLocallyFree := InvertibleSheaf.isLocallyFree_obj E₂.det
  have : M₂.IsFiniteType := InvertibleSheaf.isFiniteType_obj E₂.det
  have : M₁.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj E₁.det
  have : M₂.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj E₂.det
  have : Q.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward _ D.subschemeι
  have : (M₂ ⊗ D.sheaf).IsQuasicoherent := inferInstance
  have : (M₂ ⊗ Q).IsQuasicoherent := inferInstance
  have hS_tensor : ((ShortComplex.mk ιD πD hιπD).map (tensorLeft M₂)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft M₂ D.shortExact_toPushforwardSubscheme
  let ιM₂ : M₂ ⊗ D.sheaf ⟶ M₂ := (M₂ ◁ ιD) ≫ (ρ_ M₂).hom
  let pM₂ : M₂ ⟶ M₂ ⊗ Q := (ρ_ M₂).inv ≫ (M₂ ◁ πD)
  have hιp : ιM₂ ≫ pM₂ = 0 := by
    dsimp only [ιM₂, pM₂]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact ((ShortComplex.mk ιD πD hιπD).map (tensorLeft M₂)).zero
  let S_iso : (ShortComplex.mk ιD πD hιπD).map (tensorLeft M₂) ≅
      ShortComplex.mk ιM₂ pM₂ hιp :=
    ShortComplex.isoMk (Iso.refl _) (ρ_ M₂) (Iso.refl _)
      (by simp [ιM₂]) (by simp [pM₂])
  have hS : (ShortComplex.mk ιM₂ pM₂ hιp).ShortExact :=
    ShortComplex.shortExact_of_iso S_iso hS_tensor
  let detφ : M₁ ⟶ M₂ := detCotangentToLogCotangent K hD
  have hcomp_zero : detφ ≫ pM₂ = 0 := by
    refine zero_of_forall_sectionsFunctor (detφ ≫ pM₂) fun x ↦ ?_
    obtain ⟨U, hxU, ⟨c⟩⟩ :=
      (Scheme.IdealSheafData.isNormalCrossings_iff_baseRingToStructurePresheaf K D).mp hD x
    refine ⟨U.1, hxU, U.2, ?_⟩
    obtain ⟨t₁, t₂, ht⟩ := exists_local_det_trivializations K hD U c
    let F := Scheme.Modules.sectionsFunctor U.1
    ext s
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    have hs : (F.map detφ).hom s = c.generator • t₂.symm (t₁ s) := by
      apply t₂.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul]
      exact ht s
    rw [hs]
    have hpU : F.map pM₂ =
        (ρ_ (F.obj M₂)).inv ≫ (F.obj M₂ ◁ (Functor.LaxMonoidal.ε F ≫ F.map πD)) ≫
          Functor.LaxMonoidal.μ F M₂ Q := by
      dsimp only [pM₂]
      rw [Functor.map_comp, sectionsFunctor_map_rightUnitor_inv, Category.assoc, Category.assoc,
        ← Functor.LaxMonoidal.μ_natural_right, ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [hpU, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    have htmul : ((ρ_ (F.obj M₂)).inv).hom (c.generator • t₂.symm (t₁ s)) =
        t₂.symm (t₁ s) ⊗ₜ[Γ(X, U.1)] c.generator := by
      change (c.generator • t₂.symm (t₁ s)) ⊗ₜ[Γ(X, U.1)] (1 : Γ(X, U.1)) = _
      rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    rw [htmul]
    have hmem : c.generator ∈ D.sections U.1 :=
      (D.sections_eq_ideal U).symm ▸ c.mem_ideal_iff.mpr dvd_rfl
    have hπ0 : (Functor.LaxMonoidal.ε F ≫ F.map πD).hom c.generator = 0 := by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, sectionsFunctor_ε_apply U.1 c.generator]
      exact (D.subschemeι_app_eq_zero_iff).mpr hmem
    change (Functor.LaxMonoidal.μ F M₂ Q).hom
        ((F.obj M₂ ◁ (Functor.LaxMonoidal.ε F ≫ F.map πD)).hom
          (t₂.symm (t₁ s) ⊗ₜ[Γ(X, U.1)] c.generator)) = 0
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, hπ0, TensorProduct.tmul_zero, map_zero]
  let α : M₁ ⟶ M₂ ⊗ D.sheaf := hS.fIsKernel.lift (KernelFork.ofι detφ hcomp_zero)
  have hα : α ≫ ιM₂ = detφ :=
    hS.fIsKernel.fac (KernelFork.ofι detφ hcomp_zero) WalkingParallelPair.zero
  have : IsIso α := by
    refine isIso_of_forall_sectionsFunctor α fun x ↦ ?_
    obtain ⟨U, hxU, ⟨c⟩⟩ :=
      (Scheme.IdealSheafData.isNormalCrossings_iff_baseRingToStructurePresheaf K D).mp hD x
    refine ⟨U.1, hxU, U.2, ?_⟩
    obtain ⟨t₁, t₂, ht⟩ := exists_local_det_trivializations K hD U c
    let R := Γ(X, U.1)
    let F := Scheme.Modules.sectionsFunctor U.1
    have : IsIso (Functor.LaxMonoidal.μ F M₂ D.sheaf) := isIso_sectionsFunctor_μ U.2 M₂ D.sheaf
    have hε_iso : IsIso (Functor.LaxMonoidal.ε F) := by
      rw [Scheme.Modules.sectionsFunctor_ε]; exact IsIso.id _
    have hmem : c.generator ∈ D.sections U.1 :=
      (D.sections_eq_ideal U).symm ▸ c.mem_ideal_iff.mpr dvd_rfl
    have hreg : IsSMulRegular R c.generator := fun x y hxy ↦
      sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp c.generator_mem_nonZeroDivisors).1 (x - y)
        (by rw [mul_sub, sub_eq_zero]; exact hxy))
    let gD : F.obj D.sheaf := D.sectionMk c.generator hmem
    let eD_lin : R →ₗ[R] F.obj D.sheaf :=
      { toFun := fun r ↦ r • gD
        map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ gD
        map_smul' := fun r₁ r₂ ↦ by rw [smul_eq_mul, mul_smul]; rfl }
    have heD_app : ∀ r : R, ((F.map ιD).hom (eD_lin r) : R) = c.generator * r := fun r ↦ by
      have h1 : (F.map ιD).hom (eD_lin r) = r • (F.map ιD).hom gD :=
        LinearMap.map_smul (F.map ιD).hom r gD
      have h2 : (F.map ιD).hom gD = (c.generator : F.obj (𝟙_ X.Modules)) :=
        D.sheafι_app_sectionMk c.generator hmem
      rw [h1, h2]
      exact mul_comm r c.generator
    have heD_bij : Function.Bijective eD_lin := by
      constructor
      · intro r₁ r₂ hr
        have h1 : c.generator * r₁ = c.generator * r₂ := by
          rw [← heD_app r₁, ← heD_app r₂, hr]
        exact hreg h1
      · intro d
        let sd : R := D.sheafι.app U.1 d
        have hd_mem : sd ∈ Ideal.span {c.generator} := by
          rw [← c.ideal_eq_span_generator, ← D.sections_eq_ideal]
          exact D.sheafι_app_mem U.1 d
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hd_mem
        refine ⟨r, D.sheafι_app_injective U.1 ?_⟩
        exact (heD_app r).trans hr.symm
    let eD : R ≃ₗ[R] F.obj D.sheaf := LinearEquiv.ofBijective eD_lin heD_bij
    let eProd : R ≃ₗ[R] (F.obj M₂ ⊗[R] F.obj D.sheaf) :=
      (TensorProduct.rid R R).symm.trans (TensorProduct.congr t₂.symm eD)
    let ιDU : F.obj D.sheaf ⟶ 𝟙_ (ModuleCat R) :=
      F.map ιD ≫ inv (Functor.LaxMonoidal.ε F)
    let ψ : (F.obj M₂ ⊗ F.obj D.sheaf : ModuleCat R) ⟶ F.obj M₂ :=
      (F.obj M₂ ◁ ιDU) ≫ (ρ_ (F.obj M₂)).hom
    have hμ_ι : Functor.LaxMonoidal.μ F M₂ D.sheaf ≫ F.map ιM₂ = ψ := by
      dsimp only [ιM₂, ψ, ιDU]
      rw [Functor.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural_right,
        Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc]
      have hru : Functor.LaxMonoidal.μ F M₂ (𝟙_ X.Modules) ≫ F.map (ρ_ M₂).hom =
          (F.obj M₂ ◁ inv (Functor.LaxMonoidal.ε F)) ≫ (ρ_ (F.obj M₂)).hom := by
        have h0 := (Functor.LaxMonoidal.right_unitality F M₂).symm
        calc Functor.LaxMonoidal.μ F M₂ (𝟙_ X.Modules) ≫ F.map (ρ_ M₂).hom
            = (F.obj M₂ ◁ inv (Functor.LaxMonoidal.ε F)) ≫
                (F.obj M₂ ◁ Functor.LaxMonoidal.ε F) ≫
                Functor.LaxMonoidal.μ F M₂ (𝟙_ X.Modules) ≫ F.map (ρ_ M₂).hom := by
              rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
                MonoidalCategory.whiskerLeft_id, Category.id_comp]
          _ = (F.obj M₂ ◁ inv (Functor.LaxMonoidal.ε F)) ≫ (ρ_ (F.obj M₂)).hom := by
              rw [h0]
      rw [hru]
    have hψ_eProd : ∀ r : R, t₂ (ψ.hom (eProd r)) = c.generator * r := fun r ↦ by
      have he : eProd r = t₂.symm 1 ⊗ₜ[R] eD r := by
        simp only [eProd, LinearEquiv.trans_apply, TensorProduct.rid_symm_apply,
          TensorProduct.congr_tmul]
        rw [show r = r • (1 : R) from ((smul_eq_mul r 1).trans (mul_one r)).symm,
          map_smul, TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one]
      rw [he]
      change t₂ (((ρ_ (F.obj M₂)).hom).hom
        ((F.obj M₂ ◁ ιDU).hom (t₂.symm 1 ⊗ₜ[R] eD r))) = _
      rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
      have hιDU : ιDU.hom (eD r) = c.generator * r := by
        dsimp only [ιDU]
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, sectionsFunctor_inv_ε_apply U.1]
        exact heD_app r
      change t₂ (ιDU.hom (eD r) • t₂.symm 1) = _
      rw [hιDU, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    have hψ_inj : Function.Injective ψ.hom := by
      intro x y hxy
      apply eProd.symm.injective
      have h1 : t₂ (ψ.hom (eProd (eProd.symm x))) = t₂ (ψ.hom (eProd (eProd.symm y))) := by
        rw [eProd.apply_symm_apply, eProd.apply_symm_apply, hxy]
      rw [hψ_eProd, hψ_eProd] at h1
      exact hreg h1
    have hα_eq : ∀ s : F.obj M₁,
        (inv (Functor.LaxMonoidal.μ F M₂ D.sheaf)).hom ((F.map α).hom s) = eProd (t₁ s) :=
      fun s ↦ by
      apply hψ_inj
      apply t₂.injective
      rw [hψ_eProd (t₁ s), ← ht s]
      congr 1
      have h1 : (F.map α ≫ inv (Functor.LaxMonoidal.μ F M₂ D.sheaf) ≫ ψ) = F.map detφ := by
        rw [← hμ_ι, IsIso.inv_hom_id_assoc, ← F.map_comp, hα]
      exact ConcreteCategory.congr_hom h1 s
    have hα_bij : Function.Bijective (F.map α).hom := by
      have hcomp_eq : ⇑(F.map α).hom =
          ⇑(Functor.LaxMonoidal.μ F M₂ D.sheaf).hom ∘ ⇑eProd ∘ ⇑t₁ := by
        funext s
        have h1 := congrArg (Functor.LaxMonoidal.μ F M₂ D.sheaf).hom (hα_eq s)
        have h2 := ConcreteCategory.congr_hom
          (IsIso.inv_hom_id (Functor.LaxMonoidal.μ F M₂ D.sheaf)) ((F.map α).hom s)
        exact h2.symm.trans h1
      rw [hcomp_eq]
      have hμ_bij : Function.Bijective (Functor.LaxMonoidal.μ F M₂ D.sheaf).hom :=
        (ConcreteCategory.isIso_iff_bijective (Functor.LaxMonoidal.μ F M₂ D.sheaf)).mp inferInstance
      exact hμ_bij.comp (eProd.bijective.comp t₁.bijective)
    exact (ConcreteCategory.isIso_iff_bijective (F.map α)).mpr hα_bij
  exact ⟨asIso α⟩

end GlobalIsomorphism

/-! ### 5. Main Determinant Formulas in `LineBundleClass X` -/

/-- **Deligne's logarithmic cotangent determinant formula** for a normal crossings divisor `D` on a
smooth `K`-scheme `X`: the determinant line bundle of the logarithmic cotangent sheaf
`Ω¹_X(log D)` satisfies `[det Ω¹_X(log D)] = [det Ω¹_{X/K}] · [ℐ_D]⁻¹` in `LineBundleClass X`. -/
theorem lineBundleClass_det_logCotangent_of_isNormalCrossings (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    {D : X.IdealSheafData} (hD : D.IsNormalCrossings K) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.logCotangent K hD).det =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.relativeDifferentials K X).det *
        (LineBundleClass.mk hD.isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
  obtain ⟨e⟩ := exists_det_iso_tensor_idealSheaf K hD
  let L₁ := (FiniteLocallyFreeSheaf.relativeDifferentials K X).det
  let L₂ := (FiniteLocallyFreeSheaf.logCotangent K hD).det
  let L_D := hD.isEffectiveCartier.toInvertibleSheaf
  have he : L₁.obj ≅ (InvertibleSheaf.tensorProduct L₂ L_D).obj :=
    e ≪≫ MonoidalCategory.whiskerLeftIso L₂.obj
        (eqToIso hD.isEffectiveCartier.toInvertibleSheaf_obj.symm) ≪≫
      (InvertibleSheaf.tensorProductObjIso L₂ L_D).symm
  have hmk : LineBundleClass.mk L₁ = LineBundleClass.mk L₂ * LineBundleClass.mk L_D := by
    rw [← LineBundleClass.mk_tensorProduct]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨he⟩
  rw [hmk, mul_inv_cancel_right]

/-- **Logarithmic cotangent determinant formula for simple normal crossings arrangements**: for a
finite simple normal crossings arrangement `𝒟` on a smooth `K`-scheme `X` with boundary ideal
`D = ∏_{C ∈ 𝒟} C`, the determinant line bundle of `Ω¹_X(log D)` satisfies
`[det Ω¹_X(log D)] = [det Ω¹_{X/K}] · ∏_{C ∈ 𝒟} [𝒪_X(C)]` in `LineBundleClass X`. -/
theorem lineBundleClass_det_logCotangent_snc (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.logCotangent K h𝒟.isNormalCrossings).det =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.relativeDifferentials K X).det *
        ∏ D ∈ 𝒟.attach,
          LineBundleClass.mk
            (h𝒟.isSmoothIrreducibleDivisor D.2).isEffectiveCartier.divisorLineBundle := by
  rw [lineBundleClass_det_logCotangent_of_isNormalCrossings K h𝒟.isNormalCrossings]
  congr 1
  have hEff : ∀ D ∈ 𝒟, D.IsEffectiveCartier := fun D hD ↦
    (h𝒟.isSmoothIrreducibleDivisor hD).isEffectiveCartier
  have hcongr : LineBundleClass.mk h𝒟.isNormalCrossings.isEffectiveCartier.toInvertibleSheaf =
      LineBundleClass.mk (TauCeti.isEffectiveCartier_prod hEff).toInvertibleSheaf :=
    LineBundleClass.mk_toInvertibleSheaf_congr _ _ (arrangementIdeal_def 𝒟)
  rw [hcongr, LineBundleClass.mk_toInvertibleSheaf_prod 𝒟 hEff, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun D _ ↦ ?_
  exact (Scheme.IdealSheafData.IsEffectiveCartier.mk_divisorLineBundle
    (h𝒟.isSmoothIrreducibleDivisor D.2).isEffectiveCartier).symm

end PaperLib.AlgebraicGeometry
