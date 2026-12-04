module

public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.FixedRankBundle
public import PaperLib.AlgebraicGeometry.RelativeProj.TwistPicard.ProjectiveBundle
public import PaperLib.AlgebraicGeometry.TangentPositivity.KovacsConjecture
public import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-!
# Endomorphism Splitting and Projective Triviality of Vector Bundles

This module establishes the bundle-splitting criteria used in the proof of
Andreatta–Wiśniewski projective-bundle descent:
1. Every line-bundle direct sum $\mathcal{L}^{\oplus r}$ is projectively trivial.
2. Every fixed-rank vector bundle on a nonempty subsingleton scheme (in particular
   $\mathrm{Spec}\,K$ and any $0$-dimensional smooth variety) is free.
3. Every smooth variety over an algebraically closed field $K$ admits a $K$-rational point.
4. For any vector bundle $\mathcal{E}$ of rank $r \ge 1$ on a smooth proper variety $X / K$ over
   $K = \overline{K}$, if $\mathcal{E}^\vee \otimes \mathcal{E} \cong \mathcal{O}_X^{\oplus r^2}$,
   then $\mathcal{E} \cong \mathcal{L}^{\oplus r}$ for some invertible sheaf $\mathcal{L}$ on $X$.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

section BasicFacts

/-- Every line-bundle direct sum $\mathcal{L}^{\oplus r}$ is projectively trivial. -/
theorem isProjectivelyTrivial_lineSum {X : Scheme.{u}} (L : InvertibleSheaf X) (r : ℕ) :
    (FixedRank.lineSum L r).IsProjectivelyTrivial := by
  rw [FixedRank.isProjectivelyTrivial_iff]
  have hEq : (toQuasicoherent X).obj (FixedRank.lineSum L r).obj =
      (toQuasicoherent X).obj (FixedRank.free X r).obj ⊗ L.toQuasicoherent :=
    ObjectProperty.FullSubcategory.ext (FixedRank.lineSum_obj_obj L r)
  let e : Over.mk (X.projectiveBundleToBase
        ((toQuasicoherent X).obj (FixedRank.lineSum L r).obj)) ≅
      Over.mk (X.projectiveBundleToBase
        ((toQuasicoherent X).obj (FixedRank.free X r).obj ⊗ L.toQuasicoherent)) :=
    Over.isoMk (X.projectiveBundleCongr (eqToIso hEq.symm))
      (X.projectiveBundleCongr_hom_toBase (eqToIso hEq.symm))
  let t : Over.mk (X.projectiveBundleToBase
        ((toQuasicoherent X).obj (FixedRank.free X r).obj ⊗ L.toQuasicoherent)) ≅
      Over.mk (X.projectiveBundleToBase ((toQuasicoherent X).obj (FixedRank.free X r).obj)) :=
    Over.isoMk
      (GradedQuasicoherentAlgebra.projectiveBundleTwistIso
        ((toQuasicoherent X).obj (FixedRank.free X r).obj) L)
      (GradedQuasicoherentAlgebra.projectiveBundleTwistIso_hom_toBase
        ((toQuasicoherent X).obj (FixedRank.free X r).obj) L)
  exact ⟨e ≪≫ t⟩

/-- Every smooth variety over an algebraically closed field $K$ admits a $K$-rational point. -/
theorem exists_ratPoint_of_isSmoothVarietyOver (K : Type u) [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothVarietyOver K] :
    ∃ x : Spec (.of K) ⟶ X, x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
  obtain ⟨L, hFL, hAL, hfin, _, g, _, hg⟩ :=
    Scheme.IsSmoothVarietyOver.exists_finite_isSeparable_point (K := K) (X := X)
  let _ : Field L := hFL
  let _ : Algebra K L := hAL
  let _ : Module.Finite K L := hfin
  have hbij : Function.Bijective (algebraMap K L) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : K ≃+* L := RingEquiv.ofBijective (algebraMap K L) hbij
  let s : Spec (.of K) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  refine ⟨s ≫ g, ?_⟩
  rw [Category.assoc, hg, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c
  change e.symm (algebraMap K L c) = c
  exact e.symm_apply_apply c

/-- Every fixed-rank vector bundle on a nonempty subsingleton scheme is free. -/
theorem fixedRank_iso_free_of_subsingleton (X : Scheme.{u}) [Nonempty X] [Subsingleton X]
    {r : ℕ} (E : FixedRank X r) :
    Nonempty (E ≅ FixedRank.free X r) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hxU, σ, hσ, hfin⟩ := E.obj.exists_generatingSections x
  have hUtop : U = ⊤ := top_unique fun y _ ↦ (Subsingleton.elim x y) ▸ hxU
  subst hUtop
  have hcard : Nat.card σ.I = r := by
    rw [← E.obj.rank_apply_eq_natCard hxU σ, E.rank_apply]
  have hFintype : Fintype σ.I := Fintype.ofFinite σ.I
  have hcard' : Fintype.card σ.I = Fintype.card (ULift.{u} (Fin r)) := by
    simpa [Nat.card_eq_fintype_card] using hcard
  let eI : σ.I ≃ ULift.{u} (Fin r) := Fintype.equivOfCardEq hcard'
  let eOver : E.obj.obj.over (⊤ : X.Opens) ≅
      _root_.SheafOfModules.free σ.I :=
    (asIso σ.π).symm
  let eTop : E.obj.obj.restrict (⊤ : X.Opens).ι ≅
      _root_.SheafOfModules.free σ.I :=
    Scheme.Modules.restrictIsoFreeOfOverIsoFree E.obj.obj ⊤ eOver
  let eRestr : (Scheme.Modules.pullback X.topIso.hom).obj E.obj.obj ≅
      _root_.SheafOfModules.free σ.I :=
    (Scheme.Modules.pullbackCongr X.topIso_hom).app E.obj.obj ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (⊤ : X.Opens).ι).symm).app E.obj.obj ≪≫
      eTop
  let eFreeX : FiniteLocallyFreeSheaf.free X σ.I ≅
      FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r)) :=
    PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeEquivIso X eI
  let eObj : E.obj.obj ≅ (FixedRank.free X r).obj.obj :=
    ((Scheme.Modules.pullbackId X).symm.app E.obj.obj) ≪≫
      ((Scheme.Modules.pullbackCongr X.topIso.inv_hom_id.symm).app E.obj.obj) ≪≫
      ((Scheme.Modules.pullbackComp X.topIso.inv X.topIso.hom).symm.app E.obj.obj) ≪≫
      ((Scheme.Modules.pullback X.topIso.inv).mapIso eRestr) ≪≫
      (SheafOfModules.pullbackObjFreeIso X.topIso.inv.toRingCatSheafHom σ.I) ≪≫
      (eqToIso (FiniteLocallyFreeSheaf.free_obj X σ.I).symm) ≪≫
      ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso eFreeX) ≪≫
      (eqToIso (FiniteLocallyFreeSheaf.free_obj X (ULift.{u} (Fin r)))) ≪≫
      (eqToIso (congrArg (fun M : FiniteLocallyFreeSheaf X ↦ M.obj)
        (FixedRank.free_obj X r).symm))
  exact ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ eObj)⟩

/-- Every fixed-rank vector bundle on a $0$-dimensional smooth variety is free. -/
theorem fixedRank_iso_free_of_varietyDim_eq_zero (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [hX : X.IsSmoothVarietyOver K]
    [IsIntegral X] (h0 : X.varietyDim K = 0) {r : ℕ} (E : FixedRank X r) :
    Nonempty (E ≅ FixedRank.free X r) := by
  let _ : LocallyOfFiniteType (X ↘ Spec (.of K)) := hX.toLocallyOfFiniteType
  have : Subsingleton X := (Scheme.varietyDim_eq_zero_iff_subsingleton K).mp h0
  exact fixedRank_iso_free_of_subsingleton X E

end BasicFacts

section EndomorphismBundle

/-- The endomorphism bundle $\mathcal{E}^\vee \otimes \mathcal{E}$ of a constant-rank-$r$
vector bundle $\mathcal{E}$, bundled at constant rank $r^2$. -/
noncomputable def endo {X : Scheme.{u}} {r : ℕ} (E : FixedRank X r) : FixedRank X (r * r) :=
  E.dual.tensor E

@[simp]
theorem endo_obj_obj {X : Scheme.{u}} {r : ℕ} (E : FixedRank X r) :
    (endo E).obj.obj = E.dual.obj.obj ⊗ E.obj.obj :=
  FixedRank.tensor_obj_obj E.dual E

/-- Internal-Hom transport along an isomorphism in the first argument. -/
private noncomputable def ihomPreIso {C : Type*} [Category C] [MonoidalCategory C]
    {M N : C} [Closed M] [Closed N] (e : M ≅ N) (Z : C) :
    (ihom M).obj Z ≅ (ihom N).obj Z where
  hom := (pre e.inv).app Z
  inv := (pre e.hom).app Z
  hom_inv_id := by
    apply uncurry_injective
    simp [uncurry_pre_app, ← MonoidalCategory.comp_whiskerRight_assoc, uncurry_id_eq_ev]
  inv_hom_id := by
    apply uncurry_injective
    simp [uncurry_pre_app, ← MonoidalCategory.comp_whiskerRight_assoc, uncurry_id_eq_ev]

/-- The endomorphism bundle of a line-bundle sum $\mathcal{L}^{\oplus r}$ is free of rank
$r^2$. -/
theorem endo_lineSum_iso_free {X : Scheme.{u}} (L : InvertibleSheaf X) (r : ℕ) :
    Nonempty (endo (FixedRank.lineSum L r) ≅ FixedRank.free X (r * r)) := by
  let E := FixedRank.lineSum L r
  let F := FixedRank.free X r
  let A : X.Modules := F.obj.obj
  let _ : E.obj.obj.IsLocallyFree := E.obj.property.1
  let _ : E.obj.obj.IsFiniteType :=
    let M : _root_.SheafOfModules X.ringCatSheaf := E.obj.obj
    have : M.IsFinitePresentation := E.obj.property.2
    inferInstanceAs M.IsFiniteType
  let _ : A.IsLocallyFree := F.obj.property.1
  let _ : A.IsFiniteType :=
    let M : _root_.SheafOfModules X.ringCatSheaf := A
    have : M.IsFinitePresentation := F.obj.property.2
    inferInstanceAs M.IsFiniteType
  let LF := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let _ : L.obj.IsLocallyFree := LF.property.1
  let _ : L.obj.IsFiniteType :=
    let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
    have : M.IsFinitePresentation := LF.property.2
    inferInstanceAs M.IsFiniteType
  have _ : IsIso (TauCeti.dualTensorIhom (C := X.Modules) E.obj.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree E.obj.obj
  have _ : IsIso (TauCeti.dualTensorIhom (C := X.Modules) A) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree A
  have _ : IsIso (TauCeti.dualTensorIhom (C := X.Modules) L.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree L.obj
  have hE : E.obj.obj ≅ L.obj ⊗ A :=
    eqToIso (FixedRank.lineSum_obj_obj L r) ≪≫ (β_ A L.obj)
  let e0 : (endo E).obj.obj ≅ (ihom E.obj.obj).obj E.obj.obj :=
    eqToIso (endo_obj_obj E) ≪≫
      ((asIso (TauCeti.dualTensorIhom (C := X.Modules) E.obj.obj)).app E.obj.obj)
  let e1 : (ihom E.obj.obj).obj E.obj.obj ≅ (ihom (L.obj ⊗ A)).obj (L.obj ⊗ A) :=
    ihomPreIso hE E.obj.obj ≪≫ (ihom (L.obj ⊗ A)).mapIso hE
  let e2 : (ihom (L.obj ⊗ A)).obj (L.obj ⊗ A) ≅
      (ihom A).obj ((ihom L.obj).obj (L.obj ⊗ A)) :=
    ihomCurryIso L.obj A (L.obj ⊗ A)
  let eCancelL : (ihom L.obj).obj (L.obj ⊗ A) ≅ A :=
    (((asIso (TauCeti.dualTensorIhom (C := X.Modules) L.obj)).app (L.obj ⊗ A)).symm) ≪≫
      (α_ ((ihom L.obj).obj (𝟙_ X.Modules)) L.obj A).symm ≪≫
      whiskerRightIso (β_ ((ihom L.obj).obj (𝟙_ X.Modules)) L.obj) A ≪≫
      whiskerRightIso (InvertibleSheaf.evaluationDualIsoSheaf L) A ≪≫
      (λ_ A)
  let e3 : (ihom A).obj ((ihom L.obj).obj (L.obj ⊗ A)) ≅ (ihom A).obj A :=
    (ihom A).mapIso eCancelL
  let e4 : (ihom A).obj A ≅ A.dual ⊗ A :=
    (((asIso (TauCeti.dualTensorIhom (C := X.Modules) A)).app A).symm)
  let eFreeDual : (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r))).obj ≅ A.dual :=
    ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      (FiniteLocallyFreeSheaf.freeIsoDual X (ULift.{u} (Fin r)))) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.dual_obj _) ≪≫
      eqToIso (congrArg (fun M : FiniteLocallyFreeSheaf X ↦ (M.obj).dual)
        (FixedRank.free_obj X r).symm)
  let e5 : A.dual ⊗ A ≅ (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r))).obj ⊗
      (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r))).obj :=
    eFreeDual.symm ⊗ᵢ eqToIso (congrArg (fun M : FiniteLocallyFreeSheaf X ↦ M.obj)
      (FixedRank.free_obj X r))
  let e6 : (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r))).obj ⊗
      (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r))).obj ≅
        (FixedRank.free X (r * r)).obj.obj :=
    (eqToIso (FiniteLocallyFreeSheaf.free_obj X (ULift.{u} (Fin r))) ⊗ᵢ
        eqToIso (FiniteLocallyFreeSheaf.free_obj X (ULift.{u} (Fin r)))) ≪≫
      TauCeti.SheafOfModules.freeTensorFreeIso (R := X.sheaf)
        (ULift.{u} (Fin r)) (ULift.{u} (Fin r)) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj X
        (ULift.{u} (Fin r) × ULift.{u} (Fin r))).symm ≪≫
      ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        (PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeEquivIso X
          ((Equiv.prodCongr Equiv.ulift Equiv.ulift).trans
            (finProdFinEquiv.trans Equiv.ulift.symm)))) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj X (ULift.{u} (Fin (r * r)))) ≪≫
      eqToIso (congrArg (fun M : FiniteLocallyFreeSheaf X ↦ M.obj)
        (FixedRank.free_obj X (r * r)).symm)
  exact ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (e0 ≪≫ e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6))⟩

private lemma isFiniteLocallyFree_of_retract {X : Scheme.{u}} {M N : X.Modules}
    (i : M ⟶ N) (p : N ⟶ M) (hip : i ≫ p = 𝟙 M)
    (hN : Scheme.Modules.isFiniteLocallyFree X N) :
    Scheme.Modules.isFiniteLocallyFree X M := by
  let rf : Retract M N := ⟨i, p, hip⟩
  refine (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback X.affineCover M).2 fun k ↦ ?_
  let U := X.affineCover.X k
  let f := X.affineCover.f k
  have _ : IsAffine U := Scheme.isAffine_affineCover X k
  let R := Γ(U, ⊤)
  let g : Spec R ⟶ X := U.isoSpec.inv ≫ f
  have h1 := (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback X.affineCover N).1 hN k
  have _ := h1.1
  have _ := h1.2
  have hNf : Scheme.Modules.isFiniteLocallyFree (Spec R) ((Scheme.Modules.pullback g).obj N) :=
    (Scheme.Modules.isFiniteLocallyFree (Spec R)).prop_of_iso
      ((Scheme.Modules.pullbackComp U.isoSpec.inv f).app N)
      ⟨Scheme.Modules.isLocallyFree_pullback U.isoSpec.inv _,
        Scheme.Modules.isFinitePresentation_pullback U.isoSpec.inv _⟩
  let rfg := rf.map (Scheme.Modules.pullback g)
  have _ := hNf.2
  have _ : ((Scheme.Modules.pullback g).obj N).IsQuasicoherent :=
    let F : _root_.SheafOfModules (Spec R).ringCatSheaf := (Scheme.Modules.pullback g).obj N
    have : F.IsFinitePresentation := hNf.2
    inferInstanceAs F.IsQuasicoherent
  let q : (Scheme.Modules.pullback g).obj N ⟶ (Scheme.Modules.pullback g).obj N :=
    𝟙 _ - rfg.r ≫ rfg.i
  have hq_comp : rfg.i ≫ q = 0 := by simp [q, Preadditive.comp_sub, rfg.retract_assoc]
  have hMker := KernelFork.IsLimit.ofι rfg.i hq_comp (fun s _ ↦ s ≫ rfg.r)
    (fun s hs ↦ (sub_eq_zero.1
      (by simpa [q, Preadditive.comp_sub, Category.assoc] using hs)).symm)
    (fun _ _ _ hm ↦ by rw [← hm, Category.assoc, rfg.retract, Category.comp_id])
  have _ : ((Scheme.Modules.pullback g).obj M).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      (limit.isoLimitCone ⟨_, hMker⟩) (Scheme.Modules.isQuasicoherent_kernel q)
  obtain ⟨_, _⟩ :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨_, hNf⟩
  let rΓ := rfg.map moduleSpecΓFunctor
  have hfinM : Module.Finite R (moduleSpecΓFunctor.obj
      ((Scheme.Modules.pullback g).obj M)) :=
    Module.Finite.of_surjective rΓ.r.hom fun m ↦
      ⟨rΓ.i.hom m, by change (rΓ.i ≫ rΓ.r) m = m; simp [rΓ.retract]⟩
  have hprojM := Module.Projective.of_split rΓ.i.hom rΓ.r.hom
    (by ext x; change (rΓ.i ≫ rΓ.r) x = x; simp)
  have hiso : IsIso ((Scheme.Modules.pullback g).obj M).fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _
  have hMg : Scheme.Modules.isFiniteLocallyFree (Spec R) ((Scheme.Modules.pullback g).obj M) :=
    (Scheme.Modules.isFiniteLocallyFree (Spec R)).prop_of_iso
      (@asIso _ _ _ _ ((Scheme.Modules.pullback g).obj M).fromTildeΓ hiso)
      ((TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff
        (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback g).obj M))).2
        ⟨hfinM, hprojM⟩)
  have _ := hMg.1
  have _ := hMg.2
  have eBack : (Scheme.Modules.pullback U.isoSpec.hom).obj
      ((Scheme.Modules.pullback g).obj M) ≅ (Scheme.Modules.pullback f).obj M :=
    (Scheme.Modules.pullbackComp U.isoSpec.hom g).app M ≪≫
      (Scheme.Modules.pullbackCongr (by simp [g])).app M
  exact (Scheme.Modules.isFiniteLocallyFree U).prop_of_iso eBack
    ⟨Scheme.Modules.isLocallyFree_pullback U.isoSpec.hom _,
      Scheme.Modules.isFinitePresentation_pullback U.isoSpec.hom _⟩

private lemma whiskerLeft_globalSectionsSmul {X : Scheme.{u}} (A B : X.Modules) (c : Γ(X, ⊤)) :
    A ◁ Scheme.Modules.globalSectionsSmul B c =
      Scheme.Modules.globalSectionsSmul (A ⊗ B) c := by
  apply curry_injective
  have hcoev : curry (𝟙 (A ⊗ B)) = (ihom.coev A).app B := by
    rw [MonoidalClosed.curry_eq]
    simp
  have h1 : curry (A ◁ Scheme.Modules.globalSectionsSmul B c) =
      Scheme.Modules.globalSectionsSmul B c ≫ (ihom.coev A).app B := by
    rw [← Category.comp_id (A ◁ Scheme.Modules.globalSectionsSmul B c),
      curry_natural_left, hcoev]
  have h2 : curry (Scheme.Modules.globalSectionsSmul (A ⊗ B) c) =
      (ihom.coev A).app B ≫ Scheme.Modules.globalSectionsSmul ((ihom A).obj (A ⊗ B)) c :=
    (curry_eq (Scheme.Modules.globalSectionsSmul (A ⊗ B) c)).trans
      (congrArg ((ihom.coev A).app B ≫ ·)
        (Scheme.Modules.ihom_map_globalSectionsSmul A (A ⊗ B) c))
  exact h1.trans
    ((Scheme.Modules.globalSectionsSmul_naturality ((ihom.coev A).app B) c).trans h2.symm)

private lemma whiskerRight_globalSectionsSmul {X : Scheme.{u}} (A B : X.Modules) (c : Γ(X, ⊤)) :
    Scheme.Modules.globalSectionsSmul A c ▷ B =
      Scheme.Modules.globalSectionsSmul (A ⊗ B) c := by
  rw [← cancel_mono (β_ A B).hom, BraidedCategory.braiding_naturality_left,
    Scheme.Modules.globalSectionsSmul_naturality, whiskerLeft_globalSectionsSmul]

/-- **Endomorphism splitting criterion via global endomorphism dimension and point-pullback
injectivity**: on a proper geometrically integral variety `X / K` with a `K`-point `x`, if
`dim_K Γ(X, E^∨ ⊗ E) = r^2` and pullback to `x` is injective on global endomorphisms of `E`,
then `E ≅ L^{⊕ r}` for some invertible sheaf `L`. -/
theorem exists_lineSum_iso_of_finrank_end_of_pullback_injective
    (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [X.IsGeometricallyIntegralVarietyOver K]
    {r : ℕ} (hr : 1 ≤ r) (E : FixedRank X r)
    (x : Spec (.of K) ⟶ X) (hx : x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hfinEndo : Module.finrank K Γ((endo E).obj.obj, ⊤) = r * r)
    (hpb_inj : ∀ φ : CategoryTheory.End E.obj.obj,
      (Scheme.Modules.pullback x).map φ.asHom = 0 → φ = 0) :
    ∃ L : InvertibleSheaf X, Nonempty (E ≅ FixedRank.lineSum L r) := by
  have _ : IsIntegral X :=
    (inferInstance : X.IsGeometricallyIntegralVarietyOver K).toIsVarietyOver.toIsIntegral
  have _ : X.IsProperVarietyOver K := Scheme.IsProperVarietyOver.of_isProper K
  have hbijΓ : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K X) :=
    Scheme.bijective_baseRingToGlobalSections_of_isProperVarietyOver K X
  let eΓ : K ≃+* Γ(X, ⊤) := RingEquiv.ofBijective _ hbijΓ
  let eΓSpec : Γ(Spec (.of K), ⊤) ≃+* K :=
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have hx_base : ∀ c : K, x.appTop (eΓ c) = eΓSpec.symm c := by
    intro c
    have hc : eΓ c = (X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c) :=
      Scheme.Modules.baseRingToGlobalSections_apply K X c
    have hcomp : (X ↘ Spec (.of K)).appTop ≫ x.appTop = 𝟙 (Γ(Spec (.of K), ⊤)) := by
      rw [← Scheme.Hom.comp_appTop, hx, Scheme.Hom.id_appTop]
    have h1 := ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of K)).inv c)
    change x.appTop ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) =
      eΓSpec.symm c at h1
    rw [← hc] at h1
    exact h1
  let M : X.Modules := E.obj.obj
  have _ : M.IsLocallyFree := E.obj.property.1
  have _ : M.IsFiniteType :=
    let F : _root_.SheafOfModules X.ringCatSheaf := M
    have : F.IsFinitePresentation := E.obj.property.2
    inferInstanceAs F.IsFiniteType
  have _ : IsIso (TauCeti.dualTensorIhom (C := X.Modules) M) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree M
  let algHomEnd : K →+* CategoryTheory.End M :=
    (Scheme.Modules.globalSectionsAction M).comp eΓ.toRingHom
  have halg_asHom : ∀ c : K, (algHomEnd c).asHom = Scheme.Modules.globalSectionsSmul M (eΓ c) :=
    fun c ↦ congrArg End.asHom (Scheme.Modules.globalSectionsAction_apply M (eΓ c))
  let _ : Algebra K (CategoryTheory.End M) := algHomEnd.toAlgebra' fun c φ ↦ by
    ext1
    rw [End.mul_asHom, End.mul_asHom, halg_asHom]
    exact (Scheme.Modules.globalSectionsSmul_naturality φ.asHom (eΓ c)).symm
  have hsmul_end : ∀ (c : K) (φ : CategoryTheory.End M),
      (c • φ).asHom = Scheme.Modules.globalSectionsSmul M (eΓ c) ≫ φ.asHom := fun c φ ↦ by
    change ((algHomEnd c) * φ).asHom = _
    rw [End.mul_asHom, halg_asHom, Scheme.Modules.globalSectionsSmul_naturality]
  let eEndoIhom : (ihom M).obj M ≅ (endo E).obj.obj :=
    ((asIso (TauCeti.dualTensorIhom (C := X.Modules) M)).app M).symm ≪≫
      eqToIso (endo_obj_obj E).symm
  let uEquiv : (𝟙_ X.Modules ⟶ (endo E).obj.obj) ≃ Γ((endo E).obj.obj, ⊤) :=
    Scheme.Modules.unitHomEquivTop ((endo E).obj.obj)
  have huEquiv_add : ∀ f g : 𝟙_ X.Modules ⟶ (endo E).obj.obj,
      uEquiv (f + g) = uEquiv f + uEquiv g := fun f g ↦
    (Scheme.Modules.unitHomEquivTop_apply ((endo E).obj.obj) (f + g)).trans
      ((Scheme.Modules.unitHomEquivTop_apply ((endo E).obj.obj) f).symm ▸
        (Scheme.Modules.unitHomEquivTop_apply ((endo E).obj.obj) g).symm ▸ rfl)
  have huEquiv_comp : ∀ (f : 𝟙_ X.Modules ⟶ (endo E).obj.obj)
      (p : (endo E).obj.obj ⟶ (endo E).obj.obj),
      uEquiv (f ≫ p) = p.app ⊤ (uEquiv f) := fun f p ↦
    Scheme.Modules.unitHomEquivTop_comp _ f p
  let ΦtoFun : CategoryTheory.End M → Γ((endo E).obj.obj, ⊤) := fun φ ↦
    uEquiv (curry ((ρ_ M).hom ≫ φ.asHom) ≫ eEndoIhom.hom)
  let hΦ_lin : CategoryTheory.End M ≃ₗ[K] Γ((endo E).obj.obj, ⊤) :=
    { toFun := ΦtoFun
      invFun := fun s ↦ End.of ((ρ_ M).inv ≫ uncurry (uEquiv.symm s ≫ eEndoIhom.inv))
      left_inv := fun φ ↦ by
        ext1
        dsimp only [ΦtoFun]
        rw [Equiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          uncurry_curry, Iso.inv_hom_id_assoc]
      right_inv := fun s ↦ by
        dsimp only [ΦtoFun]
        rw [Iso.hom_inv_id_assoc, curry_uncurry, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Equiv.apply_symm_apply]
      map_add' := fun φ ψ ↦ by
        dsimp only [ΦtoFun]
        have hadd : curry ((ρ_ M).hom ≫ (φ + ψ).asHom) =
            curry ((ρ_ M).hom ≫ φ.asHom) + curry ((ρ_ M).hom ≫ ψ.asHom) := by
          let _ : MonoidalPreadditive X.Modules :=
            TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
          apply uncurry_injective
          rw [uncurry_curry, End.add_asHom, Preadditive.comp_add, uncurry_eq,
            MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, ← uncurry_eq,
            ← uncurry_eq, uncurry_curry, uncurry_curry]
        rw [hadd, Preadditive.add_comp, huEquiv_add]
      map_smul' := fun c φ ↦ by
        dsimp only [ΦtoFun, RingHom.id_apply]
        rw [hsmul_end, ← Scheme.Modules.globalSectionsSmul_naturality_assoc (ρ_ M).hom,
          ← whiskerLeft_globalSectionsSmul, curry_natural_left, Category.assoc,
          Scheme.Modules.globalSectionsSmul_naturality, huEquiv_comp]
        have h_app := ConcreteCategory.congr_hom
          (Scheme.Modules.globalSectionsSmul_app ((endo E).obj.obj) (eΓ c) ⊤)
          (ΦtoFun φ)
        change ((Scheme.Modules.globalSectionsSmul ((endo E).obj.obj) (eΓ c)).app ⊤)
          (ΦtoFun φ) = c • ΦtoFun φ
        rw [h_app, Scheme.Modules.base_smul_globalSections]
        change (X.presheaf.map (⊤ : X.Opens).leTop.op (eΓ c)) • ΦtoFun φ = eΓ c • ΦtoFun φ
        have hmap : X.presheaf.map (⊤ : X.Opens).leTop.op (eΓ c) = eΓ c := by
          change (X.presheaf.map (𝟙 (op ⊤))) (eΓ c) = eΓ c
          rw [X.presheaf.map_id, ConcreteCategory.id_apply]
        rw [hmap] }
  have hfinEnd : Module.finrank K (CategoryTheory.End M) = r * r := by
    rw [hΦ_lin.finrank_eq, hfinEndo]
  have _ : Module.Finite K Γ((endo E).obj.obj, ⊤) :=
    Module.finite_of_finrank_pos (by rw [hfinEndo]; exact Nat.mul_pos hr hr)
  have _ : FiniteDimensional K (CategoryTheory.End M) :=
    LinearEquiv.finiteDimensional hΦ_lin.symm
  -- Step B: `K`-algebra equiv `End M ≃ₐ[K] Matrix (Fin r) (Fin r) K` via pullback to `x`.
  let EPt := (FixedRank.pullback x).obj E
  obtain ⟨ePt⟩ := fixedRank_iso_free_of_subsingleton (Spec (.of K)) EPt
  let ePtMod : (Scheme.Modules.pullback x).obj M ≅
      (FixedRank.free (Spec (.of K)) r).obj.obj :=
    eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj x E.obj).symm.trans
      (congrArg (fun N : FiniteLocallyFreeSheaf (Spec (.of K)) ↦ N.obj)
        (FixedRank.pullback_obj_obj x E).symm)) ≪≫
      ((Scheme.Modules.isFiniteLocallyFree (Spec (.of K))).ι.mapIso
        ((FixedRank.toFiniteLocallyFree (Spec (.of K)) r).mapIso ePt))
  let conjPt : CategoryTheory.End M →+*
      CategoryTheory.End (FixedRank.free (Spec (.of K)) r) :=
    { toFun := fun φ ↦ End.of (ObjectProperty.homMk (ObjectProperty.homMk
        (ePtMod.inv ≫ (Scheme.Modules.pullback x).map φ.asHom ≫ ePtMod.hom)))
      map_one' := by
        ext1; apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
        simp
      map_mul' := fun φ ψ ↦ by
        ext1; apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
        simp [End.mul_asHom]
      map_zero' := by
        ext1; apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
        simp
      map_add' := fun φ ψ ↦ by
        ext1; apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
        change _ = (ePtMod.inv ≫ (Scheme.Modules.pullback x).map φ.asHom ≫ ePtMod.hom) +
          (ePtMod.inv ≫ (Scheme.Modules.pullback x).map ψ.asHom ≫ ePtMod.hom)
        simp [End.add_asHom, Preadditive.add_comp, Preadditive.comp_add] }
  let φPtRing : CategoryTheory.End M →+* Matrix (Fin r) (Fin r) K :=
    RingHom.comp (RingHom.mapMatrix eΓSpec.toRingHom)
      ((PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeEndRingEquivMatrix
        (Spec (.of K)) r).toRingHom.comp conjPt)
  have hFreeSmul : ∀ (s : Γ(Spec (.of K), ⊤)) (i j : Fin r),
      (PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeHomMatrix
        (X := Spec (.of K)) (r := r)
        (ObjectProperty.homMk (ObjectProperty.homMk
          (Scheme.Modules.globalSectionsSmul
            (FixedRank.free (Spec (.of K)) r).obj.obj s)))) i j =
        if i = j then s else 0 := by
    intro s i j
    have hcmp : ((FiniteLocallyFreeSheaf.freeBicone (Spec (.of K)) (ULift.{u} (Fin r))).ι
        (ULift.up j) ≫ (eqToHom (FixedRank.free_obj (Spec (.of K)) r).symm ≫
          ObjectProperty.homMk (ObjectProperty.homMk (Scheme.Modules.globalSectionsSmul
            (FixedRank.free (Spec (.of K)) r).obj.obj s)).hom ≫
          eqToHom (FixedRank.free_obj (Spec (.of K)) r)).hom) =
        Scheme.Modules.globalSectionsSmul (𝟙_ (Spec (.of K)).Modules) s ≫
          (FiniteLocallyFreeSheaf.freeBicone (Spec (.of K)) (ULift.{u} (Fin r))).ι
            (ULift.up j) := by
      let m1 : (FiniteLocallyFreeSheaf.free (Spec (.of K)) (ULift.{u} (Fin r))).obj ⟶
          (FixedRank.free (Spec (.of K)) r).obj.obj :=
        (eqToHom (FixedRank.free_obj (Spec (.of K)) r).symm).hom
      let m2 : (FixedRank.free (Spec (.of K)) r).obj.obj ⟶
          (FiniteLocallyFreeSheaf.free (Spec (.of K)) (ULift.{u} (Fin r))).obj :=
        (eqToHom (FixedRank.free_obj (Spec (.of K)) r)).hom
      have hm12 : m1 ≫ m2 = 𝟙 _ := by
        change (eqToHom (FixedRank.free_obj (Spec (.of K)) r).symm ≫
          eqToHom (FixedRank.free_obj (Spec (.of K)) r)).hom = 𝟙 _
        simp
      have hmid : m1 ≫ Scheme.Modules.globalSectionsSmul
            (FixedRank.free (Spec (.of K)) r).obj.obj s ≫ m2 =
          Scheme.Modules.globalSectionsSmul _ s := by
        rw [Scheme.Modules.globalSectionsSmul_naturality m2 s, ← Category.assoc m1, hm12,
          Category.id_comp]
      calc ((FiniteLocallyFreeSheaf.freeBicone (Spec (.of K)) (ULift.{u} (Fin r))).ι
              (ULift.up j) ≫ (eqToHom (FixedRank.free_obj (Spec (.of K)) r).symm ≫
                ObjectProperty.homMk (ObjectProperty.homMk (Scheme.Modules.globalSectionsSmul
                  (FixedRank.free (Spec (.of K)) r).obj.obj s)).hom ≫
                eqToHom (FixedRank.free_obj (Spec (.of K)) r)).hom)
        _ = (FiniteLocallyFreeSheaf.freeBicone (Spec (.of K)) (ULift.{u} (Fin r))).ι
              (ULift.up j) ≫ m1 ≫ Scheme.Modules.globalSectionsSmul
                (FixedRank.free (Spec (.of K)) r).obj.obj s ≫ m2 := rfl
        _ = (FiniteLocallyFreeSheaf.freeBicone (Spec (.of K)) (ULift.{u} (Fin r))).ι
              (ULift.up j) ≫ Scheme.Modules.globalSectionsSmul _ s := by rw [hmid]
        _ = Scheme.Modules.globalSectionsSmul (𝟙_ (Spec (.of K)).Modules) s ≫
              (FiniteLocallyFreeSheaf.freeBicone (Spec (.of K)) (ULift.{u} (Fin r))).ι
                (ULift.up j) := by
          rw [Scheme.Modules.globalSectionsSmul_naturality]
    change FiniteLocallyFreeSheaf.unitHomFreeEquiv (Spec (.of K)) (ULift.{u} (Fin r))
      ((FiniteLocallyFreeSheaf.freeBicone (Spec (.of K)) (ULift.{u} (Fin r))).ι (ULift.up j) ≫
        (eqToHom (FixedRank.free_obj (Spec (.of K)) r).symm ≫
          ObjectProperty.homMk (ObjectProperty.homMk (Scheme.Modules.globalSectionsSmul
            (FixedRank.free (Spec (.of K)) r).obj.obj s)).hom ≫
          eqToHom (FixedRank.free_obj (Spec (.of K)) r)).hom) (ULift.up i) =
      if i = j then s else 0
    rw [hcmp, FiniteLocallyFreeSheaf.unitHomFreeEquiv_globalSectionsSmul_comp]
    change (s • FiniteLocallyFreeSheaf.unitHomFreeEquiv (Spec (.of K)) (ULift.{u} (Fin r))
      (_root_.SheafOfModules.ιFree (ULift.up j))) (ULift.up i) = _
    rw [FiniteLocallyFreeSheaf.unitHomFreeEquiv_ιFree]
    simp [Pi.single_apply]
  let Ψ : CategoryTheory.End M →ₐ[K] Matrix (Fin r) (Fin r) K :=
    { toRingHom := φPtRing
      commutes' := fun c ↦ by
        ext i j
        have hcomp : ePtMod.inv ≫ (Scheme.Modules.pullback x).map (algHomEnd c).asHom ≫
            ePtMod.hom = Scheme.Modules.globalSectionsSmul _ (x.appTop (eΓ c)) := by
          rw [halg_asHom, Scheme.Modules.pullback_map_globalSectionsSmul,
            Scheme.Modules.globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]
        have h1 :
            (PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeHomMatrix
              (X := Spec (.of K)) (r := r)
              (ObjectProperty.homMk (ObjectProperty.homMk
                (ePtMod.inv ≫ (Scheme.Modules.pullback x).map (algHomEnd c).asHom ≫
                  ePtMod.hom)))) i j =
            if i = j then x.appTop (eΓ c) else 0 := by
          rw [hcomp]; exact hFreeSmul (x.appTop (eΓ c)) i j
        change eΓSpec (PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeHomMatrix
          (ObjectProperty.homMk (ObjectProperty.homMk
            (ePtMod.inv ≫ (Scheme.Modules.pullback x).map (algHomEnd c).asHom ≫
              ePtMod.hom))) i j) = (Matrix.diagonal fun _ ↦ c) i j
        rw [h1, hx_base]
        simp only [Matrix.diagonal_apply]
        split_ifs <;> simp }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    have hconj : conjPt φ = 0 := by
      have h1 : RingHom.mapMatrix eΓSpec.toRingHom
          ((PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeEndRingEquivMatrix
            (Spec (.of K)) r) (conjPt φ)) = 0 := hφ
      have h2 :
          (PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeEndRingEquivMatrix
            (Spec (.of K)) r) (conjPt φ) = 0 := by
        ext i j
        apply eΓSpec.injective
        have := congrArg (fun A : Matrix (Fin r) (Fin r) K ↦ A i j) h1
        change eΓSpec
          ((PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeEndRingEquivMatrix
            (Spec (.of K)) r) (conjPt φ) i j) =
          eΓSpec ((0 : Matrix (Fin r) (Fin r) (Γ(Spec (.of K), ⊤))) i j)
        simpa [RingHom.mapMatrix_apply] using this
      exact
        (PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeEndRingEquivMatrix
          (Spec (.of K)) r).injective
        (h2.trans (map_zero _).symm)
    have hpbφ : (Scheme.Modules.pullback x).map φ.asHom = 0 := by
      have h0 := congrArg (fun ψ : CategoryTheory.End (FixedRank.free (Spec (.of K)) r) ↦
        ePtMod.hom ≫ ψ.asHom.hom.hom ≫ ePtMod.inv) hconj
      simpa [conjPt] using h0
    exact hpb_inj φ hpbφ
  have hΨ_surj : Function.Surjective Ψ := by
    have hlinj : Function.Injective Ψ.toLinearMap := hΨ_inj
    let eLin : CategoryTheory.End M ≃ₗ[K] LinearMap.range Ψ.toLinearMap :=
      LinearEquiv.ofInjective Ψ.toLinearMap hlinj
    have htop : LinearMap.range Ψ.toLinearMap = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← eLin.finrank_eq, hfinEnd, Module.finrank_matrix, Fintype.card_fin,
        Module.finrank_self, mul_one]
    intro A
    have hmem : A ∈ LinearMap.range Ψ.toLinearMap := htop ▸ Submodule.mem_top
    exact hmem
  let ΨEquiv : CategoryTheory.End M ≃ₐ[K] Matrix (Fin r) (Fin r) K :=
    AlgEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩
  -- Step C: Lift matrix units `u i j` and split `M` by the idempotent `u i₀ i₀`.
  let i0 : Fin r := ⟨0, hr⟩
  let u : Fin r → Fin r → (M ⟶ M) :=
    fun i j ↦ (ΨEquiv.symm (Matrix.single i j (1 : K))).asHom
  have hu_mul : ∀ a b c d : Fin r,
      u c d ≫ u a b = if b = c then u a d else 0 := by
    intro a b c d
    have hmat : Matrix.single a b (1 : K) * Matrix.single c d (1 : K) =
        if b = c then Matrix.single a d (1 : K) else 0 := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.single_apply]
      by_cases hbc : b = c
      · simp only [hbc, ↓reduceIte, Matrix.single_apply]
        rw [Finset.sum_eq_single b]
        · by_cases ha : a = p <;> by_cases hd : d = q <;> simp [ha, hd, hbc]
        · intro j _ hjb
          simp [← hbc, hjb.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hbj : b = j
        · simp [← hbj, Ne.symm hbc]
        · simp [hbj]
    have h1 := congrArg (fun X ↦ (ΨEquiv.symm X).asHom) hmat
    rw [map_mul, End.mul_asHom] at h1
    rw [h1]
    by_cases hbc : b = c
    · simp [u, hbc]
    · simp [u, hbc]
  have hu_sum : (∑ i : Fin r, u i i) = 𝟙 M := by
    have hmat : (∑ i : Fin r, Matrix.single i i (1 : K)) = 1 := by
      ext p q
      rw [Matrix.sum_apply, Finset.sum_eq_single p]
      · simp [Matrix.single_apply, Matrix.one_apply]
      · intro i _ hip
        simp [hip]
      · intro h; exact absurd (Finset.mem_univ p) h
    have h1 := congrArg (fun X ↦ (ΨEquiv.symm X).asHom) hmat
    simpa [u, map_sum] using h1
  let e0 : M ⟶ M := u i0 i0
  have he0 : e0 ≫ e0 = e0 := by simpa [e0] using hu_mul i0 i0 i0 i0
  let L_0 : X.Modules := Limits.kernel (𝟙 M - e0)
  let ι0 : L_0 ⟶ M := Limits.kernel.ι (𝟙 M - e0)
  have hι0_e0 : ι0 ≫ e0 = ι0 := by
    have h := Limits.kernel.condition (𝟙 M - e0)
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
    exact h.symm
  let π0 : M ⟶ L_0 := Limits.kernel.lift (𝟙 M - e0) e0 (by simp [Preadditive.comp_sub, he0])
  have hπ0ι0 : π0 ≫ ι0 = e0 := Limits.kernel.lift_ι _ _ _
  have hι0π0 : ι0 ≫ π0 = 𝟙 L_0 := by
    rw [← cancel_mono ι0, Category.assoc, hπ0ι0, hι0_e0, Category.id_comp]
  have hL0_flf : Scheme.Modules.isFiniteLocallyFree X L_0 :=
    isFiniteLocallyFree_of_retract ι0 π0 hι0π0 E.obj.property
  let L_0_flf : FiniteLocallyFreeSheaf X := ⟨L_0, hL0_flf⟩
  let ιi : ULift.{u} (Fin r) → (L_0 ⟶ M) := fun i ↦ ι0 ≫ u i.down i0
  let πi : ULift.{u} (Fin r) → (M ⟶ L_0) := fun i ↦ u i0 i.down ≫ π0
  have hιπ_ij : ∀ i j : ULift.{u} (Fin r),
      ιi i ≫ πi j = if i = j then 𝟙 L_0 else 0 := by
    intro i j
    dsimp only [ιi, πi]
    rw [Category.assoc, ← Category.assoc (u i.down i0), hu_mul i0 j.down i.down i0]
    rcases eq_or_ne j.down i.down with hij | hij
    · have hij' : i = j := ULift.ext hij.symm
      simp only [hij, hij', ↓reduceIte]
      change ι0 ≫ e0 ≫ π0 = 𝟙 L_0
      rw [← Category.assoc, hι0_e0, hι0π0]
    · have hij' : i ≠ j := fun h ↦ hij (congrArg ULift.down h).symm
      simp only [hij, hij', ↓reduceIte, Limits.zero_comp, Limits.comp_zero]
  have hsum_πι : (∑ i : ULift.{u} (Fin r), πi i ≫ ιi i) = 𝟙 M := by
    have hterm : ∀ i : ULift.{u} (Fin r), πi i ≫ ιi i = u i.down i.down := fun i ↦ by
      dsimp only [πi, ιi]
      rw [Category.assoc, reassoc_of% hπ0ι0]
      change u i0 i.down ≫ u i0 i0 ≫ u i.down i0 = u i.down i.down
      rw [← Category.assoc (u i0 i.down), hu_mul i0 i0 i0 i.down]
      simp only [↓reduceIte, hu_mul]
    simp_rw [hterm]
    rw [← Equiv.sum_comp Equiv.ulift.symm]
    exact hu_sum
  let B := FiniteLocallyFreeSheaf.freeBicone X (ULift.{u} (Fin r))
  let hB := FiniteLocallyFreeSheaf.isBilimitFreeBicone X (ULift.{u} (Fin r))
  let fDesc : (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r))).obj ⟶ (ihom L_0).obj M :=
    hB.isColimit.desc (Cofan.mk ((ihom L_0).obj M) fun i ↦ curry ((ρ_ L_0).hom ≫ ιi i))
  let homMod : (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r))).obj ⊗ L_0 ⟶ M :=
    (β_ _ L_0).hom ≫ uncurry fDesc
  let invMod : M ⟶ (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r))).obj ⊗ L_0 :=
    ∑ i : ULift.{u} (Fin r), πi i ≫ (λ_ L_0).inv ≫ (B.ι i ▷ L_0)
  have hιFree_hom : ∀ i : ULift.{u} (Fin r),
      (B.ι i ▷ L_0) ≫ homMod = (λ_ L_0).hom ≫ ιi i := by
    intro i
    dsimp only [homMod]
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← uncurry_natural_left]
    have hfac : B.ι i ≫ fDesc = curry ((ρ_ L_0).hom ≫ ιi i) :=
      hB.isColimit.fac
        (Cofan.mk ((ihom L_0).obj M) fun i ↦ curry ((ρ_ L_0).hom ≫ ιi i)) ⟨i⟩
    rw [hfac, uncurry_curry, ← Category.assoc, braiding_rightUnitor]
  have hhom_inv : homMod ≫ invMod = 𝟙 _ := by
    rw [← cancel_epi (β_ L_0 _).hom, Category.comp_id]
    apply curry_injective
    apply FiniteLocallyFreeSheaf.free_obj_hom_ext
    intro j
    apply uncurry_injective (A := L_0)
    change uncurry (B.ι j ≫ curry ((β_ L_0 _).hom ≫ homMod ≫ invMod)) =
      uncurry (B.ι j ≫ curry ((β_ L_0 _).hom ≫ 𝟙 _))
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
      Category.comp_id, Category.assoc, BraidedCategory.braiding_naturality_right_assoc]
    change (β_ L_0 (𝟙_ X.Modules)).hom ≫ ((B.ι j ▷ L_0) ≫ homMod) ≫ invMod = _
    rw [hιFree_hom j]
    dsimp only [invMod]
    rw [Category.assoc, Preadditive.comp_sum]
    have hsum1 : (∑ i : ULift.{u} (Fin r),
        ιi j ≫ πi i ≫ (λ_ L_0).inv ≫ (B.ι i ▷ L_0)) =
        (λ_ L_0).inv ≫ (B.ι j ▷ L_0) := by
      rw [Finset.sum_eq_single j]
      · simp [← Category.assoc, hιπ_ij j j]
      · intro i _ hij
        simp [← Category.assoc, hιπ_ij j i, hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum1, Iso.hom_inv_id_assoc, ← BraidedCategory.braiding_naturality_right]
  have hinv_hom : invMod ≫ homMod = 𝟙 M := by
    dsimp only [invMod]
    rw [Preadditive.sum_comp]
    have hterm : ∀ i : ULift.{u} (Fin r),
        (πi i ≫ (λ_ L_0).inv ≫ (B.ι i ▷ L_0)) ≫ homMod = πi i ≫ ιi i := by
      intro i
      simp only [Category.assoc, hιFree_hom i, Iso.inv_hom_id_assoc]
    simp_rw [hterm]
    exact hsum_πι
  let eMod : (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r))).obj ⊗ L_0 ≅ M :=
    { hom := homMod, inv := invMod, hom_inv_id := hhom_inv, inv_hom_id := hinv_hom }
  let eFLFMod : (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r)) ⊗ L_0_flf).obj ≅ E.obj.obj :=
    (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree X).ι
      (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r))) L_0_flf).symm ≪≫ eMod
  have hrank : ∀ p : X, L_0_flf.rank p = 1 := by
    intro p
    have h1 := congrFun (congrArg DFunLike.coe (FiniteLocallyFreeSheaf.rank_eq_of_iso eFLFMod)) p
    rw [FiniteLocallyFreeSheaf.rank_tensor_apply, FiniteLocallyFreeSheaf.rank_free_apply,
      Nat.card_ulift, Nat.card_fin, E.rank_apply] at h1
    exact Nat.mul_left_cancel hr (h1.trans (mul_one r).symm)
  let hL_inv : SheafOfModules.isInvertible X L_0 :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one L_0_flf).2 hrank
  let L : InvertibleSheaf X := ⟨L_0, hL_inv⟩
  refine ⟨L, ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ ?_)⟩⟩
  exact eMod.symm ≪≫
    whiskerRightIso (eqToIso (congrArg (fun N : FiniteLocallyFreeSheaf X ↦ N.obj)
      (FixedRank.free_obj X r).symm)) L_0 ≪≫
    eqToIso (FixedRank.lineSum_obj_obj L r).symm

/-- **Endomorphism splitting criterion**: on a smooth proper variety $X / K$ over an algebraically
closed field $K$, if a constant-rank-$r$ ($r \ge 1$) vector bundle $\mathcal{E}$ has trivialized
endomorphism bundle $\mathcal{E}^\vee \otimes \mathcal{E} \cong \mathcal{O}_X^{\oplus r^2}$,
then $\mathcal{E} \cong \mathcal{L}^{\oplus r}$ for some invertible sheaf $\mathcal{L}$ on $X$. -/
theorem exists_lineSum_iso_of_endo_iso_free
    (K : Type u) [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProperVarietyOver K]
    {r : ℕ} (hr : 1 ≤ r) (E : FixedRank X r)
    (hEndo : Nonempty (endo E ≅ FixedRank.free X (r * r))) :
    ∃ L : InvertibleSheaf X, Nonempty (E ≅ FixedRank.lineSum L r) := by
  obtain ⟨eEndo⟩ := hEndo
  obtain ⟨x, hx⟩ := exists_ratPoint_of_isSmoothVarietyOver K X
  have _ : X.IsGeometricallyIntegralVarietyOver K :=
    Scheme.IsVarietyOver.isGeometricallyIntegralVarietyOver_of_isAlgClosed K X
  have hbijΓ : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K X) :=
    Scheme.bijective_baseRingToGlobalSections_of_isProperVarietyOver K X
  let eΓ : K ≃+* Γ(X, ⊤) := RingEquiv.ofBijective _ hbijΓ
  let eΓSpec : Γ(Spec (.of K), ⊤) ≃+* K :=
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have hx_base : ∀ c : K, x.appTop (eΓ c) = eΓSpec.symm c := by
    intro c
    have hc : eΓ c = (X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c) :=
      Scheme.Modules.baseRingToGlobalSections_apply K X c
    have hcomp : (X ↘ Spec (.of K)).appTop ≫ x.appTop = 𝟙 (Γ(Spec (.of K), ⊤)) := by
      rw [← Scheme.Hom.comp_appTop, hx, Scheme.Hom.id_appTop]
    have h1 := ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of K)).inv c)
    change x.appTop ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) =
      eΓSpec.symm c at h1
    rw [← hc] at h1
    exact h1
  have hx_inj : Function.Injective x.appTop := by
    intro a b hab
    apply eΓ.symm.injective
    have ha := congrArg eΓSpec (hx_base (eΓ.symm a))
    have hb := congrArg eΓSpec (hx_base (eΓ.symm b))
    simp only [eΓ.apply_symm_apply, eΓSpec.apply_symm_apply] at ha hb
    rw [← ha, ← hb, hab]
  let M : X.Modules := E.obj.obj
  have _ : M.IsLocallyFree := E.obj.property.1
  have _ : M.IsFiniteType :=
    let F : _root_.SheafOfModules X.ringCatSheaf := M
    have : F.IsFinitePresentation := E.obj.property.2
    inferInstanceAs F.IsFiniteType
  have _ : IsIso (TauCeti.dualTensorIhom (C := X.Modules) M) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree M
  let eEndoFree : (endo E).obj.obj ≅
      (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin (r * r)))).obj :=
    ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      ((FixedRank.toFiniteLocallyFree X (r * r)).mapIso eEndo)) ≪≫
      eqToIso (congrArg (fun N : FiniteLocallyFreeSheaf X ↦ N.obj)
        (FixedRank.free_obj X (r * r))) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj X (ULift.{u} (Fin (r * r))))
  let eEndoMod : (ihom M).obj M ≅
      (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin (r * r)))).obj :=
    ((asIso (TauCeti.dualTensorIhom (C := X.Modules) M)).app M).symm ≪≫
      eqToIso (endo_obj_obj E).symm ≪≫ eEndoFree
  let uEquiv : (𝟙_ X.Modules ⟶ (endo E).obj.obj) ≃ Γ((endo E).obj.obj, ⊤) :=
    Scheme.Modules.unitHomEquivTop ((endo E).obj.obj)
  have huEquiv_add : ∀ f g : 𝟙_ X.Modules ⟶ (endo E).obj.obj,
      uEquiv (f + g) = uEquiv f + uEquiv g := fun f g ↦
    (Scheme.Modules.unitHomEquivTop_apply ((endo E).obj.obj) (f + g)).trans
      ((Scheme.Modules.unitHomEquivTop_apply ((endo E).obj.obj) f).symm ▸
        (Scheme.Modules.unitHomEquivTop_apply ((endo E).obj.obj) g).symm ▸ rfl)
  have huEquiv_comp : ∀ (f : 𝟙_ X.Modules ⟶ (endo E).obj.obj)
      (p : (endo E).obj.obj ⟶ (endo E).obj.obj),
      uEquiv (f ≫ p) = p.app ⊤ (uEquiv f) := fun f p ↦
    Scheme.Modules.unitHomEquivTop_comp _ f p
  let ψEquiv : Γ((endo E).obj.obj, ⊤) ≃ₗ[K] (ULift.{u} (Fin (r * r)) → K) :=
    { toFun := fun s i ↦ eΓ.symm (FiniteLocallyFreeSheaf.unitHomFreeEquiv X
        (ULift.{u} (Fin (r * r))) (uEquiv.symm s ≫ eEndoFree.hom) i)
      invFun := fun v ↦ uEquiv
        ((FiniteLocallyFreeSheaf.unitHomFreeEquiv X (ULift.{u} (Fin (r * r)))).symm
          (fun i ↦ eΓ (v i)) ≫ eEndoFree.inv)
      left_inv := fun s ↦ by
        dsimp only
        have heq : (fun i ↦ eΓ (eΓ.symm (FiniteLocallyFreeSheaf.unitHomFreeEquiv X
            (ULift.{u} (Fin (r * r)))
            (uEquiv.symm s ≫ eEndoFree.hom) i))) =
            FiniteLocallyFreeSheaf.unitHomFreeEquiv X (ULift.{u} (Fin (r * r)))
              (uEquiv.symm s ≫ eEndoFree.hom) := by
          ext i; exact eΓ.apply_symm_apply _
        rw [heq, AddEquiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          Equiv.apply_symm_apply]
      right_inv := fun v ↦ by
        dsimp only
        ext i
        rw [Equiv.symm_apply_apply uEquiv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          AddEquiv.apply_symm_apply]
        exact eΓ.symm_apply_apply (v i)
      map_add' := fun s₁ s₂ ↦ by
        ext i
        have hadd : uEquiv.symm (s₁ + s₂) = uEquiv.symm s₁ + uEquiv.symm s₂ := by
          apply uEquiv.injective
          rw [Equiv.apply_symm_apply, huEquiv_add, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
        rw [hadd, Preadditive.add_comp, map_add, Pi.add_apply, map_add]; rfl
      map_smul' := fun c s ↦ by
        ext i
        have hsm : uEquiv.symm (c • s) =
            (𝟙_ X.Modules).globalSectionsSmul (eΓ c) ≫ uEquiv.symm s := by
          apply uEquiv.injective
          rw [Equiv.apply_symm_apply, Scheme.Modules.globalSectionsSmul_naturality,
            huEquiv_comp, Equiv.apply_symm_apply]
          have h_app := ConcreteCategory.congr_hom
            (Scheme.Modules.globalSectionsSmul_app ((endo E).obj.obj) (eΓ c) ⊤) s
          change c • s =
            ((Scheme.Modules.globalSectionsSmul ((endo E).obj.obj) (eΓ c)).app ⊤) s
          rw [h_app, Scheme.Modules.base_smul_globalSections]
          change eΓ c • s = (X.presheaf.map (⊤ : X.Opens).leTop.op (eΓ c)) • s
          have hmap : X.presheaf.map (⊤ : X.Opens).leTop.op (eΓ c) = eΓ c := by
            change (X.presheaf.map (𝟙 (op ⊤))) (eΓ c) = eΓ c
            rw [X.presheaf.map_id, ConcreteCategory.id_apply]
          rw [hmap]
        rw [RingHom.id_apply, hsm, Category.assoc,
          FiniteLocallyFreeSheaf.unitHomFreeEquiv_globalSectionsSmul_comp, Pi.smul_apply,
          smul_eq_mul, map_mul, eΓ.symm_apply_apply, Pi.smul_apply, smul_eq_mul] }
  have hfinEndo : Module.finrank K Γ((endo E).obj.obj, ⊤) = r * r := by
    rw [ψEquiv.finrank_eq]
    simp
  refine exists_lineSum_iso_of_finrank_end_of_pullback_injective K X hr E x hx hfinEndo
    fun φ hpbφ ↦ ?_
  let cφ : 𝟙_ X.Modules ⟶ (ihom M).obj M := curry ((ρ_ M).hom ≫ φ.asHom)
  have hpbc : (Scheme.Modules.pullback x).map cφ = 0 := by
    let _ : MonoidalPreadditive (Spec (.of K)).Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive (Spec (.of K)).sheaf
    have _ := FiniteLocallyFreeSheaf.isIso_pullbackIhomComparison E.obj x
    have _ : IsIso ((TauCeti.AlgebraicGeometry.pullbackIhomComparison M x).app M) :=
      inferInstance
    have hinvδ : ((Scheme.Modules.pullback x).obj M ◁ (Scheme.Modules.pullback x).map cφ) ≫
        inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback x) M ((ihom M).obj M)) =
        inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback x) M (𝟙_ X.Modules)) ≫
        (Scheme.Modules.pullback x).map (M ◁ cφ) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp,
        ← Functor.OplaxMonoidal.δ_natural_right]
    have hev0 : (Scheme.Modules.pullback x).map (M ◁ cφ) ≫
        (Scheme.Modules.pullback x).map ((ihom.ev M).app M) = 0 := by
      rw [← Functor.map_comp, ← uncurry_eq, uncurry_curry, Functor.map_comp, hpbφ, comp_zero]
    have hcomp : ((Scheme.Modules.pullback x).obj M ◁
          ((Scheme.Modules.pullbackObjUnitIso x).inv ≫
            (Scheme.Modules.pullback x).map cφ)) ≫
        ((Scheme.Modules.pullback x).obj M ◁
          (TauCeti.AlgebraicGeometry.pullbackIhomComparison M x).app M) ≫
        (ihom.ev ((Scheme.Modules.pullback x).obj M)).app
          ((Scheme.Modules.pullback x).obj M) = 0 := by
      rw [TauCeti.AlgebraicGeometry.whiskerLeft_pullbackIhomComparison_app_comp_ev,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% hinvδ, hev0, comp_zero,
        comp_zero]
    have hη0 : (Scheme.Modules.pullbackObjUnitIso x).inv ≫
        (Scheme.Modules.pullback x).map cφ ≫
        (TauCeti.AlgebraicGeometry.pullbackIhomComparison M x).app M = 0 := by
      apply uncurry_injective
      rw [uncurry_eq, ← Category.assoc ((Scheme.Modules.pullbackObjUnitIso x).inv),
        MonoidalCategory.whiskerLeft_comp, Category.assoc, hcomp, uncurry_eq,
        MonoidalPreadditive.whiskerLeft_zero, zero_comp]
    have h1 : (Scheme.Modules.pullback x).map cφ ≫
        (TauCeti.AlgebraicGeometry.pullbackIhomComparison M x).app M = 0 :=
      (cancel_epi (Scheme.Modules.pullbackObjUnitIso x).inv).1 (hη0.trans comp_zero.symm)
    exact (cancel_mono ((TauCeti.AlgebraicGeometry.pullbackIhomComparison M x).app M)).1
      (h1.trans zero_comp.symm)
  let s : 𝟙_ X.Modules ⟶ (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin (r * r)))).obj :=
    cφ ≫ eEndoMod.hom
  let v := FiniteLocallyFreeSheaf.unitHomFreeEquiv X (ULift.{u} (Fin (r * r))) s
  let hpbIso : (Scheme.Modules.pullback x).obj
        (FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin (r * r)))).obj ≅
      (FiniteLocallyFreeSheaf.free (Spec (.of K)) (ULift.{u} (Fin (r * r)))).obj :=
    _root_.SheafOfModules.pullbackObjFreeIso x.toRingCatSheafHom (ULift.{u} (Fin (r * r)))
  have hs00 : (Scheme.Modules.pullback x).map s ≫ hpbIso.hom = 0 := by
    dsimp only [s]
    rw [Functor.map_comp, hpbc, zero_comp, zero_comp]
  have hsum : (Scheme.Modules.pullback x).map s ≫ hpbIso.hom =
      (Scheme.Modules.pullbackObjUnitIso x).hom ≫
        (FiniteLocallyFreeSheaf.unitHomFreeEquiv (Spec (.of K))
          (ULift.{u} (Fin (r * r)))).symm (fun j ↦ x.appTop (v j)) := by
    have hs0 :
        s = (FiniteLocallyFreeSheaf.unitHomFreeEquiv X (ULift.{u} (Fin (r * r)))).symm v :=
      ((FiniteLocallyFreeSheaf.unitHomFreeEquiv X _).symm_apply_apply s).symm
    rw [hs0, FiniteLocallyFreeSheaf.unitHomFreeEquiv_symm_apply, Functor.map_sum,
      Preadditive.sum_comp, FiniteLocallyFreeSheaf.unitHomFreeEquiv_symm_apply,
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (Scheme.Modules.pullback x).map
        ((𝟙_ X.Modules).globalSectionsSmul (v j) ≫ _root_.SheafOfModules.ιFree j) ≫
        (_root_.SheafOfModules.pullbackObjFreeIso x.toRingCatSheafHom
          (ULift.{u} (Fin (r * r)))).hom =
      (Scheme.Modules.pullbackObjUnitIso x).hom ≫
        (𝟙_ (Spec (.of K)).Modules).globalSectionsSmul (x.appTop (v j)) ≫
          _root_.SheafOfModules.ιFree j
    exact Scheme.Modules.pullback_map_globalSectionsSmul_comp_ιFree_comp_pullbackObjFreeIso_hom
      x (v j) j
  rw [hsum] at hs00
  have hs1 : (FiniteLocallyFreeSheaf.unitHomFreeEquiv (Spec (.of K))
      (ULift.{u} (Fin (r * r)))).symm (fun j ↦ x.appTop (v j)) = 0 :=
    (cancel_epi (Scheme.Modules.pullbackObjUnitIso x).hom).1 (hs00.trans comp_zero.symm)
  have hv0 : v = 0 := by
    ext i
    have hvj : x.appTop (v i) = 0 := by
      have h := congrFun (congrArg
        (FiniteLocallyFreeSheaf.unitHomFreeEquiv (Spec (.of K)) _) hs1) i
      simpa using h
    exact hx_inj (hvj.trans (map_zero x.appTop.hom).symm)
  have hs0 : s = 0 := by
    have h0 := congrArg (FiniteLocallyFreeSheaf.unitHomFreeEquiv X (ULift.{u} (Fin (r * r)))).symm
      hv0
    rw [AddEquiv.symm_apply_apply, map_zero] at h0
    exact h0
  have hcφ0 : cφ = 0 := (cancel_mono eEndoMod.hom).1 (hs0.trans zero_comp.symm)
  ext1
  apply (cancel_epi (ρ_ M).hom).1
  rw [End.zero_asHom, comp_zero, ← uncurry_curry ((ρ_ M).hom ≫ φ.asHom)]
  change uncurry cφ = 0
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  rw [hcφ0, uncurry_eq, MonoidalPreadditive.whiskerLeft_zero, zero_comp]

end EndomorphismBundle

end AlgebraicGeometry
