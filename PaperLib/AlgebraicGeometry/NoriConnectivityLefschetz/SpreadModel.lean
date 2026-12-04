/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.ProjectiveModel
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SpreadSmooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Spreading Out Polarized Smooth Projective Models

Given a homogeneous ideal `I_K` over a field `K` whose projective quotient
`X_K = Proj (K[X₀, …, X_m] ⧸ I_K)` is smooth of relative dimension `d` over `Spec K` and carries
an invertible sheaf `A_K` with `A_K^{⊗ M} ≅ 𝒪_{X_K}(1)`, this file spreads out the line bundle
and polarization (`exists_spread_ample_model`) and combines with `SpreadSmooth` into
`exists_spread_projective_model`.
-/

public section

open CategoryTheory Opposite TopologicalSpace Limits
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators MonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry.NoriConnectivityLefschetz

/-! ### 1. Spreading Out an Ample Line Bundle and Polarization -/

section AmpleModelSpreading

variable {K : Type u} [Field K] {m : ℕ}

private lemma isOpenCover_preimage {X Y : Scheme.{u}} (f : Y ⟶ X) {ι : Type u} {U : ι → X.Opens}
    (hU : IsOpenCover U) : IsOpenCover (fun i ↦ f ⁻¹ᵁ U i) :=
  IsOpenCover.mk <| by
    rw [← Scheme.Hom.preimage_iSup, hU.iSup_eq_top, Scheme.Hom.preimage_top]

private lemma preimage_inf_le {X Y : Scheme.{u}} (f : Y ⟶ X) (U V : X.Opens) :
    (f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V) ≤ f ⁻¹ᵁ (U ⊓ V) :=
  (Scheme.Hom.preimage_inf f).ge

private lemma injective_presheaf_map_of_eq {X : Scheme.{u}} {O₁ O₂ : X.Opens} (h : O₁ = O₂) :
    Function.Injective (X.presheaf.map (homOfLE h.le).op).hom := by
  subst h
  intro x y hxy
  have hid : X.presheaf.map (homOfLE (le_refl O₁)).op = 𝟙 _ := by
    rw [show homOfLE (le_refl O₁) = 𝟙 O₁ from Subsingleton.elim _ _, op_id, X.presheaf.map_id]
  simpa only [hid, CommRingCat.hom_id, RingHom.id_apply] using hxy

private lemma units_map_ringHom_val {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (u : Aˣ) : (Units.map φ.toMonoidHom u).val = φ u.val := rfl

private lemma appLE_comp_apply {X Y Z : Scheme.{u}} {f : Z ⟶ Y} {g : Y ⟶ X} {h : Z ⟶ X}
    (hcomp : f ≫ g = h) {U : X.Opens} {V : Y.Opens} {W : Z.Opens}
    (hUV : V ≤ g ⁻¹ᵁ U) (hVW : W ≤ f ⁻¹ᵁ V) (hUW : W ≤ h ⁻¹ᵁ U) (s : Γ(X, U)) :
    (f.appLE V W hVW).hom ((g.appLE U V hUV).hom s) = (h.appLE U W hUW).hom s := by
  have h1 : g.appLE U V hUV ≫ f.appLE V W hVW = h.appLE U W hUW := by
    rw [Scheme.Hom.appLE_comp_appLE]
    subst hcomp; rfl
  have h2 := congrArg (fun φ ↦ φ.hom s) h1
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h2

private lemma appLE_map_apply {X Y : Scheme.{u}} (f : Y ⟶ X) {U₁ U₂ : X.Opens} {V₁ V₂ : Y.Opens}
    (hU : U₂ ≤ U₁) (hV : V₂ ≤ V₁) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂) (s : Γ(X, U₁)) :
    (f.appLE U₂ V₂ h₂).hom ((X.presheaf.map (homOfLE hU).op).hom s) =
      (Y.presheaf.map (homOfLE hV).op).hom ((f.appLE U₁ V₁ h₁).hom s) := by
  have h1 : X.presheaf.map (homOfLE hU).op ≫ f.appLE U₂ V₂ h₂ =
      f.appLE U₁ V₁ h₁ ≫ Y.presheaf.map (homOfLE hV).op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h2 := congrArg (fun φ ↦ φ.hom s) h1
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h2

private lemma presheaf_map_comp_apply {X : Scheme.{u}} {U V W : X.Opens}
    (h1 : V ≤ U) (h2 : W ≤ V) (s : Γ(X, U)) :
    (X.presheaf.map (homOfLE h2).op).hom ((X.presheaf.map (homOfLE h1).op).hom s) =
      (X.presheaf.map (homOfLE (h2.trans h1)).op).hom s := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← X.presheaf.map_comp]
  rfl

private lemma appLE_comp_eq_appLE_map_apply {X Y Z : Scheme.{u}} {f : Z ⟶ Y} {g : Y ⟶ X}
    {h : Z ⟶ X} (hcomp : f ≫ g = h) {U : X.Opens} {V : Y.Opens} {W₁ W₂ : Z.Opens}
    (hUV : V ≤ g ⁻¹ᵁ U) (hVW : W₁ ≤ f ⁻¹ᵁ V) (hUW : W₂ ≤ h ⁻¹ᵁ U) (hW : W₁ ≤ W₂) (s : Γ(X, U)) :
    (f.appLE V W₁ hVW).hom ((g.appLE U V hUV).hom s) =
      (Z.presheaf.map (homOfLE hW).op).hom ((h.appLE U W₂ hUW).hom s) := by
  have h1 : g.appLE U V hUV ≫ f.appLE V W₁ hVW =
      h.appLE U W₂ hUW ≫ Z.presheaf.map (homOfLE hW).op := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_map]
    subst hcomp; rfl
  have h2 := congrArg (fun φ ↦ φ.hom s) h1
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h2

private lemma appLE_eq_map_app_apply {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {V : Y.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)) :
    (Y.presheaf.map (homOfLE h).op).hom ((f.app U).hom s) = (f.appLE U V h).hom s := by
  have h1 : f.app U ≫ Y.presheaf.map (homOfLE h).op = f.appLE U V h := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  have h2 := congrArg (fun φ ↦ φ.hom s) h1
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h2

private lemma app_hom_eq_of_hom_eq {X Y : Scheme.{u}} {f g : Y ⟶ X} (hfg : f = g)
    {U : X.Opens} {a b : Γ(X, U)} (h : (f.app U).hom a = (f.app U).hom b) :
    (g.app U).hom a = (g.app U).hom b := by
  subst hfg; exact h

/-- Base change of `Proj I.quotientGrading` pulls back `𝒪(1)` to `𝒪(1)`. -/
noncomputable def projBaseChangeMapPullbackTwistingSheafOne {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) :
    ((InvertibleSheaf.pullback (projBaseChangeMap I S)).obj (twistingSheafOneInvertible I)).obj ≅
      (twistingSheafOneInvertible (baseChangeHomIdeal I S)).obj :=
  eqToIso (by rw [InvertibleSheaf.pullback_obj_obj, projBaseChangeMap_eq,
      twistingSheafOneInvertible_obj])
    ≪≫ Proj.pullbackTwistingSheafIso (baseChangeQuotientGradedHom I S)
      (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
        (baseChangeQuotientGradedHom_algebraMap (S := S) I)
        (isBaseChange_baseChangeQuotientGradedHom I))
      (fun j : Fin (m + 1) ↦ Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j))
      (fun j ↦ I.mk_X_mem_quotientGrading j) I.iSup_basicOpen_eq_top 1
    ≪≫ eqToIso (twistingSheafOneInvertible_obj (baseChangeHomIdeal I S)).symm

/-- Base change via `projBaseChangeMapOfEq` pulls back `𝒪(1)` to `𝒪(1)`. -/
noncomputable def projBaseChangeMapOfEqPullbackTwistingSheafOne {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) S))
    (hJ : baseChangeHomIdeal I S = J) :
    ((InvertibleSheaf.pullback (projBaseChangeMapOfEq I J hJ)).obj
      (twistingSheafOneInvertible I)).obj ≅ (twistingSheafOneInvertible J).obj := by
  subst hJ
  exact eqToIso (congrArg (fun f ↦ ((InvertibleSheaf.pullback f).obj _).obj)
    (projBaseChangeMapOfEq_refl I)) ≪≫ projBaseChangeMapPullbackTwistingSheafOne I

private lemma exists_cocycle_twistingSheafOne {R : Type u} [CommRing R]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) :
    let U : ULift.{u} (Fin (m + 1)) → (Proj I.quotientGrading).Opens := fun j ↦
      Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j.down))
    have hU : IsOpenCover U := IsOpenCover.mk <| by
      rw [← Equiv.ulift.symm.iSup_comp]
      exact I.iSup_basicOpen_eq_top
    ∃ τ : UnitOneCocycle U,
      Nonempty ((gluedInvertibleSheaf U hU τ).obj ≅ (twistingSheafOneInvertible I).obj) := by
  intro U hU
  have hmem : LineBundleClass.mk (twistingSheafOneInvertible I) ∈
      (coverUnitCechH1ToPic U hU).range := by
    rw [mem_range_coverUnitCechH1ToPic_iff]
    intro j
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
    let eOver := TauCeti.SheafOfModules.freePUnitIsoUnit
        ((Proj I.quotientGrading).ringCatSheaf.over (U j)) ≪≫
      Proj.twistingSheaf.chartIso (𝒜 := I.quotientGrading) 1
        (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j.down))
        (I.mk_X_mem_quotientGrading j.down)
    exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (U j).ι).app
      (twistingSheafOneInvertible I).obj).symm ≪≫
        eqToIso (congrArg (Scheme.Modules.restrictFunctor (U j).ι).obj
          (twistingSheafOneInvertible_obj I)) ≪≫
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict eOver).symm⟩
  obtain ⟨c, hc⟩ := hmem
  induction c using QuotientGroup.induction_on with
  | H τ =>
    rw [coverUnitCechH1ToPic_mk, LineBundleClass.mk_eq_mk_iff] at hc
    exact ⟨τ, hc⟩

private lemma exists_finite_basicOpen_trivializing {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (A : InvertibleSheaf X) :
    ∃ (n : ℕ) (f c : Fin n → Γ(X, U)),
      (∑ k : Fin n, c k * f k = 1) ∧
      ∀ k : Fin n, LineBundleClass.pullback (X.basicOpen (f k)).ι (LineBundleClass.mk A) = 1 := by
  classical
  have hex (x : U) : ∃ f : Γ(X, U),
      x.1 ∈ X.basicOpen f ∧
      LineBundleClass.pullback (X.basicOpen f).ι (LineBundleClass.mk A) = 1 := by
    obtain ⟨W, eW, hxW⟩ := Scheme.Modules.exists_mem_trivialization A.obj x.1
    obtain ⟨f, hfW, hxf⟩ := hU.exists_basicOpen_le ⟨x.1, hxW⟩ x.2
    refine ⟨f, hxf, ?_⟩
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
    let incl : (X.basicOpen f : Scheme.{u}) ⟶ (W : Scheme.{u}) := X.homOfLE hfW
    have hcomp : incl ≫ W.ι = (X.basicOpen f).ι := Scheme.homOfLE_ι X hfW
    let eW_pull : (Scheme.Modules.pullback W.ι).obj A.obj ≅ 𝟙_ (W : Scheme.{u}).Modules :=
      ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app A.obj).symm ≪≫
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict eW).symm
    let e1 : ((InvertibleSheaf.pullback (X.basicOpen f).ι).obj A).obj ≅
        (Scheme.Modules.pullback incl).obj ((Scheme.Modules.pullback W.ι).obj A.obj) :=
      eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
        eqToIso (congrArg (fun φ ↦ (Scheme.Modules.pullback φ).obj A.obj) hcomp.symm) ≪≫
        ((Scheme.Modules.pullbackComp incl W.ι).app A.obj).symm
    exact ⟨e1 ≪≫ (Scheme.Modules.pullback incl).mapIso eW_pull ≪≫
      Scheme.Modules.pullbackObjUnitIso incl⟩
  choose f hf_mem hf_triv using hex
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    rw [← hU.iSup_basicOpen_eq_self_iff]
    refine le_antisymm (iSup_le fun g ↦ X.basicOpen_le g.1) fun y hy ↦ ?_
    exact Opens.mem_iSup.mpr ⟨⟨f ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩⟩, hf_mem ⟨y, hy⟩⟩
  obtain ⟨S, hS_sub, hS_span⟩ := (Ideal.span_eq_top_iff_finite (Set.range f)).mp hspan
  let eFin := S.equivFin
  have h1mem : (1 : Γ(X, U)) ∈ Ideal.span (Set.range fun k : Fin S.card ↦ (eFin.symm k).1) := by
    have hrange : (Set.range fun k : Fin S.card ↦ (eFin.symm k).1) = (S : Set Γ(X, U)) := by
      ext s
      simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (eFin.symm k).2, fun hs ↦ ⟨eFin ⟨s, hs⟩, by simp⟩⟩
    rw [hrange, hS_span]
    exact Submodule.mem_top
  obtain ⟨c0, hc0_sum⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1mem
  refine ⟨S.card, fun k ↦ (eFin.symm k).1, c0, ?_, fun k ↦ ?_⟩
  · simpa only [smul_eq_mul] using hc0_sum
  · obtain ⟨x, hx⟩ := hS_sub (eFin.symm k).2
    have hP : ∀ s : Γ(X, U), s = f x →
        LineBundleClass.pullback (X.basicOpen s).ι (LineBundleClass.mk A) = 1 := by
      rintro _ rfl; exact hf_triv x
    exact hP _ hx.symm

private lemma preimage_basicOpen_of_appLE {X Y Z : Scheme.{u}} {f : Z ⟶ Y} {g : Y ⟶ X}
    {h : Z ⟶ X} (hcomp : f ≫ g = h) {U : X.Opens} {sY : Γ(Y, g ⁻¹ᵁ U)} {sZ : Γ(Z, h ⁻¹ᵁ U)}
    (hs : (f.appLE (g ⁻¹ᵁ U) (h ⁻¹ᵁ U) (preimage_le_of_comp_eq hcomp U)).hom sY = sZ) :
    f ⁻¹ᵁ Y.basicOpen sY = Z.basicOpen sZ := by
  have heqU : h ⁻¹ᵁ U = f ⁻¹ᵁ (g ⁻¹ᵁ U) := preimage_eq_of_comp_eq hcomp U
  have h1 : f ⁻¹ᵁ Y.basicOpen sY = Z.basicOpen ((f.app (g ⁻¹ᵁ U)).hom sY) :=
    Scheme.preimage_basicOpen f sY
  rw [h1, ← hs]
  have hres : (f.appLE (g ⁻¹ᵁ U) (h ⁻¹ᵁ U) heqU.le).hom sY =
      (Z.presheaf.map (homOfLE heqU.le).op).hom ((f.app (g ⁻¹ᵁ U)).hom sY) := rfl
  rw [hres, Scheme.basicOpen_res]
  exact (inf_eq_right.mpr ((Z.basicOpen_le _).trans heqU.symm.le)).symm

private lemma isOpenCover_basicOpen_refinement {X : Scheme.{u}} {ι κ : Type u}
    (U : ι → X.Opens) (hU : IsOpenCover U) (parent : κ → ι)
    (f : ∀ k : κ, Γ(X, U (parent k)))
    (hspan : ∀ i : ι, Ideal.span {s : Γ(X, U i) | ∃ (k : κ) (h : parent k = i), h ▸ f k = s} = ⊤) :
    IsOpenCover (fun k ↦ X.basicOpen (f k)) := by
  refine IsOpenCover.mk (le_antisymm le_top ?_)
  rw [← hU.iSup_eq_top]
  refine iSup_le fun i ↦ ?_
  rw [← iSup_basicOpen_of_span_eq_top (U i) _ (hspan i)]
  refine iSup₂_le fun s hs ↦ ?_
  obtain ⟨k, hk, rfl⟩ := hs
  subst hk
  exact le_iSup (fun k ↦ X.basicOpen (f k)) k

private lemma span_eq_top_of_sum_mul_eq_one {A : Type*} [CommRing A] {n : ℕ}
    {S : Set A} (c f : Fin n → A) (hf : ∀ i, f i ∈ S) (hsum : ∑ i, c i * f i = 1) :
    Ideal.span S = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr <| hsum ▸ Ideal.sum_mem _ fun i _ ↦
    Ideal.mul_mem_left _ (c i) (Ideal.subset_span (hf i))

private lemma sum_mul_map_eq_one {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    {n : ℕ} (c f : Fin n → A) (h : ψ (∑ i, c i * f i) = ψ 1) :
    ∑ i, ψ (c i) * ψ (f i) = 1 := by
  calc
    ∑ i, ψ (c i) * ψ (f i) = ∑ i, ψ (c i * f i) :=
      Finset.sum_congr rfl fun i _ ↦ (map_mul ψ _ _).symm
    _ = ψ (∑ i, c i * f i) := (map_sum ψ _ _).symm
    _ = ψ 1 := h
    _ = 1 := map_one ψ

private lemma isOpenCover_basicOpen_spread {X₀ X₁ X₂ : Scheme.{u}}
    {p01 : X₁ ⟶ X₀} {p12 : X₂ ⟶ X₁} {p02 : X₂ ⟶ X₀} (hcomp : p12 ≫ p01 = p02)
    {ι : Type} (U : ULift.{u} ι → X₀.Opens) (hU : IsOpenCover U)
    (nj : ι → ℕ)
    (f₁ c₁ : ∀ k : ULift.{u} (Σ j : ι, Fin (nj j)), Γ(X₁, p01 ⁻¹ᵁ U (ULift.up k.down.1)))
    (happ : ∀ j : ι,
      (p12.app (p01 ⁻¹ᵁ U (ULift.up j))).hom
        (∑ i : Fin (nj j), c₁ ⟨⟨j, i⟩⟩ * f₁ ⟨⟨j, i⟩⟩) =
      (p12.app (p01 ⁻¹ᵁ U (ULift.up j))).hom 1) :
    IsOpenCover (fun k : ULift.{u} (Σ j : ι, Fin (nj j)) ↦
      X₂.basicOpen ((p12.appLE (p01 ⁻¹ᵁ U (ULift.up k.down.1))
        (p02 ⁻¹ᵁ U (ULift.up k.down.1))
        (preimage_le_of_comp_eq hcomp (U (ULift.up k.down.1)))).hom (f₁ k))) := by
  let f₂ (k : ULift.{u} (Σ j : ι, Fin (nj j))) : Γ(X₂, p02 ⁻¹ᵁ U (ULift.up k.down.1)) :=
    (p12.appLE (p01 ⁻¹ᵁ U (ULift.up k.down.1)) (p02 ⁻¹ᵁ U (ULift.up k.down.1))
      (preimage_le_of_comp_eq hcomp (U (ULift.up k.down.1)))).hom (f₁ k)
  refine isOpenCover_basicOpen_refinement (fun j ↦ p02 ⁻¹ᵁ U j)
    (isOpenCover_preimage p02 hU) (fun k : ULift.{u} (Σ j : ι, Fin (nj j)) ↦ ULift.up k.down.1)
    f₂ fun j ↦ ?_
  have hres := congrArg
    (X₂.presheaf.map (homOfLE (preimage_le_of_comp_eq hcomp (U j))).op).hom (happ j.down)
  rw [appLE_eq_map_app_apply p12, appLE_eq_map_app_apply p12] at hres
  have hsum₂ := sum_mul_map_eq_one
    (p12.appLE (p01 ⁻¹ᵁ U j) (p02 ⁻¹ᵁ U j) (preimage_le_of_comp_eq hcomp (U j))).hom
    (fun i ↦ c₁ ⟨⟨j.down, i⟩⟩) (fun i ↦ f₁ ⟨⟨j.down, i⟩⟩) hres
  exact span_eq_top_of_sum_mul_eq_one
    (fun i ↦ (p12.appLE (p01 ⁻¹ᵁ U j) (p02 ⁻¹ᵁ U j)
      (preimage_le_of_comp_eq hcomp (U j))).hom (c₁ ⟨⟨j.down, i⟩⟩))
    (fun i ↦ f₂ ⟨⟨j.down, i⟩⟩)
    (fun i ↦ ⟨⟨⟨j.down, i⟩⟩, rfl, rfl⟩) hsum₂

private lemma exists_refining_cover_spread {R : Type u} [CommRing R] [Algebra R K]
    [Algebra.FiniteType ℤ R]
    (I_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (I_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (hIK : baseChangeHomIdeal I_R K = I_K)
    (A_K : InvertibleSheaf (Proj I_K.quotientGrading)) :
    let U_R : ULift.{u} (Fin (m + 1)) → (Proj I_R.quotientGrading).Opens := fun j ↦
      Proj.basicOpen I_R.quotientGrading (Ideal.Quotient.mk I_R.toIdeal (MvPolynomial.X j.down))
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∃ (κ : Type u) (_ : Finite κ) (parent : κ → ULift.{u} (Fin (m + 1)))
          (V' : κ → (Proj (baseChangeHomIdeal I_R R').quotientGrading).Opens),
          IsOpenCover V' ∧
          (∀ k, IsAffineOpen (V' k)) ∧
          (∀ k, V' k ≤ projBaseChangeMap I_R R' ⁻¹ᵁ U_R (parent k)) ∧
          ∀ k, LineBundleClass.pullback
            ((projBaseChangeMapOfEq (baseChangeHomIdeal I_R R') I_K
              ((baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK) ⁻¹ᵁ V' k).ι)
            (LineBundleClass.mk A_K) = 1 := by
  classical
  intro U_R
  have hU_R_aff (j : ULift.{u} (Fin (m + 1))) : IsAffineOpen (U_R j) :=
    Proj.isAffineOpen_basicOpen I_R.quotientGrading _ (I_R.mk_X_mem_quotientGrading j.down) one_pos
  have hU_R_cov : IsOpenCover U_R := IsOpenCover.mk <| by
    rw [← Equiv.ulift.symm.iSup_comp]
    exact I_R.iSup_basicOpen_eq_top
  have HK := isPullback_projBaseChangeMapOfEq I_R I_K hIK
  have hU_K_aff (j : ULift.{u} (Fin (m + 1))) :
      IsAffineOpen (projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ U_R j) := by
    have : IsAffineHom (projBaseChangeMapOfEq I_R I_K hIK) :=
      MorphismProperty.of_isPullback HK.flip inferInstance
    exact (hU_R_aff j).preimage _
  have hloc (j : Fin (m + 1)) :=
    exists_finite_basicOpen_trivializing (hU_K_aff ⟨j⟩) A_K
  choose nj fj cj hsumj htrivj using hloc
  let κ : Type u := ULift.{u} (Σ j : Fin (m + 1), Fin (nj j))
  have _ : Fintype κ := inferInstance
  let parent : κ → ULift.{u} (Fin (m + 1)) := fun k ↦ ULift.up k.down.1
  let W_idx : κ × Bool → (Proj I_R.quotientGrading).Opens := fun p ↦ U_R (parent p.1)
  let s_idx : ∀ p : κ × Bool,
      Γ(Proj I_K.quotientGrading, projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ W_idx p) :=
    fun p ↦ if p.2 then fj p.1.down.1 p.1.down.2 else cj p.1.down.1 p.1.down.2
  obtain ⟨R₁, _, _, _, _, hR₁_inj, hR₁_ft, hlift⟩ :=
    exists_lift_sections_finite (K := K) (R := R) I_R I_K hIK W_idx
      (fun p ↦ hU_R_aff (parent p.1)) s_idx
  have hIK₁ : baseChangeHomIdeal (baseChangeHomIdeal I_R R₁) K = I_K :=
    (baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK
  choose f₁ hf₁ using fun k : κ ↦ hlift (k, true)
  choose c₁ hc₁ using fun k : κ ↦ hlift (k, false)
  let U₁ : Fin (m + 1) → (Proj (baseChangeHomIdeal I_R R₁).quotientGrading).Opens :=
    fun j ↦ projBaseChangeMap I_R R₁ ⁻¹ᵁ U_R ⟨j⟩
  have hU₁_aff (j : Fin (m + 1)) : IsAffineOpen (U₁ j) := by
    have : IsAffineHom (projBaseChangeMap I_R R₁) :=
      MorphismProperty.of_isPullback (isPullback_projBaseChangeMap (S := R₁) I_R).flip inferInstance
    exact (hU_R_aff ⟨j⟩).preimage _
  let sum₁ (j : Fin (m + 1)) : Γ(Proj (baseChangeHomIdeal I_R R₁).quotientGrading, U₁ j) :=
    ∑ i : Fin (nj j), c₁ ⟨⟨j, i⟩⟩ * f₁ ⟨⟨j, i⟩⟩
  have hcomp₁K := projBaseChangeMapOfEq_comp_projBaseChangeMap (S := R₁) I_R I_K hIK hIK₁
  have hsumK (j : Fin (m + 1)) :
      ((projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) I_K hIK₁).app (U₁ j)).hom (sum₁ j) =
        ((projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) I_K hIK₁).app (U₁ j)).hom 1 := by
    have heqU : projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ U_R ⟨j⟩ =
        projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) I_K hIK₁ ⁻¹ᵁ U₁ j :=
      preimage_eq_of_comp_eq hcomp₁K (U_R ⟨j⟩)
    apply injective_presheaf_map_of_eq heqU
    let φ : Γ(Proj (baseChangeHomIdeal I_R R₁).quotientGrading, U₁ j) →+*
        Γ(Proj I_K.quotientGrading, projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ U_R ⟨j⟩) :=
      ((projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) I_K hIK₁).appLE (U₁ j)
        (projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ U_R ⟨j⟩) heqU.le).hom
    change φ (sum₁ j) = φ 1
    calc
      φ (sum₁ j) = ∑ i : Fin (nj j), φ (c₁ ⟨⟨j, i⟩⟩ * f₁ ⟨⟨j, i⟩⟩) := map_sum φ _ _
      _ = ∑ i : Fin (nj j), cj j i * fj j i := Finset.sum_congr rfl fun i _ ↦
        (map_mul φ _ _).trans (congrArg₂ (· * ·) (hc₁ ⟨⟨j, i⟩⟩) (hf₁ ⟨⟨j, i⟩⟩))
      _ = 1 := hsumj j
      _ = φ 1 := (map_one φ).symm
  obtain ⟨R₂, _, _, _, _, hR₂_inj, hR₂_ft, heq₂⟩ :=
    exists_eq_sections_finite (K := K) (R := R₁) hR₁_inj (baseChangeHomIdeal I_R R₁) I_K hIK₁
      U₁ hU₁_aff sum₁ (fun _ ↦ 1) hsumK
  let instRR₂ : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
  have hT12 : IsScalarTower R R₁ R₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT2K : IsScalarTower R R₂ K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R K r = algebraMap R₂ K (algebraMap R₁ R₂ (algebraMap R R₁ r))
    rw [← IsScalarTower.algebraMap_apply R₁ R₂ K, ← IsScalarTower.algebraMap_apply R R₁ K]
  have h12 : baseChangeHomIdeal (baseChangeHomIdeal I_R R₁) R₂ = baseChangeHomIdeal I_R R₂ :=
    baseChangeHomIdeal_baseChangeHomIdeal I_R
  have hIK₂ : baseChangeHomIdeal (baseChangeHomIdeal I_R R₂) K = I_K :=
    (baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK
  let p12 := projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) (baseChangeHomIdeal I_R R₂) h12
  have hcomp₁₂ : p12 ≫ projBaseChangeMap I_R R₁ = projBaseChangeMap I_R R₂ := by
    rw [projBaseChangeMapOfEq_comp_projBaseChangeMap (S := R₁) I_R (baseChangeHomIdeal I_R R₂)
      rfl h12, projBaseChangeMapOfEq_refl]
  have hcomp₂K :=
    projBaseChangeMapOfEq_comp (baseChangeHomIdeal I_R R₁) (baseChangeHomIdeal I_R R₂) I_K
      h12 hIK₂ hIK₁
  have hcomp₂ := projBaseChangeMapOfEq_comp_projBaseChangeMap (S := R₂) I_R I_K hIK hIK₂
  let f₂ (k : κ) :
      Γ(Proj (baseChangeHomIdeal I_R R₂).quotientGrading,
        projBaseChangeMap I_R R₂ ⁻¹ᵁ U_R (parent k)) :=
    (p12.appLE (projBaseChangeMap I_R R₁ ⁻¹ᵁ U_R (parent k))
      (projBaseChangeMap I_R R₂ ⁻¹ᵁ U_R (parent k))
      (preimage_le_of_comp_eq hcomp₁₂ (U_R (parent k)))).hom (f₁ k)
  let V₂ : κ → (Proj (baseChangeHomIdeal I_R R₂).quotientGrading).Opens :=
    fun k ↦ (Proj (baseChangeHomIdeal I_R R₂).quotientGrading).basicOpen (f₂ k)
  have happ_eq (j : Fin (m + 1)) :
      (p12.app (U₁ j)).hom (sum₁ j) = (p12.app (U₁ j)).hom 1 := by
    have h := heq₂ j
    dsimp only [p12]
    have hsubst : ∀ {J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R₂)}
        (hJ : baseChangeHomIdeal (baseChangeHomIdeal I_R R₁) R₂ = J),
        ((projBaseChangeMap (baseChangeHomIdeal I_R R₁) R₂).app (U₁ j)).hom (sum₁ j) =
          ((projBaseChangeMap (baseChangeHomIdeal I_R R₁) R₂).app (U₁ j)).hom 1 →
        ((projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) J hJ).app (U₁ j)).hom (sum₁ j) =
          ((projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) J hJ).app (U₁ j)).hom 1 := by
      intro J hJ hxy; subst hJ
      exact app_hom_eq_of_hom_eq (projBaseChangeMapOfEq_refl _).symm hxy
    exact hsubst h12 h
  have hV₂_cov : IsOpenCover V₂ :=
    isOpenCover_basicOpen_spread hcomp₁₂ U_R hU_R_cov nj f₁ c₁ happ_eq
  have hV₂_aff (k : κ) : IsAffineOpen (V₂ k) := by
    have : IsAffineHom (projBaseChangeMap I_R R₂) :=
      MorphismProperty.of_isPullback (isPullback_projBaseChangeMap (S := R₂) I_R).flip inferInstance
    exact ((hU_R_aff (parent k)).preimage _).basicOpen (f₂ k)
  have hV₂_le (k : κ) : V₂ k ≤ projBaseChangeMap I_R R₂ ⁻¹ᵁ U_R (parent k) :=
    (Proj (baseChangeHomIdeal I_R R₂).quotientGrading).basicOpen_le (f₂ k)
  have hV₂_pre (k : κ) :
      projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₂) I_K hIK₂ ⁻¹ᵁ V₂ k =
        (Proj I_K.quotientGrading).basicOpen (fj k.down.1 k.down.2) :=
    preimage_basicOpen_of_appLE hcomp₂
      ((appLE_comp_apply hcomp₂K _ _ _ (f₁ k)).trans (hf₁ k))
  refine ⟨R₂, inferInstance, instRR₂, inferInstance, hT2K, hR₂_inj, hR₂_ft,
    κ, inferInstance, parent, V₂, hV₂_cov, hV₂_aff, hV₂_le, fun k ↦ ?_⟩
  rw [hV₂_pre k]
  exact htrivj k.down.1 k.down.2

private lemma exists_glued_cocycle_and_coboundary_on_cover {X : Scheme.{u}} {ι κ : Type u}
    {U : ι → X.Opens} (hU : IsOpenCover U) {V : κ → X.Opens} (hV : IsOpenCover V)
    (parent : κ → ι) (hVle : ∀ k, V k ≤ U (parent k))
    (τ : UnitOneCocycle U) (A O1 : InvertibleSheaf X) (M : ℕ)
    (hO1 : Nonempty ((gluedInvertibleSheaf U hU τ).obj ≅ O1.obj))
    (hpow : Nonempty ((A.npow M).obj ≅ O1.obj))
    (htriv : ∀ k, LineBundleClass.pullback (V k).ι (LineBundleClass.mk A) = 1) :
    let φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U :=
      ⟨parent, fun k ↦ homOfLE (hVle k)⟩
    ∃ (g : UnitOneCocycle V) (u : ∀ k, Γ(X, V k)ˣ),
      Nonempty ((gluedInvertibleSheaf V hV g).obj ≅ A.obj) ∧
      ∀ k₁ k₂, Scheme.resUnits inf_le_left (u k₁) * (UnitOneCocycle.pullbackHom φ τ).1 k₁ k₂ =
        (g.1 k₁ k₂) ^ M * Scheme.resUnits inf_le_right (u k₂) := by
  intro φ
  have hmemA : LineBundleClass.mk A ∈ (coverUnitCechH1ToPic V hV).range :=
    (mem_range_coverUnitCechH1ToPic_iff V hV).mpr htriv
  obtain ⟨cA, hcA⟩ := hmemA
  induction cA using QuotientGroup.induction_on with
  | H g =>
    rw [coverUnitCechH1ToPic_mk, LineBundleClass.mk_eq_mk_iff] at hcA
    have hpic_pow : LineBundleClass.mk (gluedInvertibleSheaf V hV (g ^ M)) =
        LineBundleClass.mk (gluedInvertibleSheaf V hV (UnitOneCocycle.pullbackHom φ τ)) := by
      have h1 : coverUnitCechH1ToPic V hV (QuotientGroup.mk (g ^ M)) =
          LineBundleClass.mk (A.npow M) := by
        rw [QuotientGroup.mk_pow, map_pow, coverUnitCechH1ToPic_mk,
          LineBundleClass.mk_eq_mk_iff.mpr hcA, ← InvertibleSheaf.mk_npow]
      have h2 : coverUnitCechH1ToPic V hV (QuotientGroup.mk (UnitOneCocycle.pullbackHom φ τ)) =
          LineBundleClass.mk O1 := by
        rw [← CoverUnitCechH1.pullbackHom_mk φ τ, coverUnitCechH1ToPic_pullbackHom U hU hV φ,
          coverUnitCechH1ToPic_mk, LineBundleClass.mk_eq_mk_iff.mpr hO1]
      rw [← coverUnitCechH1ToPic_mk V hV (g ^ M), ← coverUnitCechH1ToPic_mk V hV _, h1, h2]
      exact LineBundleClass.mk_eq_mk_iff.mpr hpow
    obtain ⟨u, hu⟩ := (isUnitCohomologous_iff V).mp <| (nonempty_iso_gluedInvertibleSheaf_iff V hV
      (g ^ M) (UnitOneCocycle.pullbackHom φ τ)).mp (LineBundleClass.mk_eq_mk_iff.mp hpic_pow)
    exact ⟨g, u, hcA, hu⟩

private lemma pullback_glued_of_map_eq {X Y : Scheme.{u}} (f : Y ⟶ X) {κ : Type u}
    {V : κ → X.Opens} (hV : IsOpenCover V) (gX : UnitOneCocycle V)
    (gY : UnitOneCocycle (fun k ↦ f ⁻¹ᵁ V k))
    (hmap : ∀ k₁ k₂, (mapUnitOneCocycle f gX).1 k₁ k₂ = gY.1 k₁ k₂) :
    Nonempty (((InvertibleSheaf.pullback f).obj (gluedInvertibleSheaf V hV gX)).obj ≅
      (gluedInvertibleSheaf (fun k ↦ f ⁻¹ᵁ V k) (isOpenCover_preimage f hV) gY).obj) := by
  have heq : mapUnitOneCocycle f gX = gY := Subtype.ext (funext₂ hmap)
  exact ⟨pullbackGluedInvertibleSheafIso f hV gX ≪≫
    eqToIso (congrArg (fun g ↦ (gluedInvertibleSheaf _ (isOpenCover_preimage f hV) g).obj) heq)⟩

private lemma glued_pow_iso_of_coboundary {X : Scheme.{u}} {ι κ : Type u}
    {U : ι → X.Opens} (hU : IsOpenCover U) {V : κ → X.Opens} (hV : IsOpenCover V)
    (parent : κ → ι) (hVle : ∀ k, V k ≤ U (parent k))
    (τ : UnitOneCocycle U) (O1 : InvertibleSheaf X) (M : ℕ)
    (hO1 : Nonempty ((gluedInvertibleSheaf U hU τ).obj ≅ O1.obj))
    (g : UnitOneCocycle V) (u : ∀ k, Γ(X, V k)ˣ)
    (hu : ∀ k₁ k₂,
      Scheme.resUnits inf_le_left (u k₁) *
        (UnitOneCocycle.pullbackHom (⟨parent, fun k ↦ homOfLE (hVle k)⟩ :
          FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) τ).1 k₁ k₂ =
      (g.1 k₁ k₂) ^ M * Scheme.resUnits inf_le_right (u k₂)) :
    Nonempty (((gluedInvertibleSheaf V hV g).npow M).obj ≅ O1.obj) := by
  let φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U := ⟨parent, fun k ↦ homOfLE (hVle k)⟩
  have h1 : LineBundleClass.mk ((gluedInvertibleSheaf V hV g).npow M) =
      LineBundleClass.mk (gluedInvertibleSheaf V hV (g ^ M)) := by
    rw [InvertibleSheaf.mk_npow, ← coverUnitCechH1ToPic_mk V hV g, ← map_pow,
      ← QuotientGroup.mk_pow, coverUnitCechH1ToPic_mk]
  have h2 : Nonempty ((gluedInvertibleSheaf V hV (g ^ M)).obj ≅
      (gluedInvertibleSheaf V hV (UnitOneCocycle.pullbackHom φ τ)).obj) :=
    (nonempty_iso_gluedInvertibleSheaf_iff V hV (g ^ M) (UnitOneCocycle.pullbackHom φ τ)).mpr
      ((isUnitCohomologous_iff V).mpr ⟨u, hu⟩)
  have h3 : Nonempty ((gluedInvertibleSheaf V hV (UnitOneCocycle.pullbackHom φ τ)).obj ≅
      (gluedInvertibleSheaf U hU τ).obj) :=
    ⟨(gluedInvertibleSheafPullbackIso U hU hV φ τ).symm⟩
  obtain ⟨e1⟩ := LineBundleClass.mk_eq_mk_iff.mp h1
  obtain ⟨e2⟩ := h2
  obtain ⟨e3⟩ := h3
  obtain ⟨e4⟩ := hO1
  exact ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4⟩

private lemma mapUnitOneCocycle_pullbackHom_apply {X Y : Scheme.{u}} (f : Y ⟶ X)
    {ι κ : Type u} {U : ι → X.Opens} {V : κ → X.Opens}
    (parent : κ → ι) (hVle : ∀ k, V k ≤ U (parent k))
    (τ : UnitOneCocycle U) (k₁ k₂ : κ) :
    let φX : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U :=
      ⟨parent, fun k ↦ homOfLE (hVle k)⟩
    let φY : FormalCoproduct.mk κ (fun k ↦ f ⁻¹ᵁ V k) ⟶
        FormalCoproduct.mk ι (fun i ↦ f ⁻¹ᵁ U i) :=
      ⟨parent, fun k ↦ homOfLE (Scheme.Hom.preimage_mono f (hVle k))⟩
    (UnitOneCocycle.pullbackHom φY (mapUnitOneCocycle f τ)).1 k₁ k₂ =
      Units.map (f.appLE (V k₁ ⊓ V k₂) (f ⁻¹ᵁ V k₁ ⊓ f ⁻¹ᵁ V k₂)
        (preimage_inf_le f (V k₁) (V k₂))).hom.toMonoidHom
        ((UnitOneCocycle.pullbackHom φX τ).1 k₁ k₂) := by
  intro φX φY
  rw [UnitOneCocycle.pullbackHom_apply_coe, UnitOneCocycle.pullbackHom_apply_coe,
    mapUnitOneCocycle_apply_coe]
  exact resUnits_map_appLE f (inf_le_inf (hVle k₁) (hVle k₂))
    (inf_le_inf (Scheme.Hom.preimage_mono f (hVle k₁)) (Scheme.Hom.preimage_mono f (hVle k₂)))
    (preimage_inf_le f (V k₁) (V k₂)) (preimage_inf_le f (U (parent k₁)) (U (parent k₂)))
    (τ.1 (parent k₁) (parent k₂))

private lemma spread_cocycle_and_coboundary_data {X_1 X_K : Scheme.{u}} {f1K : X_K ⟶ X_1}
    {ι κ : Type u} {U1 : ι → X_1.Opens} {V1 : κ → X_1.Opens}
    (parent : κ → ι) (hV1le : ∀ k, V1 k ≤ U1 (parent k))
    (τ1 : UnitOneCocycle U1)
    (g1 : ∀ k₁ k₂ : κ, Γ(X_1, V1 k₁ ⊓ V1 k₂)ˣ)
    (u1 : ∀ k : κ, Γ(X_1, V1 k)ˣ) (M : ℕ)
    (gK : UnitOneCocycle (fun k ↦ f1K ⁻¹ᵁ V1 k))
    (uK : ∀ k : κ, Γ(X_K, f1K ⁻¹ᵁ V1 k)ˣ)
    (hgK : ∀ k₁ k₂,
      Units.map (f1K.appLE (V1 k₁ ⊓ V1 k₂) (f1K ⁻¹ᵁ V1 k₁ ⊓ f1K ⁻¹ᵁ V1 k₂)
        (preimage_inf_le f1K (V1 k₁) (V1 k₂))).hom.toMonoidHom (g1 k₁ k₂) = gK.1 k₁ k₂)
    (huK : ∀ k, Units.map (f1K.app (V1 k)).hom.toMonoidHom (u1 k) = uK k)
    (hcobK : ∀ k₁ k₂,
      let φK : FormalCoproduct.mk κ (fun k ↦ f1K ⁻¹ᵁ V1 k) ⟶
          FormalCoproduct.mk ι (fun i ↦ f1K ⁻¹ᵁ U1 i) :=
        ⟨parent, fun k ↦ homOfLE (Scheme.Hom.preimage_mono f1K (hV1le k))⟩
      Scheme.resUnits inf_le_left (uK k₁) *
        (UnitOneCocycle.pullbackHom φK (mapUnitOneCocycle f1K τ1)).1 k₁ k₂ =
      (gK.1 k₁ k₂) ^ M * Scheme.resUnits inf_le_right (uK k₂)) :
    let φ1 : FormalCoproduct.mk κ V1 ⟶ FormalCoproduct.mk ι U1 :=
      ⟨parent, fun k ↦ homOfLE (hV1le k)⟩
    (∀ k₁ k₂ k₃ : κ,
      (f1K.app ((V1 k₁ ⊓ V1 k₂) ⊓ V1 k₃)).hom
        (Scheme.resUnits (inf_le_inf_right (V1 k₃) inf_le_left) (g1 k₁ k₃)).val =
      (f1K.app ((V1 k₁ ⊓ V1 k₂) ⊓ V1 k₃)).hom
        (Scheme.resUnits inf_le_left (g1 k₁ k₂) *
          Scheme.resUnits (inf_le_inf_right (V1 k₃) inf_le_right) (g1 k₂ k₃)).val) ∧
    (∀ k₁ k₂ : κ,
      (f1K.app (V1 k₁ ⊓ V1 k₂)).hom
        (Scheme.resUnits inf_le_left (u1 k₁) * (UnitOneCocycle.pullbackHom φ1 τ1).1 k₁ k₂).val =
      (f1K.app (V1 k₁ ⊓ V1 k₂)).hom
        ((g1 k₁ k₂) ^ M * Scheme.resUnits inf_le_right (u1 k₂)).val) := by
  intro φ1
  constructor
  · intro k₁ k₂ k₃
    have hle : ((f1K ⁻¹ᵁ V1 k₁) ⊓ (f1K ⁻¹ᵁ V1 k₂)) ⊓ (f1K ⁻¹ᵁ V1 k₃) ≤
        f1K ⁻¹ᵁ ((V1 k₁ ⊓ V1 k₂) ⊓ V1 k₃) := by
      rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf]
    have heq : ((f1K ⁻¹ᵁ V1 k₁) ⊓ (f1K ⁻¹ᵁ V1 k₂)) ⊓ (f1K ⁻¹ᵁ V1 k₃) =
        f1K ⁻¹ᵁ ((V1 k₁ ⊓ V1 k₂) ⊓ V1 k₃) := by
      rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf]
    apply injective_presheaf_map_of_eq heq
    change (f1K.appLE ((V1 k₁ ⊓ V1 k₂) ⊓ V1 k₃) _ hle).hom _ =
      (f1K.appLE ((V1 k₁ ⊓ V1 k₂) ⊓ V1 k₃) _ hle).hom _
    have hL := congrArg Units.val (resUnits_map_appLE f1K (inf_le_inf_right (V1 k₃) inf_le_left)
      (inf_le_inf_right (f1K ⁻¹ᵁ V1 k₃) inf_le_left) hle (preimage_inf_le f1K (V1 k₁) (V1 k₃))
      (g1 k₁ k₃))
    have hR1 := congrArg Units.val (resUnits_map_appLE f1K inf_le_left inf_le_left hle
      (preimage_inf_le f1K (V1 k₁) (V1 k₂)) (g1 k₁ k₂))
    have hR2 := congrArg Units.val (resUnits_map_appLE f1K (inf_le_inf_right (V1 k₃) inf_le_right)
      (inf_le_inf_right (f1K ⁻¹ᵁ V1 k₃) inf_le_right) hle (preimage_inf_le f1K (V1 k₂) (V1 k₃))
      (g1 k₂ k₃))
    have hcoc := congrArg Units.val ((mem_unitOneCocycleSubgroup_iff _).mp gK.2 k₁ k₂ k₃)
    rw [Units.val_mul, map_mul]
    exact hL.symm.trans ((congrArg (fun x ↦ (Scheme.resUnits _ x).val) (hgK k₁ k₃)).trans
      (hcoc.trans (by
        rw [Units.val_mul, ← hgK k₁ k₂, ← hgK k₂ k₃]
        exact congrArg₂ (· * ·) hR1 hR2)))
  · intro k₁ k₂
    have heq : f1K ⁻¹ᵁ V1 k₁ ⊓ f1K ⁻¹ᵁ V1 k₂ = f1K ⁻¹ᵁ (V1 k₁ ⊓ V1 k₂) :=
      (Scheme.Hom.preimage_inf f1K).symm
    apply injective_presheaf_map_of_eq heq
    change (f1K.appLE (V1 k₁ ⊓ V1 k₂) _ heq.le).hom _ =
      (f1K.appLE (V1 k₁ ⊓ V1 k₂) _ heq.le).hom _
    have huL := congrArg Units.val (resUnits_map_appLE f1K inf_le_left inf_le_left heq.le le_rfl
      (u1 k₁))
    have huR := congrArg Units.val (resUnits_map_appLE f1K inf_le_right inf_le_right heq.le le_rfl
      (u1 k₂))
    have hτ := congrArg Units.val (mapUnitOneCocycle_pullbackHom_apply f1K parent hV1le τ1 k₁ k₂)
    have hcob := congrArg Units.val (hcobK k₁ k₂)
    rw [Units.val_mul, map_mul, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow]
    have hu1_eq (k : κ) :
        Units.map (f1K.appLE (V1 k) (f1K ⁻¹ᵁ V1 k) le_rfl).hom.toMonoidHom (u1 k) = uK k := by
      rw [Scheme.Hom.appLE_eq_app]; exact huK k
    rw [hu1_eq k₁] at huL
    rw [hu1_eq k₂] at huR
    rw [units_map_ringHom_val] at huL huR hτ
    have hg_val : (f1K.appLE (V1 k₁ ⊓ V1 k₂) _ heq.le).hom (g1 k₁ k₂).val = (gK.1 k₁ k₂).val :=
      congrArg Units.val (hgK k₁ k₂)
    rw [← huL, ← hτ, ← Units.val_mul, hcob, Units.val_mul, Units.val_pow_eq_pow_val,
      ← hg_val, ← huR]

private lemma build_spread_cocycle_from_eq {X_1 X_2 X_K : Scheme.{u}}
    {f12 : X_2 ⟶ X_1} {f2K : X_K ⟶ X_2} {f1K : X_K ⟶ X_1}
    (hcomp : f2K ≫ f12 = f1K)
    {ι κ : Type u} {U1 : ι → X_1.Opens} {V1 : κ → X_1.Opens}
    (parent : κ → ι) (hV1le : ∀ k, V1 k ≤ U1 (parent k))
    (τ1 : UnitOneCocycle U1)
    (g1 : ∀ k₁ k₂ : κ, Γ(X_1, V1 k₁ ⊓ V1 k₂)ˣ)
    (u1 : ∀ k : κ, Γ(X_1, V1 k)ˣ) (M : ℕ)
    (gK : UnitOneCocycle (fun k ↦ f1K ⁻¹ᵁ V1 k))
    (hgK : ∀ k₁ k₂,
      Units.map (f1K.appLE (V1 k₁ ⊓ V1 k₂) (f1K ⁻¹ᵁ V1 k₁ ⊓ f1K ⁻¹ᵁ V1 k₂)
        (preimage_inf_le f1K (V1 k₁) (V1 k₂))).hom.toMonoidHom (g1 k₁ k₂) = gK.1 k₁ k₂)
    (hcoc2 : ∀ k₁ k₂ k₃ : κ,
      (f12.app ((V1 k₁ ⊓ V1 k₂) ⊓ V1 k₃)).hom
        (Scheme.resUnits (inf_le_inf_right (V1 k₃) inf_le_left) (g1 k₁ k₃)).val =
      (f12.app ((V1 k₁ ⊓ V1 k₂) ⊓ V1 k₃)).hom
        (Scheme.resUnits inf_le_left (g1 k₁ k₂) *
          Scheme.resUnits (inf_le_inf_right (V1 k₃) inf_le_right) (g1 k₂ k₃)).val)
    (hcob2 : ∀ k₁ k₂ : κ,
      let φ1 : FormalCoproduct.mk κ V1 ⟶ FormalCoproduct.mk ι U1 :=
        ⟨parent, fun k ↦ homOfLE (hV1le k)⟩
      (f12.app (V1 k₁ ⊓ V1 k₂)).hom
        (Scheme.resUnits inf_le_left (u1 k₁) * (UnitOneCocycle.pullbackHom φ1 τ1).1 k₁ k₂).val =
      (f12.app (V1 k₁ ⊓ V1 k₂)).hom
        ((g1 k₁ k₂) ^ M * Scheme.resUnits inf_le_right (u1 k₂)).val) :
    let V2 : κ → X_2.Opens := fun k ↦ f12 ⁻¹ᵁ V1 k
    let U2 : ι → X_2.Opens := fun i ↦ f12 ⁻¹ᵁ U1 i
    let φ2 : FormalCoproduct.mk κ V2 ⟶ FormalCoproduct.mk ι U2 :=
      ⟨parent, fun k ↦ homOfLE (Scheme.Hom.preimage_mono f12 (hV1le k))⟩
    ∃ (g2 : UnitOneCocycle V2) (u2 : ∀ k, Γ(X_2, V2 k)ˣ),
      (∀ k₁ k₂,
        Scheme.resUnits (inf_le_left : V2 k₁ ⊓ V2 k₂ ≤ V2 k₁) (u2 k₁) *
          (UnitOneCocycle.pullbackHom φ2 (mapUnitOneCocycle f12 τ1)).1 k₁ k₂ =
        (g2.1 k₁ k₂) ^ M * Scheme.resUnits (inf_le_right : V2 k₁ ⊓ V2 k₂ ≤ V2 k₂) (u2 k₂)) ∧
      (∀ k₁ k₂,
        Units.map (f2K.appLE (V2 k₁ ⊓ V2 k₂) (f1K ⁻¹ᵁ V1 k₁ ⊓ f1K ⁻¹ᵁ V1 k₂)
          (by dsimp only [V2]; rw [Scheme.Hom.preimage_inf, ← preimage_eq_of_comp_eq hcomp (V1 k₁),
            ← preimage_eq_of_comp_eq hcomp (V1 k₂)])).hom.toMonoidHom (g2.1 k₁ k₂) =
        gK.1 k₁ k₂) := by
  intro V2 U2 φ2
  let g2_fn (k₁ k₂ : κ) : Γ(X_2, V2 k₁ ⊓ V2 k₂)ˣ :=
    Units.map (f12.appLE (V1 k₁ ⊓ V1 k₂) (V2 k₁ ⊓ V2 k₂)
      (preimage_inf_le f12 (V1 k₁) (V1 k₂))).hom.toMonoidHom (g1 k₁ k₂)
  have hg2_coc : g2_fn ∈ unitOneCocycleSubgroup V2 := by
    rw [mem_unitOneCocycleSubgroup_iff]
    intro k₁ k₂ k₃
    have hle : (V2 k₁ ⊓ V2 k₂) ⊓ V2 k₃ ≤ f12 ⁻¹ᵁ ((V1 k₁ ⊓ V1 k₂) ⊓ V1 k₃) := by
      rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf]
    apply Units.ext
    have hL := congrArg Units.val (resUnits_map_appLE f12 (inf_le_inf_right (V1 k₃) inf_le_left)
      (inf_le_inf_right (V2 k₃) inf_le_left) hle (preimage_inf_le f12 (V1 k₁) (V1 k₃)) (g1 k₁ k₃))
    have hR1 := congrArg Units.val (resUnits_map_appLE f12 inf_le_left inf_le_left hle
      (preimage_inf_le f12 (V1 k₁) (V1 k₂)) (g1 k₁ k₂))
    have hR2 := congrArg Units.val (resUnits_map_appLE f12 (inf_le_inf_right (V1 k₃) inf_le_right)
      (inf_le_inf_right (V2 k₃) inf_le_right) hle (preimage_inf_le f12 (V1 k₂) (V1 k₃)) (g1 k₂ k₃))
    have hres := congrArg (X_2.presheaf.map (homOfLE hle).op).hom (hcoc2 k₁ k₂ k₃)
    change (f12.appLE ((V1 k₁ ⊓ V1 k₂) ⊓ V1 k₃) _ hle).hom _ =
      (f12.appLE ((V1 k₁ ⊓ V1 k₂) ⊓ V1 k₃) _ hle).hom _ at hres
    rw [Units.val_mul]
    exact hL.trans (hres.trans (by
      rw [Units.val_mul, map_mul]; exact congrArg₂ (· * ·) hR1.symm hR2.symm))
  let g2 : UnitOneCocycle V2 := ⟨g2_fn, hg2_coc⟩
  let u2 (k : κ) : Γ(X_2, V2 k)ˣ := Units.map (f12.app (V1 k)).hom.toMonoidHom (u1 k)
  refine ⟨g2, u2, fun k₁ k₂ ↦ ?_, fun k₁ k₂ ↦ ?_⟩
  · apply Units.ext
    have hle := preimage_inf_le f12 (V1 k₁) (V1 k₂)
    have hres := congrArg (X_2.presheaf.map (homOfLE hle).op).hom (hcob2 k₁ k₂)
    change (f12.appLE (V1 k₁ ⊓ V1 k₂) (V2 k₁ ⊓ V2 k₂) hle).hom _ =
      (f12.appLE (V1 k₁ ⊓ V1 k₂) (V2 k₁ ⊓ V2 k₂) hle).hom _ at hres
    have huL := congrArg Units.val
      (resUnits_map_appLE f12 inf_le_left inf_le_left hle le_rfl (u1 k₁))
    have huR := congrArg Units.val
      (resUnits_map_appLE f12 inf_le_right inf_le_right hle le_rfl (u1 k₂))
    have hτ := congrArg Units.val (mapUnitOneCocycle_pullbackHom_apply f12 parent hV1le τ1 k₁ k₂)
    rw [Scheme.Hom.appLE_eq_app] at huL huR
    rw [units_map_ringHom_val] at huL huR hτ
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, huL, hτ, ← map_mul,
      ← Units.val_mul, hres, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, huR]
    rfl
  · apply Units.ext
    exact (appLE_comp_apply hcomp _ _ _ (g1 k₁ k₂).val).trans (congrArg Units.val (hgK k₁ k₂))

private lemma prepare_cocycle_eq_sections {X_1 X_2 X_K : Scheme.{u}}
    {p12 : X_2 ⟶ X_1} {p2K : X_K ⟶ X_2} {p1K : X_K ⟶ X_1} (hcomp₁₂K : p2K ≫ p12 = p1K)
    {ι κ : Type u} {U₁ : ι → X_1.Opens} {V₁ : κ → X_1.Opens}
    (parent : κ → ι) (hV₁_le : ∀ k, V₁ k ≤ U₁ (parent k))
    (τ₁ : UnitOneCocycle U₁) (M : ℕ)
    (g_K : UnitOneCocycle (fun k ↦ p1K ⁻¹ᵁ V₁ k)) (u_K : ∀ k, Γ(X_K, p1K ⁻¹ᵁ V₁ k)ˣ)
    (hcob_K : ∀ k₁ k₂,
      let φK : FormalCoproduct.mk κ (fun k ↦ p1K ⁻¹ᵁ V₁ k) ⟶
          FormalCoproduct.mk ι (fun i ↦ p1K ⁻¹ᵁ U₁ i) :=
        ⟨parent, fun k ↦ homOfLE (Scheme.Hom.preimage_mono p1K (hV₁_le k))⟩
      Scheme.resUnits inf_le_left (u_K k₁) *
        (UnitOneCocycle.pullbackHom φK (mapUnitOneCocycle p1K τ₁)).1 k₁ k₂ =
      (g_K.1 k₁ k₂) ^ M * Scheme.resUnits inf_le_right (u_K k₂))
    (g₂raw : ∀ p : κ × κ, Γ(X_2, p12 ⁻¹ᵁ (V₁ p.1 ⊓ V₁ p.2))ˣ)
    (hg₂raw : ∀ p : κ × κ,
      Units.map (p2K.appLE (p12 ⁻¹ᵁ (V₁ p.1 ⊓ V₁ p.2)) (p1K ⁻¹ᵁ (V₁ p.1 ⊓ V₁ p.2))
        (preimage_le_of_comp_eq hcomp₁₂K (V₁ p.1 ⊓ V₁ p.2))).hom.toMonoidHom (g₂raw p) =
      Scheme.resUnits (le_of_eq (Scheme.Hom.preimage_inf p1K)) (g_K.1 p.1 p.2))
    (u₂raw : ∀ k : κ, Γ(X_2, p12 ⁻¹ᵁ V₁ k)ˣ)
    (hu₂raw : ∀ k : κ,
      Units.map (p2K.appLE (p12 ⁻¹ᵁ V₁ k) (p1K ⁻¹ᵁ V₁ k)
        (preimage_le_of_comp_eq hcomp₁₂K (V₁ k))).hom.toMonoidHom (u₂raw k) = u_K k) :
    let V₂ : κ → X_2.Opens := fun k ↦ p12 ⁻¹ᵁ V₁ k
    let U₂ : ι → X_2.Opens := fun i ↦ p12 ⁻¹ᵁ U₁ i
    let g₂ (k₁ k₂ : κ) : Γ(X_2, V₂ k₁ ⊓ V₂ k₂)ˣ :=
      Scheme.resUnits (preimage_inf_le p12 (V₁ k₁) (V₁ k₂)) (g₂raw (k₁, k₂))
    let φ₂ : FormalCoproduct.mk κ V₂ ⟶ FormalCoproduct.mk ι U₂ :=
      ⟨parent, fun k ↦ homOfLE (Scheme.Hom.preimage_mono p12 (hV₁_le k))⟩
    let τ₂ : UnitOneCocycle U₂ := mapUnitOneCocycle p12 τ₁
    ∃ g_K2 : UnitOneCocycle (fun k ↦ p2K ⁻¹ᵁ V₂ k),
      (∀ k₁ k₂, g_K2.1 k₁ k₂ = Scheme.resUnits (le_of_eq (congrArg₂ (· ⊓ ·)
        (preimage_eq_of_comp_eq hcomp₁₂K (V₁ k₁)).symm
        (preimage_eq_of_comp_eq hcomp₁₂K (V₁ k₂)).symm)) (g_K.1 k₁ k₂)) ∧
      (∀ k₁ k₂, Units.map (p2K.appLE (V₂ k₁ ⊓ V₂ k₂) (p2K ⁻¹ᵁ V₂ k₁ ⊓ p2K ⁻¹ᵁ V₂ k₂)
        (preimage_inf_le p2K (V₂ k₁) (V₂ k₂))).hom.toMonoidHom (g₂ k₁ k₂) = g_K2.1 k₁ k₂) ∧
      (∀ k₁ k₂ k₃ : κ,
        (p2K.app ((V₂ k₁ ⊓ V₂ k₂) ⊓ V₂ k₃)).hom
          (Scheme.resUnits (inf_le_inf_right (V₂ k₃) inf_le_left) (g₂ k₁ k₃)).val =
        (p2K.app ((V₂ k₁ ⊓ V₂ k₂) ⊓ V₂ k₃)).hom
          (Scheme.resUnits inf_le_left (g₂ k₁ k₂) *
            Scheme.resUnits (inf_le_inf_right (V₂ k₃) inf_le_right) (g₂ k₂ k₃)).val) ∧
      (∀ k₁ k₂ : κ,
        (p2K.app (V₂ k₁ ⊓ V₂ k₂)).hom
          (Scheme.resUnits inf_le_left (u₂raw k₁) *
            (UnitOneCocycle.pullbackHom φ₂ τ₂).1 k₁ k₂).val =
        (p2K.app (V₂ k₁ ⊓ V₂ k₂)).hom
          ((g₂ k₁ k₂) ^ M * Scheme.resUnits inf_le_right (u₂raw k₂)).val) := by
  intro V₂ U₂ g₂ φ₂ τ₂
  have hV₂K_eq (k : κ) : p2K ⁻¹ᵁ V₂ k = p1K ⁻¹ᵁ V₁ k :=
    (preimage_eq_of_comp_eq hcomp₁₂K (V₁ k)).symm
  let g_K2 : UnitOneCocycle (fun k ↦ p2K ⁻¹ᵁ V₂ k) :=
    ⟨fun k₁ k₂ ↦ Scheme.resUnits (le_of_eq (congrArg₂ (· ⊓ ·) (hV₂K_eq k₁) (hV₂K_eq k₂)))
        (g_K.1 k₁ k₂),
    (mem_unitOneCocycleSubgroup_iff _).mpr fun k₁ k₂ k₃ ↦ by
      have h := congrArg (Scheme.resUnits (le_of_eq (congrArg₂ (· ⊓ ·)
        (congrArg₂ (· ⊓ ·) (hV₂K_eq k₁) (hV₂K_eq k₂)) (hV₂K_eq k₃))))
        ((mem_unitOneCocycleSubgroup_iff _).mp g_K.2 k₁ k₂ k₃)
      simpa only [map_mul, Scheme.resUnits_resUnits] using h⟩
  have hg₂_K (k₁ k₂ : κ) :
      Units.map (p2K.appLE (V₂ k₁ ⊓ V₂ k₂) (p2K ⁻¹ᵁ V₂ k₁ ⊓ p2K ⁻¹ᵁ V₂ k₂)
        (preimage_inf_le p2K (V₂ k₁) (V₂ k₂))).hom.toMonoidHom (g₂ k₁ k₂) = g_K2.1 k₁ k₂ := by
    apply Units.ext
    have hle1 : p2K ⁻¹ᵁ V₂ k₁ ⊓ p2K ⁻¹ᵁ V₂ k₂ ≤ p1K ⁻¹ᵁ (V₁ k₁ ⊓ V₁ k₂) := by
      rw [Scheme.Hom.preimage_inf, hV₂K_eq k₁, hV₂K_eq k₂]
    have hval := appLE_map_apply p2K (preimage_inf_le p12 (V₁ k₁) (V₁ k₂)) hle1
      (preimage_le_of_comp_eq hcomp₁₂K (V₁ k₁ ⊓ V₁ k₂))
      (preimage_inf_le p2K (V₂ k₁) (V₂ k₂)) (g₂raw (k₁, k₂)).val
    have hraw := congrArg Units.val (hg₂raw (k₁, k₂))
    rw [units_map_ringHom_val, Scheme.resUnits_coe] at hraw
    rw [units_map_ringHom_val]
    dsimp only [g₂, g_K2]
    rw [Scheme.resUnits_coe, Scheme.resUnits_coe, hval, hraw, presheaf_map_comp_apply]
  let u_K2 (k : κ) : Γ(X_K, p2K ⁻¹ᵁ V₂ k)ˣ :=
    Units.map (p2K.app (V₂ k)).hom.toMonoidHom (u₂raw k)
  have hu_K2_eq (k : κ) :
      Scheme.resUnits (le_of_eq (hV₂K_eq k).symm) (u_K2 k) = u_K k := by
    apply Units.ext
    have h := congrArg Units.val (hu₂raw k)
    rw [units_map_ringHom_val] at h
    dsimp only [u_K2]
    rw [Scheme.resUnits_coe, units_map_ringHom_val, appLE_eq_map_app_apply]
    exact h
  have hcob_K2 (k₁ k₂ : κ) :
      let φK2 : FormalCoproduct.mk κ (fun k ↦ p2K ⁻¹ᵁ V₂ k) ⟶
          FormalCoproduct.mk ι (fun j ↦ p2K ⁻¹ᵁ U₂ j) :=
        ⟨parent, fun k ↦ homOfLE (Scheme.Hom.preimage_mono p2K
          (Scheme.Hom.preimage_mono p12 (hV₁_le k)))⟩
      Scheme.resUnits (inf_le_left : p2K ⁻¹ᵁ V₂ k₁ ⊓ p2K ⁻¹ᵁ V₂ k₂ ≤ p2K ⁻¹ᵁ V₂ k₁) (u_K2 k₁) *
        (UnitOneCocycle.pullbackHom φK2 (mapUnitOneCocycle p2K τ₂)).1 k₁ k₂ =
      (g_K2.1 k₁ k₂) ^ M *
        Scheme.resUnits (inf_le_right : p2K ⁻¹ᵁ V₂ k₁ ⊓ p2K ⁻¹ᵁ V₂ k₂ ≤ p2K ⁻¹ᵁ V₂ k₂)
          (u_K2 k₂) := by
    intro φK2
    have hpre_eq : p2K ⁻¹ᵁ V₂ k₁ ⊓ p2K ⁻¹ᵁ V₂ k₂ = p1K ⁻¹ᵁ V₁ k₁ ⊓ p1K ⁻¹ᵁ V₁ k₂ :=
      congrArg₂ (· ⊓ ·) (hV₂K_eq k₁) (hV₂K_eq k₂)
    have h := congrArg (Scheme.resUnits (le_of_eq hpre_eq)) (hcob_K k₁ k₂)
    simp only [map_mul, map_pow, Scheme.resUnits_resUnits] at h
    have hτ_eq : (UnitOneCocycle.pullbackHom φK2 (mapUnitOneCocycle p2K τ₂)).1 k₁ k₂ =
        Scheme.resUnits (le_of_eq hpre_eq)
          ((UnitOneCocycle.pullbackHom (⟨parent, fun k ↦ homOfLE (Scheme.Hom.preimage_mono p1K
            (hV₁_le k))⟩ : FormalCoproduct.mk κ (fun k ↦ p1K ⁻¹ᵁ V₁ k) ⟶
              FormalCoproduct.mk ι (fun i ↦ p1K ⁻¹ᵁ U₁ i))
            (mapUnitOneCocycle p1K τ₁)).1 k₁ k₂) := by
      apply Units.ext
      have h1 := congrArg Units.val (mapUnitOneCocycle_pullbackHom_apply p2K parent
        (fun k ↦ Scheme.Hom.preimage_mono p12 (hV₁_le k)) τ₂ k₁ k₂)
      have h2 := congrArg Units.val (mapUnitOneCocycle_pullbackHom_apply p12 parent hV₁_le τ₁ k₁ k₂)
      have h3 := congrArg Units.val (mapUnitOneCocycle_pullbackHom_apply p1K parent hV₁_le τ₁ k₁ k₂)
      rw [units_map_ringHom_val] at h1 h2 h3
      have hval := appLE_comp_eq_appLE_map_apply hcomp₁₂K (preimage_inf_le p12 (V₁ k₁) (V₁ k₂))
        (preimage_inf_le p2K (V₂ k₁) (V₂ k₂)) (preimage_inf_le p1K (V₁ k₁) (V₁ k₂))
        (le_of_eq hpre_eq) ((UnitOneCocycle.pullbackHom
          (⟨parent, fun k ↦ homOfLE (hV₁_le k)⟩ : FormalCoproduct.mk κ V₁ ⟶ FormalCoproduct.mk _ U₁)
          τ₁).1 k₁ k₂).val
      rw [h1, h2, hval, ← h3, Scheme.resUnits_coe]
    have huL_eq : Scheme.resUnits inf_le_left (u_K2 k₁) =
        Scheme.resUnits ((le_of_eq hpre_eq).trans inf_le_left) (u_K k₁) := by
      rw [← hu_K2_eq k₁, Scheme.resUnits_resUnits]
    have huR_eq : Scheme.resUnits inf_le_right (u_K2 k₂) =
        Scheme.resUnits ((le_of_eq hpre_eq).trans inf_le_right) (u_K k₂) := by
      rw [← hu_K2_eq k₂, Scheme.resUnits_resUnits]
    rw [huL_eq, huR_eq, hτ_eq]
    exact h
  have hdata := spread_cocycle_and_coboundary_data (f1K := p2K)
    parent (fun k ↦ Scheme.Hom.preimage_mono p12 (hV₁_le k)) τ₂
    g₂ u₂raw M g_K2 u_K2 hg₂_K (fun _ ↦ rfl) hcob_K2
  exact ⟨g_K2, fun _ _ ↦ rfl, hg₂_K, hdata.1, hdata.2⟩

private lemma assemble_spread_invertible_sheaf {X_2 X_3 X_K : Scheme.{u}}
    {p23 : X_3 ⟶ X_2} {p3K : X_K ⟶ X_3} {p2K : X_K ⟶ X_2} (hcomp₂₃K : p3K ≫ p23 = p2K)
    {ι κ : Type u} {U₂ : ι → X_2.Opens} (hU₂_cov : IsOpenCover U₂)
    {V₂ : κ → X_2.Opens} (hV₂_cov : IsOpenCover V₂)
    (parent : κ → ι) (hV₂_le : ∀ k, V₂ k ≤ U₂ (parent k))
    (τ₂ : UnitOneCocycle U₂) (O1₃ : InvertibleSheaf X_3) (M : ℕ)
    (hτ₃_O1 : Nonempty ((gluedInvertibleSheaf (fun i ↦ p23 ⁻¹ᵁ U₂ i)
      (isOpenCover_preimage p23 hU₂_cov) (mapUnitOneCocycle p23 τ₂)).obj ≅ O1₃.obj))
    (g₂ : ∀ k₁ k₂ : κ, Γ(X_2, V₂ k₁ ⊓ V₂ k₂)ˣ) (u₂ : ∀ k : κ, Γ(X_2, V₂ k)ˣ)
    {V_K : κ → X_K.Opens} (hV_K_cov : IsOpenCover V_K) (hV₂K_eq : ∀ k, p2K ⁻¹ᵁ V₂ k = V_K k)
    (g_K : UnitOneCocycle V_K) (A_K : InvertibleSheaf X_K)
    (hg_K_iso : Nonempty ((gluedInvertibleSheaf V_K hV_K_cov g_K).obj ≅ A_K.obj))
    (g_K2 : UnitOneCocycle (fun k ↦ p2K ⁻¹ᵁ V₂ k))
    (hg_K2_eq : ∀ k₁ k₂, g_K2.1 k₁ k₂ =
      Scheme.resUnits (le_of_eq (congrArg₂ (· ⊓ ·) (hV₂K_eq k₁) (hV₂K_eq k₂))) (g_K.1 k₁ k₂))
    (hg₂_K : ∀ k₁ k₂,
      Units.map (p2K.appLE (V₂ k₁ ⊓ V₂ k₂) (p2K ⁻¹ᵁ V₂ k₁ ⊓ p2K ⁻¹ᵁ V₂ k₂)
        (preimage_inf_le p2K (V₂ k₁) (V₂ k₂))).hom.toMonoidHom (g₂ k₁ k₂) = g_K2.1 k₁ k₂)
    (hcoc₃ : ∀ k₁ k₂ k₃ : κ,
      (p23.app ((V₂ k₁ ⊓ V₂ k₂) ⊓ V₂ k₃)).hom
        (Scheme.resUnits (inf_le_inf_right (V₂ k₃) inf_le_left) (g₂ k₁ k₃)).val =
      (p23.app ((V₂ k₁ ⊓ V₂ k₂) ⊓ V₂ k₃)).hom
        (Scheme.resUnits inf_le_left (g₂ k₁ k₂) *
          Scheme.resUnits (inf_le_inf_right (V₂ k₃) inf_le_right) (g₂ k₂ k₃)).val)
    (hcob₃ : ∀ k₁ k₂ : κ,
      let φ₂ : FormalCoproduct.mk κ V₂ ⟶ FormalCoproduct.mk ι U₂ :=
        ⟨parent, fun k ↦ homOfLE (hV₂_le k)⟩
      (p23.app (V₂ k₁ ⊓ V₂ k₂)).hom
        (Scheme.resUnits inf_le_left (u₂ k₁) * (UnitOneCocycle.pullbackHom φ₂ τ₂).1 k₁ k₂).val =
      (p23.app (V₂ k₁ ⊓ V₂ k₂)).hom
        ((g₂ k₁ k₂) ^ M * Scheme.resUnits inf_le_right (u₂ k₂)).val) :
    ∃ A₃ : InvertibleSheaf X_3,
      Nonempty (((InvertibleSheaf.pullback p3K).obj A₃).obj ≅ A_K.obj) ∧
      Nonempty ((A₃.npow M).obj ≅ O1₃.obj) := by
  obtain ⟨g₃, u₃, hcob₃_u, hg₃K⟩ :=
    build_spread_cocycle_from_eq hcomp₂₃K parent hV₂_le τ₂ g₂ u₂ M g_K2 hg₂_K hcoc₃ hcob₃
  let V₃ : κ → X_3.Opens := fun k ↦ p23 ⁻¹ᵁ V₂ k
  let U₃ : ι → X_3.Opens := fun j ↦ p23 ⁻¹ᵁ U₂ j
  have hV₃_cov : IsOpenCover V₃ := isOpenCover_preimage p23 hV₂_cov
  have hU₃_cov : IsOpenCover U₃ := isOpenCover_preimage p23 hU₂_cov
  let A₃ : InvertibleSheaf X_3 := gluedInvertibleSheaf V₃ hV₃_cov g₃
  have hA₃_pow : Nonempty ((A₃.npow M).obj ≅ O1₃.obj) :=
    glued_pow_iso_of_coboundary hU₃_cov hV₃_cov parent
      (fun k ↦ Scheme.Hom.preimage_mono p23 (hV₂_le k))
      (mapUnitOneCocycle p23 τ₂) O1₃ M hτ₃_O1 g₃ u₃ hcob₃_u
  have hA₃_pull : Nonempty (((InvertibleSheaf.pullback p3K).obj A₃).obj ≅ A_K.obj) := by
    let V_K3 : κ → X_K.Opens := fun k ↦ p3K ⁻¹ᵁ V₃ k
    have hV_K3_eq_2 (k : κ) : V_K3 k = p2K ⁻¹ᵁ V₂ k :=
      (preimage_eq_of_comp_eq hcomp₂₃K (V₂ k)).symm
    have hV_K3_eq : V_K3 = V_K := funext fun k ↦ (hV_K3_eq_2 k).trans (hV₂K_eq k)
    have hV_K3_cov : IsOpenCover V_K3 := isOpenCover_preimage p3K hV₃_cov
    let φ3 : FormalCoproduct.mk κ V_K3 ⟶ FormalCoproduct.mk κ V_K :=
      ⟨id, fun k ↦ homOfLE (le_of_eq (congrFun hV_K3_eq k))⟩
    have hpull_eq : mapUnitOneCocycle p3K g₃ = UnitOneCocycle.pullbackHom φ3 g_K := by
      apply Subtype.ext
      funext k₁ k₂
      apply Units.ext
      rw [mapUnitOneCocycle_apply_coe, UnitOneCocycle.pullbackHom_apply_coe, units_map_ringHom_val,
        Scheme.resUnits_coe]
      have h1 := congrArg Units.val (hg₃K k₁ k₂)
      rw [units_map_ringHom_val, hg_K2_eq, Scheme.resUnits_coe] at h1
      have h2 : p3K ⁻¹ᵁ V₃ k₁ ⊓ p3K ⁻¹ᵁ V₃ k₂ = p2K ⁻¹ᵁ V₂ k₁ ⊓ p2K ⁻¹ᵁ V₂ k₂ :=
        congrArg₂ (· ⊓ ·) (hV_K3_eq_2 k₁) (hV_K3_eq_2 k₂)
      have h3 := appLE_map_apply p3K (le_refl (V₃ k₁ ⊓ V₃ k₂)) (le_of_eq h2)
        (by dsimp only [V₃]; rw [Scheme.Hom.preimage_inf, ← preimage_eq_of_comp_eq hcomp₂₃K (V₂ k₁),
          ← preimage_eq_of_comp_eq hcomp₂₃K (V₂ k₂)])
        (preimage_inf_le p3K (V₃ k₁) (V₃ k₂)) (g₃.1 k₁ k₂).val
      have hid : (X_3.presheaf.map (homOfLE (le_refl (V₃ k₁ ⊓ V₃ k₂))).op).hom (g₃.1 k₁ k₂).val =
          (g₃.1 k₁ k₂).val := by
        have h : X_3.presheaf.map (homOfLE (le_refl (V₃ k₁ ⊓ V₃ k₂))).op = 𝟙 _ := by
          rw [show homOfLE (le_refl (V₃ k₁ ⊓ V₃ k₂)) = 𝟙 _ from Subsingleton.elim _ _, op_id,
            X_3.presheaf.map_id]
        simp only [h, CommRingCat.hom_id, RingHom.id_apply]
      rw [hid, h1, presheaf_map_comp_apply] at h3
      exact h3
    obtain ⟨eK⟩ := hg_K_iso
    exact ⟨pullbackGluedInvertibleSheafIso p3K hV₃_cov g₃ ≪≫
      eqToIso (congrArg (fun g ↦ (gluedInvertibleSheaf V_K3 hV_K3_cov g).obj) hpull_eq) ≪≫
      (gluedInvertibleSheafPullbackIso V_K hV_K_cov hV_K3_cov φ3 g_K).symm ≪≫ eK⟩
  exact ⟨A₃, hA₃_pull, hA₃_pow⟩

private lemma exists_spread_ample_model_from_cover {R₁ : Type u} [CommRing R₁] [Algebra R₁ K]
    [Algebra.FiniteType ℤ R₁]
    (I₁ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R₁))
    (I_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (hIK₁ : baseChangeHomIdeal I₁ K = I_K)
    (A_K : InvertibleSheaf (Proj I_K.quotientGrading)) (M : ℕ)
    (hpow_K : Nonempty ((A_K.npow M).obj ≅ (twistingSheafOneInvertible I_K).obj))
    {κ : Type u} [Finite κ] (parent : κ → ULift.{u} (Fin (m + 1)))
    (U₁ : ULift.{u} (Fin (m + 1)) → (Proj I₁.quotientGrading).Opens) (hU₁_cov : IsOpenCover U₁)
    (τ₁ : UnitOneCocycle U₁)
    (hτ₁_O1 : Nonempty ((gluedInvertibleSheaf U₁ hU₁_cov τ₁).obj ≅
      (twistingSheafOneInvertible I₁).obj))
    (V₁ : κ → (Proj I₁.quotientGrading).Opens) (hV₁_cov : IsOpenCover V₁)
    (hV₁_aff : ∀ k, IsAffineOpen (V₁ k)) (hV₁_le : ∀ k, V₁ k ≤ U₁ (parent k))
    (hV₁_triv : ∀ k, LineBundleClass.pullback
      ((projBaseChangeMapOfEq I₁ I_K hIK₁ ⁻¹ᵁ V₁ k).ι) (LineBundleClass.mk A_K) = 1) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R₁ R') (_ : Algebra R' K)
      (_ : IsScalarTower R₁ R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∃ A' : InvertibleSheaf (Proj (baseChangeHomIdeal I₁ R').quotientGrading),
          Nonempty (((InvertibleSheaf.pullback
            (projBaseChangeMapOfEq (baseChangeHomIdeal I₁ R') I_K
              ((baseChangeHomIdeal_baseChangeHomIdeal I₁).trans hIK₁))).obj A').obj ≅ A_K.obj) ∧
          Nonempty ((A'.npow M).obj ≅
            (twistingSheafOneInvertible (baseChangeHomIdeal I₁ R')).obj) := by
  let p1K := projBaseChangeMapOfEq I₁ I_K hIK₁
  let U_K : ULift.{u} (Fin (m + 1)) → (Proj I_K.quotientGrading).Opens := fun j ↦ p1K ⁻¹ᵁ U₁ j
  let V_K : κ → (Proj I_K.quotientGrading).Opens := fun k ↦ p1K ⁻¹ᵁ V₁ k
  have hU_K_cov : IsOpenCover U_K := isOpenCover_preimage p1K hU₁_cov
  have hV_K_cov : IsOpenCover V_K := isOpenCover_preimage p1K hV₁_cov
  let τ_K : UnitOneCocycle U_K := mapUnitOneCocycle p1K τ₁
  have hτ_K_O1 : Nonempty ((gluedInvertibleSheaf U_K hU_K_cov τ_K).obj ≅
      (twistingSheafOneInvertible I_K).obj) := by
    obtain ⟨eτ⟩ := hτ₁_O1
    exact ⟨(pullbackGluedInvertibleSheafIso p1K hU₁_cov τ₁).symm ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      (Scheme.Modules.pullback p1K).mapIso eτ ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj _ _)).symm ≪≫
      projBaseChangeMapOfEqPullbackTwistingSheafOne I₁ I_K hIK₁⟩
  obtain ⟨g_K, u_K, hg_K_iso, hcob_K⟩ := exists_glued_cocycle_and_coboundary_on_cover
    hU_K_cov hV_K_cov parent (fun k ↦ Scheme.Hom.preimage_mono p1K (hV₁_le k))
    τ_K A_K (twistingSheafOneInvertible I_K) M hτ_K_O1 hpow_K hV₁_triv
  have hdiag₁ := isAffineHom_diagonal_proj I₁
  let W_u : (κ × κ) ⊕ κ → (Proj I₁.quotientGrading).Opens :=
    Sum.elim (fun p ↦ V₁ p.1 ⊓ V₁ p.2) V₁
  have hW_u_aff : ∀ z, IsAffineOpen (W_u z) := Sum.rec
    (fun p ↦ IsAffineOpen.inf (hV₁_aff p.1) (hV₁_aff p.2)) hV₁_aff
  let unit_K : ∀ z : (κ × κ) ⊕ κ, Γ(Proj I_K.quotientGrading, p1K ⁻¹ᵁ W_u z)ˣ :=
    Sum.rec
      (fun p ↦ Scheme.resUnits (le_of_eq (Scheme.Hom.preimage_inf p1K)) (g_K.1 p.1 p.2))
      u_K
  obtain ⟨R₂, _, _, _, _, hR₂_inj, hR₂_ft, hlift_u⟩ :=
    exists_lift_units_finite (K := K) (R := R₁) I₁ I_K hIK₁ W_u hW_u_aff unit_K
  have hIK₂ : baseChangeHomIdeal (baseChangeHomIdeal I₁ R₂) K = I_K :=
    (baseChangeHomIdeal_baseChangeHomIdeal I₁).trans hIK₁
  let p12 := projBaseChangeMap I₁ R₂
  let p2K := projBaseChangeMapOfEq (baseChangeHomIdeal I₁ R₂) I_K hIK₂
  have hcomp₁₂K := projBaseChangeMapOfEq_comp_projBaseChangeMap (S := R₂) I₁ I_K hIK₁ hIK₂
  choose g₂raw hg₂raw using fun p : κ × κ ↦ hlift_u (Sum.inl p)
  choose u₂raw hu₂raw using fun k : κ ↦ hlift_u (Sum.inr k)
  obtain ⟨g_K2, hg_K2_eq, hg₂_K, hdata₁, hdata₂⟩ :=
    prepare_cocycle_eq_sections hcomp₁₂K parent hV₁_le τ₁ M g_K u_K hcob_K
      g₂raw hg₂raw u₂raw hu₂raw
  let V₂ : κ → (Proj (baseChangeHomIdeal I₁ R₂).quotientGrading).Opens := fun k ↦ p12 ⁻¹ᵁ V₁ k
  let U₂ : ULift.{u} (Fin (m + 1)) → (Proj (baseChangeHomIdeal I₁ R₂).quotientGrading).Opens :=
    fun j ↦ p12 ⁻¹ᵁ U₁ j
  let g₂ (k₁ k₂ : κ) : Γ(Proj (baseChangeHomIdeal I₁ R₂).quotientGrading, V₂ k₁ ⊓ V₂ k₂)ˣ :=
    Scheme.resUnits (preimage_inf_le p12 (V₁ k₁) (V₁ k₂)) (g₂raw (k₁, k₂))
  have hV₂_aff (k : κ) : IsAffineOpen (V₂ k) := by
    have : IsAffineHom p12 :=
      MorphismProperty.of_isPullback (isPullback_projBaseChangeMap (S := R₂) I₁).flip inferInstance
    exact (hV₁_aff k).preimage _
  have hdiag₂ := isAffineHom_diagonal_proj (baseChangeHomIdeal I₁ R₂)
  let φ₂ : FormalCoproduct.mk κ V₂ ⟶ FormalCoproduct.mk (ULift.{u} (Fin (m + 1))) U₂ :=
    ⟨parent, fun k ↦ homOfLE (Scheme.Hom.preimage_mono p12 (hV₁_le k))⟩
  let τ₂ : UnitOneCocycle U₂ := mapUnitOneCocycle p12 τ₁
  let W_eq : (κ × κ × κ) ⊕ (κ × κ) → (Proj (baseChangeHomIdeal I₁ R₂).quotientGrading).Opens :=
    Sum.elim (fun t ↦ (V₂ t.1 ⊓ V₂ t.2.1) ⊓ V₂ t.2.2) (fun p ↦ V₂ p.1 ⊓ V₂ p.2)
  have hW_eq_aff : ∀ z, IsAffineOpen (W_eq z) := Sum.rec
    (fun t ↦ IsAffineOpen.inf (IsAffineOpen.inf (hV₂_aff t.1) (hV₂_aff t.2.1))
      (hV₂_aff t.2.2))
    (fun p ↦ IsAffineOpen.inf (hV₂_aff p.1) (hV₂_aff p.2))
  let a_eq : ∀ z, Γ(Proj (baseChangeHomIdeal I₁ R₂).quotientGrading, W_eq z) :=
    Sum.rec
      (fun t ↦ (Scheme.resUnits (inf_le_inf_right (V₂ t.2.2) inf_le_left) (g₂ t.1 t.2.2)).val)
      (fun p ↦ (Scheme.resUnits inf_le_left (u₂raw p.1) *
        (UnitOneCocycle.pullbackHom φ₂ τ₂).1 p.1 p.2).val)
  let b_eq : ∀ z, Γ(Proj (baseChangeHomIdeal I₁ R₂).quotientGrading, W_eq z) :=
    Sum.rec
      (fun t ↦ (Scheme.resUnits inf_le_left (g₂ t.1 t.2.1) *
        Scheme.resUnits (inf_le_inf_right (V₂ t.2.2) inf_le_right) (g₂ t.2.1 t.2.2)).val)
      (fun p ↦ ((g₂ p.1 p.2) ^ M * Scheme.resUnits inf_le_right (u₂raw p.2)).val)
  have hab_eq : ∀ z, (p2K.app (W_eq z)).hom (a_eq z) = (p2K.app (W_eq z)).hom (b_eq z) :=
    Sum.rec (fun t ↦ hdata₁ t.1 t.2.1 t.2.2) (fun p ↦ hdata₂ p.1 p.2)
  obtain ⟨R₃, _, _, _, _, hR₃_inj, hR₃_ft, heq₃⟩ :=
    exists_eq_sections_finite (K := K) (R := R₂) hR₂_inj (baseChangeHomIdeal I₁ R₂) I_K hIK₂
      W_eq hW_eq_aff a_eq b_eq hab_eq
  let instR13 : Algebra R₁ R₃ := ((algebraMap R₂ R₃).comp (algebraMap R₁ R₂)).toAlgebra
  have hT123 : IsScalarTower R₁ R₂ R₃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT13K : IsScalarTower R₁ R₃ K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R₁ K r = algebraMap R₃ K (algebraMap R₂ R₃ (algebraMap R₁ R₂ r))
    rw [← IsScalarTower.algebraMap_apply R₂ R₃ K, ← IsScalarTower.algebraMap_apply R₁ R₂ K]
  have hI23 : baseChangeHomIdeal (baseChangeHomIdeal I₁ R₂) R₃ = baseChangeHomIdeal I₁ R₃ :=
    baseChangeHomIdeal_baseChangeHomIdeal I₁
  have hIK₃ : baseChangeHomIdeal (baseChangeHomIdeal I₁ R₃) K = I_K :=
    (baseChangeHomIdeal_baseChangeHomIdeal I₁).trans hIK₁
  let p23 := projBaseChangeMapOfEq (baseChangeHomIdeal I₁ R₂) (baseChangeHomIdeal I₁ R₃) hI23
  have hcomp₂₃K := projBaseChangeMapOfEq_comp (baseChangeHomIdeal I₁ R₂) (baseChangeHomIdeal I₁ R₃)
    I_K hI23 hIK₃ hIK₂
  have heq₃_p23 (z : (κ × κ × κ) ⊕ (κ × κ)) :
      (p23.app (W_eq z)).hom (a_eq z) = (p23.app (W_eq z)).hom (b_eq z) := by
    have h := heq₃ z
    dsimp only [p23]
    have hsubst : ∀ {J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R₃)}
        (hJ : baseChangeHomIdeal (baseChangeHomIdeal I₁ R₂) R₃ = J),
        ((projBaseChangeMap (baseChangeHomIdeal I₁ R₂) R₃).app (W_eq z)).hom (a_eq z) =
        ((projBaseChangeMap (baseChangeHomIdeal I₁ R₂) R₃).app (W_eq z)).hom (b_eq z) →
        ((projBaseChangeMapOfEq (baseChangeHomIdeal I₁ R₂) J hJ).app (W_eq z)).hom (a_eq z) =
        ((projBaseChangeMapOfEq (baseChangeHomIdeal I₁ R₂) J hJ).app (W_eq z)).hom (b_eq z) := by
      intro J hJ hxy; subst hJ
      exact app_hom_eq_of_hom_eq (projBaseChangeMapOfEq_refl _).symm hxy
    exact hsubst hI23 h
  have hV₂_cov : IsOpenCover V₂ := isOpenCover_preimage p12 hV₁_cov
  have hU₂_cov : IsOpenCover U₂ := isOpenCover_preimage p12 hU₁_cov
  have hτ₂_O1 : Nonempty ((gluedInvertibleSheaf U₂ hU₂_cov τ₂).obj ≅
      (twistingSheafOneInvertible (baseChangeHomIdeal I₁ R₂)).obj) := by
    obtain ⟨eτ⟩ := hτ₁_O1
    exact ⟨(pullbackGluedInvertibleSheafIso p12 hU₁_cov τ₁).symm ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      (Scheme.Modules.pullback p12).mapIso eτ ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj _ _)).symm ≪≫
      projBaseChangeMapPullbackTwistingSheafOne I₁⟩
  have hτ₃_O1 : Nonempty ((gluedInvertibleSheaf (fun i ↦ p23 ⁻¹ᵁ U₂ i)
      (isOpenCover_preimage p23 hU₂_cov) (mapUnitOneCocycle p23 τ₂)).obj ≅
      (twistingSheafOneInvertible (baseChangeHomIdeal I₁ R₃)).obj) := by
    obtain ⟨eτ⟩ := hτ₂_O1
    exact ⟨(pullbackGluedInvertibleSheafIso p23 hU₂_cov τ₂).symm ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      (Scheme.Modules.pullback p23).mapIso eτ ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj _ _)).symm ≪≫
      projBaseChangeMapOfEqPullbackTwistingSheafOne
        (baseChangeHomIdeal I₁ R₂) (baseChangeHomIdeal I₁ R₃) hI23⟩
  obtain ⟨A₃, hA₃_pull, hA₃_pow⟩ := assemble_spread_invertible_sheaf hcomp₂₃K hU₂_cov hV₂_cov
    parent (fun k ↦ Scheme.Hom.preimage_mono p12 (hV₁_le k)) τ₂
    (twistingSheafOneInvertible (baseChangeHomIdeal I₁ R₃)) M hτ₃_O1 g₂ u₂raw hV_K_cov
    (fun k ↦ (preimage_eq_of_comp_eq hcomp₁₂K (V₁ k)).symm) g_K A_K hg_K_iso g_K2 hg_K2_eq hg₂_K
    (fun k₁ k₂ k₃ ↦ heq₃_p23 (Sum.inl (k₁, k₂, k₃)))
    (fun k₁ k₂ ↦ heq₃_p23 (Sum.inr (k₁, k₂)))
  exact ⟨R₃, inferInstance, instR13, inferInstance, hT13K, hR₃_inj, hR₃_ft, A₃, hA₃_pull, hA₃_pow⟩

/-- Spread out an invertible sheaf `A_K` on `Proj I_K.quotientGrading` satisfying
`A_K^{⊗ M} ≅ 𝒪(1)` (`M > 0`) to an invertible sheaf `A_{R'}` on
`Proj (baseChangeHomIdeal I_R R').quotientGrading` satisfying `A_{R'}^{⊗ M} ≅ 𝒪(1)` and
pulling back to `A_K`. -/
theorem exists_spread_ample_model {R : Type u} [CommRing R] [Algebra R K]
    [Algebra.FiniteType ℤ R]
    (I_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (I_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (hIK : baseChangeHomIdeal I_R K = I_K)
    (A_K : InvertibleSheaf (Proj I_K.quotientGrading)) (M : ℕ)
    (hpow_K : Nonempty ((A_K.npow M).obj ≅ (twistingSheafOneInvertible I_K).obj)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∃ A' : InvertibleSheaf (Proj (baseChangeHomIdeal I_R R').quotientGrading),
          Nonempty (((InvertibleSheaf.pullback
            (projBaseChangeMapOfEq (baseChangeHomIdeal I_R R') I_K
              ((baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK))).obj A').obj ≅ A_K.obj) ∧
          Nonempty ((A'.npow M).obj ≅
            (twistingSheafOneInvertible (baseChangeHomIdeal I_R R')).obj) := by
  let U_R : ULift.{u} (Fin (m + 1)) → (Proj I_R.quotientGrading).Opens := fun j ↦
    Proj.basicOpen I_R.quotientGrading (Ideal.Quotient.mk I_R.toIdeal (MvPolynomial.X j.down))
  have hU_R_cov : IsOpenCover U_R := IsOpenCover.mk <| by
    rw [← Equiv.ulift.symm.iSup_comp]
    exact I_R.iSup_basicOpen_eq_top
  obtain ⟨τ_R, hτ_R⟩ := exists_cocycle_twistingSheafOne I_R
  obtain ⟨R₁, _, _, _, _, _, hR₁_ft, κ, _, parent, V₁, hV₁_cov, hV₁_aff, hV₁_le, hV₁_triv⟩ :=
    exists_refining_cover_spread (K := K) (R := R) I_R I_K hIK A_K
  have hIK₁ : baseChangeHomIdeal (baseChangeHomIdeal I_R R₁) K = I_K :=
    (baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK
  let pR1 := projBaseChangeMap I_R R₁
  let U₁ : ULift.{u} (Fin (m + 1)) → (Proj (baseChangeHomIdeal I_R R₁).quotientGrading).Opens :=
    fun j ↦ pR1 ⁻¹ᵁ U_R j
  have hU₁_cov : IsOpenCover U₁ := isOpenCover_preimage pR1 hU_R_cov
  let τ₁ : UnitOneCocycle U₁ := mapUnitOneCocycle pR1 τ_R
  have hτ₁_O1 : Nonempty ((gluedInvertibleSheaf U₁ hU₁_cov τ₁).obj ≅
      (twistingSheafOneInvertible (baseChangeHomIdeal I_R R₁)).obj) := by
    obtain ⟨eτ⟩ := hτ_R
    exact ⟨(pullbackGluedInvertibleSheafIso pR1 hU_R_cov τ_R).symm ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      (Scheme.Modules.pullback pR1).mapIso eτ ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj _ _)).symm ≪≫
      projBaseChangeMapPullbackTwistingSheafOne I_R⟩
  obtain ⟨R', _, _, _, _, hR'_inj, hR'_ft, A', hA'_pull, hA'_pow⟩ :=
    exists_spread_ample_model_from_cover (K := K) (R₁ := R₁) (baseChangeHomIdeal I_R R₁) I_K
      hIK₁ A_K M hpow_K parent U₁ hU₁_cov τ₁ hτ₁_O1 V₁ hV₁_cov hV₁_aff hV₁_le hV₁_triv
  let instRR' : Algebra R R' := ((algebraMap R₁ R').comp (algebraMap R R₁)).toAlgebra
  have hT01' : IsScalarTower R R₁ R' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT'K : IsScalarTower R R' K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R K r = algebraMap R' K (algebraMap R₁ R' (algebraMap R R₁ r))
    rw [← IsScalarTower.algebraMap_apply R₁ R' K, ← IsScalarTower.algebraMap_apply R R₁ K]
  have hIeq : baseChangeHomIdeal (baseChangeHomIdeal I_R R₁) R' = baseChangeHomIdeal I_R R' :=
    baseChangeHomIdeal_baseChangeHomIdeal I_R
  have htrans : ∀ {J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R')}
      (hJ : baseChangeHomIdeal (baseChangeHomIdeal I_R R₁) R' = J)
      (hJK : baseChangeHomIdeal J K = I_K),
      ∃ B : InvertibleSheaf (Proj J.quotientGrading),
        Nonempty (((InvertibleSheaf.pullback (projBaseChangeMapOfEq J I_K hJK)).obj B).obj ≅
          A_K.obj) ∧
        Nonempty ((B.npow M).obj ≅ (twistingSheafOneInvertible J).obj) := by
    intro J hJ hJK
    subst hJ
    exact ⟨A', hA'_pull, hA'_pow⟩
  obtain ⟨B, hB_pull, hB_pow⟩ := htrans hIeq ((baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK)
  exact ⟨R', inferInstance, instRR', inferInstance, hT'K, hR'_inj, hR'_ft, B, hB_pull, hB_pow⟩

end AmpleModelSpreading

/-! ### 2. Master Projective Smooth Polarized Model Spreading -/

section FullProjectiveModelSpreading

variable {K : Type u} [Field K]

/-- **Master Spreading Out of a Smooth Projective Polarized Model**: given a homogeneous ideal
`I_K` over a field `K` with `Proj I_K.quotientGrading / Spec K` smooth of relative dimension `d`
and an invertible sheaf `A_K` with `A_K^{⊗ M} ≅ 𝒪(1)`, there exists a finite-type `ℤ`-algebra `R`
injecting into `K`, a homogeneous ideal `I_R` over `R` with `baseChangeHomIdeal I_R K = I_K`,
such that `Proj I_R.quotientGrading / Spec R` is smooth of relative dimension `d` and carries an
invertible sheaf `A_R` satisfying `A_R^{⊗ M} ≅ 𝒪(1)` whose pullback to `Proj I_K.quotientGrading`
is isomorphic to `A_K`. -/
theorem exists_spread_projective_model {m d : ℕ}
    (I_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    [SmoothOfRelativeDimension d (Proj I_K.quotientGrading ↘ Spec (.of K))]
    (A_K : InvertibleSheaf (Proj I_K.quotientGrading)) (M : ℕ)
    (hpow_K : Nonempty ((A_K.npow M).obj ≅ (twistingSheafOneInvertible I_K).obj)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra R K)
      (I_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)),
      Function.Injective (algebraMap R K) ∧ Algebra.FiniteType ℤ R ∧
        ∃ hIK : baseChangeHomIdeal I_R K = I_K,
          SmoothOfRelativeDimension d (Proj I_R.quotientGrading ↘ Spec (.of R)) ∧
          ∃ A_R : InvertibleSheaf (Proj I_R.quotientGrading),
            Nonempty (((InvertibleSheaf.pullback
              (projBaseChangeMapOfEq I_R I_K hIK)).obj A_R).obj ≅ A_K.obj) ∧
            Nonempty ((A_R.npow M).obj ≅ (twistingSheafOneInvertible I_R).obj) := by
  obtain ⟨R₀, _, _, I₀, hR₀_inj, hR₀_ft, hIK₀⟩ :=
    exists_finiteType_homogeneousIdeal (K := K) I_K
  obtain ⟨R₁, _, _, _, _, _, hR₁_ft, hsm₁⟩ :=
    exists_spread_smoothOfRelativeDimension (K := K) (R := R₀) (d := d) hR₀_inj I₀ I_K hIK₀
  let I₁ := baseChangeHomIdeal I₀ R₁
  have hIK₁ : baseChangeHomIdeal I₁ K = I_K :=
    (baseChangeHomIdeal_baseChangeHomIdeal I₀).trans hIK₀
  obtain ⟨R₂, _, _, _, _, hR₂_inj, hR₂_ft, A₂, hA₂_pull, hA₂_pow⟩ :=
    exists_spread_ample_model (K := K) (R := R₁) I₁ I_K hIK₁ A_K M hpow_K
  let I₂ := baseChangeHomIdeal I₁ R₂
  have hIK₂ : baseChangeHomIdeal I₂ K = I_K :=
    (baseChangeHomIdeal_baseChangeHomIdeal I₁).trans hIK₁
  have hsm₂ : SmoothOfRelativeDimension d (Proj I₂.quotientGrading ↘ Spec (.of R₂)) :=
    MorphismProperty.of_isPullback (isPullback_projBaseChangeMap (S := R₂) I₁) hsm₁
  exact ⟨R₂, inferInstance, inferInstance, I₂, hR₂_inj, hR₂_ft, hIK₂, hsm₂, A₂, hA₂_pull, hA₂_pow⟩

end FullProjectiveModelSpreading

end AlgebraicGeometry.NoriConnectivityLefschetz
