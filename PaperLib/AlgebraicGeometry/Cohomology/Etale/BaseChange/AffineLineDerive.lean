/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange.AffineLineExt
public import TauCeti.CategoryTheory.Abelian.AcyclicResolution
public import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Derived Small Étale Pushforwards and Relative Module `Ext` Comparison

This module establishes the derived-functor and relative cohomology infrastructure on
`Scheme.smallEtaleTopology` used for relative purity and base change along projective-line
sections:

1. Injective acyclicity of `forgetModSheaf : Sh(X_ét, Mod_Λ) ⥤ Sh(X_ét, Ab)` via conservative
   stalkwise skyscraper embeddings (`subsingleton_H'_succ_forget_of_injective`).
2. Commutation of higher direct images with the forgetful functor
   `R^q f_{*,Ab}(U(F)) ≅ U(R^q f_{*,Mod} F)` (`higherDirectImageForgetIso`).
3. Degenerate Leray adjunction `Ext^q_Y(M, f_{*,Mod} F) ≃+ Ext^q_X(f^* M, F)` for
   `f_{*,Mod}`-acyclic module sheaves (`bijective_smallEtaleExtPullbackHom_of_acyclic`).
4. Relative `Ext` comparison `Ext^q_{Mod_Λ}(i_* Λ_Z, F) ≃+ H^q(Y, U; U(F))` compatible with
   forgetting support (`relativeModExtAddEquiv`,
   `cohomologyPresheafObjIsoH_toH'_relativeModExtAddEquiv`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM 270, 305, Springer,
  1972–1973, Exposé V & Exposé XVI.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. III & Ch. VI §5.1.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
open Category (assoc id_comp comp_id)
open scoped TensorProduct PaperLib Polynomial

universe u

namespace PaperLib

/-! ### Section 1: Abstract Homological Algebra Helpers -/

section AbstractCategoryHelpers

private theorem bijective_of_comm_exact_surj {A₁ B₁ C₁ A₂ B₂ C₂ : Type*} [AddCommGroup A₁]
    [AddCommGroup B₁] [AddCommGroup C₁] [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
    (f₁ : A₁ →+ B₁) (g₁ : B₁ →+ C₁) (f₂ : A₂ →+ B₂) (g₂ : B₂ →+ C₂)
    (eA : A₁ →+ A₂) (eB : B₁ →+ B₂) (eC : C₁ →+ C₂)
    (h1 : f₂.comp eA = eB.comp f₁) (h2 : g₂.comp eB = eC.comp g₁)
    (heA : Function.Bijective eA) (heB : Function.Bijective eB)
    (hex₁ : Function.Exact f₁ g₁) (hex₂ : Function.Exact f₂ g₂)
    (hs₁ : Function.Surjective g₁) (hs₂ : Function.Surjective g₂) :
    Function.Bijective eC := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_, fun c' ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := hs₁ c
    obtain ⟨a', ha'⟩ := (hex₂ (eB b)).mp ((DFunLike.congr_fun h2 b).trans hc)
    obtain ⟨a, rfl⟩ := heA.2 a'
    rw [heB.1 ((DFunLike.congr_fun h1 a).symm.trans ha').symm]; exact (hex₁ (f₁ a)).mpr ⟨a, rfl⟩
  · obtain ⟨b', rfl⟩ := hs₂ c'; obtain ⟨b, rfl⟩ := heB.2 b'
    exact ⟨g₁ b, (DFunLike.congr_fun h2 b).symm⟩

private theorem ext_subsingleton_of_shortExact_injective {C : Type*} [Category* C] [Abelian C]
    [hC : HasExt.{u} C] {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂] [Injective S.X₃]
    (Z : C) (hsurj0 : ∀ φ : Z ⟶ S.X₃, ∃ ψ : Z ⟶ S.X₂, ψ ≫ S.g = φ) (q : ℕ) :
    Subsingleton (Ext.{u} Z S.X₁ (q + 1)) := by
  have _ : Subsingleton (Ext.{u} Z S.X₂ (q + 1)) := Ext.subsingleton_of_injective _ _ _
  cases q with
  | zero =>
    have hsurjExt : Function.Surjective (fun α : Ext.{u} Z S.X₂ 0 ↦
        α.comp (Ext.mk₀ S.g) (add_zero 0)) := fun b ↦ by
      obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective Z S.X₃).2 b
      obtain ⟨ψ, hψ⟩ := hsurj0 φ
      exact ⟨Ext.mk₀ ψ, by dsimp only; rw [Ext.mk₀_comp_mk₀, hψ]⟩
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₁ Z hS x (Subsingleton.elim _ _) rfl
    obtain ⟨d, rfl⟩ := hsurjExt c; rw [← hc]
    exact ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₃' Z hS 0 1 rfl) _).mpr ⟨d, rfl⟩
  | succ k =>
    have _ : Subsingleton (Ext.{u} Z S.X₃ (k + 1)) := Ext.subsingleton_of_injective _ _ _
    exact subsingleton_of_forall_eq 0 fun x ↦ by
      obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₁ Z hS x (Subsingleton.elim _ _) rfl
      rw [← hc, Subsingleton.elim c 0, Ext.zero_comp]

private theorem ext_subsingleton_of_iso {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {Z G₁ G₂ : C} (e : G₁ ≅ G₂) (q : ℕ) (_ : Subsingleton (Ext.{u} Z G₁ q)) :
    Subsingleton (Ext.{u} Z G₂ q) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    have h0 : x.comp (Ext.mk₀ e.inv) (add_zero q) = 0 := Subsingleton.elim _ _
    have h1 := congrArg (fun β ↦ β.comp (Ext.mk₀ e.hom) (add_zero q)) h0
    rw [Ext.comp_assoc _ _ _ (add_zero q) (add_zero 0) (add_zero q), Ext.mk₀_comp_mk₀,
      Iso.inv_hom_id, Ext.comp_mk₀_id, Ext.zero_comp] at h1
    exact h1

private theorem ext_subsingleton_X3_of_shortExact {C : Type*} [Category* C] [Abelian C]
    [HasExt.{u} C] {S : ShortComplex C} (hS : S.ShortExact) (Z : C) (k : ℕ)
    (_ : Subsingleton (Ext.{u} Z S.X₁ (k + 2))) (_ : Subsingleton (Ext.{u} Z S.X₂ (k + 1))) :
    Subsingleton (Ext.{u} Z S.X₃ (k + 1)) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₃ Z hS x rfl (Subsingleton.elim _ _)
    rw [← hc, Subsingleton.elim c 0, Ext.zero_comp]

private def familyExtAcyclic {D : Type*} [Category* D] [Abelian D] [HasExt.{u} D]
    {ι : Type*} (Z : ι → D) : ObjectProperty D :=
  fun G ↦ ∀ (w : ι) (k : ℕ), Subsingleton (Ext.{u} (Z w) G (k + 1))

private instance familyExtAcyclic_isClosedUnderIsomorphisms {D : Type*} [Category* D] [Abelian D]
    [HasExt.{u} D] {ι : Type*} (Z : ι → D) :
    (familyExtAcyclic.{u} Z).IsClosedUnderIsomorphisms :=
  ⟨fun {_ _} e hG w k ↦ ext_subsingleton_of_iso e (k + 1) (hG w k)⟩

private theorem familyExtAcyclic_of_injective {D : Type*} [Category* D] [Abelian D] [HasExt.{u} D]
    {ι : Type*} (Z : ι → D) (G : D) [Injective G] : familyExtAcyclic.{u} Z G :=
  fun _ _ ↦ Ext.subsingleton_of_injective _ _ _

private theorem familyExtAcyclic_shortExact {D : Type*} [Category* D] [Abelian D] [HasExt.{u} D]
    {ι : Type*} (Z : ι → D) (S : ShortComplex D) (hS : S.ShortExact)
    (h1 : familyExtAcyclic.{u} Z S.X₁) (h2 : familyExtAcyclic.{u} Z S.X₂) :
    familyExtAcyclic.{u} Z S.X₃ :=
  fun w k ↦ ext_subsingleton_X3_of_shortExact hS (Z w) k (h1 w (k + 1)) (h2 w k)

private theorem surj_hom_of_shortExact_ext1 {C : Type*} [Category* C] [Abelian C]
    [hC : HasExt.{u} C] {S : ShortComplex C} (hS : S.ShortExact) (Z : C)
    (_ : Subsingleton (Ext.{u} Z S.X₁ 1)) (φ : Z ⟶ S.X₃) :
    ∃ ψ : Z ⟶ S.X₂, ψ ≫ S.g = φ := by
  obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₃ Z hS (Ext.mk₀ φ) rfl (Subsingleton.elim _ _)
  obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective Z S.X₂).2 c
  rw [Ext.mk₀_comp_mk₀] at hc
  exact ⟨ψ, (Ext.mk₀_bijective Z S.X₃).1 hc⟩

private def single0MapIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (U : C ⥤ D) [U.Additive] (F : C) :
    (CochainComplex.single₀ D).obj (U.obj F) ≅
      (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((CochainComplex.single₀ C).obj F) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ match n with
      | 0 => Iso.refl _
      | _ + 1 => (Limits.isZero_zero _).iso (U.map_isZero (Limits.isZero_zero _)))
    (fun i j hij ↦ match i, j with
      | _, _ + 1 => (U.map_isZero (Limits.isZero_zero _)).eq_of_tgt _ _
      | _ + 1, 0 => (Limits.isZero_zero _).eq_of_src _ _
      | 0, 0 => absurd hij (by simp))

private def injResAug {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (U : C ⥤ D) [U.Additive] (F : C) :
    (CochainComplex.single₀ D).obj (U.obj F) ⟶
      (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution F).cocomplex :=
  (single0MapIso U F).hom ≫
    (U.mapHomologicalComplex (ComplexShape.up ℕ)).map (injectiveResolution F).ι

private instance quasiIso_injResAug {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [EnoughInjectives C] (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] (F : C) : QuasiIso (injResAug U F) := by
  have : QuasiIso ((U.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (injectiveResolution F).ι) := inferInstance
  exact quasiIso_comp _ _

private def pushforwardComplexIso {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] [Abelian C₁] [Abelian C₂] [Abelian D₁] [Abelian D₂]
    (U₁ : C₁ ⥤ D₁) [U₁.Additive] (U₂ : C₂ ⥤ D₂) [U₂.Additive]
    (pfC : C₁ ⥤ C₂) [pfC.Additive] (pfD : D₁ ⥤ D₂) [pfD.Additive]
    (e : pfC ⋙ U₂ ≅ U₁ ⋙ pfD) (K : CochainComplex C₁ ℕ) :
    (pfD.mapHomologicalComplex _).obj ((U₁.mapHomologicalComplex _).obj K) ≅
      (U₂.mapHomologicalComplex _).obj ((pfC.mapHomologicalComplex _).obj K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ e.symm.app (K.X n))
    (fun i j _ ↦ (e.symm.hom.naturality (K.d i j)).symm)

private def rightDerivedForgetIso {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] [Abelian C₁] [Abelian C₂] [Abelian D₁] [Abelian D₂]
    [EnoughInjectives C₁] [EnoughInjectives D₁]
    (U₁ : C₁ ⥤ D₁) [U₁.Additive] [PreservesFiniteLimits U₁] [PreservesFiniteColimits U₁]
    (U₂ : C₂ ⥤ D₂) [U₂.Additive] [PreservesFiniteLimits U₂] [PreservesFiniteColimits U₂]
    (pfC : C₁ ⥤ C₂) [pfC.Additive] (pfD : D₁ ⥤ D₂) [pfD.Additive]
    (e : pfC ⋙ U₂ ≅ U₁ ⋙ pfD)
    (P : ObjectProperty D₁) [P.IsClosedUnderIsomorphisms]
    (hinj : ∀ (G : D₁) [Injective G], P G)
    (hP : ∀ S : ShortComplex D₁, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hF : ∀ S : ShortComplex D₁, S.ShortExact → P S.X₁ → P S.X₂ → (S.map pfD).ShortExact)
    (hUI : ∀ (I : C₁) [Injective I], P (U₁.obj I)) (F : C₁) (q : ℕ) :
    (pfD.rightDerived q).obj (U₁.obj F) ≅ U₂.obj ((pfC.rightDerived q).obj F) :=
  let R := injectiveResolution F
  let hK : ∀ n, P (((U₁.mapHomologicalComplex _).obj R.cocomplex).X n) :=
    fun n ↦ hUI (R.cocomplex.X n)
  pfD.rightDerivedObjIsoOfResolution P (fun G hG ↦ @hinj G hG) hP hF (injResAug U₁ F) hK q ≪≫
    (HomologicalComplex.homologyFunctor D₂ (ComplexShape.up ℕ) q).mapIso
      (pushforwardComplexIso U₁ U₂ pfC pfD e R.cocomplex) ≪≫
    (U₂.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).app _ ≪≫
    U₂.mapIso (R.isoRightDerivedObj pfC q).symm

private theorem rightDerivedForgetIso_naturality {C₁ C₂ D₁ D₂ : Type*} [Category* C₁]
    [Category* C₂] [Category* D₁] [Category* D₂] [Abelian C₁] [Abelian C₂] [Abelian D₁] [Abelian D₂]
    [EnoughInjectives C₁] [EnoughInjectives D₁]
    (U₁ : C₁ ⥤ D₁) [U₁.Additive] [PreservesFiniteLimits U₁] [PreservesFiniteColimits U₁]
    (U₂ : C₂ ⥤ D₂) [U₂.Additive] [PreservesFiniteLimits U₂] [PreservesFiniteColimits U₂]
    (pfC : C₁ ⥤ C₂) [pfC.Additive] (pfD : D₁ ⥤ D₂) [pfD.Additive]
    (e : pfC ⋙ U₂ ≅ U₁ ⋙ pfD)
    (P : ObjectProperty D₁) [P.IsClosedUnderIsomorphisms]
    (hinj : ∀ (G : D₁) [Injective G], P G)
    (hP : ∀ S : ShortComplex D₁, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hF : ∀ S : ShortComplex D₁, S.ShortExact → P S.X₁ → P S.X₂ → (S.map pfD).ShortExact)
    (hUI : ∀ (I : C₁) [Injective I], P (U₁.obj I)) {F G : C₁} (φ : F ⟶ G) (q : ℕ) :
    (pfD.rightDerived q).map (U₁.map φ) ≫
        (rightDerivedForgetIso U₁ U₂ pfC pfD e P hinj hP hF hUI G q).hom =
      (rightDerivedForgetIso U₁ U₂ pfC pfD e P hinj hP hF hUI F q).hom ≫
        U₂.map ((pfC.rightDerived q).map φ) := by
  let R_F := injectiveResolution F; let R_G := injectiveResolution G
  let ψ : R_F.cocomplex ⟶ R_G.cocomplex := InjectiveResolution.desc φ R_G R_F
  have hK_F : ∀ n, P (((U₁.mapHomologicalComplex _).obj R_F.cocomplex).X n) :=
    fun n ↦ hUI (R_F.cocomplex.X n)
  have hK_G : ∀ n, P (((U₁.mapHomologicalComplex _).obj R_G.cocomplex).X n) :=
    fun n ↦ hUI (R_G.cocomplex.X n)
  have haug : injResAug U₁ F ≫ (U₁.mapHomologicalComplex _).map ψ =
      (CochainComplex.single₀ D₁).map (U₁.map φ) ≫ injResAug U₁ G := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    cases n with
    | zero =>
      have hcomm0 : R_F.ι.f 0 ≫ ψ.f 0 = ((CochainComplex.single₀ C₁).map φ).f 0 ≫ R_G.ι.f 0 :=
        congrArg (fun τ ↦ τ.f 0) (InjectiveResolution.desc_commutes φ R_G R_F)
      have hU0 : ((CochainComplex.single₀ D₁).map (U₁.map φ)).f 0 =
          (single0MapIso U₁ F).hom.f 0 ≫
            U₁.map (((CochainComplex.single₀ C₁).map φ).f 0) ≫ (single0MapIso U₁ G).inv.f 0 := by
        simp [single0MapIso, CochainComplex.single₀]
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
      dsimp only [injResAug, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
      rw [assoc, ← U₁.map_comp, hcomm0, U₁.map_comp, hU0, assoc, assoc,
        ← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id, HomologicalComplex.id_f, id_comp]
    | succ _ => exact (Limits.isZero_zero _).eq_of_src _ _
  have h1 := pfD.rightDerivedObjIsoOfResolution_hom_naturality P (fun H hH ↦ @hinj H hH) hP hF
    (injResAug U₁ F) hK_F (injResAug U₁ G) hK_G (U₁.map φ)
    ((U₁.mapHomologicalComplex _).map ψ) haug q
  have h2_cpx : (pfD.mapHomologicalComplex _).map ((U₁.mapHomologicalComplex _).map ψ) ≫
      (pushforwardComplexIso U₁ U₂ pfC pfD e R_G.cocomplex).hom =
      (pushforwardComplexIso U₁ U₂ pfC pfD e R_F.cocomplex).hom ≫
        (U₂.mapHomologicalComplex _).map ((pfC.mapHomologicalComplex _).map ψ) :=
    HomologicalComplex.hom_ext _ _ fun k ↦ e.symm.hom.naturality (ψ.f k)
  have h2 := congrArg (HomologicalComplex.homologyFunctor D₂ (ComplexShape.up ℕ) q).map h2_cpx
  simp only [Functor.map_comp] at h2
  have h3 := (U₂.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).hom.naturality
    ((pfC.mapHomologicalComplex _).map ψ)
  have h4_raw := InjectiveResolution.isoRightDerivedObj_hom_naturality φ R_F R_G ψ
    (InjectiveResolution.desc_commutes_zero φ R_G R_F) pfC q
  have h4 : U₂.map ((HomologicalComplex.homologyFunctor C₂ (ComplexShape.up ℕ) q).map
        ((pfC.mapHomologicalComplex _).map ψ)) ≫
      U₂.map (R_G.isoRightDerivedObj pfC q).inv =
      U₂.map (R_F.isoRightDerivedObj pfC q).inv ≫ U₂.map ((pfC.rightDerived q).map φ) := by
    rw [← U₂.map_comp, ← U₂.map_comp]; apply congrArg U₂.map
    rw [Iso.comp_inv_eq, assoc, h4_raw, Iso.inv_hom_id_assoc]; rfl
  let a1F := (pfD.rightDerivedObjIsoOfResolution P (fun H hH ↦ @hinj H hH) hP hF
    (injResAug U₁ F) hK_F q).hom
  let a1G := (pfD.rightDerivedObjIsoOfResolution P (fun H hH ↦ @hinj H hH) hP hF
    (injResAug U₁ G) hK_G q).hom
  let a2F := (HomologicalComplex.homologyFunctor D₂ (ComplexShape.up ℕ) q).map
    (pushforwardComplexIso U₁ U₂ pfC pfD e R_F.cocomplex).hom
  let a2G := (HomologicalComplex.homologyFunctor D₂ (ComplexShape.up ℕ) q).map
    (pushforwardComplexIso U₁ U₂ pfC pfD e R_G.cocomplex).hom
  let a3F := ((U₂.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).app
    ((pfC.mapHomologicalComplex _).obj R_F.cocomplex)).hom
  let a3G := ((U₂.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) q).app
    ((pfC.mapHomologicalComplex _).obj R_G.cocomplex)).hom
  let a4F := U₂.map (R_F.isoRightDerivedObj pfC q).inv
  let a4G := U₂.map (R_G.isoRightDerivedObj pfC q).inv
  change (pfD.rightDerived q).map (U₁.map φ) ≫ (a1G ≫ a2G ≫ a3G ≫ a4G) =
    (a1F ≫ a2F ≫ a3F ≫ a4F) ≫ U₂.map ((pfC.rightDerived q).map φ)
  have h1' : (pfD.rightDerived q).map (U₁.map φ) ≫ a1G =
      a1F ≫ (HomologicalComplex.homologyFunctor D₂ (ComplexShape.up ℕ) q).map
        ((pfD.mapHomologicalComplex _).map ((U₁.mapHomologicalComplex _).map ψ)) := h1
  have h2' : (HomologicalComplex.homologyFunctor D₂ (ComplexShape.up ℕ) q).map
        ((pfD.mapHomologicalComplex _).map ((U₁.mapHomologicalComplex _).map ψ)) ≫ a2G =
      a2F ≫ (HomologicalComplex.homologyFunctor D₂ (ComplexShape.up ℕ) q).map
        ((U₂.mapHomologicalComplex _).map ((pfC.mapHomologicalComplex _).map ψ)) := h2
  have h3' : (HomologicalComplex.homologyFunctor D₂ (ComplexShape.up ℕ) q).map
        ((U₂.mapHomologicalComplex _).map ((pfC.mapHomologicalComplex _).map ψ)) ≫ a3G =
      a3F ≫ U₂.map ((HomologicalComplex.homologyFunctor C₂ (ComplexShape.up ℕ) q).map
        ((pfC.mapHomologicalComplex _).map ψ)) := h3
  have h4' : U₂.map ((HomologicalComplex.homologyFunctor C₂ (ComplexShape.up ℕ) q).map
        ((pfC.mapHomologicalComplex _).map ψ)) ≫ a4G =
      a4F ≫ U₂.map ((pfC.rightDerived q).map φ) := h4
  rw [← assoc, h1', assoc, ← assoc _ a2G, h2', assoc, ← assoc _ a3G, h3', assoc, h4',
    assoc, assoc, assoc]

private def rightDerivedForgetIsoFamily {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] [Abelian C₁] [Abelian C₂] [Abelian D₁] [Abelian D₂]
    [EnoughInjectives C₁] [EnoughInjectives D₁] [hD₁ : HasExt.{u} D₁]
    (U₁ : C₁ ⥤ D₁) [U₁.Additive] [PreservesFiniteLimits U₁] [PreservesFiniteColimits U₁]
    (U₂ : C₂ ⥤ D₂) [U₂.Additive] [PreservesFiniteLimits U₂] [PreservesFiniteColimits U₂]
    (pfC : C₁ ⥤ C₂) [pfC.Additive] (pfD : D₁ ⥤ D₂) [pfD.Additive]
    (e : pfC ⋙ U₂ ≅ U₁ ⋙ pfD) {ι : Type*} (Z : ι → D₁)
    (hF : ∀ S : ShortComplex D₁, S.ShortExact →
      (∀ (w : ι) (k : ℕ), Subsingleton (Ext.{u} (Z w) S.X₁ (k + 1))) → (S.map pfD).ShortExact)
    (hUI : ∀ (I : C₁) [Injective I] (w : ι) (k : ℕ),
      Subsingleton (Ext.{u} (Z w) (U₁.obj I) (k + 1)))
    (F : C₁) (q : ℕ) (H : D₁ ⥤ D₂) (hH : H = pfD.rightDerived q) :
    H.obj (U₁.obj F) ≅ U₂.obj ((pfC.rightDerived q).obj F) :=
  eqToIso (congrArg (fun K ↦ K.obj (U₁.obj F)) hH) ≪≫
    rightDerivedForgetIso U₁ U₂ pfC pfD e (familyExtAcyclic.{u} Z)
      (fun G hG ↦ @familyExtAcyclic_of_injective _ _ _ _ _ _ G hG)
      (familyExtAcyclic_shortExact Z) (fun S hS h1 _ ↦ hF S hS h1) (fun I hI ↦ @hUI I hI) F q

private theorem rightDerivedForgetIsoFamily_naturality {C₁ C₂ D₁ D₂ : Type*} [Category* C₁]
    [Category* C₂] [Category* D₁] [Category* D₂] [Abelian C₁] [Abelian C₂] [Abelian D₁] [Abelian D₂]
    [EnoughInjectives C₁] [EnoughInjectives D₁] [hD₁ : HasExt.{u} D₁]
    (U₁ : C₁ ⥤ D₁) [U₁.Additive] [PreservesFiniteLimits U₁] [PreservesFiniteColimits U₁]
    (U₂ : C₂ ⥤ D₂) [U₂.Additive] [PreservesFiniteLimits U₂] [PreservesFiniteColimits U₂]
    (pfC : C₁ ⥤ C₂) [pfC.Additive] (pfD : D₁ ⥤ D₂) [pfD.Additive]
    (e : pfC ⋙ U₂ ≅ U₁ ⋙ pfD) {ι : Type*} (Z : ι → D₁)
    (hF : ∀ S : ShortComplex D₁, S.ShortExact →
      (∀ (w : ι) (k : ℕ), Subsingleton (Ext.{u} (Z w) S.X₁ (k + 1))) → (S.map pfD).ShortExact)
    (hUI : ∀ (I : C₁) [Injective I] (w : ι) (k : ℕ),
      Subsingleton (Ext.{u} (Z w) (U₁.obj I) (k + 1)))
    {F G : C₁} (φ : F ⟶ G) (q : ℕ) (H : D₁ ⥤ D₂) (hH : H = pfD.rightDerived q) :
    H.map (U₁.map φ) ≫
        (rightDerivedForgetIsoFamily U₁ U₂ pfC pfD e Z hF hUI G q H hH).hom =
      (rightDerivedForgetIsoFamily U₁ U₂ pfC pfD e Z hF hUI F q H hH).hom ≫
        U₂.map ((pfC.rightDerived q).map φ) := by
  subst hH
  simpa only [rightDerivedForgetIsoFamily, eqToIso_refl, Iso.refl_trans] using
    rightDerivedForgetIso_naturality U₁ U₂ pfC pfD e (familyExtAcyclic.{u} Z)
      (fun K hK ↦ @familyExtAcyclic_of_injective _ _ _ _ _ _ K hK)
      (familyExtAcyclic_shortExact Z) (fun S hS h1 _ ↦ hF S hS h1) (fun I hI ↦ @hUI I hI) φ q

private theorem bijective_extPullbackHom_of_acyclic {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [HasExt.{u} C] [HasExt.{u} D]
    {pb : D ⥤ C} {pf : C ⥤ D} (adj : pb ⊣ pf)
    [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    [pf.Additive] [PreservesFiniteLimits pf] (M : D) (q : ℕ) (G : C)
    (hG : ∀ k : ℕ, IsZero ((pf.rightDerived (k + 1)).obj G)) :
    Function.Bijective
      (((Ext.mk₀ (adj.counit.app G)).postcomp (pb.obj M) (add_zero q)).comp
        (pb.mapExtAddHom M (pf.obj G) q)) := by
  induction q generalizing G with
  | zero =>
    have hcomp : (fun α : Ext.{u} M (pf.obj G) 0 ↦
        ((Ext.mk₀ (adj.counit.app G)).postcomp (pb.obj M) (add_zero 0)).comp
          (pb.mapExtAddHom M (pf.obj G) 0) α) =
        Ext.addEquiv₀.symm ∘ (adj.homEquiv M G).symm ∘ Ext.addEquiv₀ := by
      funext α; obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective M (pf.obj G)).2 α
      change (Ext.mapExactFunctor pb (Ext.mk₀ φ)).comp (Ext.mk₀ (adj.counit.app G)) (add_zero 0) =
        Ext.mk₀ ((adj.homEquiv M G).symm (Ext.addEquiv₀ (Ext.mk₀ φ)))
      rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
        show Ext.addEquiv₀ (Ext.mk₀ φ) = φ from Ext.addEquiv₀.apply_symm_apply φ,
        Adjunction.homEquiv_counit]
    change Function.Bijective (fun α ↦ _); rw [hcomp]
    exact Ext.addEquiv₀.symm.bijective.comp
      ((adj.homEquiv M G).symm.bijective.comp Ext.addEquiv₀.bijective)
  | succ q ih =>
    let J := Injective.under G; let ι := Injective.ι G; let K := cokernel ι; let π := cokernel.π ι
    let S := ShortComplex.mk ι π (cokernel.condition ι)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel ι) inferInstance inferInstance
    have hSpf : (S.map pf).ShortExact :=
      (pf.shortExact_map_iff_isZero_rightDerived_one hS).mpr (hG 0)
    have _ : Injective (pf.obj J) := adj.map_injective J inferInstance
    have hJ : ∀ k, IsZero ((pf.rightDerived (k + 1)).obj J) :=
      fun k ↦ Functor.isZero_rightDerived_obj_injective_succ pf k J
    have hK : ∀ k, IsZero ((pf.rightDerived (k + 1)).obj K) :=
      fun k ↦ (pf.isZero_rightDerived_obj_X₃_iff hS k).mpr (hG (k + 1))
    have _ : Injective (S.map pf).X₂ := adj.map_injective J inferInstance
    have _ : Subsingleton (Ext.{u} M (S.map pf).X₂ (q + 1)) := Ext.subsingleton_of_injective _ _ _
    have _ : Subsingleton (Ext.{u} (pb.obj M) S.X₂ (q + 1)) := Ext.subsingleton_of_injective _ _ _
    refine bijective_of_comm_exact_surj
      ((Ext.mk₀ (pf.map π)).postcomp M (add_zero q)) (hSpf.extClass.postcomp M rfl)
      ((Ext.mk₀ π).postcomp (pb.obj M) (add_zero q)) (hS.extClass.postcomp (pb.obj M) rfl)
      (((Ext.mk₀ (adj.counit.app J)).postcomp (pb.obj M) (add_zero q)).comp
        (pb.mapExtAddHom M (pf.obj J) q))
      (((Ext.mk₀ (adj.counit.app K)).postcomp (pb.obj M) (add_zero q)).comp
        (pb.mapExtAddHom M (pf.obj K) q))
      (((Ext.mk₀ (adj.counit.app G)).postcomp (pb.obj M) (add_zero (q + 1))).comp
        (pb.mapExtAddHom M (pf.obj G) (q + 1)))
      (AddMonoidHom.ext fun α ↦ by
        change ((pb.mapExtAddHom M _ q α).comp (Ext.mk₀ (adj.counit.app J)) (add_zero q)).comp
            (Ext.mk₀ π) (add_zero q) =
          (pb.mapExtAddHom M _ q (α.comp (Ext.mk₀ (pf.map π)) (add_zero q))).comp
            (Ext.mk₀ (adj.counit.app K)) (add_zero q)
        have hnat := adj.counit.naturality π; dsimp only [Functor.id_map] at hnat
        rw [Ext.comp_assoc _ _ _ (add_zero q) (add_zero 0) (add_zero q), Ext.mk₀_comp_mk₀,
          ← hnat, ← Ext.mk₀_comp_mk₀,
          ← Ext.comp_assoc _ _ _ (add_zero q) (add_zero 0) (add_zero q)]
        change ((α.mapExactFunctor pb).comp (Ext.mk₀ (pb.map (pf.map π))) (add_zero q)).comp _ _ =
          ((α.comp (Ext.mk₀ (pf.map π)) (add_zero q)).mapExactFunctor pb).comp _ _
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀])
      (AddMonoidHom.ext fun α ↦ by
        change ((α.mapExactFunctor pb).comp (Ext.mk₀ (adj.counit.app K)) (add_zero q)).comp
            hS.extClass rfl =
          ((α.comp hSpf.extClass rfl).mapExactFunctor pb).comp
            (Ext.mk₀ (adj.counit.app G)) (add_zero (q + 1))
        let φ : (S.map pf).map pb ⟶ S :=
          { τ₁ := adj.counit.app G, τ₂ := adj.counit.app J, τ₃ := adj.counit.app K
            comm₁₂ := (adj.counit.naturality ι).symm, comm₂₃ := (adj.counit.naturality π).symm }
        have hnat := (hSpf.map_of_exact pb).extClass_naturality hS φ
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
          Ext.comp_assoc _ _ _ (add_zero q) (zero_add 1) rfl, ← hnat,
          ← Ext.comp_assoc _ _ _ rfl (add_zero 1) (add_zero (q + 1))])
      (ih J hJ) (ih K hK)
      (fun x ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' M hSpf q (q + 1) rfl) x)
      (fun x ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (pb.obj M) hS q (q + 1) rfl) x)
      (fun y ↦ Ext.covariant_sequence_exact₁ M hSpf y (Subsingleton.elim _ _) rfl)
      (fun y ↦ Ext.covariant_sequence_exact₁ (pb.obj M) hS y (Subsingleton.elim _ _) rfl)

private theorem bijective_extPullbackHom_of_acyclic_pt {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [hC : HasExt.{u} C] [hD : HasExt.{u} D]
    {pb : D ⥤ C} {pf : C ⥤ D} (adj : pb ⊣ pf)
    [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    [pf.Additive] [PreservesFiniteLimits pf] (M : D) (q : ℕ) (G : C)
    (hG : ∀ k : ℕ, IsZero ((pf.rightDerived (k + 1)).obj G))
    (F : Ext.{u} M (pf.obj G) q →+ Ext.{u} (pb.obj M) G q)
    (hF : ∀ α, F α = (α.mapExactFunctor pb).comp (Ext.mk₀ (adj.counit.app G)) (add_zero q)) :
    Function.Bijective F := by
  have heq : (F : Ext.{u} M (pf.obj G) q → Ext.{u} (pb.obj M) G q) =
      (((Ext.mk₀ (adj.counit.app G)).postcomp (pb.obj M) (add_zero q)).comp
        (pb.mapExtAddHom M (pf.obj G) q)) := funext hF
  exact heq ▸ bijective_extPullbackHom_of_acyclic adj M q G hG

private theorem ext_precomp_mapExactFunctor_comp_mk0 {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [hC : HasExt.{u} C] [hD : HasExt.{u} D]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    {Z : D} {R F G : C} (r : Z ⟶ U.obj R) (φ : F ⟶ G) (q : ℕ) (α : Ext.{u} R F q) :
    (Ext.mk₀ r).comp ((α.comp (Ext.mk₀ φ) (add_zero q)).mapExactFunctor U) (zero_add q) =
      ((Ext.mk₀ r).comp (α.mapExactFunctor U) (zero_add q)).comp
        (Ext.mk₀ (U.map φ)) (add_zero q) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero]

private abbrev GrothExt {C : Type*} [Category* C] [Abelian C] [IsGrothendieckAbelian.{u} C]
    (X Y : C) (q : ℕ) : Type u :=
  @Abelian.Ext C _ _ (IsGrothendieckAbelian.hasExt.{u} C) X Y q

private abbrev GrothExtHom {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [IsGrothendieckAbelian.{u} C] [IsGrothendieckAbelian.{u} D]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    {Z : D} {R F : C} (r : Z ⟶ U.obj R) (q : ℕ) :
    GrothExt.{u} R F q →+ GrothExt.{u} Z (U.obj F) q :=
  @AddMonoidHom.comp _ _ _ _ _ _
    (@Ext.precomp D _ _ (IsGrothendieckAbelian.hasExt.{u} D) _ _ _
      (@Ext.mk₀ D _ _ (IsGrothendieckAbelian.hasExt.{u} D) _ _ r) (U.obj F) _ _ (zero_add q))
    (@Functor.mapExtAddHom C _ _ D _ _ U _ _ _
      (IsGrothendieckAbelian.hasExt.{u} C) (IsGrothendieckAbelian.hasExt.{u} D) R F q)

private abbrev GrothExtEquiv {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [IsGrothendieckAbelian.{u} C] [IsGrothendieckAbelian.{u} D]
    (X Y : C) (X' Y' : D) (q : ℕ) : Type u :=
  @AddEquiv (GrothExt.{u} X Y q) (GrothExt.{u} X' Y' q)
    (@AddSemigroup.toAdd _ (@AddMonoid.toAddSemigroup _ (@SubNegMonoid.toAddMonoid _
      (@AddGroup.toSubNegMonoid _ (@AddCommGroup.toAddGroup _
        (@Ext.instAddCommGroup C _ _ (IsGrothendieckAbelian.hasExt.{u} C) X Y q))))))
    (@AddSemigroup.toAdd _ (@AddMonoid.toAddSemigroup _ (@SubNegMonoid.toAddMonoid _
      (@AddGroup.toSubNegMonoid _ (@AddCommGroup.toAddGroup _
        (@Ext.instAddCommGroup D _ _ (IsGrothendieckAbelian.hasExt.{u} D) X' Y' q))))))

private theorem ext_addEquiv0_precomp_mapExactFunctor_mk0 {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [hC : HasExt.{u} C] [hD : HasExt.{u} D]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    {Z : D} {R F : C} (r : Z ⟶ U.obj R) (φ : R ⟶ F) :
    Ext.addEquiv₀ ((Ext.mk₀ r).comp ((Ext.mk₀ φ).mapExactFunctor U) (zero_add 0)) =
      r ≫ U.map φ := by
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  exact Ext.addEquiv₀.apply_symm_apply (r ≫ U.map φ)

private theorem bijective_ext0_of_eq {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [IsGrothendieckAbelian.{u} C] [IsGrothendieckAbelian.{u} D]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    {Z : D} {R F : C} {K : Type u} (r : Z ⟶ U.obj R)
    (eL : (R ⟶ F) ≃ K) (eR : GrothExt.{u} Z (U.obj F) 0 ≃ K)
    (h : ∀ φ : R ⟶ F, eR ((@Ext.mk₀ D _ _ (IsGrothendieckAbelian.hasExt.{u} D) _ _ r).comp
      (@Ext.mapExactFunctor C _ _ D _ _ U _ _ _ (IsGrothendieckAbelian.hasExt.{u} C)
        (IsGrothendieckAbelian.hasExt.{u} D) _ _ _
        (@Ext.mk₀ C _ _ (IsGrothendieckAbelian.hasExt.{u} C) _ _ φ)) (zero_add 0)) = eL φ) :
    Function.Bijective (GrothExtHom U (F := F) r 0) := by
  let _ : HasExt.{u} C := IsGrothendieckAbelian.hasExt.{u} C
  let _ : HasExt.{u} D := IsGrothendieckAbelian.hasExt.{u} D
  have hcomm : (eR : _ → _) ∘ (GrothExtHom U (F := F) r 0 : GrothExt.{u} R F 0 → _) =
      (Ext.addEquiv₀.toEquiv.trans eL : Ext.{u} R F 0 → K) := by
    funext α; obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective R F).2 α
    change eR ((Ext.mk₀ r).comp ((Ext.mk₀ φ).mapExactFunctor U) (zero_add 0)) =
      eL (Ext.addEquiv₀ (Ext.mk₀ φ))
    rw [show Ext.addEquiv₀ (Ext.mk₀ φ) = φ from Ext.addEquiv₀.apply_symm_apply φ]
    exact h φ
  exact (Function.Bijective.of_comp_iff' eR.bijective _).mp
    (hcomm ▸ (Ext.addEquiv₀.toEquiv.trans eL).bijective)

private theorem bijective_extPrecompMapHom {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [hC : HasExt.{u} C] [hD : HasExt.{u} D]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    {Z : D} {R : C} (r : Z ⟶ U.obj R)
    (h0 : ∀ F : C, Function.Bijective
      (fun α : Ext.{u} R F 0 ↦ (Ext.mk₀ r).comp (α.mapExactFunctor U) (zero_add 0)))
    (hinj : ∀ (I : C) [Injective I] (q : ℕ), Subsingleton (Ext.{u} Z (U.obj I) (q + 1)))
    (q : ℕ) (F : C) :
    Function.Bijective
      (((Ext.mk₀ r).precomp (U.obj F) (zero_add q)).comp (U.mapExtAddHom R F q)) := by
  induction q generalizing F with
  | zero => exact h0 F
  | succ q ih =>
    let I := Injective.under F; let ι := Injective.ι F; let Q := cokernel ι; let π := cokernel.π ι
    let S := ShortComplex.mk ι π (cokernel.condition ι)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel ι) inferInstance inferInstance
    have hSU : (S.map U).ShortExact := hS.map_of_exact U
    have _ : Subsingleton (Ext.{u} R S.X₂ (q + 1)) := Ext.subsingleton_of_injective _ _ _
    have _ : Subsingleton (Ext.{u} Z (S.map U).X₂ (q + 1)) := hinj I q
    refine bijective_of_comm_exact_surj
      ((Ext.mk₀ π).postcomp R (add_zero q)) (hS.extClass.postcomp R rfl)
      ((Ext.mk₀ (U.map π)).postcomp Z (add_zero q)) (hSU.extClass.postcomp Z rfl)
      (((Ext.mk₀ r).precomp (U.obj I) (zero_add q)).comp (U.mapExtAddHom R I q))
      (((Ext.mk₀ r).precomp (U.obj Q) (zero_add q)).comp (U.mapExtAddHom R Q q))
      (((Ext.mk₀ r).precomp (U.obj F) (zero_add (q + 1))).comp (U.mapExtAddHom R F (q + 1)))
      (AddMonoidHom.ext fun α ↦ (ext_precomp_mapExactFunctor_comp_mk0 U r π q α).symm)
      (AddMonoidHom.ext fun α ↦ by
        change ((Ext.mk₀ r).comp (α.mapExactFunctor U) (zero_add q)).comp hSU.extClass rfl =
          (Ext.mk₀ r).comp ((α.comp hS.extClass rfl).mapExactFunctor U) (zero_add (q + 1))
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
          ← Ext.comp_assoc _ _ _ (zero_add q) rfl (by omega)])
      (ih I) (ih Q)
      (fun x ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' R hS q (q + 1) rfl) x)
      (fun x ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' Z hSU q (q + 1) rfl) x)
      (fun y ↦ Ext.covariant_sequence_exact₁ R hS y (Subsingleton.elim _ _) rfl)
      (fun y ↦ Ext.covariant_sequence_exact₁ Z hSU y (Subsingleton.elim _ _) rfl)

private theorem exists_grothExtPrecompEquiv {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [IsGrothendieckAbelian.{u} C] [IsGrothendieckAbelian.{u} D]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    {Z : D} {R : C} (r : Z ⟶ U.obj R)
    (h0 : ∀ F : C, Function.Bijective (GrothExtHom U (F := F) r 0))
    (hinj : ∀ (I : C) [Injective I] (q : ℕ), Subsingleton (GrothExt.{u} Z (U.obj I) (q + 1)))
    (F : C) (q : ℕ) :
    ∃ e : GrothExtEquiv.{u} R F Z (U.obj F) q, ∀ α, e α = GrothExtHom U (F := F) r q α := by
  let _ : HasExt.{u} C := IsGrothendieckAbelian.hasExt.{u} C
  let _ : HasExt.{u} D := IsGrothendieckAbelian.hasExt.{u} D
  have hbij := bijective_extPrecompMapHom U r h0 hinj q F
  exact ⟨AddEquiv.ofBijective _ hbij, AddEquiv.ofBijective_apply _ hbij⟩

private theorem groth_comp_mk0 {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [IsGrothendieckAbelian.{u} C] [IsGrothendieckAbelian.{u} D]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    {Z : D} {R F G : C} (r : Z ⟶ U.obj R) (φ : F ⟶ G) (q : ℕ)
    (eF : GrothExtEquiv.{u} R F Z (U.obj F) q)
    (eG : GrothExtEquiv.{u} R G Z (U.obj G) q)
    (hF : ∀ α, eF α = GrothExtHom U (F := F) r q α)
    (hG : ∀ α, eG α = GrothExtHom U (F := G) r q α)
    (α : GrothExt.{u} R F q) :
    eG (@Ext.comp C _ _ (IsGrothendieckAbelian.hasExt.{u} C) _ _ _ _ _ α
        (@Ext.mk₀ C _ _ (IsGrothendieckAbelian.hasExt.{u} C) _ _ φ) _ (add_zero q)) =
      @Ext.comp D _ _ (IsGrothendieckAbelian.hasExt.{u} D) _ _ _ _ _ (eF α)
        (@Ext.mk₀ D _ _ (IsGrothendieckAbelian.hasExt.{u} D) _ _ (U.map φ)) _ (add_zero q) := by
  let _ : HasExt.{u} C := IsGrothendieckAbelian.hasExt.{u} C
  let _ : HasExt.{u} D := IsGrothendieckAbelian.hasExt.{u} D
  rw [hG, hF]
  change (Ext.mk₀ r).comp ((α.comp (Ext.mk₀ φ) (add_zero q)).mapExactFunctor U) (zero_add q) =
    ((Ext.mk₀ r).comp (α.mapExactFunctor U) (zero_add q)).comp (Ext.mk₀ (U.map φ)) (add_zero q)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero]

private theorem groth_zero_apply {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [IsGrothendieckAbelian.{u} C] [IsGrothendieckAbelian.{u} D]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    {Z : D} {R F : C} {K : Type u} (r : Z ⟶ U.obj R)
    (e0 : GrothExtEquiv.{u} R F Z (U.obj F) 0)
    (he0 : ∀ α, e0 α = GrothExtHom U (F := F) r 0 α)
    (g : GrothExt.{u} Z (U.obj F) 0 → K) (φ : R ⟶ F) (val : K)
    (h : g ((@Ext.mk₀ D _ _ (IsGrothendieckAbelian.hasExt.{u} D) _ _ r).comp
      (@Ext.mapExactFunctor C _ _ D _ _ U _ _ _ (IsGrothendieckAbelian.hasExt.{u} C)
        (IsGrothendieckAbelian.hasExt.{u} D) _ _ _
        (@Ext.mk₀ C _ _ (IsGrothendieckAbelian.hasExt.{u} C) _ _ φ)) (zero_add 0)) = val) :
    g (e0 (@Ext.mk₀ C _ _ (IsGrothendieckAbelian.hasExt.{u} C) _ _ φ)) = val := by
  rw [he0]; exact h

private theorem ext_four_precomp_mapExactFunctor_eq {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [hC : HasExt.{u} C] [hD : HasExt.{u} D]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    {A B E : D} {R S T F : C}
    (a : A ⟶ B) (b : B ⟶ E) (c : E ⟶ U.obj R) (d : R ⟶ S) (e : A ⟶ U.obj T) (g : T ⟶ S)
    (h : a ≫ b ≫ c ≫ U.map d = e ≫ U.map g) (q : ℕ) (α : Ext.{u} S F q)
    (lhs y : Ext.{u} A (U.obj F) q) (t : Ext.{u} B (U.obj F) q) (x : Ext.{u} E (U.obj F) q)
    (hlhs : lhs = (Ext.mk₀ a).comp t (zero_add q))
    (ht : t = (Ext.mk₀ b).comp x (zero_add q))
    (hx : x = (Ext.mk₀ c).comp (((Ext.mk₀ d).comp α (zero_add q)).mapExactFunctor U) (zero_add q))
    (hy : y = (Ext.mk₀ e).comp (((Ext.mk₀ g).comp α (zero_add q)).mapExactFunctor U) (zero_add q)) :
    lhs = y := by
  subst hlhs; subst ht; subst hx; subst hy
  have hpre {P Q' M : D} (f₁ : P ⟶ Q') (f₂ : Q' ⟶ M) (β : Ext.{u} M (U.obj F) q) :
      (Ext.mk₀ f₁).comp ((Ext.mk₀ f₂).comp β (zero_add q)) (zero_add q) =
        (Ext.mk₀ (f₁ ≫ f₂)).comp β (zero_add q) := by
    rw [← Ext.comp_assoc (Ext.mk₀ f₁) (Ext.mk₀ f₂) β (zero_add 0) (zero_add q) (zero_add q),
      Ext.mk₀_comp_mk₀]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, hpre, hpre, hpre, hpre, assoc, assoc, h]

end AbstractCategoryHelpers

/-! ### Section 2: Injective Acyclicity, Higher Direct Images, Leray Adjunction, Relative `Ext` -/

section DerivedPushforwardAndRelativeExt

private abbrev EtMod (X : Scheme.{u}) (Λ : Type u) [CommRing Λ] :=
  Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)

private abbrev EtAb (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private def addCommGrpPiEquiv {ι : Type u} (X : ι → AddCommGrpCat.{u})
    [HasLimit (Discrete.functor X)] : (∏ᶜ X : AddCommGrpCat.{u}) ≅ AddCommGrpCat.of (∀ i, X i) :=
  (limit.isLimit _).conePointUniqueUpToIso (AddCommGrpCat.HasLimit.productLimitCone X).isLimit

private theorem addCommGrpPiEquiv_apply {ι : Type u} (X : ι → AddCommGrpCat.{u})
    [HasLimit (Discrete.functor X)] (z : (∏ᶜ X : AddCommGrpCat.{u})) (i : ι) :
    (addCommGrpPiEquiv X).hom z i = Limits.Pi.π X i z :=
  ConcreteCategory.congr_hom ((limit.isLimit (Discrete.functor X)).conePointUniqueUpToIso_hom_comp
    (AddCommGrpCat.HasLimit.productLimitCone X).isLimit ⟨i⟩) z

private theorem addCommGrpCat_shortExact_pi {ι : Type u} (SC : ι → ShortComplex AddCommGrpCat.{u})
    (hSC : ∀ i, (SC i).ShortExact) :
    (ShortComplex.mk (Limits.Pi.map fun i ↦ (SC i).f) (Limits.Pi.map fun i ↦ (SC i).g)
      (Limits.Pi.hom_ext _ _ fun i ↦ by
        rw [assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, (SC i).zero,
          Limits.comp_zero, Limits.zero_comp])).ShortExact := by
  let e1 := addCommGrpPiEquiv (fun i ↦ (SC i).X₁); let e2 := addCommGrpPiEquiv (fun i ↦ (SC i).X₂)
  let e3 := addCommGrpPiEquiv (fun i ↦ (SC i).X₃)
  have hm {A B : ι → AddCommGrpCat.{u}} (φ : ∀ i, A i ⟶ B i) (z) (i) :
      (addCommGrpPiEquiv B).hom (Limits.Pi.map φ z) i = φ i ((addCommGrpPiEquiv A).hom z i) := by
    rw [addCommGrpPiEquiv_apply, addCommGrpPiEquiv_apply, ← ConcreteCategory.comp_apply,
      Limits.Pi.map_π]; rfl
  have hi1 := ((ConcreteCategory.isIso_iff_bijective e1.hom).mp inferInstance).1
  have hi2 := ((ConcreteCategory.isIso_iff_bijective e2.hom).mp inferInstance).1
  have hi3 := ((ConcreteCategory.isIso_iff_bijective e3.hom).mp inferInstance).1
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr fun y hy ↦ ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr fun a b hab ↦ hi1 <| funext fun i ↦
      (AddCommGrpCat.mono_iff_injective (SC i).f).mp (hSC i).mono_f <| by
        rw [← hm (fun j ↦ (SC j).f), ← hm (fun j ↦ (SC j).f), hab])
    ((AddCommGrpCat.epi_iff_surjective _).mpr fun y ↦ by
      have hs (i) := (AddCommGrpCat.epi_iff_surjective (SC i).g).mp (hSC i).epi_g
      refine ⟨e2.inv fun i ↦ (hs i (e3.hom y i)).choose, hi3 <| funext fun i ↦ ?_⟩
      rw [hm (fun j ↦ (SC j).g), show e2.hom (e2.inv _) = _ from ConcreteCategory.congr_hom
        e2.inv_hom_id _]; exact (hs i _).choose_spec)
  have hex (i) : ∃ a, (SC i).f a = e2.hom y i :=
    (ShortComplex.ab_exact_iff (SC i)).mp (hSC i).exact (e2.hom y i)
      (by rw [← hm (fun j ↦ (SC j).g), hy, map_zero]; rfl)
  refine ⟨e1.inv fun i ↦ (hex i).choose, hi2 <| funext fun i ↦ ?_⟩
  rw [hm (fun j ↦ (SC j).f), show e1.hom (e1.inv _) = _ from ConcreteCategory.congr_hom
    e1.inv_hom_id _]; exact (hex i).choose_spec

private theorem injective_cokernel_addCommGrp {A D : AddCommGrpCat.{u}} [Injective D]
    (i : A ⟶ D) : Injective (cokernel i) := by
  have hdiv : ∀ (d : D) (m : ℤ), m ≠ 0 → ∃ y : D, m • y = d := fun d m hm ↦ by
    let mulM : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) :=
      AddCommGrpCat.ofHom ⟨⟨fun z ↦ ULift.up (m * z.down), ULift.ext (mul_zero m)⟩,
        fun a b ↦ ULift.ext (mul_add m a.down b.down)⟩
    have : Mono mulM := (AddCommGrpCat.mono_iff_injective _).mpr fun _ _ hab ↦
      ULift.ext (mul_left_cancel₀ hm (congrArg ULift.down hab))
    let f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ D := AddCommGrpCat.ofHom
      ⟨⟨fun z ↦ z.down • d, zero_zsmul d⟩, fun a b ↦ add_zsmul d a.down b.down⟩
    refine ⟨Injective.factorThru f mulM (ULift.up 1), ?_⟩
    have hcomp := ConcreteCategory.congr_hom (Injective.comp_factorThru f mulM) (ULift.up 1)
    have hm1 : mulM (ULift.up 1) = m • (ULift.up (1 : ℤ)) :=
      ULift.ext (by change m * 1 = m • (1 : ℤ); simp)
    rw [ConcreteCategory.comp_apply, hm1, map_zsmul] at hcomp; simpa [f] using hcomp
  let _ : DivisibleBy D ℤ :=
    { div := fun d m ↦ if h : m = 0 then 0 else (hdiv d m h).choose, div_zero := fun _ ↦ by simp,
      div_cancel := fun {m} d hm ↦ by simp [hm, (hdiv d m hm).choose_spec] }
  have hsurj := (AddCommGrpCat.epi_iff_surjective (cokernel.π i)).mp inferInstance
  let Q : AddCommGrpCat.{u} := cokernel i
  let _ : DivisibleBy Q ℤ :=
    { div := fun q m ↦ if m = 0 then 0 else cokernel.π i (DivisibleBy.div (hsurj q).choose m),
      div_zero := fun _ ↦ by simp,
      div_cancel := fun {m} q hm ↦ by
        simp [hm, ← map_zsmul, DivisibleBy.div_cancel _ hm, (hsurj q).choose_spec] }
  exact AddCommGrpCat.injective_of_divisible Q

private theorem subsingleton_H'_succ_piSkyscraper (S : Scheme.{u})
    [HasLimitsOfShape (Discrete S) (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    (A : S → AddCommGrpCat.{u}) (W : S.Etale) (q : ℕ) :
    Subsingleton ((∏ᶜ fun x : S ↦ (Scheme.pointSmallEtale
      (GeometricPoint.ofPoint x).hom).skyscraperSheaf (A x)).H' (q + 1) W) := by
  have : HasLimitsOfShape (Discrete S) AddCommGrpCat.{u} := HasLimitsOfSize.has_limits_of_shape _
  let Φ (x : S) := Scheme.pointSmallEtale (GeometricPoint.ofPoint x).hom
  let D (x : S) := Injective.under (A x); let ι (x : S) := Injective.ι (A x)
  let Q (x : S) := cokernel (ι x); let π (x : S) := cokernel.π (ι x)
  let FA := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (A x)
  let FD := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (D x)
  let FQ := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (Q x)
  let f : FA ⟶ FD := Limits.Pi.map fun x ↦ (Φ x).skyscraperSheafFunctor.map (ι x)
  let g : FD ⟶ FQ := Limits.Pi.map fun x ↦ (Φ x).skyscraperSheafFunctor.map (π x)
  have _ (x : S) : Injective ((Φ x).skyscraperSheaf (D x)) :=
    (Φ x).skyscraperSheafAdjunction.map_injective (D x) inferInstance
  have _ (x : S) : Injective ((Φ x).skyscraperSheaf (Q x)) :=
    (Φ x).skyscraperSheafAdjunction.map_injective (Q x) (injective_cokernel_addCommGrp (ι x))
  have _ : Injective FD := inferInstance; have _ : Injective FQ := inferInstance
  let SC := ShortComplex.mk f g (Limits.Pi.hom_ext _ _ fun x ↦ by
    rw [assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, ← Functor.map_comp, cokernel.condition,
      Functor.map_zero, Limits.comp_zero, Limits.zero_comp])
  have hsec_ex (V : S.Etale) :
      (SC.map (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
        (evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op V))).ShortExact := by
    let evV := sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op V)
    have _ (x : S) : HasLimitsOfShape (Discrete ((Φ x).fiber.obj V)) AddCommGrpCat.{u} :=
      HasLimitsOfSize.has_limits_of_shape _
    let scx (x : S) : ShortComplex AddCommGrpCat.{u} :=
      ShortComplex.mk (ι x) (π x) (cokernel.condition (ι x))
    have hscx (x : S) : (scx x).ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_cokernel (ι x)) inferInstance inferInstance
    let scFib (x : S) := ShortComplex.mk (Limits.Pi.map fun _ : (Φ x).fiber.obj V ↦ ι x)
      (Limits.Pi.map fun _ : (Φ x).fiber.obj V ↦ π x)
      (Limits.Pi.hom_ext _ _ fun u ↦ by
        rw [assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, cokernel.condition,
          Limits.comp_zero, Limits.zero_comp])
    refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
        (PreservesProduct.iso evV (fun x : S ↦ (Φ x).skyscraperSheaf (A x)))
        (PreservesProduct.iso evV (fun x : S ↦ (Φ x).skyscraperSheaf (D x)))
        (PreservesProduct.iso evV (fun x : S ↦ (Φ x).skyscraperSheaf (Q x)))
        (Limits.Pi.hom_ext _ _ fun x ↦ by
          change (piComparison evV (fun y ↦ (Φ y).skyscraperSheaf (A y)) ≫
              Limits.Pi.map fun y ↦ evV.map ((Φ y).skyscraperSheafFunctor.map (ι y))) ≫
              Limits.Pi.π (fun y ↦ evV.obj ((Φ y).skyscraperSheaf (D y))) x =
            (evV.map f ≫ piComparison evV (fun y ↦ (Φ y).skyscraperSheaf (D y))) ≫
              Limits.Pi.π (fun y ↦ evV.obj ((Φ y).skyscraperSheaf (D y))) x
          rw [assoc, assoc, Limits.Pi.map_π, piComparison_comp_π_assoc, piComparison_comp_π,
            ← evV.map_comp, ← evV.map_comp]
          exact congrArg evV.map
            (Limits.Pi.map_π (fun y : S ↦ (Φ y).skyscraperSheafFunctor.map (ι y)) x).symm)
        (Limits.Pi.hom_ext _ _ fun x ↦ by
          change (piComparison evV (fun y ↦ (Φ y).skyscraperSheaf (D y)) ≫
              Limits.Pi.map fun y ↦ evV.map ((Φ y).skyscraperSheafFunctor.map (π y))) ≫
              Limits.Pi.π (fun y ↦ evV.obj ((Φ y).skyscraperSheaf (Q y))) x =
            (evV.map g ≫ piComparison evV (fun y ↦ (Φ y).skyscraperSheaf (Q y))) ≫
              Limits.Pi.π (fun y ↦ evV.obj ((Φ y).skyscraperSheaf (Q y))) x
          rw [assoc, assoc, Limits.Pi.map_π, piComparison_comp_π_assoc, piComparison_comp_π,
            ← evV.map_comp, ← evV.map_comp]
          exact congrArg evV.map
            (Limits.Pi.map_π (fun y : S ↦ (Φ y).skyscraperSheafFunctor.map (π y)) x).symm)).symm
      (addCommGrpCat_shortExact_pi scFib fun x ↦
        addCommGrpCat_shortExact_pi (fun _ : (Φ x).fiber.obj V ↦ scx x) (fun _ ↦ hscx x))
  have hpre : (SC.map (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u})).ShortExact := by
    let P := SC.map (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u})
    have : ∀ V, Mono (P.f.app V) := fun V ↦ (hsec_ex V.unop).mono_f
    have : ∀ V, Epi (P.g.app V) := fun V ↦ (hsec_ex V.unop).epi_g
    refine ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app P.f)
      (NatTrans.epi_of_epi_app P.g)
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    refine NatTrans.ext <| funext fun V ↦
      (((ShortComplex.exact_iff_isZero_homology _).mp (hsec_ex V.unop).exact).of_iso
        (P.mapHomologyIso ((evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj V)).symm).eq_of_src _ _
  have hSC : SC.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (asIso ((sheafificationAdjunction _ _).counit.app FA))
      (asIso ((sheafificationAdjunction _ _).counit.app FD))
      (asIso ((sheafificationAdjunction _ _).counit.app FQ))
      (by simpa using ((sheafificationAdjunction _ _).counit.naturality f).symm)
      (by simpa using ((sheafificationAdjunction _ _).counit.naturality g).symm))
    (hpre.map_of_exact (presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{u}))
  let Z := (freeYonedaSheafFunctor S.smallEtaleTopology).obj W
  have hsurj0 : ∀ φ : Z ⟶ SC.X₃, ∃ ψ : Z ⟶ SC.X₂, ψ ≫ SC.g = φ := fun φ ↦ by
    let eD := freeYonedaSheafSectionsEquiv S.smallEtaleTopology W FD
    let eQ := freeYonedaSheafSectionsEquiv S.smallEtaleTopology W FQ
    obtain ⟨d, hd⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (hsec_ex W).epi_g (eQ φ)
    refine ⟨eD.symm d, eQ.injective ?_⟩
    rw [freeYonedaSheafSectionsEquiv_naturality_right, eD.apply_symm_apply]; exact hd
  exact @Function.Injective.subsingleton _ _ _
    (FA.H'AddEquivExt (q + 1) W).injective
    (ext_subsingleton_of_shortExact_injective hSC Z hsurj0 q)

/-- For any injective sheaf `I` of `Λ`-modules on `S_ét`, `H'^{q+1}(W, U(I)) = 0` for all
`W : S.Etale` and `q : ℕ`. -/
theorem subsingleton_H'_succ_forget_of_injective (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (I : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) [Injective I] (W : S.Etale) (q : ℕ) :
    Subsingleton (((forgetModSheaf S Λ).obj I).H' (q + 1) W) := by
  have _ : HasLimitsOfShape (Discrete S) (ModuleCat.{u} Λ) := HasLimitsOfSize.has_limits_of_shape _
  have _ : HasLimitsOfShape (Discrete S) AddCommGrpCat.{u} := HasLimitsOfSize.has_limits_of_shape _
  have _ : HasLimitsOfShape (Discrete S) (EtMod S Λ) := HasLimitsOfSize.has_limits_of_shape _
  have _ : HasLimitsOfShape (Discrete S) (EtAb S) := HasLimitsOfSize.has_limits_of_shape _
  let Φ (x : S) := Scheme.pointSmallEtale (GeometricPoint.ofPoint x).hom
  let E (x : S) : ModuleCat.{u} Λ := Injective.under ((Φ x).sheafFiber.obj I)
  let J := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (E x)
  let adjPt (x : S) := (Φ x).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)
  let i : I ⟶ J := Limits.Pi.lift fun x ↦
    (adjPt x).homEquiv I (E x) (Injective.ι ((Φ x).sheafFiber.obj I))
  have _ : Mono i := by
    refine (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectMonomorphisms
      (ModuleCat.{u} Λ)).mono_iff i).mpr fun ⟨_, ⟨x⟩⟩ ↦ ?_
    have hfac : (Φ x).sheafFiber.map i ≫
        ((Φ x).sheafFiber.map (Limits.Pi.π (fun y : S ↦ (Φ y).skyscraperSheaf (E y)) x) ≫
          (adjPt x).counit.app (E x)) = Injective.ι ((Φ x).sheafFiber.obj I) := by
      rw [← Functor.map_comp_assoc]
      have hπ : i ≫ Limits.Pi.π (fun y : S ↦ (Φ y).skyscraperSheaf (E y)) x =
          (adjPt x).homEquiv I (E x) (Injective.ι ((Φ x).sheafFiber.obj I)) :=
        limit.lift_π (Fan.mk I fun y : S ↦
          (adjPt y).homEquiv I (E y) (Injective.ι ((Φ y).sheafFiber.obj I))) ⟨x⟩
      rw [hπ]
      exact ((adjPt x).homEquiv_counit I (E x) _).symm.trans (Equiv.symm_apply_apply _ _)
    exact @mono_of_mono_fac _ _ _ _ _ _ _ _ (Injective.ι_mono ((Φ x).sheafFiber.obj I)) hfac
  let r : J ⟶ I := Injective.factorThru (𝟙 I) i
  have hir : i ≫ r = 𝟙 I := Injective.comp_factorThru (𝟙 I) i
  have hLF (x : S) (V : S.Etaleᵒᵖ) :
      HasLimitsOfShape (Discrete ((Φ x).fiber.obj V.unop)) (ModuleCat.{u} Λ) :=
    HasLimitsOfSize.has_limits_of_shape _
  let eJ : (forgetModSheaf S Λ).obj J ≅
      ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf
        ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj (E x)) :=
    (PreservesProduct.iso (forgetModSheaf S Λ) _).trans
      (Limits.Pi.mapIso fun x ↦
        let F := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
        let isoAt (V : S.Etaleᵒᵖ) : F.obj (∏ᶜ fun _ : (Φ x).fiber.obj V.unop ↦ E x) ≅
            ∏ᶜ fun _ : (Φ x).fiber.obj V.unop ↦ F.obj (E x) :=
          let _ := hLF x V; PreservesProduct.iso F (fun _ : (Φ x).fiber.obj V.unop ↦ E x)
        ObjectProperty.isoMk _ (NatIso.ofComponents isoAt fun {U V} g ↦ by
          let _ := hLF x U; let _ := hLF x V
          apply Limits.Pi.hom_ext; intro v
          change (F.map (Limits.Pi.lift fun w ↦ Limits.Pi.π (fun _ : (Φ x).fiber.obj U.unop ↦ E x)
              ((Φ x).fiber.map g.unop w)) ≫
              piComparison F (fun _ : (Φ x).fiber.obj V.unop ↦ E x)) ≫
              Limits.Pi.π (fun _ : (Φ x).fiber.obj V.unop ↦ F.obj (E x)) v =
            (piComparison F (fun _ : (Φ x).fiber.obj U.unop ↦ E x) ≫
              Limits.Pi.lift fun w ↦ Limits.Pi.π (fun _ : (Φ x).fiber.obj U.unop ↦ F.obj (E x))
                ((Φ x).fiber.map g.unop w)) ≫
              Limits.Pi.π (fun _ : (Φ x).fiber.obj V.unop ↦ F.obj (E x)) v
          rw [assoc, assoc, piComparison_comp_π, ← F.map_comp]
          have hL : (Limits.Pi.lift fun w : (Φ x).fiber.obj V.unop ↦
              Limits.Pi.π (fun _ : (Φ x).fiber.obj U.unop ↦ E x) ((Φ x).fiber.map g.unop w)) ≫
              Limits.Pi.π (fun _ : (Φ x).fiber.obj V.unop ↦ E x) v =
              Limits.Pi.π (fun _ : (Φ x).fiber.obj U.unop ↦ E x) ((Φ x).fiber.map g.unop v) :=
            limit.lift_π (Fan.mk _ _) ⟨v⟩
          have hR : (Limits.Pi.lift fun w : (Φ x).fiber.obj V.unop ↦
              Limits.Pi.π (fun _ : (Φ x).fiber.obj U.unop ↦ F.obj (E x))
                ((Φ x).fiber.map g.unop w)) ≫
              Limits.Pi.π (fun _ : (Φ x).fiber.obj V.unop ↦ F.obj (E x)) v =
              Limits.Pi.π (fun _ : (Φ x).fiber.obj U.unop ↦ F.obj (E x))
                ((Φ x).fiber.map g.unop v) := limit.lift_π (Fan.mk _ _) ⟨v⟩
          rw [hL, hR, piComparison_comp_π]))
  have _ : Subsingleton ((∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf
      ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj (E x))).H' (q + 1) W) :=
    subsingleton_H'_succ_piSkyscraper S _ W q
  have _ : Subsingleton (((forgetModSheaf S Λ).obj J).H' (q + 1) W) :=
    (((Sheaf.cohomologyPresheafFunctor S.smallEtaleTopology (q + 1)).mapIso eJ).app
      (op W)).addCommGroupIsoToAddEquiv.injective.subsingleton
  refine ⟨fun a b ↦ ?_⟩
  let mp (F G : EtMod S Λ) (φ : F ⟶ G) :=
    ((Sheaf.cohomologyPresheafFunctor S.smallEtaleTopology (q + 1)).map
      ((forgetModSheaf S Λ).map φ)).app (op W)
  have hsec (z : ((forgetModSheaf S Λ).obj I).H' (q + 1) W) : mp J I r (mp I J i z) = z := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp,
      ← (forgetModSheaf S Λ).map_comp, hir, (forgetModSheaf S Λ).map_id,
      CategoryTheory.Functor.map_id]; rfl
  rw [← hsec a, ← hsec b, Subsingleton.elim (mp I J i a) (mp I J i b)]

private theorem forgetAcyclicProp_map_shortExact {X Y : Scheme.{u}} (f : X ⟶ Y)
    (S : ShortComplex (EtAb X)) (hS : S.ShortExact)
    (h1 : ∀ (W : X.Etale) (k : ℕ),
      Subsingleton (@Abelian.Ext (EtAb X) _ inferInstance (IsGrothendieckAbelian.hasExt.{u} _)
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W) S.X₁ (k + 1))) :
    (S.map (f.smallEtalePushforward AddCommGrpCat.{u})).ShortExact := by
  let pfAb := f.smallEtalePushforward AddCommGrpCat.{u}
  have hepi : Epi (pfAb.map S.g) := by
    have hsurj (V : Y.Etale) : Function.Surjective ((pfAb.map S.g).hom.app (op V)) := fun y ↦ by
      let W := f.smallEtaleBaseChange.obj V
      let Z := (freeYonedaSheafFunctor X.smallEtaleTopology).obj W
      let e2 := freeYonedaSheafSectionsEquiv X.smallEtaleTopology W S.X₂
      let e3 := freeYonedaSheafSectionsEquiv X.smallEtaleTopology W S.X₃
      obtain ⟨ψ, hψ⟩ := surj_hom_of_shortExact_ext1
        (hC := IsGrothendieckAbelian.hasExt.{u} (EtAb X)) hS Z (h1 W 0) (e3.symm y)
      refine ⟨e2 ψ, ?_⟩
      change S.g.hom.app (op W) (e2 ψ) = y
      rw [← freeYonedaSheafSectionsEquiv_naturality_right, hψ]
      exact e3.apply_symm_apply y
    have _ (V : Y.Etaleᵒᵖ) : Epi (((sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
        (pfAb.map S.g)).app V) := (AddCommGrpCat.epi_iff_surjective _).mpr (hsurj V.unop)
    have _ : Epi ((sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map (pfAb.map S.g)) :=
      NatTrans.epi_of_epi_app _
    exact Functor.epi_of_epi_map (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u})
      inferInstance
  have _ : Mono S.f := hS.mono_f
  have _ : Mono (S.map pfAb).f := inferInstanceAs (Mono (pfAb.map S.f))
  exact ShortComplex.ShortExact.mk'
    (hS.exact.map_of_mono_of_preservesKernel pfAb hS.mono_f inferInstance) inferInstance hepi

private theorem forgetAcyclicProp_forget_injective (X : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (I : EtMod X Λ) [Injective I] (W : X.Etale) (k : ℕ) :
    Subsingleton (@Abelian.Ext (EtAb X) _ inferInstance (IsGrothendieckAbelian.hasExt.{u} _)
      ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W)
      ((forgetModSheaf X Λ).obj I) (k + 1)) :=
  have _ := subsingleton_H'_succ_forget_of_injective X Λ I W k
  (((forgetModSheaf X Λ).obj I).H'AddEquivExt (k + 1) W).symm.injective.subsingleton

/-- Higher direct images of `U(F)` along `f : X ⟶ Y` identify canonically with `U(R^q f_{*,Mod} F)`
for any `F : Sh(X_ét, Mod_Λ)`. -/
def higherDirectImageForgetIso {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ) :
    (f.smallEtaleHigherDirectImage q).obj ((forgetModSheaf X Λ).obj F) ≅
      (forgetModSheaf Y Λ).obj
        (((f.smallEtalePushforward (ModuleCat.{u} Λ)).rightDerived q).obj F) :=
  rightDerivedForgetIsoFamily (hD₁ := IsGrothendieckAbelian.hasExt.{u} (EtAb X))
    (forgetModSheaf X Λ) (forgetModSheaf Y Λ)
    (f.smallEtalePushforward (ModuleCat.{u} Λ)) (f.smallEtalePushforward AddCommGrpCat.{u})
    (forgetModSheafPushforwardIso f Λ) (freeYonedaSheafFunctor X.smallEtaleTopology).obj
    (forgetAcyclicProp_map_shortExact f) (forgetAcyclicProp_forget_injective X Λ) F q
    (f.smallEtaleHigherDirectImage q) (f.smallEtaleHigherDirectImage_def q)

/-- Naturality of `higherDirectImageForgetIso` in `F : Sh(X_ét, Mod_Λ)`. -/
theorem higherDirectImageForgetIso_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G) (q : ℕ) :
    (f.smallEtaleHigherDirectImage q).map ((forgetModSheaf X Λ).map φ) ≫
        (higherDirectImageForgetIso f Λ G q).hom =
      (higherDirectImageForgetIso f Λ F q).hom ≫
        (forgetModSheaf Y Λ).map
          (((f.smallEtalePushforward (ModuleCat.{u} Λ)).rightDerived q).map φ) :=
  rightDerivedForgetIsoFamily_naturality (hD₁ := IsGrothendieckAbelian.hasExt.{u} (EtAb X))
    (forgetModSheaf X Λ) (forgetModSheaf Y Λ)
    (f.smallEtalePushforward (ModuleCat.{u} Λ)) (f.smallEtalePushforward AddCommGrpCat.{u})
    (forgetModSheafPushforwardIso f Λ) (freeYonedaSheafFunctor X.smallEtaleTopology).obj
    (forgetAcyclicProp_map_shortExact f) (forgetAcyclicProp_forget_injective X Λ) φ q
    (f.smallEtaleHigherDirectImage q) (f.smallEtaleHigherDirectImage_def q)

/-- For any injective `I : Sh(X_ét, Mod_Λ)`, `R^{q+1} f_{*,Ab} (U(I)) = 0`. -/
theorem isZero_higherDirectImage_succ_forget_of_injective {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] (I : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) [Injective I]
    (q : ℕ) :
    IsZero ((f.smallEtaleHigherDirectImage (q + 1)).obj ((forgetModSheaf X Λ).obj I)) :=
  IsZero.of_iso ((forgetModSheaf Y Λ).map_isZero
    (Functor.isZero_rightDerived_obj_injective_succ _ _ _))
    (higherDirectImageForgetIso f Λ I (q + 1))

/-- Adjunction pullback homomorphism `Ext^q_Y(M, f_* G) →+ Ext^q_X(f^* M, G)` in `Mod_Λ`. -/
@[expose] def smallEtaleExtPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
    (M : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ) :
    Ext.{u} M ((f.smallEtalePushforward (ModuleCat.{u} Λ)).obj G) q →+
      Ext.{u} ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj M) G q :=
  ((Ext.mk₀ ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).counit.app G)).postcomp _ (add_zero q)).comp
    ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapExtAddHom M _ q)

/-- **Degenerate Leray Adjunction**: if `R^{k+1} f_{*,Mod} G = 0` for all `k : ℕ`, then
`Ext^q_Y(M, f_* G) →+ Ext^q_X(f^* M, G)` is bijective for all `M` and `q : ℕ`. -/
theorem bijective_smallEtaleExtPullbackHom_of_acyclic {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] (M : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (q : ℕ) (G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (hG : ∀ k : ℕ, IsZero (((f.smallEtalePushforward (ModuleCat.{u} Λ)).rightDerived (k + 1)).obj
      G)) :
    Function.Bijective (smallEtaleExtPullbackHom f Λ M G q) :=
  bijective_extPullbackHom_of_acyclic_pt
    (pb := f.smallEtalePullback (ModuleCat.{u} Λ))
    (pf := f.smallEtalePushforward (ModuleCat.{u} Λ))
    (f.smallEtaleAdjunction (ModuleCat.{u} Λ)) M q G hG
    (smallEtaleExtPullbackHom f Λ M G q) (fun _ ↦ rfl)

/-- Canonical comparison morphism `ℤ[W] ⟶ U(Λ[W])` on the small étale site of `Y`. -/
@[expose] def freeAbToModYoneda (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ] (W : Y.Etale) :
    (freeYonedaSheafFunctor Y.smallEtaleTopology).obj W ⟶
      (forgetModSheaf Y Λ).obj ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).obj W) :=
  (freeYonedaSheafSectionsEquiv Y.smallEtaleTopology W _).symm
    (freeModuleYonedaSheafSectionsEquiv Y.smallEtaleTopology Λ W _ (𝟙 _))

/-- Canonical comparison morphism `ℤ_{Y,U} ⟶ U(R_{Y,U})` between the abelian and `Λ`-module
relative free Yoneda sheaves attached to an open immersion `j : U ↪ Y`. -/
@[expose] def freeRelAbToMod (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ] {U : Scheme.{u}}
    (j : U ⟶ Y) [IsOpenImmersion j] :
    relativeFreeYonedaSheaf Y.smallEtaleTopology
        ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)) ⟶
      (forgetModSheaf Y Λ).obj (relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ
        ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))) :=
  let jHom := (Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)
  cokernel.desc _ (freeAbToModYoneda Y Λ (Scheme.Etale.mk (𝟙 Y)) ≫
      (forgetModSheaf Y Λ).map (cokernel.π _)) (by
    apply (freeYonedaSheafSectionsEquiv Y.smallEtaleTopology (Scheme.Etale.mk j) _).injective
    rw [map_zero, ← assoc, freeYonedaSheafSectionsEquiv_naturality_right,
      freeYonedaSheafSectionsEquiv_naturality_left]
    dsimp only [freeAbToModYoneda]; rw [AddEquiv.apply_symm_apply]
    let pMod := cokernel.π ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map jHom)
    change pMod.hom.app (op (Scheme.Etale.mk j))
      (((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).obj
        (Scheme.Etale.mk (𝟙 Y))).obj.map jHom.op
        (freeModuleYonedaSheafSectionsEquiv Y.smallEtaleTopology Λ (Scheme.Etale.mk (𝟙 Y)) _
          (𝟙 _))) = 0
    rw [← freeModuleYonedaSheafSectionsEquiv_naturality_left,
      ← freeModuleYonedaSheafSectionsEquiv_naturality_right, comp_id]
    dsimp only [pMod]; rw [cokernel.condition, map_zero])

/-- Canonical comparison map `Ext^q_{Mod_Λ}(R_{Y,U}, F) →+ H^q(Y, U; U(F))`. -/
@[expose] def relativeModExtHom (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ] {U : Scheme.{u}}
    (j : U ⟶ Y) [IsOpenImmersion j] (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ) :
    Ext.{u} (relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ
        ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))) F q →+
      ((forgetModSheaf Y Λ).obj F).relativeH'
        ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)) q :=
  ((Ext.mk₀ (freeRelAbToMod Y Λ j)).precomp ((forgetModSheaf Y Λ).obj F) (zero_add q)).comp
    ((forgetModSheaf Y Λ).mapExtAddHom _ F q)

private theorem relativeModExtHom_zero_raw (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    {U : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (φ : relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ
      ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)) ⟶ F) :
    ((@Sheaf.relativeH'.zeroEquiv _ _ _ _ (IsGrothendieckAbelian.hasExt.{u} (EtAb Y))
      ((forgetModSheaf Y Λ).obj F) _ _
      ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))
      ((@Ext.mk₀ (EtAb Y) _ _ (IsGrothendieckAbelian.hasExt.{u} (EtAb Y)) _ _
          (freeRelAbToMod Y Λ j)).comp
        (@Ext.mapExactFunctor (EtMod Y Λ) _ _ (EtAb Y) _ _ (forgetModSheaf Y Λ) _ _ _
          (IsGrothendieckAbelian.hasExt.{u} (EtMod Y Λ))
          (IsGrothendieckAbelian.hasExt.{u} (EtAb Y)) _ _ _
          (@Ext.mk₀ (EtMod Y Λ) _ _ (IsGrothendieckAbelian.hasExt.{u} (EtMod Y Λ)) _ _ φ))
        (zero_add 0))).1 :
        F.obj.obj (op (Scheme.Etale.mk (𝟙 Y)))) =
      (relativeFreeModuleYonedaSheafHomEquiv Y.smallEtaleTopology Λ
        ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)) F φ).1 := by
  let jHom := (Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)
  rw [Sheaf.relativeH'.coe_zeroEquiv_apply, coe_relativeFreeModuleYonedaSheafHomEquiv_apply,
    ext_addEquiv0_precomp_mapExactFunctor_mk0
      (hC := IsGrothendieckAbelian.hasExt.{u} (EtMod Y Λ))
      (hD := IsGrothendieckAbelian.hasExt.{u} (EtAb Y))
      (forgetModSheaf Y Λ) (freeRelAbToMod Y Λ j) φ, ← assoc]
  dsimp only [freeRelAbToMod]
  rw [cokernel.π_desc, assoc, ← (forgetModSheaf Y Λ).map_comp,
    freeYonedaSheafSectionsEquiv_naturality_right]
  dsimp only [freeAbToModYoneda]
  rw [AddEquiv.apply_symm_apply]
  change ((cokernel.π ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map jHom) ≫
      φ).hom.app (op (Scheme.Etale.mk (𝟙 Y)))) _ = _
  rw [← freeModuleYonedaSheafSectionsEquiv_naturality_right, id_comp]

private theorem bijective_relativeModExtHom_zero (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    {U : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] (G : EtMod Y Λ) :
    Function.Bijective (GrothExtHom (forgetModSheaf Y Λ) (F := G) (freeRelAbToMod Y Λ j) 0) := by
  let jHom := (Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)
  let eK : ↥(AddCommGrpCat.Hom.hom (((forgetModSheaf Y Λ).obj G).obj.map jHom.op)).ker ≃
      ↥(ModuleCat.Hom.hom (G.obj.map jHom.op)).ker :=
    Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
  exact bijective_ext0_of_eq (forgetModSheaf Y Λ) (freeRelAbToMod Y Λ j)
    (relativeFreeModuleYonedaSheafHomEquiv Y.smallEtaleTopology Λ jHom G).toEquiv
    ((@Sheaf.relativeH'.zeroEquiv _ _ _ _ (IsGrothendieckAbelian.hasExt.{u} (EtAb Y))
      ((forgetModSheaf Y Λ).obj G) _ _ jHom).toEquiv.trans eK)
    (fun φ ↦ Subtype.ext (relativeModExtHom_zero_raw Y Λ j G φ))

private theorem subsingleton_relativeH'_succ_forget_of_injective (Y : Scheme.{u}) (Λ : Type u)
    [CommRing Λ] {U : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] (I : EtMod Y Λ) [Injective I]
    (k : ℕ) :
    Subsingleton (GrothExt.{u}
      (relativeFreeYonedaSheaf Y.smallEtaleTopology
        ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)))
      ((forgetModSheaf Y Λ).obj I) (k + 1)) := by
  let jHom := (Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)
  have _ : Mono jHom := ⟨fun {W} f g _ ↦ MorphismProperty.Over.Hom.ext
    ((cancel_mono j).mp (f.w.trans g.w.symm))⟩
  cases k with
  | zero =>
    refine @Sheaf.relativeH'.subsingleton_one _ _ _ _ (IsGrothendieckAbelian.hasExt.{u} (EtAb Y))
      ((forgetModSheaf Y Λ).obj I) _ _ jHom inferInstance (fun s ↦ ?_)
      (subsingleton_H'_succ_forget_of_injective Y Λ I (Scheme.Etale.mk (𝟙 Y)) 0)
    let fU := (freeModuleYonedaSheafSectionsEquiv Y.smallEtaleTopology Λ
      (Scheme.Etale.mk j) I).symm s
    let fY := Injective.factorThru fU
      ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).map jHom)
    refine ⟨freeModuleYonedaSheafSectionsEquiv Y.smallEtaleTopology Λ
      (Scheme.Etale.mk (𝟙 Y)) I fY, ?_⟩
    change I.obj.map jHom.op _ = s
    rw [← freeModuleYonedaSheafSectionsEquiv_naturality_left, Injective.comp_factorThru]
    exact (freeModuleYonedaSheafSectionsEquiv _ _ _ _).apply_symm_apply s
  | succ r =>
    exact @Sheaf.relativeH'.subsingleton_add_two _ _ _ _
      (IsGrothendieckAbelian.hasExt.{u} (EtAb Y))
      ((forgetModSheaf Y Λ).obj I) _ _ jHom inferInstance r
      (subsingleton_H'_succ_forget_of_injective Y Λ I (Scheme.Etale.mk j) r)
      (subsingleton_H'_succ_forget_of_injective Y Λ I (Scheme.Etale.mk (𝟙 Y)) (r + 1))

private structure RelModExtBox (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ] {U : Scheme.{u}}
    (j : U ⟶ Y) [IsOpenImmersion j] (F : EtMod Y Λ) (q : ℕ) where
  equiv : GrothExtEquiv
    (relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ
      ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))) F
    (relativeFreeYonedaSheaf Y.smallEtaleTopology
      ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))) ((forgetModSheaf Y Λ).obj F) q
  apply_eq : ∀ α, equiv α =
    GrothExtHom (forgetModSheaf Y Λ) (F := F) (freeRelAbToMod Y Λ j) q α

private theorem nonempty_relModExtBox (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ] {U : Scheme.{u}}
    (j : U ⟶ Y) [IsOpenImmersion j] (F : EtMod Y Λ) (q : ℕ) :
    Nonempty (RelModExtBox Y Λ j F q) :=
  let ⟨e, he⟩ := exists_grothExtPrecompEquiv (forgetModSheaf Y Λ) (freeRelAbToMod Y Λ j)
    (bijective_relativeModExtHom_zero Y Λ j)
    (fun I _ k ↦ subsingleton_relativeH'_succ_forget_of_injective Y Λ j I k) F q
  ⟨⟨e, he⟩⟩

/-- **Relative `Ext` Comparison**: for an open immersion `j : U ↪ Y` and `F : Sh(Y_ét, Mod_Λ)`,
`Ext^q_{Mod_Λ}(R_{Y,U}, F) ≃+ H^q(Y, U; U(F))`. -/
def relativeModExtAddEquiv (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ] {U : Scheme.{u}}
    (j : U ⟶ Y) [IsOpenImmersion j] (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ) :
    Ext.{u} (relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ
        ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))) F q ≃+
      ((forgetModSheaf Y Λ).obj F).relativeH'
        ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)) q :=
  (Classical.choice (nonempty_relModExtBox Y Λ j F q)).equiv

/-- Evaluation formula for `relativeModExtAddEquiv`. -/
@[simp] theorem relativeModExtAddEquiv_apply (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    {U : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ)
    (α : Ext.{u} (relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ
      ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))) F q) :
    relativeModExtAddEquiv Y Λ j F q α = relativeModExtHom Y Λ j F q α :=
  (Classical.choice (nonempty_relModExtBox Y Λ j F q)).apply_eq α

/-- Naturality of `relativeModExtAddEquiv` under postcomposition with a sheaf morphism `φ : F ⟶ G`.
-/
theorem relativeModExtAddEquiv_comp_mk0 (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    {U : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
    {F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G) (q : ℕ)
    (α : Ext.{u} (relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ
      ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))) F q) :
    relativeModExtAddEquiv Y Λ j G q (α.comp (Ext.mk₀ φ) (add_zero q)) =
      (relativeModExtAddEquiv Y Λ j F q α).comp
        (Ext.mk₀ ((forgetModSheaf Y Λ).map φ)) (add_zero q) :=
  groth_comp_mk0 (forgetModSheaf Y Λ) (freeRelAbToMod Y Λ j) φ q
    (Classical.choice (nonempty_relModExtBox Y Λ j F q)).equiv
    (Classical.choice (nonempty_relModExtBox Y Λ j G q)).equiv
    (Classical.choice (nonempty_relModExtBox Y Λ j F q)).apply_eq
    (Classical.choice (nonempty_relModExtBox Y Λ j G q)).apply_eq α

/-- Degree-`0` characterization of `relativeModExtAddEquiv`: on `Ext.mk₀ φ`, it agrees with the
underlying global section vanishing on `U` attached by `relativeFreeModuleYonedaSheafHomEquiv`. -/
theorem relativeModExtAddEquiv_zero (Y : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    {U : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (φ : relativeFreeModuleYonedaSheaf Y.smallEtaleTopology Λ
      ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)) ⟶ F) :
    ((Sheaf.relativeH'.zeroEquiv ((forgetModSheaf Y Λ).obj F)
      ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))
      (relativeModExtAddEquiv Y Λ j F 0 (Ext.mk₀ φ))).1 :
        F.obj.obj (op (Scheme.Etale.mk (𝟙 Y)))) =
      (relativeFreeModuleYonedaSheafHomEquiv Y.smallEtaleTopology Λ
        ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)) F φ).1 :=
  groth_zero_apply (forgetModSheaf Y Λ) (freeRelAbToMod Y Λ j)
    (Classical.choice (nonempty_relModExtBox Y Λ j F 0)).equiv
    (Classical.choice (nonempty_relModExtBox Y Λ j F 0)).apply_eq
    (fun x ↦ ((@Sheaf.relativeH'.zeroEquiv _ _ _ _ (IsGrothendieckAbelian.hasExt.{u} (EtAb Y))
      ((forgetModSheaf Y Λ).obj F) _ _
      ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)) x).1 :
        F.obj.obj (op (Scheme.Etale.mk (𝟙 Y)))))
    φ _ (relativeModExtHom_zero_raw Y Λ j F φ)

private theorem freeYoneda_relMod_comp_eq {U Z Y : Scheme.{u}} (j : U ⟶ Y) (i : Z ⟶ Y)
    [IsOpenImmersion j] [IsClosedImmersion i] (hcompl : Set.range j = (Set.range i)ᶜ)
    (Λ : Type u) [CommRing Λ] :
    (Scheme.Etale.mkIdTerminal Y).freeYonedaSheafIsoConstant.inv ≫
        cokernel.π ((freeYonedaSheafFunctor Y.smallEtaleTopology).map
          ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))) ≫
        freeRelAbToMod Y Λ j ≫
        (forgetModSheaf Y Λ).map (relativeFreeModIsoClosedPushforward j i hcompl Λ).hom =
      constantIntToForgetUnit Y Λ ≫ (forgetModSheaf Y Λ).map (closedPushforwardUnitHom i Λ) := by
  let T := Scheme.Etale.mk (𝟙 Y); let hT := Scheme.Etale.mkIdTerminal Y
  let jHom := hT.from (Scheme.Etale.mk j); let UY := forgetModSheaf Y Λ
  let eTop := freeModYonedaTerminalIso Y Λ
  have hcomp_base : hT.freeYonedaSheafIsoConstant.inv ≫ freeAbToModYoneda Y Λ T =
      constantIntToForgetUnit Y Λ ≫ UY.map eTop.inv := by
    let eC := (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u} hT).homEquiv
      (.of (ULift.{u} ℤ)) (UY.obj ((freeModuleYonedaSheafFunctor Y.smallEtaleTopology Λ).obj T))
    apply eC.injective; apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
    rw [hT.freeYonedaSheafSectionsEquiv_inv_comp]
    have hL : freeYonedaSheafSectionsEquiv Y.smallEtaleTopology T _ (freeAbToModYoneda Y Λ T) =
        freeModuleYonedaSheafSectionsEquiv Y.smallEtaleTopology Λ T _ (𝟙 _) :=
      (freeYonedaSheafSectionsEquiv Y.smallEtaleTopology T _).apply_symm_apply _
    rw [hL, ← freeModYonedaTerminalIso_inv_unitSection Y Λ]
    have htri := (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).homEquiv_unit
      _ _ (constantIntToForgetUnit Y Λ)
    have htri_val : (((sheafificationAdjunction Y.smallEtaleTopology
        AddCommGrpCat.{u}).homEquiv _ _) (constantIntToForgetUnit Y Λ)).app (op T)
        (ULift.up 1) = modUnitGlobalSection Y Λ := by
      let P0 : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
        (Functor.const Y.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
      change (((sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).homEquiv P0 _)
          (((sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).homEquiv P0 _).symm
            _)).app (op T) (ULift.up (1 : ℤ)) = _
      rw [Equiv.apply_symm_apply]
      exact congrArg _ (Int.cast_one (R := Λ))
    have happ : (((toSheafify Y.smallEtaleTopology _).app (op T) ≫
        (constantIntToForgetUnit Y Λ).hom.app (op T)) (ULift.up 1)) = modUnitGlobalSection Y Λ :=
      (ConcreteCategory.congr_hom
        (congrArg (fun τ : (Functor.const Y.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
          (UY.obj (𝟙_ _)).obj ↦ τ.app (op T)) htri.symm)
        (ULift.up 1)).trans htri_val
    change _ = (UY.map eTop.inv).hom.app (op T)
      (((toSheafify Y.smallEtaleTopology _).app (op T) ≫
        (constantIntToForgetUnit Y Λ).hom.app (op T)) (ULift.up 1))
    rw [happ]; rfl
  rw [← assoc (cokernel.π _)]; dsimp only [freeRelAbToMod]
  rw [cokernel.π_desc, assoc, ← UY.map_comp,
    cokernel_pi_comp_relativeFreeModIsoClosedPushforward_hom,
    ← assoc hT.freeYonedaSheafIsoConstant.inv, hcomp_base, assoc]
  dsimp only [eTop]
  rw [← UY.map_comp, Iso.inv_hom_id_assoc]

/-- Under `relativeModExtAddEquiv` and `relativeFreeModIsoClosedPushforward`, the pair map
`relativeH'.toH'` corresponds to precomposition with `closedPushforwardUnitHom` via
`forgetModuleExtAddEquiv`. -/
theorem cohomologyPresheafObjIsoH_toH'_relativeModExtAddEquiv {U Z Y : Scheme.{u}} (j : U ⟶ Y)
    (i : Z ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion i] (hcompl : Set.range j = (Set.range i)ᶜ)
    (Λ : Type u) [CommRing Λ] (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ)
    (α : Ext.{u} ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj
      (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)))) F q) :
    (((forgetModSheaf Y Λ).obj F).cohomologyPresheafObjIsoH q (Scheme.Etale.mkIdTerminal Y)).hom
        (Sheaf.relativeH'.toH' ((forgetModSheaf Y Λ).obj F)
          ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)) q
          (relativeModExtAddEquiv Y Λ j F q
            ((Ext.mk₀ (relativeFreeModIsoClosedPushforward j i hcompl Λ).hom).comp α
              (zero_add q)))) =
      forgetModuleExtAddEquiv Y Λ F q
        ((Ext.mk₀ (closedPushforwardUnitHom i Λ)).comp α (zero_add q)) :=
  ext_four_precomp_mapExactFunctor_eq (forgetModSheaf Y Λ)
    (Scheme.Etale.mkIdTerminal Y).freeYonedaSheafIsoConstant.inv
    (cokernel.π ((freeYonedaSheafFunctor Y.smallEtaleTopology).map
      ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j))))
    (freeRelAbToMod Y Λ j) (relativeFreeModIsoClosedPushforward j i hcompl Λ).hom
    (constantIntToForgetUnit Y Λ) (closedPushforwardUnitHom i Λ)
    (freeYoneda_relMod_comp_eq j i hcompl Λ) q α _ _ _ _
    (Sheaf.cohomologyPresheafObjIsoH_hom_apply ((forgetModSheaf Y Λ).obj F) q
      (Scheme.Etale.mkIdTerminal Y) _)
    (Sheaf.relativeH'.H'AddEquivExt_toH' ((forgetModSheaf Y Λ).obj F)
      ((Scheme.Etale.mkIdTerminal Y).from (Scheme.Etale.mk j)) _)
    (relativeModExtAddEquiv_apply Y Λ j F q _)
    (forgetModuleExtAddEquiv_apply Y Λ F q _)

end DerivedPushforwardAndRelativeExt

end PaperLib
