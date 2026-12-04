module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.CokernelBound

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ProjOkaCoherence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectiveCoherence
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Case B Pullback Vanishing for Localized Cokernel Components

Proves `valSnapperSheaf_locComp_pullback_eq_zero_of_target_trdeg_lt`: on a projective flat
model `𝒴` over `Spec (𝒪_K)` with a model morphism `ψ : 𝒴 ⟶ 𝒳` over `Spec (𝒪_K)`,
if `η` is a top special-fiber point of `𝒴` whose image `ψ η` has special-fiber transcendence
degree strictly less than `Y.varietyDim K`, then `valSnapperSheaf` of any localized component
`locComp M F 𝒬` at `η` vanishes on all pullbacks `(InvertibleSheaf.pullback ψ).obj (ℒs i)`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry PaperLib.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre AlgebraicGeometry.ValLength
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentEval AlgebraicGeometry.ValComponentExact
open AlgebraicGeometry.CokernelSnapper AlgebraicGeometry.ValEvaluation
open AlgebraicGeometry.CokernelEval AlgebraicGeometry.CokernelBound
open scoped BigOperators TensorProduct ZeroObject

namespace AlgebraicGeometry.CokernelCaseB

section CaseB

private noncomputable def mapFinPower {𝒳 : Scheme.{u}} [HasFiniteBiproducts 𝒳.Modules]
    {A B : 𝒳.Modules} (p : A ⟶ B) :
    ∀ r : ℕ, finPowerSheaf A r ⟶ finPowerSheaf B r
  | 0 => (eqToIso (finPowerSheaf_zero A)).hom ≫ (eqToIso (finPowerSheaf_zero B)).inv
  | r + 1 =>
    (eqToIso (finPowerSheaf_succ A r)).hom ≫
      biprod.map p (mapFinPower p r) ≫
      (eqToIso (finPowerSheaf_succ B r)).inv

private lemma epi_mapFinPower {𝒳 : Scheme.{u}} [HasFiniteBiproducts 𝒳.Modules]
    {A B : 𝒳.Modules} (p : A ⟶ B) [Epi p] :
    ∀ r : ℕ, Epi (mapFinPower p r)
  | 0 => by
    dsimp only [mapFinPower]
    exact epi_comp _ _
  | r + 1 => by
    have _ := epi_mapFinPower p r
    dsimp only [mapFinPower]
    infer_instance

private lemma exists_factor_finPower_cokernel {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] [HasFiniteBiproducts 𝒳.Modules] (L : InvertibleSheaf 𝒳) {c : R}
    {fN : (InvertibleSheaf.trivial 𝒳).obj ⟶ (InvertibleSheaf.trivial 𝒳).obj}
    (hfN : fN = (InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 c)) [Mono fN]
    (𝒬 : 𝒳.Modules)
    (hkill : 𝒬.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 c) = 0) :
    let eL : L.obj ⊗ (InvertibleSheaf.trivial 𝒳).obj ≅ L.obj :=
      (MonoidalCategory.whiskerLeftIso L.obj (InvertibleSheaf.trivialObjIsoUnit 𝒳)) ≪≫
        ρ_ L.obj
    let pL : L.obj ⟶ L.obj ⊗ cokernel fN := eL.inv ≫ (L.obj ◁ cokernel.π fN)
    ∀ (r : ℕ) (g : finPowerSheaf L.obj r ⟶ 𝒬),
      ∃ g' : finPowerSheaf (L.obj ⊗ cokernel fN) r ⟶ 𝒬, mapFinPower pL r ≫ g' = g := by
  intro eL pL r
  induction r with
  | zero =>
    intro g
    refine ⟨0, ?_⟩
    rw [Limits.comp_zero]
    exact (Limits.zero_of_source_iso_zero g (eqToIso (finPowerSheaf_zero L.obj))).symm
  | succ r ih =>
    intro g
    let eA := eqToIso (finPowerSheaf_succ L.obj r)
    let eB := eqToIso (finPowerSheaf_succ (L.obj ⊗ cokernel fN) r)
    let g₁ : L.obj ⟶ 𝒬 := biprod.inl ≫ eA.inv ≫ g
    let g₂ : finPowerSheaf L.obj r ⟶ 𝒬 := biprod.inr ≫ eA.inv ≫ g
    obtain ⟨g₂', hg₂'⟩ := ih g₂
    have hsmul : (L.obj ◁ fN) ≫ eL.hom =
        eL.hom ≫ L.obj.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 c) := by
      rw [hfN, ← globalSectionsSmul_tensor_eq_whiskerLeft L.obj (InvertibleSheaf.trivial 𝒳).obj
        (Scheme.Modules.baseRingToGlobalSections R 𝒳 c)]
      exact Scheme.Modules.globalSectionsSmul_naturality eL.hom _
    have hzero : (L.obj ◁ fN) ≫ eL.hom ≫ g₁ = 0 := by
      rw [← Category.assoc, hsmul, Category.assoc,
        Scheme.Modules.globalSectionsSmul_naturality g₁, hkill, Limits.comp_zero,
        Limits.comp_zero]
    let g₁' : L.obj ⊗ cokernel fN ⟶ 𝒬 :=
      (cokernelWhiskerLeftIsoEval L fN).inv ≫ cokernel.desc (L.obj ◁ fN) (eL.hom ≫ g₁) hzero
    have hg₁' : pL ≫ g₁' = g₁ := by
      have hfac : (L.obj ◁ cokernel.π fN) ≫ (cokernelWhiskerLeftIsoEval L fN).inv =
          cokernel.π (L.obj ◁ fN) :=
        cokernelWhiskerLeftIsoEval_inv_fac L fN
      dsimp only [pL, g₁']
      rw [← Category.assoc, Category.assoc eL.inv, hfac, Category.assoc,
        cokernel.π_desc, ← Category.assoc, eL.inv_hom_id, Category.id_comp]
    refine ⟨eB.hom ≫ biprod.desc g₁' g₂', ?_⟩
    dsimp only [mapFinPower]
    rw [Category.assoc, Category.assoc, eB.inv_hom_id_assoc, ← Iso.eq_inv_comp]
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_map_assoc, biprod.inl_desc, hg₁']
    · rw [biprod.inr_map_assoc, biprod.inr_desc, hg₂']

private lemma stalkMapLinear_multSectionMor_finPower_eq_zero {𝒳 : Scheme.{u}}
    [HasFiniteBiproducts 𝒳.Modules] (x : 𝒳) (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤))
    (Q : 𝒳.Modules) (hQ : stalkMapLinear x (multSectionMor M F Q) = 0) :
    ∀ r : ℕ, stalkMapLinear x (multSectionMor M F (finPowerSheaf Q r)) = 0
  | 0 => by
    ext w
    have h0 : 𝟙 (finPowerSheaf Q 0) = 0 :=
      Limits.zero_of_source_iso_zero _ (eqToIso (finPowerSheaf_zero Q))
    have hfac : multSectionMor M F (finPowerSheaf Q 0) =
        multSectionMor M F (finPowerSheaf Q 0) ≫ 𝟙 (finPowerSheaf Q 0) :=
      (Category.comp_id _).symm
    rw [hfac, h0, Limits.comp_zero, stalkMapLinear_zero, LinearMap.zero_apply]
  | r + 1 => by
    have ih := stalkMapLinear_multSectionMor_finPower_eq_zero x M F Q hQ r
    let eQ := eqToIso (finPowerSheaf_succ Q r)
    let S_bp : ShortComplex 𝒳.Modules :=
      ShortComplex.mk (biprod.inl : Q ⟶ Q ⊞ finPowerSheaf Q r) biprod.snd biprod.inl_snd
    have hS_bp : S_bp.ShortExact :=
      { exact := (ShortComplex.Splitting.ofHasBinaryBiproduct Q (finPowerSheaf Q r)).exact
        mono_f := inferInstance
        epi_g := inferInstance }
    ext z
    let z' := stalkMapLinear x eQ.hom
      (stalkMapLinear x (multSectionMor M F (finPowerSheaf Q (r + 1))) z)
    have hz'_eq : z' = stalkMapLinear x (multSectionMor M F (Q ⊞ finPowerSheaf Q r))
        (stalkMapLinear x (M.dual.obj ◁ eQ.hom) z) := by
      dsimp only [z']
      rw [← LinearMap.comp_apply, stalkMapLinear_comp, ← multSectionMor_naturality,
        ← stalkMapLinear_comp, LinearMap.comp_apply]
    have h_snd : stalkMapLinear x biprod.snd z' = 0 := by
      rw [hz'_eq, ← LinearMap.comp_apply, stalkMapLinear_comp, ← multSectionMor_naturality,
        ← stalkMapLinear_comp, LinearMap.comp_apply, ih, LinearMap.zero_apply]
    obtain ⟨q, hq⟩ := (stalkMapLinear_exact_of_shortExact x hS_bp z').mp h_snd
    have h_fst : stalkMapLinear x biprod.fst z' = 0 := by
      rw [hz'_eq, ← LinearMap.comp_apply, stalkMapLinear_comp, ← multSectionMor_naturality,
        ← stalkMapLinear_comp, LinearMap.comp_apply, hQ, LinearMap.zero_apply]
    have hq0 : q = 0 := by
      have h1 : stalkMapLinear x (biprod.fst : Q ⊞ finPowerSheaf Q r ⟶ Q)
          (stalkMapLinear x (biprod.inl : Q ⟶ Q ⊞ finPowerSheaf Q r) q) = q := by
        rw [← LinearMap.comp_apply, stalkMapLinear_comp, biprod.inl_fst, stalkMapLinear_id]
        rfl
      rw [hq, h_fst] at h1
      exact h1.symm
    have hz'0 : z' = 0 := by rw [← hq, hq0, map_zero]
    have hcancel := congrArg (stalkMapLinear x eQ.inv) hz'0
    rw [← LinearMap.comp_apply, stalkMapLinear_comp, eQ.hom_inv_id, stalkMapLinear_id,
      map_zero] at hcancel
    exact hcancel

private lemma stalkMapLinear_multSectionMor_tensorLeft_zero {𝒳 : Scheme.{u}} (x : 𝒳)
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤)) (L : InvertibleSheaf 𝒳)
    (𝒬 : 𝒳.Modules) [𝒬.IsQuasicoherent]
    (h : stalkMapLinear x (multSectionMor M F 𝒬) = 0) :
    stalkMapLinear x (multSectionMor M F (L.obj ⊗ 𝒬)) = 0 := by
  have _ : (L.obj ⊗ locComp M F 𝒬).IsQuasicoherent := inferInstance
  have _ : Subsingleton ((locComp M F 𝒬).presheaf.stalk x) :=
    stalkMapLinear_locComp_subsingleton x M F 𝒬 h
  let iso := L.obj.tensorUnderlyingIso (locComp M F 𝒬) ≪≫
    (SheafOfModules.tensorProductIso 𝒳.sheaf L.obj (locComp M F 𝒬)).symm
  let e₁ := (stalkLinearEquivOfIso x iso).toEquiv
  let e₂ := (SheafOfModules.tensorStalkEquiv 𝒳.sheaf L.obj (locComp M F 𝒬) x).toEquiv
  have _ : Subsingleton ((L.obj ⊗ locComp M F 𝒬).presheaf.stalk x) := by
    let e := e₁.trans e₂
    refine ⟨fun a b ↦ e.injective ?_⟩
    have hz : ∀ t : (L.obj.presheaf.stalk x) ⊗[𝒳.presheaf.stalk x]
        (locComp M F 𝒬).presheaf.stalk x, t = 0 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul _ b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
      | add _ _ ha hb => rw [ha, hb, add_zero]
    exact (hz (e a)).trans (hz (e b)).symm
  have eLoc := locCompTensorIso M F L 𝒬
  have _ : Subsingleton ((locComp M F (L.obj ⊗ 𝒬)).presheaf.stalk x) :=
    (stalkMapLinear_injective_of_mono x eLoc.hom).subsingleton
  ext z
  change (stalkMapLinear x (multSectionMor M F (L.obj ⊗ 𝒬))) z = 0
  have hfac : multSectionMor M F (L.obj ⊗ 𝒬) =
      Abelian.factorThruImage (multSectionMor M F (L.obj ⊗ 𝒬)) ≫
        Abelian.image.ι (multSectionMor M F (L.obj ⊗ 𝒬)) := (Abelian.image.fac _).symm
  rw [hfac, ← stalkMapLinear_comp]
  have h0 :
      stalkMapLinear x (Abelian.factorThruImage (multSectionMor M F (L.obj ⊗ 𝒬))) z = 0 :=
    Subsingleton.elim _ _
  simp only [LinearMap.comp_apply, h0, map_zero]

private lemma isBaseTorsion_finPowerSheaf {R : Type u} [CommRing R] [IsDomain R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] [HasFiniteBiproducts 𝒳.Modules]
    {Q : 𝒳.Modules} (htQ : IsBaseTorsion R 𝒳 Q) :
    ∀ r : ℕ, IsBaseTorsion R 𝒳 (finPowerSheaf Q r)
  | 0 => ⟨1, one_ne_zero, by
    have hz : 𝟙 (finPowerSheaf Q 0) = 0 :=
      Limits.zero_of_source_iso_zero _ (eqToIso (finPowerSheaf_zero Q))
    rw [← Category.comp_id ((finPowerSheaf Q 0).globalSectionsSmul _), hz, Limits.comp_zero]⟩
  | r + 1 =>
    isBaseTorsion_of_iso (eqToIso (finPowerSheaf_succ Q r)).symm
      (isBaseTorsion_biprod_eval htQ (isBaseTorsion_finPowerSheaf htQ r))

private lemma valSnapperSheaf_locComp_finPowerSheaf_eq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤))
    (ξ : topSpecialFiberPoints K X 𝒳 h𝒳) (hξ_nv : ξ.1 ∈ M.obj.nonvanishingLocus F)
    (Q : 𝒳.Modules) [Q.IsCoherent]
    (htQ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 Q)
    (hηQ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F Q) = 0)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    ∀ (r : ℕ) [HasFiniteBiproducts 𝒳.Modules],
      let R := NormedField.valuationSubring K
      let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
      let _ : (finPowerSheaf Q r).IsCoherent := isCoherent_finPowerSheaf Q r
      let _ : (locComp M F (finPowerSheaf Q r)).IsCoherent :=
        isCoherent_locComp M F (finPowerSheaf Q r)
      let _ : (locComp M F Q).IsCoherent := isCoherent_locComp M F Q
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (finPowerSheaf Q r))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _)
            (isBaseTorsion_finPowerSheaf htQ r)) ℒs =
        (r : ℝ) * valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F Q)
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) htQ) ℒs
  | 0 => by
    intro _ _ _ _ _
    have hsub_loc : Subsingleton ((locComp M F (finPowerSheaf Q 0)).presheaf.stalk ξ.1) := by
      have _ : Subsingleton ((finPowerSheaf Q 0).presheaf.stalk ξ.1) := by
        have h0 : 𝟙 (finPowerSheaf Q 0) = 0 :=
          Limits.zero_of_source_iso_zero _ (eqToIso (finPowerSheaf_zero Q))
        refine ⟨fun a b ↦ ?_⟩
        have ha : stalkMapLinear ξ.1 (𝟙 (finPowerSheaf Q 0)) a = 0 := by
          rw [h0, stalkMapLinear_zero, LinearMap.zero_apply]
        have hb : stalkMapLinear ξ.1 (𝟙 (finPowerSheaf Q 0)) b = 0 := by
          rw [h0, stalkMapLinear_zero, LinearMap.zero_apply]
        rw [stalkMapLinear_id] at ha hb
        exact ha.trans hb.symm
      exact (stalkMapLinear_injective_of_mono ξ.1 (Abelian.image.ι _)).subsingleton
    have hdim : topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K)
          (locComp M F (finPowerSheaf Q 0)) :
          Set (specialFiber (NormedField.valuationSubring K) 𝒳)) <
        (X.varietyDim K : WithBot ℕ∞) := by
      refine topologicalKrullDim_lt_of_miss_topSpecialFiberPoints h𝒳 _ fun z hz hm ↦ ?_
      let η : topSpecialFiberPoints K X 𝒳 h𝒳 := ⟨specialFiberFst _ 𝒳 z, hm⟩
      by_cases hη : η = ξ
      · rw [← hη] at hsub_loc
        exact not_nontrivial_iff_subsingleton.mpr hsub_loc hz
      · have h0 : stalkMapLinear η.1 (multSectionMor M F (finPowerSheaf Q 0)) = 0 :=
          stalkMapLinear_multSectionMor_finPower_eq_zero η.1 M F Q (hηQ η hη) 0
        exact not_nontrivial_iff_subsingleton.mpr
          (stalkMapLinear_locComp_subsingleton η.1 M F (finPowerSheaf Q 0) h0) hz
    rw [valSnapperSheaf_eq_zero_of_dim_lt K 𝒳 (X.varietyDim K) _ _ ℒs hdim, Nat.cast_zero,
      zero_mul]
  | r + 1 => by
    intro R _ _ _ _
    have _ : (finPowerSheaf Q r).IsCoherent := isCoherent_finPowerSheaf Q r
    have _ : (locComp M F (finPowerSheaf Q r)).IsCoherent :=
      isCoherent_locComp M F (finPowerSheaf Q r)
    have _ : (Q ⊞ finPowerSheaf Q r).IsCoherent := inferInstance
    have _ : (locComp M F (Q ⊞ finPowerSheaf Q r)).IsCoherent :=
      isCoherent_locComp M F (Q ⊞ finPowerSheaf Q r)
    have ih := valSnapperSheaf_locComp_finPowerSheaf_eq h𝒳 M F ξ hξ_nv Q htQ hηQ ℒs r
    have hη_r : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
        stalkMapLinear η.1 (multSectionMor M F (finPowerSheaf Q r)) = 0 := fun η hne ↦
      stalkMapLinear_multSectionMor_finPower_eq_zero η.1 M F Q (hηQ η hne) r
    have hη_succ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
        stalkMapLinear η.1 (multSectionMor M F (finPowerSheaf Q (r + 1))) = 0 := fun η hne ↦
      stalkMapLinear_multSectionMor_finPower_eq_zero η.1 M F Q (hηQ η hne) (r + 1)
    let eQ := eqToIso (finPowerSheaf_succ Q r)
    have hη_bp : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
        stalkMapLinear η.1 (multSectionMor M F (Q ⊞ finPowerSheaf Q r)) = 0 := fun η hne ↦
      stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M F eQ.inv (hη_succ η hne)
    let S_bp : ShortComplex 𝒳.Modules :=
      ShortComplex.mk (biprod.inl : Q ⟶ Q ⊞ finPowerSheaf Q r) biprod.snd biprod.inl_snd
    have hS_bp : S_bp.ShortExact :=
      { exact := (ShortComplex.Splitting.ofHasBinaryBiproduct Q (finPowerSheaf Q r)).exact
        mono_f := inferInstance
        epi_g := inferInstance }
    have hcongr_bp := valSnapperSheaf_locComp_congr_of_stalk_bijective h𝒳 M F ξ hξ_nv
      (isBaseTorsion_finPowerSheaf htQ (r + 1))
      (isBaseTorsion_biprod_eval htQ (isBaseTorsion_finPowerSheaf htQ r))
      hη_succ hη_bp eQ.hom
      ⟨fun a b hab ↦ by
        have := congrArg (stalkMapLinear ξ.1 eQ.inv) hab
        change (stalkMapLinear ξ.1 eQ.inv ∘ₗ stalkMapLinear ξ.1 eQ.hom) a =
          (stalkMapLinear ξ.1 eQ.inv ∘ₗ stalkMapLinear ξ.1 eQ.hom) b at this
        rwa [stalkMapLinear_comp, eQ.hom_inv_id, stalkMapLinear_id] at this,
      fun y ↦ ⟨stalkMapLinear ξ.1 eQ.inv y, by
        change (stalkMapLinear ξ.1 eQ.hom ∘ₗ stalkMapLinear ξ.1 eQ.inv) y = y
        rw [stalkMapLinear_comp, eQ.inv_hom_id, stalkMapLinear_id]; rfl⟩⟩ ℒs
    have hadd := valSnapperSheaf_locComp_add_of_shortExact h𝒳 M F ξ hξ_nv hS_bp
      htQ (isBaseTorsion_biprod_eval htQ (isBaseTorsion_finPowerSheaf htQ r))
      (isBaseTorsion_finPowerSheaf htQ r) hηQ hη_bp hη_r ℒs
    rw [hcongr_bp, hadd, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- **Case B** vanishing for `valSnapperSheaf` of a localized component on a model `𝒴` over
`ψ : 𝒴 ⟶ 𝒳` whenever `ψ η` has special-fiber transcendence degree strictly less than
`Y.varietyDim K`. -/
theorem valSnapperSheaf_locComp_pullback_eq_zero_of_target_trdeg_lt
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X Y 𝒳 𝒴 : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral Y] [IsIntegral 𝒴]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    (hProjY : 𝒴.IsProjectiveOver (NormedField.valuationSubring K))
    {j𝒳 : X ⟶ 𝒳} {j𝒴 : Y ⟶ 𝒴}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j𝒳) (h𝒴 : IsProperFlatModelOver K Y 𝒴 j𝒴)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    [Flat (𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (ψ : 𝒴 ⟶ 𝒳) (hψ_over : ψ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (η : topSpecialFiberPoints K Y 𝒴 h𝒴)
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (ψ η.1) =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField (ψ η.1)) < (Y.varietyDim K : Cardinal))
    (𝒬 : 𝒴.Modules) [𝒬.IsCoherent]
    (ht𝒬 : IsBaseTorsion (NormedField.valuationSubring K) 𝒴 𝒬)
    (M : InvertibleSheaf 𝒴) (F : Γ(M.obj, ⊤)) (hη_nv : η.1 ∈ M.obj.nonvanishingLocus F)
    (hη_zero : ∀ η' : topSpecialFiberPoints K Y 𝒴 h𝒴, η' ≠ η →
      stalkMapLinear η'.1 (multSectionMor M F 𝒬) = 0)
    (ℒs : Fin (Y.varietyDim K) → InvertibleSheaf 𝒳) :
    let R := NormedField.valuationSubring K
    let _ : 𝒴.IsOkaCoherent :=
      let _ := hProjY; isOkaCoherent_of_isProjective_flat (R := R)
    let _ : (locComp M F 𝒬).IsCoherent := isCoherent_locComp M F 𝒬
    valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp M F 𝒬)
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬)
      (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i)) = 0 := by
  intro R _ _
  let _ := hProjY
  let _ : HasFiniteBiproducts 𝒴.Modules := .of_hasFiniteProducts
  let d := Y.varietyDim K
  let B₁ : (Fin d → InvertibleSheaf 𝒳) → ℝ := fun ℳs ↦
    valSnapperSheaf K 𝒴 d (locComp M F 𝒬)
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬)
      (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℳs i))
  let B₂ : (Fin d → InvertibleSheaf 𝒳) → ℝ := fun _ ↦ 0
  have hdim_Y : topologicalKrullDim (specialFiberSupport R (locComp M F 𝒬) :
        Set (specialFiber R 𝒴)) ≤ (d : WithBot ℕ∞) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le).trans
      (topologicalKrullDim_specialFiber_le K h𝒴
        (specialFiberFst R 𝒴) (IsPullback.of_hasPullback _ _))
  have hcongr₁ : ∀ ℳs ℳs' : Fin d → InvertibleSheaf 𝒳,
      (∀ i, LineBundleClass.mk (ℳs i) = LineBundleClass.mk (ℳs' i)) →
        B₁ ℳs = B₁ ℳs' :=
    fun _ _ h ↦ valSnapperSheaf_congr_mk K 𝒴 d (locComp M F 𝒬) _ fun i ↦ by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, h i]
  have hperm₁ : ∀ (σ : Equiv.Perm (Fin d)) (ℳs : Fin d → InvertibleSheaf 𝒳),
      B₁ (ℳs ∘ ⇑σ) = B₁ ℳs :=
    fun σ ℳs ↦ valSnapperSheaf_perm K 𝒴 (locComp M F 𝒬) _ σ
      (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℳs i))
  have hadd₁ : ∀ (ℳs : Fin d → InvertibleSheaf 𝒳) (i : Fin d)
      (A B : InvertibleSheaf 𝒳),
      B₁ (Function.update ℳs i (A.tensorProduct B)) =
        B₁ (Function.update ℳs i A) + B₁ (Function.update ℳs i B) := by
    intro ℳs i A B
    let htloc := isBaseTorsion_sub_mono_eval (Abelian.image.ι (multSectionMor M F 𝒬)) ht𝒬
    have hupd_tp :
        valSnapperSheaf K 𝒴 d (locComp M F 𝒬) htloc
            (fun j ↦ (InvertibleSheaf.pullback ψ).obj
              (Function.update ℳs i (A.tensorProduct B) j)) =
          valSnapperSheaf K 𝒴 d (locComp M F 𝒬) htloc
            (Function.update (fun j ↦ (InvertibleSheaf.pullback ψ).obj (ℳs j)) i
              (((InvertibleSheaf.pullback ψ).obj A).tensorProduct
                ((InvertibleSheaf.pullback ψ).obj B))) := by
      refine valSnapperSheaf_congr_mk K 𝒴 d (locComp M F 𝒬) htloc fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, ← LineBundleClass.pullback_mk,
          ← LineBundleClass.pullbackHom_apply, LineBundleClass.mk_tensorProduct, map_mul]
      · simp only [Function.update_of_ne hj]
    have hupd_A :
        valSnapperSheaf K 𝒴 d (locComp M F 𝒬) htloc
            (fun j ↦ (InvertibleSheaf.pullback ψ).obj (Function.update ℳs i A j)) =
          valSnapperSheaf K 𝒴 d (locComp M F 𝒬) htloc
            (Function.update (fun j ↦ (InvertibleSheaf.pullback ψ).obj (ℳs j)) i
              ((InvertibleSheaf.pullback ψ).obj A)) := by
      refine valSnapperSheaf_congr_mk K 𝒴 d (locComp M F 𝒬) htloc fun j ↦ ?_
      by_cases hj : j = i <;> simp [hj]
    have hupd_B :
        valSnapperSheaf K 𝒴 d (locComp M F 𝒬) htloc
            (fun j ↦ (InvertibleSheaf.pullback ψ).obj (Function.update ℳs i B j)) =
          valSnapperSheaf K 𝒴 d (locComp M F 𝒬) htloc
            (Function.update (fun j ↦ (InvertibleSheaf.pullback ψ).obj (ℳs j)) i
              ((InvertibleSheaf.pullback ψ).obj B)) := by
      refine valSnapperSheaf_congr_mk K 𝒴 d (locComp M F 𝒬) htloc fun j ↦ ?_
      by_cases hj : j = i <;> simp [hj]
    dsimp only [B₁]
    rw [hupd_tp, hupd_A, hupd_B]
    exact valSnapperSheaf_update_tensorProduct K 𝒴 (locComp M F 𝒬) htloc hdim_Y _ i _ _
  have htriv₁ : ∀ (ℳs : Fin d → InvertibleSheaf 𝒳) (i : Fin d),
      B₁ (Function.update ℳs i (InvertibleSheaf.trivial 𝒳)) = 0 := by
    intro ℳs i
    let htloc := isBaseTorsion_sub_mono_eval (Abelian.image.ι (multSectionMor M F 𝒬)) ht𝒬
    have hupd_tr :
        valSnapperSheaf K 𝒴 d (locComp M F 𝒬) htloc
            (fun j ↦ (InvertibleSheaf.pullback ψ).obj
              (Function.update ℳs i (InvertibleSheaf.trivial 𝒳) j)) =
          valSnapperSheaf K 𝒴 d (locComp M F 𝒬) htloc
            (Function.update (fun j ↦ (InvertibleSheaf.pullback ψ).obj (ℳs j)) i
              (InvertibleSheaf.trivial 𝒴)) := by
      refine valSnapperSheaf_congr_mk K 𝒴 d (locComp M F 𝒬) htloc fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, ← LineBundleClass.pullback_mk,
          ← LineBundleClass.pullbackHom_apply, LineBundleClass.mk_trivial, map_one]
      · simp only [Function.update_of_ne hj]
    dsimp only [B₁]
    rw [hupd_tr]
    exact valSnapperSheaf_update_trivial K 𝒴 d (locComp M F 𝒬) htloc _ i
  have hdiag : ∀ H : InvertibleSheaf 𝒳, H.IsVeryAmple R →
      B₁ (fun _ ↦ H) = B₂ (fun _ ↦ H) := by
    intro H hH
    dsimp only [B₁, B₂]
    let H' : InvertibleSheaf 𝒴 := (InvertibleSheaf.pullback ψ).obj H
    have hH_gg : H.IsGloballyGenerated := hH.isGloballyGenerated
    have hH'_gg : H'.IsGloballyGenerated := by
      rw [InvertibleSheaf.isGloballyGenerated_iff] at hH_gg ⊢
      intro y
      obtain ⟨s, hs⟩ := hH_gg (ψ y)
      let t : Γ(H'.obj, ⊤) := ψ.pullbackSections H.obj ⊤ s
      have ht_eq : H'.obj.nonvanishingLocus t = ψ ⁻¹ᵁ H.obj.nonvanishingLocus s :=
        InvertibleSheaf.nonvanishingLocus_pullbackSections ψ H ⊤ s
      refine ⟨t, ?_⟩
      rw [ht_eq]
      exact hs
    have hdim_sf : topologicalKrullDim (specialFiber R 𝒴) < ((d + 1 : ℕ) : WithBot ℕ∞) :=
      lt_of_le_of_lt (topologicalKrullDim_specialFiber_le K h𝒴
          (specialFiberFst R 𝒴) (IsPullback.of_hasPullback _ _))
        (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d)))
    have h_nonneg : 0 ≤ valSnapperSheaf K 𝒴 d (locComp M F 𝒬)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬) (fun _ ↦ H') :=
      valSnapperSheaf_nonneg_of_isGloballyGenerated K 𝒴 d hdim_sf (locComp M F 𝒬) _ H' hH'_gg
    obtain ⟨π, hπ0, hπ1⟩ := exists_pseudoUniformizer_gp K
    obtain ⟨N, hN, hkill⟩ := isBaseTorsion_implies_kill_pow ht𝒬 hπ0 hπ1
    let fN := (InvertibleSheaf.trivial 𝒴).obj.globalSectionsSmul
      ((Scheme.Modules.baseRingToGlobalSections R 𝒴 π) ^ N)
    have hfN_eq : fN = (InvertibleSheaf.trivial 𝒴).obj.globalSectionsSmul
        (Scheme.Modules.baseRingToGlobalSections R 𝒴 (π ^ N)) := by
      simp only [fN, map_pow]
    have hN0 : π ^ N ≠ 0 := fun h ↦ hπ0 (eq_zero_of_pow_eq_zero (congrArg Subtype.val h))
    have _ : Mono fN := by
      rw [hfN_eq]
      exact mono_globalSectionsSmul_of_invertible (InvertibleSheaf.trivial 𝒴) hN0
    have _ : (InvertibleSheaf.trivial 𝒴).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
        (M := (InvertibleSheaf.trivial 𝒴).obj)
    have _ : (cokernel fN).IsCoherent := inferInstance
    obtain ⟨ℋ_Y, hℋ_Y⟩ := ValSerre.exists_isVeryAmple_of_isProjectiveOver R (X := 𝒴)
    obtain ⟨n, i₀, _, _, _⟩ :=
      (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion R).mp hℋ_Y
    let eSym := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
    have _ : IsClosedImmersion eSym.inv := inferInstance
    let i : 𝒴 ⟶ projSpace R n := i₀ ≫ eSym.inv
    have _ : IsClosedImmersion i := inferInstance
    have he_over : eSym.inv ≫ (projSpace R n ↘ Spec (.of R)) =
        (projectiveSpace R n ↘ Spec (.of R)) := by
      have hhom : eSym.hom ≫ (projectiveSpace R n ↘ Spec (.of R)) =
          (projSpace R n ↘ Spec (.of R)) := CategoryTheory.comp_over eSym.hom (Spec (.of R))
      rw [← hhom, ← Category.assoc, eSym.inv_hom_id, Category.id_comp]
    have _ : i.IsOver (Spec (.of R)) := by
      refine ⟨?_⟩
      change (i₀ ≫ eSym.inv) ≫ (projSpace R n ↘ Spec (.of R)) = _
      rw [Category.assoc, he_over, CategoryTheory.comp_over i₀ (Spec (.of R))]
    let P_push := (Scheme.Modules.pushforward i).obj 𝒬
    have _ : P_push.IsCoherent := by
      have _ : (projSpace R n).IsOkaCoherent := isOkaCoherent_projSpace R n
      have _ : 𝒬.IsQuasicoherent := inferInstance
      have _ : IsFinite i := inferInstance
      have _ : P_push.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward 𝒬 i
      refine Scheme.Modules.isCoherent_of_isCoherent_sections _ fun U hU ↦ ?_
      let P := projSpace R n
      let V : 𝒴.Opens := i ⁻¹ᵁ U
      have hV : IsAffineOpen V := hU.preimage i
      have _ : Module.IsCoherent Γ(𝒴, V) Γ(𝒬, V) :=
        𝒬.isCoherent_sections_of_isAffineOpen V hV
      have _ : IsProper (P ↘ Spec (.of R)) := inferInstance
      have _ : IsProper (𝒴 ↘ Spec (.of R)) := h𝒴.isProper_model
      let φP : CommRingCat.of R ⟶ Γ(P, U) :=
        (Scheme.ΓSpecIso (.of R)).inv ≫ (P ↘ Spec (.of R)).appLE ⊤ U (by simp)
      let φY : CommRingCat.of R ⟶ Γ(𝒴, V) :=
        (Scheme.ΓSpecIso (.of R)).inv ≫ (𝒴 ↘ Spec (.of R)).appLE ⊤ V (by simp)
      have hspec_eq : ∀ {Z : Scheme.{u}} [Z.Over (Spec (.of R))] (W : Z.Opens)
          (hW : IsAffineOpen W),
          Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (Z ↘ Spec (.of R)).appLE ⊤ W (by simp)) =
          ((hW.fromSpec ≫ (Z ↘ Spec (.of R))) ≫ (Spec (.of R)).isoSpec.hom) ≫
            Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
        intro Z _ W hW
        have h1 : Spec.map ((Z ↘ Spec (.of R)).appLE ⊤ W (by simp)) ≫
            (isAffineOpen_top (Spec (.of R))).fromSpec = hW.fromSpec ≫ (Z ↘ Spec (.of R)) :=
          IsAffineOpen.SpecMap_appLE_fromSpec (Z ↘ Spec (.of R))
            (isAffineOpen_top (Spec (.of R))) hW (by simp)
        have h2 : Spec.map ((Z ↘ Spec (.of R)).appLE ⊤ W (by simp)) =
            (hW.fromSpec ≫ (Z ↘ Spec (.of R))) ≫ (Spec (.of R)).isoSpec.hom := by
          rw [← h1, IsAffineOpen.fromSpec_top, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [Spec.map_comp, ← h2]
      have hP_ft : φP.hom.FiniteType := by
        have hSpec : LocallyOfFiniteType (Spec.map φP) := by
          rw [hspec_eq U hU]
          have _ : LocallyOfFiniteType (P ↘ Spec (.of R)) := inferInstance
          have _ : LocallyOfFiniteType hU.fromSpec := inferInstance
          infer_instance
        rwa [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})]
      have hY_ft : φY.hom.FiniteType := by
        have hSpec : LocallyOfFiniteType (Spec.map φY) := by
          rw [hspec_eq V hV]
          have _ : LocallyOfFiniteType (𝒴 ↘ Spec (.of R)) := inferInstance
          have _ : LocallyOfFiniteType hV.fromSpec := inferInstance
          infer_instance
        rwa [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})]
      have hY_fl : φY.hom.Flat := by
        have hSpec : Flat (Spec.map φY) := by
          rw [hspec_eq V hV]
          have _ : Flat (hV.fromSpec ≫ (𝒴 ↘ Spec (.of R))) :=
            MorphismProperty.comp_mem @Flat hV.fromSpec
              (𝒴 ↘ Spec (.of R)) inferInstance ‹_›
          exact MorphismProperty.comp_mem @Flat _ _
            (MorphismProperty.comp_mem @Flat _ _ ‹_› inferInstance) inferInstance
        rwa [← HasRingHomProperty.Spec_iff (P := @Flat.{u})]
      have hY_fp : φY.hom.FinitePresentation := by
        let _ : Algebra R Γ(𝒴, V) := φY.hom.toAlgebra
        have _ : Algebra.FiniteType R Γ(𝒴, V) := hY_ft
        have _ : Module.Flat R Γ(𝒴, V) := RingHom.flat_algebraMap_iff.mp hY_fl
        exact ValuationRing.finitePresentation_of_finiteType_of_flat (R := R) (B := Γ(𝒴, V))
      have hcomp : φP ≫ i.app U = φY := by
        dsimp only [φP, φY]
        rw [Category.assoc]
        congr 1
        have h1 : (P ↘ Spec (.of R)).appLE ⊤ U (by simp) ≫ i.app U =
            (i ≫ (P ↘ Spec (.of R))).appLE ⊤ V (by simp) := by
          rw [i.app_eq_appLE]
          exact Scheme.Hom.appLE_comp_appLE i (P ↘ Spec (.of R)) ⊤ U V
            (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) le_rfl
        rw [h1, CategoryTheory.comp_over i (Spec (.of R))]
      have hi_fp : (i.app U).hom.FinitePresentation := by
        have hcomp' : (i.app U).hom.comp φP.hom = φY.hom := by
          rw [← CommRingCat.hom_comp, hcomp]
        exact RingHom.FinitePresentation.of_comp_finiteType φP.hom (hcomp'.symm ▸ hY_fp) hP_ft
      let _ : Algebra Γ(P, U) Γ(𝒴, V) := (i.app U).hom.toAlgebra
      have hsurj : Function.Surjective (algebraMap Γ(P, U) Γ(𝒴, V)) := i.app_surjective U hU
      have hker_fg : (RingHom.ker (Algebra.ofId Γ(P, U) Γ(𝒴, V)).toRingHom).FG := by
        have _ : Algebra.FinitePresentation Γ(P, U) Γ(𝒴, V) := hi_fp
        exact Algebra.FinitePresentation.ker_fG_of_surjective
          (Algebra.ofId Γ(P, U) Γ(𝒴, V)) hsurj
      let eAlg : (Γ(P, U) ⧸
          RingHom.ker (Algebra.ofId Γ(P, U) Γ(𝒴, V)).toRingHom) ≃ₐ[Γ(P, U)]
          Γ(𝒴, V) := Ideal.quotientKerAlgEquivOfSurjective hsurj
      have _ : Module.FinitePresentation Γ(P, U)
          (Γ(P, U) ⧸ RingHom.ker (Algebra.ofId Γ(P, U) Γ(𝒴, V)).toRingHom) :=
        Module.FinitePresentation.quotient hker_fg
      have _ : Module.FinitePresentation Γ(P, U) Γ(𝒴, V) :=
        Module.FinitePresentation.of_equiv eAlg.toLinearEquiv
      let _ : Module Γ(P, U) Γ(𝒬, V) :=
        Module.compHom Γ(𝒬, V) (algebraMap Γ(P, U) Γ(𝒴, V))
      have _ : IsScalarTower Γ(P, U) Γ(𝒴, V) Γ(𝒬, V) :=
        IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      have _ : Module.IsCoherent Γ(P, U) Γ(𝒬, V) :=
        (Module.isCoherent_iff_of_surjective hsurj).mp inferInstance
      let eSec : Γ(𝒬, V) ≃ₗ[Γ(P, U)] Γ(P_push, U) :=
        { AddEquiv.refl _ with
          map_smul' := fun _ _ ↦ rfl }
      exact Module.IsCoherent.of_equiv eSec
    obtain ⟨m, r, π_p, hπ_p⟩ := exists_epi_finPowerSheaf_twistingSheaf_neg (R := R) n P_push
    let Om_neg : InvertibleSheaf (projSpace R n) :=
      ⟨Proj.twistingSheaf (projGrading R n) (-(m : ℤ)),
        TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) (-(m : ℤ))⟩
    let L : InvertibleSheaf 𝒴 := (InvertibleSheaf.pullback i).obj Om_neg
    have hpb_fin : ∀ k : ℕ,
        (Scheme.Modules.pullback i).obj (finPowerSheaf Om_neg.obj k) ≅
          finPowerSheaf L.obj k := by
      intro k
      induction k with
      | zero =>
        exact (Scheme.Modules.pullback i).mapIso (eqToIso (finPowerSheaf_zero Om_neg.obj)) ≪≫
          ((Scheme.Modules.pullback i).map_isZero (isZero_zero _)).isoZero ≪≫
          (isZero_zero _).isoZero.symm ≪≫
          (eqToIso (finPowerSheaf_zero L.obj)).symm
      | succ k ihk =>
        have _ : PreservesBinaryBiproducts (Scheme.Modules.pullback i) :=
          preservesBinaryBiproducts_of_preservesBinaryCoproducts (Scheme.Modules.pullback i)
        exact (Scheme.Modules.pullback i).mapIso
            (eqToIso (finPowerSheaf_succ Om_neg.obj k)) ≪≫
          (Scheme.Modules.pullback i).mapBiprod Om_neg.obj
            (finPowerSheaf Om_neg.obj k) ≪≫
          biprod.mapIso (Iso.refl _) ihk ≪≫
          (eqToIso (finPowerSheaf_succ L.obj k)).symm
    have hπ_pb : Epi ((Scheme.Modules.pullback i).map π_p) := by
      refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
      let adj := Scheme.Modules.pullbackPushforwardAdjunction i
      refine (adj.homEquiv P_push Z).injective ?_
      rw [← cancel_epi π_p, ← adj.homEquiv_naturality_left,
        ← adj.homEquiv_naturality_left, hg]
    have h_faithful : (Scheme.Modules.pushforward i).Faithful := by
      refine ⟨fun {M₁ M₂} f₁ f₂ hfg ↦ ?_⟩
      ext U s
      obtain ⟨W, hW_open, hW_eq⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
      let V : (projSpace R n).Opens := ⟨W, hW_open⟩
      have hiV : i ⁻¹ᵁ V = U := TopologicalSpace.Opens.ext hW_eq
      have happ := congrArg (fun φ ↦ φ.app V) hfg
      have hnat1 := f₁.mapPresheaf.naturality_apply (eqToHom hiV.symm).op
        ((M₁.presheaf.map (eqToHom hiV).op) s)
      have hnat2 := f₂.mapPresheaf.naturality_apply (eqToHom hiV.symm).op
        ((M₁.presheaf.map (eqToHom hiV).op) s)
      have happ_s := congrArg (fun ψ ↦ ψ (M₁.presheaf.map (eqToHom hiV).op s)) happ
      have hcancel := congrArg (M₂.presheaf.map (eqToHom hiV.symm).op) happ_s
      change M₂.presheaf.map (eqToHom hiV.symm).op
          (f₁.mapPresheaf.app (op (i ⁻¹ᵁ V)) (M₁.presheaf.map (eqToHom hiV).op s)) =
        M₂.presheaf.map (eqToHom hiV.symm).op
          (f₂.mapPresheaf.app (op (i ⁻¹ᵁ V))
            (M₁.presheaf.map (eqToHom hiV).op s)) at hcancel
      rw [← hnat1, ← hnat2] at hcancel
      simpa [← Functor.map_comp_apply, ← op_comp] using hcancel
    have hcounit : Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app 𝒬) :=
      (Scheme.Modules.pullbackPushforwardAdjunction i).counit_epi_of_R_faithful 𝒬
    let g_L : finPowerSheaf L.obj r ⟶ 𝒬 :=
      (hpb_fin r).inv ≫ (Scheme.Modules.pullback i).map π_p ≫
        (Scheme.Modules.pullbackPushforwardAdjunction i).counit.app 𝒬
    have _ : Epi g_L := inferInstance
    let eL : L.obj ⊗ (InvertibleSheaf.trivial 𝒴).obj ≅ L.obj :=
      (MonoidalCategory.whiskerLeftIso L.obj (InvertibleSheaf.trivialObjIsoUnit 𝒴)) ≪≫
        ρ_ L.obj
    let pL : L.obj ⟶ L.obj ⊗ cokernel fN := eL.inv ≫ (L.obj ◁ cokernel.π fN)
    have _ : Epi pL := by
      have _ : Epi (L.obj ◁ cokernel.π fN) := epi_tensorLeft_invertible L (cokernel.π fN)
      exact epi_comp _ _
    obtain ⟨g', hg'⟩ := exists_factor_finPower_cokernel L hfN_eq 𝒬 hkill r g_L
    have _ : Epi (mapFinPower pL r) := epi_mapFinPower pL r
    have _ : Epi g' := by
      rw [← hg'] at ‹Epi g_L›
      exact epi_of_epi (mapFinPower pL r) g'
    let Q_tw := L.obj ⊗ cokernel fN
    have _ : L.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := L.obj)
    have _ : Q_tw.IsCoherent := isCoherent_tensor_invertible_proj (R := R) L (cokernel fN)
    have _ : (finPowerSheaf Q_tw r).IsCoherent := isCoherent_finPowerSheaf Q_tw r
    let ht_fN : IsBaseTorsion R 𝒴 (cokernel fN) := ⟨π ^ N, hN0, by
      simpa only [fN, map_pow] using cokernel_globalSectionsSmul_pow_kill π N⟩
    let ht_tw : IsBaseTorsion R 𝒴 Q_tw := isBaseTorsion_tensor_invertible L ht_fN
    let ht_fr : IsBaseTorsion R 𝒴 (finPowerSheaf Q_tw r) :=
      isBaseTorsion_finPowerSheaf ht_tw r
    have hkill_both :
        (𝒬 ⊞ cokernel fN).globalSectionsSmul
          (Scheme.Modules.baseRingToGlobalSections R 𝒴 (π ^ N)) = 0 := by
      let c := Scheme.Modules.baseRingToGlobalSections R 𝒴 (π ^ N)
      have hkill_fN : (cokernel fN).globalSectionsSmul c = 0 := by
        simpa only [fN, c, map_pow] using cokernel_globalSectionsSmul_pow_kill π N
      refine biprod.hom_ext' _ _ ?_ ?_
      · rw [← Scheme.Modules.globalSectionsSmul_naturality, hkill,
          Limits.zero_comp, Limits.comp_zero]
      · rw [← Scheme.Modules.globalSectionsSmul_naturality, hkill_fN,
          Limits.zero_comp, Limits.comp_zero]
    obtain ⟨D_i, _, F_iso, hη_iso, hη'_iso⟩ :=
      exists_isolating_section_of_kill_pow_of_isVeryAmple h𝒴 hℋ_Y hπ0 hπ1 N
        (𝒬 ⊞ cokernel fN) hkill_both η.2
    let M_iso := ℋ_Y.npow D_i
    have hη_iso_Q : ∀ η' : topSpecialFiberPoints K Y 𝒴 h𝒴, η' ≠ η →
        stalkMapLinear η'.1 (multSectionMor M_iso F_iso 𝒬) = 0 := fun η' hne ↦
      stalkMapLinear_multSectionMor_eq_zero_of_mono η'.1 M_iso F_iso biprod.inl
        (hη'_iso η'.1 η'.2 (Subtype.coe_ne_coe.mpr hne))
    have hη_iso_fN : ∀ η' : topSpecialFiberPoints K Y 𝒴 h𝒴, η' ≠ η →
        stalkMapLinear η'.1 (multSectionMor M_iso F_iso (cokernel fN)) = 0 := fun η' hne ↦
      stalkMapLinear_multSectionMor_eq_zero_of_mono η'.1 M_iso F_iso biprod.inr
        (hη'_iso η'.1 η'.2 (Subtype.coe_ne_coe.mpr hne))
    have hη_iso_tw : ∀ η' : topSpecialFiberPoints K Y 𝒴 h𝒴, η' ≠ η →
        stalkMapLinear η'.1 (multSectionMor M_iso F_iso Q_tw) = 0 := fun η' hne ↦
      stalkMapLinear_multSectionMor_tensorLeft_zero η'.1 M_iso F_iso L (cokernel fN)
        (hη_iso_fN η' hne)
    have hη_iso_fr : ∀ η' : topSpecialFiberPoints K Y 𝒴 h𝒴, η' ≠ η →
        stalkMapLinear η'.1 (multSectionMor M_iso F_iso (finPowerSheaf Q_tw r)) = 0 :=
      fun η' hne ↦
        stalkMapLinear_multSectionMor_finPower_eq_zero η'.1 M_iso F_iso Q_tw (hη_iso_tw η' hne) r
    have _ : (locComp M_iso F_iso 𝒬).IsCoherent := isCoherent_locComp M_iso F_iso 𝒬
    have _ : (locComp M_iso F_iso (finPowerSheaf Q_tw r)).IsCoherent :=
      isCoherent_locComp M_iso F_iso (finPowerSheaf Q_tw r)
    have _ : (locComp M_iso F_iso Q_tw).IsCoherent := isCoherent_locComp M_iso F_iso Q_tw
    have _ : (locComp M_iso F_iso (cokernel fN)).IsCoherent :=
      isCoherent_locComp M_iso F_iso (cokernel fN)
    have hind_Q := valSnapperSheaf_locComp_indep_mf h𝒴 M M_iso F F_iso η hη_nv hη_iso
      𝒬 ht𝒬 hη_zero hη_iso_Q (fun _ ↦ H')
    have hle := valSnapperSheaf_locComp_le_of_stalk_surjective h𝒴 M_iso F_iso η hη_iso
      ht_fr ht𝒬 hη_iso_fr hη_iso_Q g'
      (stalkMapLinear_surjective_of_epi_of_isAffine g' η.1) H' hH'_gg
    have hfr := valSnapperSheaf_locComp_finPowerSheaf_eq h𝒴 M_iso F_iso η hη_iso
      Q_tw ht_tw hη_iso_tw (fun _ ↦ H') r
    have htw := valSnapperSheaf_locComp_tensor_invertible_eq h𝒴 M_iso F_iso L (cokernel fN)
      ht_fN (fun _ ↦ H')
    have heval := valSnapperSheaf_locComp_npow_eval h𝒴 hπ0 hπ1 N hN M_iso F_iso η hη_iso
      hη_iso_fN (fun _ ↦ H')
    have hsp0 := specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt h𝒳 h𝒴 ψ hψ_over
      (closedPoint_of_mem_topSpecialFiberPoints h𝒴 η.2) hξ htr_lt (fun _ ↦ H)
    have h_le0 : valSnapperSheaf K 𝒴 d (locComp M F 𝒬)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬) (fun _ ↦ H') ≤ 0 := by
      rw [hind_Q]
      refine hle.trans (le_of_eq ?_)
      rw [hfr, htw, heval, hsp0, Int.cast_zero, mul_zero, mul_zero]
    exact le_antisymm h_le0 h_nonneg
  exact symmetric_multilinear_eq_of_eq_on_veryAmple_diag B₁ B₂
    hcongr₁ hperm₁ hadd₁ htriv₁
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ (add_zero _).symm) (fun _ _ ↦ rfl)
    hdiag ℒs

end CaseB

end AlgebraicGeometry.CokernelCaseB
