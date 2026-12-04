module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ModelIBP
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SnapperMultilinear
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SpecialFiberFormula
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValSerre
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectionReduction
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Basic
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Induced
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-!
# Core Lemmas for IBP Lipschitz Continuity

Provides global generation, birational projective model domination, Shilov-mass Snapper evaluation,
and real-arithmetic estimation lemmas used in `IBPLipschitz`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter MeasureTheory
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentExact AlgebraicGeometry.CokernelSnapper
open AlgebraicGeometry.CokernelEval AlgebraicGeometry.CokernelBound
open AlgebraicGeometry.CokernelCaseA AlgebraicGeometry.ModelIBP
open scoped BigOperators Cardinal ENNReal NNReal Topology

namespace AlgebraicGeometry.IBPLipschitz

section GlobalGenAndChowHelpers

lemma isGloballyGenerated_trivial (𝒳 : Scheme.{u}) :
    (InvertibleSheaf.trivial 𝒳).IsGloballyGenerated := by
  rw [InvertibleSheaf.isGloballyGenerated_iff]
  intro x
  exact ⟨ModelMetric.trivialOneSection ⊤,
    ModelMetric.trivialOneSection_nonvanishing ⊤ trivial⟩

lemma isGloballyGenerated_tensorProduct {𝒳 : Scheme.{u}}
    {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (h₁ : ℒ₁.IsGloballyGenerated) (h₂ : ℒ₂.IsGloballyGenerated) :
    (ℒ₁.tensorProduct ℒ₂).IsGloballyGenerated := by
  rw [InvertibleSheaf.isGloballyGenerated_iff] at h₁ h₂ ⊢
  intro x
  obtain ⟨s₁, hs₁⟩ := h₁ x
  obtain ⟨s₂, hs₂⟩ := h₂ x
  exact ⟨ContinuousMetric.tensorSection ⊤ s₁ s₂,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem hs₁ hs₂⟩

lemma isGloballyGenerated_npow {𝒳 : Scheme.{u}}
    {ℒ : InvertibleSheaf 𝒳} (hℒ : ℒ.IsGloballyGenerated) (m : ℕ) :
    (ℒ.npow m).IsGloballyGenerated := by
  induction m with
  | zero => exact isGloballyGenerated_trivial 𝒳
  | succ m ih => exact isGloballyGenerated_tensorProduct ih hℒ

lemma isGloballyGenerated_pullback {𝒳 𝒴 : Scheme.{u}} (f : 𝒳 ⟶ 𝒴)
    {ℒ : InvertibleSheaf 𝒴} (hℒ : ℒ.IsGloballyGenerated) :
    ((InvertibleSheaf.pullback f).obj ℒ).IsGloballyGenerated := by
  rw [InvertibleSheaf.isGloballyGenerated_iff] at hℒ ⊢
  intro x
  obtain ⟨s, hs⟩ := hℒ (f x)
  let L' := (InvertibleSheaf.pullback f).obj ℒ
  let t : Γ(L'.obj, ⊤) := f.pullbackSections ℒ.obj ⊤ s
  have ht_eq : L'.obj.nonvanishingLocus t = f ⁻¹ᵁ ℒ.obj.nonvanishingLocus s :=
    InvertibleSheaf.nonvanishingLocus_pullbackSections f ℒ ⊤ s
  exact ⟨t, ht_eq ▸ hs⟩

lemma isVerticallyNefOver_of_isGloballyGenerated (K : Type u) [NormedField K]
    [IsUltrametricDist K] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {ℒ : InvertibleSheaf 𝒳} (hℒ : ℒ.IsGloballyGenerated) :
    IsVerticallyNefOver K 𝒳 ℒ := by
  rw [isVerticallyNefOver_iff]
  intro C _ _ _ _ hdim f _
  let κ := IsLocalRing.ResidueField (NormedField.valuationSubring K)
  have hL'_gg := isGloballyGenerated_pullback f hℒ
  have hnef := (isNefOver_def κ _).mp (isNefOver_of_isGloballyGenerated κ hL'_gg)
  have h0 := hnef C hdim (𝟙 C)
  rw [← LineBundleClass.pullback_mk, LineBundleClass.intersectionNumber_pullback,
    Category.id_comp] at h0
  exact h0

private lemma functionFieldMap_isIso_of_openImmersion_ibp {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j] :
    IsIso j.functionFieldMap := by
  have _ : IsIso (j.stalkMap (genericPoint X)) := inferInstance
  have _ : IsIso (Y.presheaf.stalkSpecializes
      (specializes_of_eq j.genericPoint_eq_of_isDominant)) :=
    ⟨Y.presheaf.stalkSpecializes (specializes_of_eq j.genericPoint_eq_of_isDominant.symm),
      by simp, by simp⟩
  have hdef : Y.presheaf.stalkSpecializes (specializes_of_eq j.genericPoint_eq_of_isDominant) ≫
      j.stalkMap (genericPoint X) = j.functionFieldMap := by
    rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  rw [← hdef]
  infer_instance

lemma exists_projective_birational_model (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    let R := NormedField.valuationSubring K
    ∃ (Y 𝒴 : Scheme.{u})
      (_ : Scheme.Over Y (Spec (.of K))) (_ : Scheme.Over 𝒴 (Spec (.of R)))
      (_ : IsIntegral Y) (_ : IsIntegral 𝒴)
      (_ : Y.IsProperVarietyOver K) (_ : 𝒴.IsProjectiveOver R)
      (jY : Y ⟶ 𝒴) (_ : IsProperFlatModelOver K Y 𝒴 jY)
      (φ : Y ⟶ X) (ψ : 𝒴 ⟶ 𝒳),
      φ.IsOver (Spec (.of K)) ∧ ∃ (hdom : IsDominant φ),
      (let _ := hdom; IsIso φ.functionFieldMap) ∧
      IsProper ψ ∧ ψ ≫ (𝒳 ↘ Spec (.of R)) = 𝒴 ↘ Spec (.of R) ∧
      jY ≫ ψ = φ ≫ j ∧ Y.varietyDim K = X.varietyDim K := by
  classical
  let R := NormedField.valuationSubring K
  let gR := NormedField.specValuationSubringMap K
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  obtain ⟨𝒴, hOv𝒴, hInt𝒴, hProj𝒴, ψ, hψ_prop, hψ_over, U₀, hU₀_ne,
      hψ_iso⟩ :=
    exists_projective_birational_of_isProper_isIntegral R (X := 𝒳)
  let p𝒴 : 𝒴 ⟶ Spec (.of R) := 𝒴 ↘ Spec (.of R)
  let Y : Scheme.{u} := pullback p𝒴 gR
  let jY : Y ⟶ 𝒴 := pullback.fst p𝒴 gR
  let pY : Y ⟶ Spec (.of K) := pullback.snd p𝒴 gR
  let _ : Y.Over (Spec (.of K)) := ⟨pY⟩
  have hpb_Y : IsPullback jY (Y ↘ Spec (.of K)) p𝒴 gR := IsPullback.of_hasPullback p𝒴 gR
  have _ : IsOpenImmersion gR := gp_isOpenImmersion_specValuationSubringMap K
  have _ : IsOpenImmersion jY := MorphismProperty.of_isPullback hpb_Y.flip ‹IsOpenImmersion gR›
  have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have _ : IsProper p𝒴 := inferInstance
  have _ : LocallyOfFiniteType p𝒴 := inferInstance
  have _ : LocallyOfFiniteType (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hpb_Y ‹LocallyOfFiniteType p𝒴›
  have _ : IsProper (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hpb_Y ‹IsProper p𝒴›
  have _ : IsSeparated (Y ↘ Spec (.of K)) := inferInstance
  have _ : QuasiCompact (Y ↘ Spec (.of K)) := inferInstance
  obtain ⟨hψ_dom, hψ_ff⟩ :=
    GraphCompactification.isDominant_and_isIso_functionFieldMap_of_isIso_restrict ψ U₀ hU₀_ne
  have _ : IsDominant ψ := hψ_dom
  have _ : IsIso ψ.functionFieldMap := hψ_ff
  have hY_ne : Nonempty Y := by
    have hmem : genericPoint 𝒴 ∈ Set.range jY := by
      rw [Scheme.Pullback.range_fst, Set.mem_preimage]
      have hcomm : p𝒴 (genericPoint 𝒴) = p𝒳 (j (genericPoint X)) := by
        calc p𝒴 (genericPoint 𝒴)
            = (ψ ≫ p𝒳) (genericPoint 𝒴) := by rw [hψ_over.comp_over]
          _ = p𝒳 (ψ (genericPoint 𝒴)) := rfl
          _ = p𝒳 (genericPoint 𝒳) := by rw [ψ.genericPoint_eq_of_isDominant]
          _ = p𝒳 (j (genericPoint X)) := by rw [j.genericPoint_eq_of_isDominant]
      rw [hcomm, ← Scheme.Hom.comp_apply, h𝒳.isPullback.w]
      exact ⟨(X ↘ Spec (.of K)) (genericPoint X), rfl⟩
    obtain ⟨y₀, _⟩ := hmem
    exact ⟨y₀⟩
  have hIntY : IsIntegral Y := isIntegral_of_isOpenImmersion jY
  have hVarY : Y.IsProperVarietyOver K := Scheme.IsProperVarietyOver.of_isProper K
  have hflat_𝒴 : Flat p𝒴 := flat_of_isIntegral_over_valuationSubring K jY hpb_Y.w
  have h𝒴 : IsProperFlatModelOver K Y 𝒴 jY := by
    rw [isProperFlatModelOver_def]
    exact ⟨inferInstance, hflat_𝒴, hpb_Y⟩
  have hcomm_lift : (jY ≫ ψ) ≫ p𝒳 = (Y ↘ Spec (.of K)) ≫ gR := by
    rw [Category.assoc, hψ_over.comp_over, hpb_Y.w]
  let φ : Y ⟶ X := h𝒳.isPullback.lift (jY ≫ ψ) (Y ↘ Spec (.of K)) hcomm_lift
  have hφ_j : φ ≫ j = jY ≫ ψ := h𝒳.isPullback.lift_fst _ _ _
  have hφ_over : φ.IsOver (Spec (.of K)) := ⟨h𝒳.isPullback.lift_snd _ _ _⟩
  have _ : IsDominant j := inferInstance
  have _ : IsDominant jY := inferInstance
  have hφ_dom : IsDominant φ := ⟨by
    change Dense (Set.range φ)
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    have hgen : φ (genericPoint Y) = genericPoint X := by
      apply j.isOpenEmbedding.injective
      change (φ ≫ j) (genericPoint Y) = j (genericPoint X)
      rw [hφ_j, Scheme.Hom.comp_apply, jY.genericPoint_eq_of_isDominant,
        ψ.genericPoint_eq_of_isDominant, j.genericPoint_eq_of_isDominant]
    have hsub : ({genericPoint X} : Set X) ⊆ Set.range φ :=
      Set.singleton_subset_iff.mpr ⟨genericPoint Y, hgen⟩
    exact closure_mono hsub (by rw [genericPoint_spec X]; trivial)⟩
  have hφ_ff : IsIso φ.functionFieldMap := by
    have _ : IsIso j.functionFieldMap :=
      functionFieldMap_isIso_of_openImmersion_ibp j
    have _ : IsIso jY.functionFieldMap :=
      functionFieldMap_isIso_of_openImmersion_ibp jY
    have h0 : (φ ≫ j).functionFieldMap = (jY ≫ ψ).functionFieldMap := by
      simp only [hφ_j]
    rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at h0
    have h1 : IsIso (j.functionFieldMap ≫ φ.functionFieldMap) := by
      rw [h0]; infer_instance
    exact IsIso.of_isIso_comp_left j.functionFieldMap φ.functionFieldMap
  have hdim_Y : Y.varietyDim K = X.varietyDim K := by
    let _ : Algebra K X.functionField := (algebraMap K X.functionField).toAlgebra
    let _ : Algebra K Y.functionField := (algebraMap K Y.functionField).toAlgebra
    let eFF : X.functionField ≃+* Y.functionField :=
      (asIso φ.functionFieldMap).commRingCatIsoToRingEquiv
    have hcompat : ∀ c : K,
        eFF (algebraMap K X.functionField c) = algebraMap K Y.functionField c := fun c ↦ by
      have happ := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hφ_over.comp_over)
        ((Scheme.ΓSpecIso (.of K)).inv c)
      rw [Scheme.Hom.comp_appTop] at happ
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_apply, Scheme.baseRingToFunctionField_apply,
        Scheme.Modules.baseRingToGlobalSections_apply,
        Scheme.Modules.baseRingToGlobalSections_apply]
      change φ.functionFieldMap (X.germToFunctionField ⊤
          ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c))) = _
      rw [← CommRingCat.comp_apply, Scheme.Hom.germToFunctionField_functionFieldMap,
        CommRingCat.comp_apply]
      have happ' : φ.app ⊤ ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) =
          (Y ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c) := happ
      rw [happ']; rfl
    let eAlg : X.functionField ≃ₐ[K] Y.functionField := AlgEquiv.ofRingEquiv (f := eFF) hcompat
    apply Nat.cast_injective (R := Cardinal)
    rw [Scheme.cast_varietyDim_eq_trdeg_functionField K,
      Scheme.cast_varietyDim_eq_trdeg_functionField K, eAlg.trdeg_eq]
  exact ⟨Y, 𝒴, ⟨pY⟩, hOv𝒴, hIntY, hInt𝒴, hVarY, hProj𝒴, jY, h𝒴, φ, ψ,
    hφ_over, hφ_dom, hφ_ff, hψ_prop, hψ_over.comp_over, hφ_j.symm, hdim_Y⟩

end GlobalGenAndChowHelpers

section ShilovMassAndSnapper

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

lemma valSnapperSheaf_finCongr
    {𝒴 : Scheme.{u}} [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒴.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {a b : ℕ} (hab : a = b) (𝒬 : 𝒴.Modules) [𝒬.IsCoherent]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒴 𝒬)
    (ℒs : Fin b → InvertibleSheaf 𝒴) :
    valSnapperSheaf K 𝒴 a 𝒬 ht (fun i ↦ ℒs (finCongr hab i)) =
      valSnapperSheaf K 𝒴 b 𝒬 ht ℒs := by
  subst hab; rfl

omit [IsUltrametricDist K] in
lemma snapperIntersection_finCongr_right (K : Type u) [NormedField K]
    {W : Scheme.{u}} [W.Over (Spec (.of K))]
    {a b : ℕ} (hab : a = b) (Ls : Fin b → InvertibleSheaf W) :
    snapperIntersection K a (fun i ↦ Ls (finCongr hab i)) =
      snapperIntersection K b Ls := by
  subst hab; rfl

lemma sum_shilov_snapper_eq_snapperIntersection
    {X' Y 𝒳₀' 𝒳₁' 𝒴 : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X'] [IsIntegral Y] [IsIntegral 𝒳₀'] [IsIntegral 𝒴]
    [LocallyOfFiniteType (X' ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {j₀' : X' ⟶ 𝒳₀'} {j₁' : X' ⟶ 𝒳₁'} {jY : Y ⟶ 𝒴}
    (h𝒳₀' : IsProperFlatModelOver K X' 𝒳₀' j₀')
    (_h𝒳₁' : IsProperFlatModelOver K X' 𝒳₁' j₁')
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀' : 𝒳₁' ⟶ 𝒳₀')
    (hπ₁₀'_over : π₁₀' ≫ (𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀' : j₁' ≫ π₁₀' = j₀')
    (φ' : Y ⟶ X') [φ'.IsOver (Spec (.of K))] [IsDominant φ'] [IsIso φ'.functionFieldMap]
    (ψ' : 𝒴 ⟶ 𝒳₁')
    (hψ'_over : ψ' ≫ (𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hjψ' : jY ≫ ψ' = φ' ≫ j₁')
    (hdim' : Y.varietyDim K = X'.varietyDim K)
    [DecidablePred (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
      π₁₀' (ψ' ξ.1) ∈ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀')]
    (ℒs₀' : Fin (X'.varietyDim K) → InvertibleSheaf 𝒳₀') :
    let _ := h𝒴.isProper_model
    let R := NormedField.valuationSubring K
    let ℒs_Y : Fin (Y.varietyDim K) → InvertibleSheaf 𝒴 := fun i ↦
      (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj (ℒs₀' (finCongr hdim' i))
    (∑ ξ ∈ Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
        π₁₀' (ψ' ξ.1) ∈ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀'),
      let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
      (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K) ℒs_Y : ℝ)) =
      (snapperIntersection K (X'.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback j₀').obj (ℒs₀' i)) : ℝ) := by
  classical
  intro _ R ℒs_Y
  let _ := h𝒳₀'.isProper_model
  let _ := h𝒳₀'.isProper_over
  let _ := h𝒴.isProper_over
  let κ := IsLocalRing.ResidueField R
  let p𝒴 := 𝒴 ↘ Spec (.of R)
  let M𝒴 := (finite_maximal_specialFiber K 𝒴).toFinset
  let M_top := M𝒴.filter (fun ξ : 𝒴 ↦
    ∃ hξ : p𝒴 ξ = IsLocalRing.closedPoint R,
      let _ := (specialFiberResidueFieldHom K 𝒴 hξ).toAlgebra
      Algebra.trdeg κ (𝒴.residueField ξ) = (Y.varietyDim K : Cardinal))
  let S_filt := Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
    π₁₀' (ψ' ξ.1) ∈ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀')
  have hS_inj : ∀ a ∈ S_filt, ∀ b ∈ S_filt, a.1 = b.1 → a = b :=
    fun _ _ _ _ h ↦ Subtype.ext h
  have hS_sub : S_filt.image Subtype.val ⊆ M_top := fun z hz ↦ by
    obtain ⟨ξ, _, rfl⟩ := Finset.mem_image.mp hz
    have hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
    have hξ_max : Maximal (fun w : 𝒴 ↦ p𝒴 w = IsLocalRing.closedPoint R) ξ.1 :=
      (mem_topSpecialFiberPoints_iff h𝒴).mp ξ.2 |>.2.1
    have hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
    exact Finset.mem_filter.mpr
      ⟨(finite_maximal_specialFiber K 𝒴).mem_toFinset.mpr ⟨hξ_sf, hξ_max⟩,
        hξ_sf, hξ_tr⟩
  let g_real : 𝒴 → ℝ := fun z ↦
    if hz : p𝒴 z = IsLocalRing.closedPoint R then
      ((p𝒴.fiberMultiplicity z : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒴 hz (Y.varietyDim K) ℒs_Y : ℝ)
    else 0
  have hsum_S :
      (∑ ξ ∈ S_filt,
        (((p𝒴.fiberMultiplicity ξ.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒴
            (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
            (Y.varietyDim K) ℒs_Y : ℝ))) =
      ∑ z ∈ S_filt.image Subtype.val, g_real z := by
    rw [Finset.sum_image hS_inj]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    dsimp only [g_real]
    rw [dite_eq_left (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)]
  have hzero_diff : ∀ z ∈ M𝒴, z ∉ S_filt.image Subtype.val → g_real z = 0 := by
    intro z hz hnot
    obtain ⟨hz_sf, hz_max⟩ := (finite_maximal_specialFiber K 𝒴).mem_toFinset.mp hz
    dsimp only [g_real]
    rw [dite_eq_left hz_sf]
    by_cases hz_top : z ∈ topSpecialFiberPoints K Y 𝒴 h𝒴
    · have hnot_mem : π₁₀' (ψ' z) ∉ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀' := by
        intro hmem
        exact hnot (Finset.mem_image.mpr ⟨⟨z, hz_top⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩)
      have hψπ_over : (ψ' ≫ π₁₀') ≫ (𝒳₀' ↘ Spec (.of R)) = p𝒴 := by
        rw [Category.assoc, hπ₁₀'_over, hψ'_over]
      have hz₀_sf :
          (𝒳₀' ↘ Spec (.of R)) (π₁₀' (ψ' z)) = IsLocalRing.closedPoint R := by
        change ((ψ' ≫ π₁₀') ≫ (𝒳₀' ↘ Spec (.of R))) z = IsLocalRing.closedPoint R
        rw [hψπ_over]; exact hz_sf
      have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳₀' hz₀_sf).toAlgebra
          Algebra.trdeg κ (𝒳₀'.residueField (π₁₀' (ψ' z))) <
            (Y.varietyDim K : Cardinal) := by
        rw [hdim']
        refine lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳₀' hz₀_sf)
          fun heq ↦ hnot_mem ?_
        exact (mem_topSpecialFiberPoints_iff h𝒳₀').mpr
          ⟨hz₀_sf, maximal_of_trdeg_eq_varietyDim h𝒳₀' hz₀_sf heq, heq⟩
      have hsnap0 := specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt h𝒳₀' h𝒴
        (ψ' ≫ π₁₀') hψπ_over hz_sf hz₀_sf htr_lt (fun i ↦ ℒs₀' (finCongr hdim' i))
      change ((p𝒴.fiberMultiplicity z : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒴 hz_sf (Y.varietyDim K) ℒs_Y : ℝ) = 0
      rw [hsnap0, Int.cast_zero, mul_zero]
    · have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒴 hz_sf).toAlgebra
          Algebra.trdeg κ (𝒴.residueField z) < (Y.varietyDim K : Cardinal) := by
        refine lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒴 hz_sf)
          fun heq ↦ hz_top ?_
        exact (mem_topSpecialFiberPoints_iff h𝒴).mpr ⟨hz_sf, hz_max, heq⟩
      have hsnap0 := specialFiberPtSnapper_eq_zero_of_trdeg_lt h𝒴 hz_sf le_rfl htr_lt ℒs_Y
      rw [hsnap0, Int.cast_zero, mul_zero]
  have hsum_all : ∑ z ∈ S_filt.image Subtype.val, g_real z = ∑ z ∈ M𝒴, g_real z :=
    Finset.sum_subset (hS_sub.trans (Finset.filter_subset _ M𝒴)) hzero_diff
  have hsf := snapperIntersection_eq_sum_specialFiber K h𝒴 ℒs_Y
  have hsf_real :
      (snapperIntersection K (Y.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback jY).obj (ℒs_Y i)) : ℝ) =
      ∑ z ∈ M𝒴, g_real z := by
    rw [hsf, Int.cast_sum, ← Finset.sum_coe_sort M𝒴]
    refine Fintype.sum_congr _ _ fun z ↦ ?_
    have hz_sf := ((finite_maximal_specialFiber K 𝒴).mem_toFinset.mp z.2).1
    dsimp only [g_real]
    rw [dite_eq_left hz_sf, Int.cast_mul, Int.cast_natCast]
  have hcomp_pb : ∀ i,
      (InvertibleSheaf.pullback jY).obj (ℒs_Y i) ≅
        (InvertibleSheaf.pullback φ').obj
          ((InvertibleSheaf.pullback j₀').obj (ℒs₀' (finCongr hdim' i))) := fun i ↦ by
    have hj_eq : jY ≫ (ψ' ≫ π₁₀') = φ' ≫ j₀' := by
      rw [← Category.assoc, hjψ', Category.assoc, hj₁₀']
    let ℳi := (ℒs₀' (finCongr hdim' i)).obj
    let eM := ((Scheme.Modules.pullbackComp jY (ψ' ≫ π₁₀')).app ℳi) ≪≫
      ((Scheme.Modules.pullbackCongr hj_eq).app ℳi) ≪≫
      ((Scheme.Modules.pullbackComp φ' j₀').app ℳi).symm
    exact ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y) eM
  have hsnap_Y_eq :
      snapperIntersection K (Y.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback jY).obj (ℒs_Y i)) =
      snapperIntersection K (X'.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback j₀').obj (ℒs₀' i)) := by
    have h_iso := snapperIntersection_congr_iso K hcomp_pb
    have h_fin := snapperIntersection_finCongr_right K hdim'
      (fun j ↦
        (InvertibleSheaf.pullback φ').obj ((InvertibleSheaf.pullback j₀').obj (ℒs₀' j)))
    have h_pb := snapperIntersection_pullback_eq_degree_mul K φ' hdim' rfl
      (fun i ↦ (InvertibleSheaf.pullback j₀').obj (ℒs₀' i))
    have hdeg1 : SchemeWeilDivisor.functionFieldDegree φ' = 1 := by
      rw [SchemeWeilDivisor.functionFieldDegree_def]
      have htop : φ'.functionFieldMap.hom.fieldRange = ⊤ := by
        ext x
        simp only [Subfield.mem_top, iff_true, RingHom.mem_fieldRange]
        exact (ConcreteCategory.bijective_of_isIso φ'.functionFieldMap).2 x
      let eL : Y.functionField ≃ₗ[φ'.functionFieldMap.hom.fieldRange]
          φ'.functionFieldMap.hom.fieldRange :=
        { toFun := fun x ↦ ⟨x, htop ▸ Subfield.mem_top x⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun x ↦ x.1
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [eL.finrank_eq, Module.finrank_self]
    rw [← h_iso, h_fin, h_pb, hdeg1, Nat.cast_one, one_mul]
  rw [hsum_S, hsum_all, ← hsf_real, hsnap_Y_eq]

end ShilovMassAndSnapper

section MainIBPHelpers

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
lemma pullback_twist_eq_ofIso {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    (φ_an : ContinuousMap (Y.BerkovichAnalytification K) (X.BerkovichAnalytification K))
    (hφ_an : φ_an = φ.berkovichMap K)
    (h : C(X.BerkovichAnalytification K, ℝ)) :
    (((ContinuousMetric.trivialMetric K X).twist h).pullback φ).ofIso
        (ModelMetric.pullbackTrivialIso φ) =
      (ContinuousMetric.trivialMetric K Y).twist (h.comp φ_an) := by
  subst hφ_an
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  let sY : Γ((InvertibleSheaf.trivial Y).obj, φ ⁻¹ᵁ ⊤) :=
    ModelMetric.trivialOneSection (φ ⁻¹ᵁ ⊤)
  refine ⟨φ ⁻¹ᵁ ⊤, sY, ModelMetric.trivialOneSection_nonvanishing _ trivial, ?_⟩
  have hh := ModelMetric.pullbackTrivialIso_hom_pullbackSections_trivialOneSection φ ⊤
  let sPb :
      Γ(((InvertibleSheaf.pullback φ).obj (InvertibleSheaf.trivial X)).obj, φ ⁻¹ᵁ ⊤) :=
    φ.pullbackSections (InvertibleSheaf.trivial X).obj ⊤ (ModelMetric.trivialOneSection ⊤)
  have hs_inv : (ModelMetric.pullbackTrivialIso φ).inv.hom.app (φ ⁻¹ᵁ ⊤) sY = sPb := by
    have h1 : (ModelMetric.pullbackTrivialIso φ).inv.hom.app (φ ⁻¹ᵁ ⊤) sY =
        ((ModelMetric.pullbackTrivialIso φ).hom ≫
          (ModelMetric.pullbackTrivialIso φ).inv).hom.app (φ ⁻¹ᵁ ⊤) sPb := by
      dsimp only [sY, sPb]
      rw [← hh]
      rfl
    have hid : (ModelMetric.pullbackTrivialIso φ).hom ≫
        (ModelMetric.pullbackTrivialIso φ).inv = 𝟙 _ :=
      (ModelMetric.pullbackTrivialIso φ).hom_inv_id
    rw [hid] at h1
    exact h1
  rw [ContinuousMetric.ofIso_norm, hs_inv,
    ContinuousMetric.pullback_norm_pullbackSections φ
      ((ContinuousMetric.trivialMetric K X).twist h)
      (ModelMetric.trivialOneSection ⊤)
      (fun _ _ ↦ ModelMetric.trivialOneSection_nonvanishing ⊤ trivial) trivial,
    ContinuousMetric.twist_norm, ContinuousMetric.twist_norm,
    ModelMetric.trivialMetric_norm_trivialOneSection _ trivial,
    ModelMetric.trivialMetric_norm_trivialOneSection _ trivial,
    ContinuousMap.comp_apply]

omit [IsUltrametricDist K] in
lemma relPotential_tensorProduct_right_const {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L₁ L₂ : InvertibleSheaf X}
    (m₁ m₁' : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    (m₁.tensorProduct m₂).relPotential (m₁'.tensorProduct m₂) =
      m₁.relPotential m₁' := by
  rw [ContinuousMetric.relPotential_tensorProduct, ContinuousMetric.relPotential_self, add_zero]

omit [IsUltrametricDist K] in
lemma snapperIntersection_fin_succ_pullback {X' X_h : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X_h (Spec (.of K))]
    [IsIntegral X'] [IsIntegral X_h]
    [IsProper (X' ↘ Spec (.of K))] [IsProper (X_h ↘ Spec (.of K))]
    (φ : X' ⟶ X_h) [φ.IsOver (Spec (.of K))] [IsDominant φ] [IsIso φ.functionFieldMap]
    {n : ℕ} (hn' : X'.varietyDim K = n + 1) (hn_h : X_h.varietyDim K = n + 1)
    (L_B : InvertibleSheaf X_h) (Ms : Fin n → InvertibleSheaf X_h) :
    snapperIntersection K (X'.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback φ).obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf X_h) L_B Ms) (finCongr hn' i))) =
      snapperIntersection K (n + 1) (Fin.cons L_B Ms) := by
  let Ls_B : Fin (n + 1) → InvertibleSheaf X_h := Fin.cons L_B Ms
  have h1 := snapperIntersection_finCongr_right K (W := X') hn'
    (fun j : Fin (n + 1) ↦ (InvertibleSheaf.pullback φ).obj (Ls_B j))
  have h2 := snapperIntersection_pullback_eq_degree_mul K φ (hn'.trans hn_h.symm) rfl
    (fun j : Fin (X_h.varietyDim K) ↦ Ls_B (finCongr hn_h j))
  have hdeg1 : SchemeWeilDivisor.functionFieldDegree φ = 1 := by
    rw [SchemeWeilDivisor.functionFieldDegree_def]
    have htop : φ.functionFieldMap.hom.fieldRange = ⊤ := by
      ext x
      simp only [Subfield.mem_top, iff_true, RingHom.mem_fieldRange]
      exact (ConcreteCategory.bijective_of_isIso φ.functionFieldMap).2 x
    let eL : X'.functionField ≃ₗ[φ.functionFieldMap.hom.fieldRange]
        φ.functionFieldMap.hom.fieldRange :=
      { toFun := fun x ↦ ⟨x, htop ▸ Subfield.mem_top x⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [eL.finrank_eq, Module.finrank_self]
  have h3 := snapperIntersection_finCongr_right K hn_h Ls_B
  calc snapperIntersection K (X'.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls_B (finCongr hn' i)))
      = snapperIntersection K (n + 1)
          (fun j ↦ (InvertibleSheaf.pullback φ).obj (Ls_B j)) := h1
    _ = snapperIntersection K (X_h.varietyDim K)
          (fun j ↦ (InvertibleSheaf.pullback φ).obj
            (Ls_B (finCongr hn_h j))) := by
        symm
        exact snapperIntersection_finCongr_right K hn_h
          (fun j ↦ (InvertibleSheaf.pullback φ).obj (Ls_B j))
    _ = (SchemeWeilDivisor.functionFieldDegree φ : ℤ) *
          snapperIntersection K (X_h.varietyDim K)
            (fun j ↦ Ls_B (finCongr hn_h j)) := h2
    _ = snapperIntersection K (n + 1) Ls_B := by
        rw [hdeg1, Nat.cast_one, one_mul, h3]

private lemma stalk_unit_linearEquiv {X : Scheme.{u}} (x : X) :
    Nonempty
      ((𝟙_ X.Modules).presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Opens.mem_top x) (⊤ : X.Opens).isOpen
  let η : U := ⟨x, hxU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf η
  let _ := (𝟙_ X.Modules).moduleSectionStalk η
  have _ := (𝟙_ X.Modules).isScalarTower_sectionStalk η
  have _ := hU.isLocalization_stalk η
  have _ := (𝟙_ X.Modules).isLocalizedModule_germₗ η hU
  exact ⟨IsLocalizedModule.mapEquiv (hU.primeIdealOf η).asIdeal.primeCompl
    ((𝟙_ X.Modules).germₗ η) (Algebra.linearMap Γ(X, U) (X.presheaf.stalk x))
    (X.presheaf.stalk x) (LinearEquiv.refl Γ(X, U) Γ(X, U))⟩

lemma stalk_inv_equiv {X : Scheme.{u}} (L : InvertibleSheaf X) (x : X) :
    Nonempty (L.obj.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x) := by
  obtain ⟨e1⟩ := stalk_invertible_linearEquiv L x
  obtain ⟨e2⟩ := stalk_unit_linearEquiv x
  exact ⟨e1.trans e2⟩

lemma isInducedByModel_pullback_comp
    {X Y 𝒳₀ 𝒳₁ 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    {j₀ : X ⟶ 𝒳₀} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    (ψ₀ : 𝒳₁ ⟶ 𝒳₀) (ψ₁ : 𝒴 ⟶ 𝒳₁)
    (hψ_over : (ψ₁ ≫ ψ₀) ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj_comm : jY ≫ ψ₁ ≫ ψ₀ = φ ≫ j₀)
    {ℒ₀ : InvertibleSheaf 𝒳₀} {L : InvertibleSheaf X}
    {e₀ : (InvertibleSheaf.pullback j₀).obj ℒ₀ ≅ L}
    {m : ContinuousMetric K L} (hm : IsInducedByModel h𝒳₀ ℒ₀ e₀ m) :
    ∃ e : (InvertibleSheaf.pullback jY).obj
        ((InvertibleSheaf.pullback ψ₁).obj ((InvertibleSheaf.pullback ψ₀).obj ℒ₀)) ≅
        (InvertibleSheaf.pullback φ).obj L,
      IsInducedByModel h𝒴
        ((InvertibleSheaf.pullback ψ₁).obj ((InvertibleSheaf.pullback ψ₀).obj ℒ₀))
        e (m.pullback φ) := by
  obtain ⟨e₂, he₂⟩ := hm.pullback φ h𝒳₀ h𝒴 (ψ₁ ≫ ψ₀) hψ_over hj_comm
  let ℒ_pb := (InvertibleSheaf.pullback ψ₁).obj ((InvertibleSheaf.pullback ψ₀).obj ℒ₀)
  let e_mid : ℒ_pb ≅ (InvertibleSheaf.pullback (ψ₁ ≫ ψ₀)).obj ℒ₀ :=
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒴)
      ((Scheme.Modules.pullbackComp ψ₁ ψ₀).app ℒ₀.obj)
  refine ⟨(InvertibleSheaf.pullback jY).mapIso e_mid ≪≫ e₂, ?_⟩
  rw [isInducedByModel_iff]
  intro p 𝒰 s hs
  let eMod : ℒ_pb.obj ≅ ((InvertibleSheaf.pullback (ψ₁ ≫ ψ₀)).obj ℒ₀).obj :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒴).ι.mapIso e_mid
  have hs' : reductionCenter h𝒴 p ∈
      ((InvertibleSheaf.pullback (ψ₁ ≫ ψ₀)).obj ℒ₀).obj.nonvanishingLocus
        (e_mid.hom.hom.app 𝒰 s) :=
    (Scheme.Modules.nonvanishingLocus_hom_app eMod s) ▸ hs
  have h1 :
      (((InvertibleSheaf.pullback jY).mapIso e_mid ≪≫ e₂).hom.hom.app (jY ⁻¹ᵁ 𝒰))
        (jY.pullbackSections ℒ_pb.obj 𝒰 s) =
      e₂.hom.hom.app (jY ⁻¹ᵁ 𝒰)
        (jY.pullbackSections ((InvertibleSheaf.pullback (ψ₁ ≫ ψ₀)).obj ℒ₀).obj 𝒰
          (e_mid.hom.hom.app 𝒰 s)) := by
    change e₂.hom.hom.app (jY ⁻¹ᵁ 𝒰)
      (((Scheme.Modules.pullback jY).map e_mid.hom.hom).app (jY ⁻¹ᵁ 𝒰)
        (jY.pullbackSections ℒ_pb.obj 𝒰 s)) = _
    rw [Scheme.Hom.pullbackSections_naturality]
  rw [h1]
  exact (isInducedByModel_iff h𝒴 _ e₂ (m.pullback φ)).mp
    he₂ p 𝒰 (e_mid.hom.hom.app 𝒰 s) hs'

omit [IsUltrametricDist K] in
lemma ofIso_eqToIso_apply {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {ι : Type*} (L : ι → InvertibleSheaf X) (m : ∀ i, ContinuousMetric K (L i))
    {i j : ι} (h : i = j) :
    (m i).ofIso (eqToIso (congrArg L h)) = m j := by
  subst h; simp [ContinuousMetric.ofIso_refl]

lemma isInducedByModel_eqToIso_left {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    {L : InvertibleSheaf X} {e : (InvertibleSheaf.pullback j).obj ℒ₂ ≅ L}
    {m : ContinuousMetric K L} (hℒ : ℒ₁ = ℒ₂)
    (hm : IsInducedByModel h𝒳 ℒ₂ e m) :
    IsInducedByModel h𝒳 ℒ₁
      (eqToIso (congrArg (InvertibleSheaf.pullback j).obj hℒ) ≪≫ e) m := by
  subst hℒ; simpa using hm

omit [IsUltrametricDist K] in
lemma ibp_real_estimate {ι : Type*} (S : Finset ι)
    (pot mult spB₂ spB₁ spA₂ spA₁ valH : ι → ℝ)
    (cA cB I₁ I₂ M eps : ℝ)
    (hibp : (∑ ξ ∈ S, pot ξ * mult ξ * spB₂ ξ) + cA * M -
        ((∑ ξ ∈ S, pot ξ * mult ξ * spB₁ ξ) + cA * M) =
      (∑ ξ ∈ S, (-valH ξ) * mult ξ * spA₂ ξ) + cB -
        ((∑ ξ ∈ S, (-valH ξ) * mult ξ * spA₁ ξ) + cB))
    (hI₁ : (∑ ξ ∈ S, (-valH ξ) * mult ξ * spA₁ ξ) = -I₁)
    (hI₂ : (∑ ξ ∈ S, (-valH ξ) * mult ξ * spA₂ ξ) = -I₂)
    (hmult : ∀ ξ, 0 ≤ mult ξ) (hB₁ : ∀ ξ, 0 ≤ spB₁ ξ)
    (hB₂ : ∀ ξ, 0 ≤ spB₂ ξ)
    (hpot : ∀ ξ, |pot ξ| ≤ eps) (hM₁ : ∑ ξ ∈ S, mult ξ * spB₁ ξ = M)
    (hM₂ : ∑ ξ ∈ S, mult ξ * spB₂ ξ = M) (hM_le : M ≤ |M|) (heps : 0 ≤ eps) :
    |I₁ - I₂| ≤ 2 * |M| * eps := by
  have hdiff : I₁ - I₂ =
      (∑ ξ ∈ S, pot ξ * mult ξ * spB₂ ξ) -
        (∑ ξ ∈ S, pot ξ * mult ξ * spB₁ ξ) := by
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, hI₂, hI₁, neg_sub_neg] at hibp
    exact hibp.symm
  have hbnd : ∀ sp : ι → ℝ, (∀ ξ, 0 ≤ sp ξ) → ∑ ξ ∈ S, mult ξ * sp ξ = M →
      |∑ ξ ∈ S, pot ξ * mult ξ * sp ξ| ≤ eps * M := fun sp hsp hsum ↦ by
    refine (Finset.abs_sum_le_sum_abs _ S).trans ?_
    calc ∑ ξ ∈ S, |pot ξ * mult ξ * sp ξ|
        = ∑ ξ ∈ S, |pot ξ| * (mult ξ * sp ξ) := Finset.sum_congr rfl fun ξ _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hmult ξ), abs_of_nonneg (hsp ξ), mul_assoc]
      _ ≤ ∑ ξ ∈ S, eps * (mult ξ * sp ξ) := Finset.sum_le_sum fun ξ _ ↦
          mul_le_mul_of_nonneg_right (hpot ξ) (mul_nonneg (hmult ξ) (hsp ξ))
      _ = eps * M := by rw [← Finset.mul_sum, hsum]
  rw [hdiff]
  calc |(∑ ξ ∈ S, pot ξ * mult ξ * spB₂ ξ) - (∑ ξ ∈ S, pot ξ * mult ξ * spB₁ ξ)|
      ≤ |∑ ξ ∈ S, pot ξ * mult ξ * spB₂ ξ| +
          |∑ ξ ∈ S, pot ξ * mult ξ * spB₁ ξ| := abs_sub _ _
    _ ≤ eps * M + eps * M := add_le_add (hbnd spB₂ hB₂ hM₂) (hbnd spB₁ hB₁ hM₁)
    _ ≤ eps * |M| + eps * |M| := by gcongr
    _ = 2 * |M| * eps := by ring

omit [IsUltrametricDist K] in
lemma zModel_rewrite_shilov {ι : Type*} (S : Finset ι)
    (ev_fn val_fn mult_fn sp_fn : ι → ℝ) (c : ℝ)
    (heq : ∀ ξ, ev_fn ξ = val_fn ξ + c) :
    (∑ ξ ∈ S, ev_fn ξ * mult_fn ξ * sp_fn ξ) =
      (∑ ξ ∈ S, val_fn ξ * mult_fn ξ * sp_fn ξ) +
        c * ∑ ξ ∈ S, mult_fn ξ * sp_fn ξ := by
  calc ∑ ξ ∈ S, ev_fn ξ * mult_fn ξ * sp_fn ξ
      = ∑ ξ ∈ S, (val_fn ξ * mult_fn ξ * sp_fn ξ +
          c * (mult_fn ξ * sp_fn ξ)) :=
        Finset.sum_congr rfl fun ξ _ ↦ by rw [heq ξ]; ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]

lemma zModel_zero_A {X X' Y 𝒳₀ 𝒳₁ 𝒳₀' 𝒳₁' 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))]
    [Scheme.Over X' (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral X'] [IsIntegral Y] [IsIntegral 𝒳₀] [IsIntegral 𝒴]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [IsProper (𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {j₀ : X ⟶ 𝒳₀} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀) (π₁₀' : 𝒳₁' ⟶ 𝒳₀')
    (ψ : 𝒴 ⟶ 𝒳₁) (ψ' : 𝒴 ⟶ 𝒳₁') (ψ_0' : 𝒳₀' ⟶ 𝒳₀)
    (hπ₁₀_over : π₁₀ ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψπ_eq : ψ ≫ π₁₀ = (ψ' ≫ π₁₀') ≫ ψ_0')
    {n : ℕ} (hnX' : X'.varietyDim K = n + 1) (hdim_Y : Y.varietyDim K = X'.varietyDim K)
    (hdim_YX : Y.varietyDim K = X.varietyDim K)
    (ℒs_fam : Fin (n + 2) → InvertibleSheaf 𝒳₀)
    (ts : Fin n → Fin (n + 2))
    (ℳ₀ : Fin n → InvertibleSheaf 𝒳₀')
    (hℳ₀ : ∀ k : Fin n, ℳ₀ k = (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam (ts k)))
    (t : Fin (n + 2))
    (ξ : topSpecialFiberPoints K Y 𝒴 h𝒴)
    (hnot : π₁₀ (ψ ξ.1) ∉ topSpecialFiberPoints K X 𝒳₀ h𝒳₀) :
    specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
        (Y.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
            ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t)) ℳ₀)
            (finCongr hnX' (finCongr hdim_Y i)))) = 0 := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let 𝒢₀ := (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t)
  have hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
  have hψπ_over : (ψ ≫ π₁₀) ≫ (𝒳₀ ↘ Spec (.of R)) = 𝒴 ↘ Spec (.of R) := by
    rw [Category.assoc, hπ₁₀_over, hψ_over]
  have hξ₀_sf :
      (𝒳₀ ↘ Spec (.of R)) ((ψ ≫ π₁₀) ξ.1) = IsLocalRing.closedPoint R := by
    change ((ψ ≫ π₁₀) ≫ (𝒳₀ ↘ Spec (.of R))) ξ.1 = IsLocalRing.closedPoint R
    rw [hψπ_over]; exact hξ_sf
  have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳₀ hξ₀_sf).toAlgebra
      Algebra.trdeg κ (𝒳₀.residueField ((ψ ≫ π₁₀) ξ.1)) <
        (Y.varietyDim K : Cardinal) := by
    rw [hdim_YX]
    refine lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳₀ hξ₀_sf)
      fun heq ↦ hnot ((mem_topSpecialFiberPoints_iff h𝒳₀).mpr
        ⟨hξ₀_sf, maximal_of_trdeg_eq_varietyDim h𝒳₀ hξ₀_sf heq, heq⟩)
  have hdim_X : X.varietyDim K = n + 1 := hdim_YX.symm.trans (hdim_Y.trans hnX')
  let ℒs_t_X : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₀ := fun i ↦
    if _ : i.val = 0 then ℒs_fam t else ℒs_fam (ts ⟨i.val - 1, by omega⟩)
  have hpb_zero := specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt h𝒳₀ h𝒴
    (ψ ≫ π₁₀) hψπ_over hξ_sf hξ₀_sf htr_lt (fun i ↦ ℒs_t_X (finCongr hdim_YX i))
  obtain ⟨W, _, _, ιW, _, hpropW, hfacW, hgenW, _⟩ :=
    exists_integral_specialFiber_component K 𝒴 hξ_sf
  rw [specialFiberPtSnapper_eq h𝒴 hξ_sf ιW hpropW hfacW hgenW le_rfl]
  dsimp only at hpb_zero
  rw [specialFiberPtSnapper_eq h𝒴 hξ_sf ιW hpropW hfacW hgenW le_rfl] at hpb_zero
  rw [← hpb_zero]
  refine snapperIntersection_congr_iso κ fun i ↦ ?_
  have hcomp_iso :
      (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀)
            (finCongr hnX' (finCongr hdim_Y i))) ≅
        (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj (ℒs_t_X (finCongr hdim_YX i)) := by
    let j_idx := finCongr hnX' (finCongr hdim_Y i)
    let k_idx := finCongr hdim_YX i
    have hk_val : k_idx.val = j_idx.val := rfl
    refine Fin.cases (motive := fun j ↦ ∀ k : Fin (X.varietyDim K), k.val = j.val →
        ((InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀) j) ≅
        (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj (ℒs_t_X k)))
      (fun k hk ↦ ?_) (fun s k hk ↦ ?_) j_idx k_idx hk_val
    · have hℒ_eq : ℒs_t_X k = ℒs_fam t := by simp [ℒs_t_X, hk]
      rw [Fin.cons_zero, hℒ_eq]
      exact ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒴)
        (((Scheme.Modules.pullbackComp (ψ' ≫ π₁₀') ψ_0').app (ℒs_fam t).obj) ≪≫
          ((Scheme.Modules.pullbackCongr hψπ_eq.symm).app (ℒs_fam t).obj))
    · have hk' : k.val = s.val + 1 := hk.trans (Fin.val_succ s)
      have hk0 : k.val ≠ 0 := by omega
      have hs_eq : (⟨k.val - 1, by omega⟩ : Fin n) = s := Fin.ext (by simp only; omega)
      have hℒ_eq : ℒs_t_X k = ℒs_fam (ts s) := by
        dsimp only [ℒs_t_X]
        rw [dite_eq_right hk0, hs_eq]
      rw [Fin.cons_succ, hℳ₀ s, hℒ_eq]
      exact ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒴)
        (((Scheme.Modules.pullbackComp (ψ' ≫ π₁₀') ψ_0').app (ℒs_fam (ts s)).obj) ≪≫
          ((Scheme.Modules.pullbackCongr hψπ_eq.symm).app (ℒs_fam (ts s)).obj))
  exact (InvertibleSheaf.pullback ιW).mapIso hcomp_iso.symm

lemma zModel_match_A {X X' Y 𝒳₀ 𝒳₁ 𝒳₀' 𝒳₁' 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))]
    [Scheme.Over X' (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral X'] [IsIntegral Y] [IsIntegral 𝒴]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [IsProper (𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {jY : Y ⟶ 𝒴} (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀) (π₁₀' : 𝒳₁' ⟶ 𝒳₀')
    (ψ : 𝒴 ⟶ 𝒳₁) (ψ' : 𝒴 ⟶ 𝒳₁') (ψ_0' : 𝒳₀' ⟶ 𝒳₀)
    (hψπ_eq : ψ ≫ π₁₀ = (ψ' ≫ π₁₀') ≫ ψ_0')
    {n : ℕ} (hn : X.varietyDim K = n + 1) (hnX' : X'.varietyDim K = n + 1)
    (hdim_Y : Y.varietyDim K = X'.varietyDim K) (hdim_YX : Y.varietyDim K = X.varietyDim K)
    (ℒs_fam : Fin (n + 2) → InvertibleSheaf 𝒳₀) (ts : Fin n → Fin (n + 2))
    (ℳ₀ : Fin n → InvertibleSheaf 𝒳₀')
    (hℳ₀ : ∀ k : Fin n, ℳ₀ k = (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam (ts k)))
    (t : Fin (n + 2)) (ℒs₀_t : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₀)
    (h0 : ℒs₀_t (finCongr hn.symm 0) = ℒs_fam t)
    (hs : ∀ (k : Fin n), ℒs₀_t (finCongr hn.symm k.succ) = ℒs_fam (ts k))
    (ξ : topSpecialFiberPoints K Y 𝒴 h𝒴) :
    specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
        (Y.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
            ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t)) ℳ₀)
            (finCongr hnX' (finCongr hdim_Y i)))) =
      specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
        (Y.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj
          (ℒs₀_t (finCongr hdim_YX i))) := by
  let κ := IsLocalRing.ResidueField (NormedField.valuationSubring K)
  let 𝒢₀ := (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t)
  have hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
  obtain ⟨W, _, _, ιW, _, hpropW, hfacW, hgenW, _⟩ :=
    exists_integral_specialFiber_component K 𝒴 hξ_sf
  rw [specialFiberPtSnapper_eq h𝒴 hξ_sf ιW hpropW hfacW hgenW le_rfl,
    specialFiberPtSnapper_eq h𝒴 hξ_sf ιW hpropW hfacW hgenW le_rfl]
  refine snapperIntersection_congr_iso κ fun i ↦ ?_
  have hcomp_iso :
      (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀)
            (finCongr hnX' (finCongr hdim_Y i))) ≅
        (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj (ℒs₀_t (finCongr hdim_YX i)) := by
    let j_idx := finCongr hnX' (finCongr hdim_Y i)
    let k_idx := finCongr hdim_YX i
    have hk_val : k_idx.val = j_idx.val := rfl
    refine Fin.cases (motive := fun j ↦ ∀ k : Fin (X.varietyDim K), k.val = j.val →
        ((InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀) j) ≅
        (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj (ℒs₀_t k)))
      (fun k hk ↦ ?_) (fun s k hk ↦ ?_) j_idx k_idx hk_val
    · have hk_eq : k = finCongr hn.symm 0 := Fin.ext (by simp [hk])
      rw [Fin.cons_zero, hk_eq, h0]
      exact ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒴)
        (((Scheme.Modules.pullbackComp (ψ' ≫ π₁₀') ψ_0').app (ℒs_fam t).obj) ≪≫
          ((Scheme.Modules.pullbackCongr hψπ_eq.symm).app (ℒs_fam t).obj))
    · have hk_eq : k = finCongr hn.symm s.succ := Fin.ext (by simpa using hk)
      rw [Fin.cons_succ, hk_eq, hs s, hℳ₀ s]
      exact ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒴)
        (((Scheme.Modules.pullbackComp (ψ' ≫ π₁₀') ψ_0').app (ℒs_fam (ts s)).obj) ≪≫
          ((Scheme.Modules.pullbackCongr hψπ_eq.symm).app (ℒs_fam (ts s)).obj))
  exact (InvertibleSheaf.pullback ιW).mapIso hcomp_iso.symm

end MainIBPHelpers

end AlgebraicGeometry.IBPLipschitz
