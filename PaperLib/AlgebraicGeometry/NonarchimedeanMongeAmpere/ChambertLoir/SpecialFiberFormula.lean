module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SpecialSnapper
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelExistence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProperCoherence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Special-Fiber Decomposition for Arbitrary Integral Proper Flat Models

Defines `specialFiberPtSnapper` canonically for any point in the special fiber of a proper `K°`-
model `(𝒳, j)` of an integral proper `K`-variety `X`, proves its independence of the choice of
integral component realization and its nonnegativity for vertically nef line bundles, and extends
the projective special-fiber decomposition from `SpecialSnapper` to arbitrary integral proper flat
models via Chow's lemma (`ProperCoherence.exists_projective_birational_of_isProper_isIntegral`).

## Main declarations

- `AlgebraicGeometry.specialFiberPtSnapper`, `AlgebraicGeometry.specialFiberPtSnapper_eq`,
  `AlgebraicGeometry.specialFiberPtSnapper_nonneg_of_isVerticallyNefOver`
- `AlgebraicGeometry.snapperIntersection_eq_sum_specialFiber_projective`
- `AlgebraicGeometry.snapperIntersection_eq_sum_specialFiber`
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open scoped BigOperators

namespace AlgebraicGeometry

section ComponentCongruence

private lemma not_isUnit_germ_congr_sf {𝒳 : Scheme.{u}} (U : 𝒳.Opens) (s : Γ(𝒳, U))
    {a b : 𝒳} (h : a = b) (ha : a ∈ U) (hb : b ∈ U) :
    ¬ IsUnit (𝒳.presheaf.germ U a ha s) → ¬ IsUnit (𝒳.presheaf.germ U b hb s) := by
  subst h; exact id

private lemma ker_le_comp_of_genericPoint_eq_sf {𝒳 V₁ V₂ : Scheme.{u}}
    [IsIntegral V₁] [IsIntegral V₂] (ι₁ : V₁ ⟶ 𝒳) (ι₂ : V₂ ⟶ 𝒳)
    (hgen : ι₁ (genericPoint V₁) = ι₂ (genericPoint V₂)) :
    ι₂.ker ≤ ι₁.ker := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U s hs ↦ ?_
  rw [RingHom.mem_ker]
  have hs0 : ι₂.app U.1 s = 0 := RingHom.mem_ker.mp (ι₂.ideal_ker_le U hs)
  by_cases hξU : ι₁ (genericPoint V₁) ∈ U.1
  · have hg₁ : ι₁ (genericPoint V₁) ∈ U.1 := hξU
    have hg₂ : ι₂ (genericPoint V₂) ∈ U.1 := hgen ▸ hξU
    have hst₂ : ι₂.stalkMap (genericPoint V₂)
        (𝒳.presheaf.germ U.1 (ι₂ (genericPoint V₂)) hg₂ s) = 0 := by
      rw [Scheme.Hom.germ_stalkMap_apply, hs0, map_zero]
    have hnu₂ : ¬ IsUnit (𝒳.presheaf.germ U.1 (ι₂ (genericPoint V₂)) hg₂ s) :=
      fun hu ↦
        not_isUnit_zero (hst₂ ▸ hu.map (ι₂.stalkMap (genericPoint V₂)).hom)
    have hnu₁ : ¬ IsUnit (𝒳.presheaf.germ U.1 (ι₁ (genericPoint V₁)) hg₁ s) :=
      not_isUnit_germ_congr_sf U.1 s hgen.symm hg₂ hg₁ hnu₂
    have hst₁ : ι₁.stalkMap (genericPoint V₁)
        (𝒳.presheaf.germ U.1 (ι₁ (genericPoint V₁)) hg₁ s) = 0 := by
      by_contra hne
      have hu : IsUnit (ι₁.stalkMap (genericPoint V₁)
          (𝒳.presheaf.germ U.1 (ι₁ (genericPoint V₁)) hg₁ s)) :=
        isUnit_iff_ne_zero.mpr hne
      exact hnu₁ (isUnit_of_map_unit (ι₁.stalkMap (genericPoint V₁)).hom _ hu)
    rw [Scheme.Hom.germ_stalkMap_apply] at hst₁
    have h0 : V₁.presheaf.germ (ι₁ ⁻¹ᵁ U.1) (genericPoint V₁) hg₁ 0 = 0 := map_zero _
    exact germ_injective_of_isIntegral (X := V₁) (genericPoint V₁) hg₁ (hst₁.trans h0.symm)
  · have hbot : ι₁ ⁻¹ᵁ U.1 = ⊥ := by
      apply Opens.ext
      exact Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        have hgen_mem : genericPoint V₁ ∈ ι₁ ⁻¹ᵁ U.1 :=
          ((genericPoint_spec V₁).mem_open_set_iff
            (ι₁ ⁻¹ᵁ U.1).isOpen).mpr ⟨w, trivial, hw⟩
        exact hξU hgen_mem
    have hsub : Subsingleton Γ(V₁, ι₁ ⁻¹ᵁ U.1) := hbot ▸ inferInstance
    exact Subsingleton.elim _ 0

private lemma iso_of_specialFiber_closedSubscheme_genericPoint_eq {R : Type u} [CommRing R]
    [IsLocalRing R] {𝒳 V₁ V₂ : Scheme.{u}} [Scheme.Over 𝒳 (Spec (.of R))]
    [Scheme.Over V₁ (Spec (.of (IsLocalRing.ResidueField R)))]
    [Scheme.Over V₂ (Spec (.of (IsLocalRing.ResidueField R)))]
    [IsIntegral V₁] [IsIntegral V₂]
    (ι₁ : V₁ ⟶ 𝒳) [IsClosedImmersion ι₁]
    (ι₂ : V₂ ⟶ 𝒳) [IsClosedImmersion ι₂]
    (hfac₁ : ι₁ ≫ (𝒳 ↘ Spec (.of R)) =
      (V₁ ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (hfac₂ : ι₂ ≫ (𝒳 ↘ Spec (.of R)) =
      (V₂ ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (hgen : ι₁ (genericPoint V₁) = ι₂ (genericPoint V₂)) :
    ∃ e : V₁ ≅ V₂,
      e.hom.IsOver (Spec (.of (IsLocalRing.ResidueField R))) ∧ e.hom ≫ ι₂ = ι₁ := by
  let g : V₁ ⟶ V₂ :=
    IsClosedImmersion.lift ι₂ ι₁ (ker_le_comp_of_genericPoint_eq_sf ι₁ ι₂ hgen)
  let h : V₂ ⟶ V₁ :=
    IsClosedImmersion.lift ι₁ ι₂ (ker_le_comp_of_genericPoint_eq_sf ι₂ ι₁ hgen.symm)
  have hg : g ≫ ι₂ = ι₁ :=
    IsClosedImmersion.lift_fac ι₂ ι₁ (ker_le_comp_of_genericPoint_eq_sf ι₁ ι₂ hgen)
  have hh : h ≫ ι₁ = ι₂ :=
    IsClosedImmersion.lift_fac ι₁ ι₂ (ker_le_comp_of_genericPoint_eq_sf ι₂ ι₁ hgen.symm)
  have hgh : g ≫ h = 𝟙 V₁ :=
    (cancel_mono ι₁).mp (by rw [Category.assoc, hh, hg, Category.id_comp])
  have hhg : h ≫ g = 𝟙 V₂ :=
    (cancel_mono ι₂).mp (by rw [Category.assoc, hg, hh, Category.id_comp])
  let e : V₁ ≅ V₂ := ⟨g, h, hgh, hhg⟩
  let iκ : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hover : e.hom.IsOver (Spec (.of (IsLocalRing.ResidueField R))) := by
    rw [Scheme.Hom.isOver_iff]
    apply (cancel_mono iκ).mp
    calc (e.hom ≫ (V₂ ↘ Spec (.of (IsLocalRing.ResidueField R)))) ≫ iκ
        = e.hom ≫ ((V₂ ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫ iκ) :=
          Category.assoc _ _ _
      _ = e.hom ≫ (ι₂ ≫ (𝒳 ↘ Spec (.of R))) := by rw [← hfac₂]
      _ = (e.hom ≫ ι₂) ≫ (𝒳 ↘ Spec (.of R)) := (Category.assoc _ _ _).symm
      _ = ι₁ ≫ (𝒳 ↘ Spec (.of R)) := by rw [hg]
      _ = (V₁ ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫ iκ := hfac₁
  exact ⟨e, hover, hg⟩

private lemma functionFieldDegree_isIso_eq_one (k : Type u) [Field k] {V₁ V₂ : Scheme.{u}}
    [Scheme.Over V₁ (Spec (.of k))] [Scheme.Over V₂ (Spec (.of k))]
    [IsIntegral V₁] [IsIntegral V₂]
    [LocallyOfFiniteType (V₁ ↘ Spec (.of k))] [LocallyOfFiniteType (V₂ ↘ Spec (.of k))]
    (e : V₁ ≅ V₂) (he_over : e.hom.IsOver (Spec (.of k))) :
    have _ : IsDominant e.hom := inferInstance
    SchemeWeilDivisor.functionFieldDegree e.hom = 1 ∧ V₁.varietyDim k = V₂.varietyDim k := by
  have _ : IsDominant e.hom := inferInstance
  have _ : IsDominant e.inv := inferInstance
  have hff_congr : ∀ {W Z : Scheme.{u}} [IrreducibleSpace W] [IrreducibleSpace Z]
      {f g : W ⟶ Z} [IsDominant f] [IsDominant g],
      f = g → f.functionFieldMap = g.functionFieldMap := fun h ↦ by subst h; rfl
  have _ : IsIso e.hom.functionFieldMap := by
    refine ⟨e.inv.functionFieldMap, ?_, ?_⟩
    · rw [← Scheme.Hom.functionFieldMap_comp]
      exact (hff_congr e.inv_hom_id).trans Scheme.Hom.functionFieldMap_id
    · rw [← Scheme.Hom.functionFieldMap_comp]
      exact (hff_congr e.hom_inv_id).trans Scheme.Hom.functionFieldMap_id
  let eFF : V₂.functionField ≃+* V₁.functionField :=
    (asIso e.hom.functionFieldMap).commRingCatIsoToRingEquiv
  have hrange_top : e.hom.functionFieldMap.hom.fieldRange = ⊤ := by
    ext x
    simp only [Subfield.mem_top, iff_true, RingHom.mem_fieldRange]
    exact (ConcreteCategory.bijective_of_isIso e.hom.functionFieldMap).2 x
  let eL : V₁.functionField ≃ₗ[e.hom.functionFieldMap.hom.fieldRange]
      e.hom.functionFieldMap.hom.fieldRange :=
    { toFun := fun x ↦ ⟨x, hrange_top.symm ▸ trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdeg : SchemeWeilDivisor.functionFieldDegree e.hom = 1 := by
    rw [SchemeWeilDivisor.functionFieldDegree_def, eL.finrank_eq, Module.finrank_self]
  let _ : Algebra k V₁.functionField :=
    (algebraMap k V₁.functionField).toAlgebra
  let _ : Algebra k V₂.functionField :=
    (algebraMap k V₂.functionField).toAlgebra
  have hcomp_k : ∀ c : k,
      eFF (algebraMap k V₂.functionField c) = algebraMap k V₁.functionField c := fun c ↦ by
    have hpb := he_over.comp_over
    have happ := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hpb)
      ((Scheme.ΓSpecIso (.of k)).inv c)
    rw [Scheme.Hom.comp_appTop] at happ
    rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToFunctionField_apply, Scheme.baseRingToFunctionField_apply,
      Scheme.Modules.baseRingToGlobalSections_apply,
      Scheme.Modules.baseRingToGlobalSections_apply]
    change e.hom.functionFieldMap (V₂.germToFunctionField ⊤
        ((V₂ ↘ Spec (.of k)).appTop ((Scheme.ΓSpecIso (.of k)).inv c))) = _
    rw [← CommRingCat.comp_apply, Scheme.Hom.germToFunctionField_functionFieldMap,
      CommRingCat.comp_apply]
    have happ' : e.hom.app ⊤ ((V₂ ↘ Spec (.of k)).appTop ((Scheme.ΓSpecIso (.of k)).inv c)) =
        (V₁ ↘ Spec (.of k)).appTop ((Scheme.ΓSpecIso (.of k)).inv c) := happ
    rw [happ']
    rfl
  let eAlg : V₂.functionField ≃ₐ[k] V₁.functionField :=
    AlgEquiv.ofRingEquiv (f := eFF) hcomp_k
  have hdim : V₁.varietyDim k = V₂.varietyDim k := by
    apply Nat.cast_injective (R := Cardinal)
    rw [Scheme.cast_varietyDim_eq_trdeg_functionField k,
      Scheme.cast_varietyDim_eq_trdeg_functionField k, eAlg.trdeg_eq]
  exact ⟨hdeg, hdim⟩

private lemma snapperIntersection_specialFiber_closedSubscheme_congr {R : Type u} [CommRing R]
    [IsLocalRing R] {𝒳 V₁ V₂ : Scheme.{u}} [Scheme.Over 𝒳 (Spec (.of R))]
    [Scheme.Over V₁ (Spec (.of (IsLocalRing.ResidueField R)))]
    [Scheme.Over V₂ (Spec (.of (IsLocalRing.ResidueField R)))]
    [IsIntegral V₁] [IsIntegral V₂]
    [IsProper (V₁ ↘ Spec (.of (IsLocalRing.ResidueField R)))]
    [IsProper (V₂ ↘ Spec (.of (IsLocalRing.ResidueField R)))]
    (ι₁ : V₁ ⟶ 𝒳) [IsClosedImmersion ι₁]
    (ι₂ : V₂ ⟶ 𝒳) [IsClosedImmersion ι₂]
    (hfac₁ : ι₁ ≫ (𝒳 ↘ Spec (.of R)) =
      (V₁ ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (hfac₂ : ι₂ ≫ (𝒳 ↘ Spec (.of R)) =
      (V₂ ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (hgen : ι₁ (genericPoint V₁) = ι₂ (genericPoint V₂))
    {d : ℕ} (hd₁ : V₁.varietyDim (IsLocalRing.ResidueField R) ≤ d)
    (ℒs : Fin d → InvertibleSheaf 𝒳) :
    snapperIntersection (IsLocalRing.ResidueField R) d
        (fun i ↦ (InvertibleSheaf.pullback ι₁).obj (ℒs i)) =
      snapperIntersection (IsLocalRing.ResidueField R) d
        (fun i ↦ (InvertibleSheaf.pullback ι₂).obj (ℒs i)) := by
  let κ := IsLocalRing.ResidueField R
  obtain ⟨e, he_over, hg⟩ :=
    iso_of_specialFiber_closedSubscheme_genericPoint_eq ι₁ ι₂ hfac₁ hfac₂ hgen
  have _ : IsDominant e.hom := inferInstance
  obtain ⟨hdeg, hdim⟩ := functionFieldDegree_isIso_eq_one κ e he_over
  have hcomp : ∀ i, (InvertibleSheaf.pullback ι₁).obj (ℒs i) ≅
      (InvertibleSheaf.pullback e.hom).obj ((InvertibleSheaf.pullback ι₂).obj (ℒs i)) :=
    fun i ↦
      let eM := ((Scheme.Modules.pullbackCongr hg.symm).app (ℒs i).obj) ≪≫
        ((Scheme.Modules.pullbackComp e.hom ι₂).app (ℒs i).obj).symm
      ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V₁) eM
  rw [snapperIntersection_congr_iso κ fun i ↦ (hcomp i).symm]
  rcases Nat.lt_or_eq_of_le hd₁ with hlt | heq
  · have hlt₂ : V₂.varietyDim κ < d := hdim ▸ hlt
    rw [snapperIntersection_eq_zero_of_varietyDim_lt κ hlt,
      snapperIntersection_eq_zero_of_varietyDim_lt κ hlt₂]
  · have heq₂ : V₂.varietyDim κ = d := hdim ▸ heq
    rw [snapperIntersection_pullback_eq_degree_mul κ e.hom heq heq₂, hdeg, Nat.cast_one, one_mul]

end ComponentCongruence

section SpecialFiberPtSnapperDef

/-- Top Snapper–Kleiman intersection of `ℒs` restricted to the integral special-fiber closed
subscheme with generic point `ξ` in `𝒳_s`. -/
@[expose]
noncomputable def specialFiberPtSnapper (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {ξ : 𝒳} (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (d : ℕ) (ℒs : Fin d → InvertibleSheaf 𝒳) : ℤ :=
  let h := exists_integral_specialFiber_component K 𝒳 hξ
  let _ := h.choose_spec.choose
  let _ := h.choose_spec.choose_spec.choose
  let ι := h.choose_spec.choose_spec.choose_spec.choose
  snapperIntersection (IsLocalRing.ResidueField (NormedField.valuationSubring K)) d
    (fun i ↦ (InvertibleSheaf.pullback ι).obj (ℒs i))

/-- Characterization of `specialFiberPtSnapper` via any integral closed subscheme realization
`ι : V ⟶ 𝒳` over `Spec κ(K°)` with generic point `ξ`. -/
theorem specialFiberPtSnapper_eq {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ξ : 𝒳} (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    {V : Scheme.{u}}
    [V.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    [IsIntegral V] (ι : V ⟶ 𝒳) [IsClosedImmersion ι]
    (hpropV :
      IsProper (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))))
    (hfacV : ι ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue (NormedField.valuationSubring K))))
    (hgenV : ι (genericPoint V) = ξ) {d : ℕ} (hd : X.varietyDim K ≤ d)
    (ℒs : Fin d → InvertibleSheaf 𝒳) :
    let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
    specialFiberPtSnapper K 𝒳 hξ d ℒs =
      snapperIntersection (IsLocalRing.ResidueField (NormedField.valuationSubring K)) d
        (fun i ↦ (InvertibleSheaf.pullback ι).obj (ℒs i)) := by
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let h := exists_integral_specialFiber_component K 𝒳 hξ
  let V₀ := h.choose
  let _ := h.choose_spec.choose
  let _ := h.choose_spec.choose_spec.choose
  let ι₀ := h.choose_spec.choose_spec.choose_spec.choose
  let _ : IsClosedImmersion ι₀ := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hprop₀ : IsProper (V₀ ↘ Spec (.of κ)) := hspec.1
  have hfac₀ := hspec.2.1
  have hgen₀ := hspec.2.2.1
  have hdim₀_tr := hspec.2.2.2
  have htr_le : (V₀.varietyDim κ : Cardinal) ≤ (X.varietyDim K : Cardinal) := by
    let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
    rw [hdim₀_tr]
    exact trdeg_residueField_le_varietyDim_of_model K h𝒳 hξ
  have hV₀_le : V₀.varietyDim κ ≤ d := le_trans (Nat.cast_le.mp htr_le) hd
  exact snapperIntersection_specialFiber_closedSubscheme_congr ι₀ ι hfac₀ hfacV
    (hgen₀.trans hgenV.symm) hV₀_le ℒs

private lemma snapperIntersection_nonneg_of_isNefOver_eq (k : Type u) [Field k] {V : Scheme.{u}}
    [Scheme.Over V (Spec (.of k))] [IsIntegral V] [IsProper (V ↘ Spec (.of k))]
    {d : ℕ} (hd : V.varietyDim k = d) (Ls : Fin d → InvertibleSheaf V)
    (hnef : ∀ i, IsNefOver k (Ls i)) :
    0 ≤ snapperIntersection k d Ls := by
  subst hd
  exact snapperIntersection_nonneg_of_isNefOver k Ls hnef

/-- Nonnegativity of `specialFiberPtSnapper` for vertically nef line bundles on an integral proper
flat model. -/
theorem specialFiberPtSnapper_nonneg_of_isVerticallyNefOver {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ξ : 𝒳} (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    {d : ℕ} (hd : X.varietyDim K ≤ d) (ℒs : Fin d → InvertibleSheaf 𝒳)
    (hnef : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs i)) :
    let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
    0 ≤ specialFiberPtSnapper K 𝒳 hξ d ℒs := by
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  obtain ⟨V, _, _, ι, _, hpropV, hfacV, hgenV, htrV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξ
  dsimp only
  rw [specialFiberPtSnapper_eq h𝒳 hξ ι hpropV hfacV hgenV hd ℒs]
  have htr_le : (V.varietyDim κ : Cardinal) ≤ (X.varietyDim K : Cardinal) := by
    let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
    rw [htrV]
    exact trdeg_residueField_le_varietyDim_of_model K h𝒳 hξ
  have hV_le : V.varietyDim κ ≤ d := le_trans (Nat.cast_le.mp htr_le) hd
  rcases Nat.lt_or_eq_of_le hV_le with hlt | heq
  · rw [snapperIntersection_eq_zero_of_varietyDim_lt κ hlt]
  · exact snapperIntersection_nonneg_of_isNefOver_eq κ heq _
      (fun i ↦ (hnef i).isNefOver_pullback ι hfacV)

/-- Vanishing of `specialFiberPtSnapper` whenever `trdeg_{κ(K°)} κ(ξ) < d`. -/
theorem specialFiberPtSnapper_eq_zero_of_trdeg_lt {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ξ : 𝒳} (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    {d : ℕ} (hd : X.varietyDim K ≤ d)
    (htr : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) < (d : Cardinal))
    (ℒs : Fin d → InvertibleSheaf 𝒳) :
    let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
    specialFiberPtSnapper K 𝒳 hξ d ℒs = 0 := by
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  obtain ⟨V, _, _, ι, _, hpropV, hfacV, hgenV, htrV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξ
  dsimp only
  rw [specialFiberPtSnapper_eq h𝒳 hξ ι hpropV hfacV hgenV hd ℒs]
  have hV_lt : V.varietyDim κ < d := by
    let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
    exact Nat.cast_lt.mp (htrV.trans_lt htr)
  exact snapperIntersection_eq_zero_of_varietyDim_lt κ hV_lt _

end SpecialFiberPtSnapperDef

section ProjectiveSpecialFiber

private lemma range_specMap_residue_sf {R : Type u} [CommRing R] [IsLocalRing R] :
    Set.range (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) =
      {IsLocalRing.closedPoint R} := by
  ext q
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    apply PrimeSpectrum.ext
    ext r
    have hbot : x.asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right x.isPrime.ne_top
    change IsLocalRing.residue R r ∈ x.asIdeal ↔ r ∈ IsLocalRing.maximalIdeal R
    rw [hbot, Ideal.mem_bot, IsLocalRing.residue_eq_zero_iff]
  · rintro rfl
    refine ⟨IsLocalRing.closedPoint (IsLocalRing.ResidueField R), ?_⟩
    apply PrimeSpectrum.ext
    ext r
    have hbot : (IsLocalRing.closedPoint (IsLocalRing.ResidueField R)).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right
        (IsLocalRing.closedPoint (IsLocalRing.ResidueField R)).isPrime.ne_top
    change IsLocalRing.residue R r ∈
        (IsLocalRing.closedPoint (IsLocalRing.ResidueField R)).asIdeal ↔
      r ∈ IsLocalRing.maximalIdeal R
    rw [hbot, Ideal.mem_bot, IsLocalRing.residue_eq_zero_iff]

private lemma maximal_specialFiber_of_isMax_pullback {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))]
    {z : (pullback (𝒳 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) : Scheme.{u})}
    (hz : IsMax z) :
    Maximal (fun w : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) w = IsLocalRing.closedPoint R)
      (pullback.fst (𝒳 ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) z) := by
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let 𝒳s := pullback p𝒳 iκ
  let fst : 𝒳s ⟶ 𝒳 := pullback.fst p𝒳 iκ
  let snd : 𝒳s ⟶ Spec (.of κ) := pullback.snd p𝒳 iκ
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsClosedImmersion fst := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback p𝒳 iκ).flip ‹IsClosedImmersion iκ›
  have hrange : Set.range fst = {w : 𝒳 | p𝒳 w = IsLocalRing.closedPoint R} := by
    rw [Scheme.Pullback.range_fst, range_specMap_residue_sf]
    rfl
  refine ⟨?_, fun w hw hle ↦ ?_⟩
  · have hcomm : p𝒳 (fst z) = iκ (snd z) :=
      congrArg (fun f : 𝒳s ⟶ Spec (.of R) ↦ f z) (IsPullback.of_hasPullback p𝒳 iκ).w
    change p𝒳 (fst z) = IsLocalRing.closedPoint R
    rw [hcomm]
    exact residue_map_pt_eq_closedPoint snd z
  · have hw' : w ∈ Set.range fst := hrange.symm ▸ hw
    obtain ⟨w', rfl⟩ := hw'
    have hsp : fst w' ⤳ fst z := Scheme.le_iff_specializes.mp hle
    have hsp_s : w' ⤳ z := fst.isClosedEmbedding.isInducing.specializes_iff.mp hsp
    have hle_s : z ≤ w' := Scheme.le_iff_specializes.mpr hsp_s
    have hback : w' ≤ z := hz hle_s
    have hsp_back : z ⤳ w' := Scheme.le_iff_specializes.mp hback
    exact le_of_eq (congrArg fst (hsp_s.antisymm hsp_back).eq)

/-- **Special-Fiber Decomposition (Projective Case)**: for a projective integral proper flat
model `(𝒳, j)` of an integral proper `K`-variety `X` of dimension `d`,
`snapperIntersection K d (j^* ℒs)` equals
`∑ ξ ∈ M_𝒳, mult(ξ) · specialFiberPtSnapper K 𝒳 ξ d ℒs`. -/
theorem snapperIntersection_eq_sum_specialFiber_projective (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
    snapperIntersection K (X.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback j).obj (ℒs i)) =
      ∑ ξ : (finite_maximal_specialFiber K 𝒳).toFinset,
        (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity
            ξ.1 : ℕ) : ℤ) *
          specialFiberPtSnapper K 𝒳
            ((finite_maximal_specialFiber K 𝒳).mem_toFinset.mp ξ.2).1
            (X.varietyDim K) ℒs := by
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let 𝒳s : Scheme.{u} := pullback p𝒳 iκ
  let fst : 𝒳s ⟶ 𝒳 := pullback.fst p𝒳 iκ
  let snd : 𝒳s ⟶ Spec (.of κ) := pullback.snd p𝒳 iκ
  let _ : 𝒳s.Over (Spec (.of κ)) := ⟨snd⟩
  have hpb_s : IsPullback fst (𝒳s ↘ Spec (.of κ)) p𝒳 iκ :=
    IsPullback.of_hasPullback p𝒳 iκ
  have _ : IsProper (𝒳s ↘ Spec (.of κ)) :=
    MorphismProperty.of_isPullback hpb_s h𝒳.isProper_model
  have _ : LocallyOfFiniteType (𝒳s ↘ Spec (.of κ)) := inferInstance
  have _ : IsNoetherian 𝒳s :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (𝒳s ↘ Spec (.of κ))
  have _ : NoetherianSpace 𝒳s := inferInstance
  have _ : (𝟙_ 𝒳s.Modules).IsCoherent := inferInstance
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsClosedImmersion fst :=
    MorphismProperty.of_isPullback hpb_s.flip ‹IsClosedImmersion iκ›
  have hm𝒳s : topologicalKrullDim 𝒳s ≤ (X.varietyDim K : WithBot ℕ∞) :=
    topologicalKrullDim_specialFiber_le K h𝒳 fst hpb_s
  have hmain := snapperIntersection_specialFiber_projective K h𝒳 ℒs fst hpb_s
  rw [hmain,
    snapperSheaf_eq_sum_stalk_length κ hm𝒳s ⊤ (𝟙_ 𝒳s.Modules) (isSupportedOn_top _)
      (fun i ↦ (InvertibleSheaf.pullback fst).obj (ℒs i))]
  let Mfin := (finite_maximal_specialFiber K 𝒳).toFinset
  have hrange : Set.range fst = {w : 𝒳 | p𝒳 w = IsLocalRing.closedPoint R} := by
    rw [Scheme.Pullback.range_fst, range_specMap_residue_sf]
    rfl
  have hbij : ∀ z ∈ maxPointFinset 𝒳s, fst z ∈ Mfin := fun z hz ↦ by
    rw [mem_maxPointFinset_iff] at hz
    have hmax := maximal_specialFiber_of_isMax_pullback 𝒳 hz
    rw [Set.Finite.mem_toFinset]
    exact ⟨hmax.1, hmax⟩
  have hsurj : ∀ ξ ∈ Mfin, ∃ z ∈ maxPointFinset 𝒳s, fst z = ξ := fun ξ hξM ↦ by
    rw [Set.Finite.mem_toFinset] at hξM
    have hξr : ξ ∈ Set.range fst := hrange.symm ▸ hξM.1
    obtain ⟨z, rfl⟩ := hξr
    refine ⟨z, mem_maxPointFinset_iff.mpr fun w hle ↦ ?_, rfl⟩
    have hsp : fst w ⤳ fst z := (Scheme.le_iff_specializes.mp hle).map fst.continuous
    have hfw : p𝒳 (fst w) = IsLocalRing.closedPoint R := by
      change fst w ∈ {x : 𝒳 | p𝒳 x = IsLocalRing.closedPoint R}
      rw [← hrange]
      exact ⟨w, rfl⟩
    have hle_X : fst w ≤ fst z := hξM.2.2 hfw (Scheme.le_iff_specializes.mpr hsp)
    exact le_of_eq (fst.isClosedEmbedding.injective
      ((hsp.antisymm (Scheme.le_iff_specializes.mp hle_X)).eq))
  rw [← Finset.sum_coe_sort (maxPointFinset 𝒳s)]
  refine Fintype.sum_bijective
    (fun z : maxPointFinset 𝒳s ↦ (⟨fst z.1, hbij z.1 z.2⟩ : Mfin))
    ⟨fun z₁ z₂ heq ↦ Subtype.ext (fst.isClosedEmbedding.injective
      (congrArg Subtype.val heq)), fun ξ ↦ by
      obtain ⟨z, hz, hzeq⟩ := hsurj ξ.1 ξ.2
      exact ⟨⟨z, hz⟩, Subtype.ext hzeq⟩⟩ _ _ fun z ↦ ?_
  have hzmax : IsMax z.1 := mem_maxPointFinset_iff.mp z.2
  have hmax : Maximal (fun w : 𝒳 ↦ p𝒳 w = IsLocalRing.closedPoint R) (fst z.1) :=
    maximal_specialFiber_of_isMax_pullback 𝒳 hzmax
  rw [length_stalk_unit_eq_self, length_stalk_specialFiber_eq_fiberMultiplicity 𝒳 hmax]
  refine congrArg ((((p𝒳.fiberMultiplicity (fst z.1) : ℕ) : ℤ) * ·)) ?_
  let Z := closedSubschemePt 𝒳s z.1
  let iZ : Z ⟶ 𝒳s := closedSubschemePtι 𝒳s z.1
  let _ : Z.Over (Spec (.of κ)) := ⟨iZ ≫ (𝒳s ↘ Spec (.of κ))⟩
  have _ : IsIntegral Z := isIntegral_closedSubschemePt 𝒳s z.1
  have _ : IsClosedImmersion (iZ ≫ fst) := inferInstance
  have _ : IsProper (Z ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ iZ (𝒳s ↘ Spec (.of κ)) inferInstance inferInstance
  have hfacZ : (iZ ≫ fst) ≫ p𝒳 = (Z ↘ Spec (.of κ)) ≫ iκ := by
    rw [Category.assoc, hpb_s.w]; rfl
  have hgenZ : (iZ ≫ fst) (genericPoint Z) = fst z.1 := by
    change fst (iZ (genericPoint Z)) = fst z.1
    rw [closedSubschemePtι_genericPoint]
  have hcomp_pb : ∀ i,
      (InvertibleSheaf.pullback iZ).obj ((InvertibleSheaf.pullback fst).obj (ℒs i)) ≅
        (InvertibleSheaf.pullback (iZ ≫ fst)).obj (ℒs i) := fun i ↦
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z)
      ((Scheme.Modules.pullbackComp iZ fst).app (ℒs i).obj)
  have hcongr := snapperIntersection_congr_iso κ fun i ↦ (hcomp_pb i).symm
  rw [closedSubschemePtSnapper_def, hcongr]
  exact (specialFiberPtSnapper_eq h𝒳 hmax.1 (iZ ≫ fst) inferInstance
    hfacZ hgenZ le_rfl ℒs).symm

end ProjectiveSpecialFiber

section ArbitrarySpecialFiber

/-- Any point of maximal transcendence degree `X.varietyDim K` in the special fiber `𝒳_s` is
maximal among all points of `𝒳_s` under specialization. -/
theorem maximal_of_trdeg_eq_varietyDim {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ξ : 𝒳} (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htr : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) = (X.varietyDim K : Cardinal)) :
    Maximal (fun w : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) w =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ := by
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let 𝒳s : Scheme.{u} := pullback p𝒳 iκ
  let fst : 𝒳s ⟶ 𝒳 := pullback.fst p𝒳 iκ
  let snd : 𝒳s ⟶ Spec (.of κ) := pullback.snd p𝒳 iκ
  let _ : 𝒳s.Over (Spec (.of κ)) := ⟨snd⟩
  have hpb_s : IsPullback fst snd p𝒳 iκ := IsPullback.of_hasPullback p𝒳 iκ
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsClosedImmersion fst :=
    MorphismProperty.of_isPullback hpb_s.flip ‹IsClosedImmersion iκ›
  have hrange : Set.range fst = {w : 𝒳 | p𝒳 w = IsLocalRing.closedPoint R} := by
    rw [Scheme.Pullback.range_fst, range_specMap_residue_sf]
    rfl
  refine ⟨hξ, fun w hw hle ↦ ?_⟩
  obtain ⟨V, _, _, ι, _, _, hfacV, hgenV, hdimV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξ
  let ι' : V ⟶ 𝒳s := hpb_s.lift ι (V ↘ Spec (.of κ)) hfacV
  have hι'_fst : ι' ≫ fst = ι := hpb_s.lift_fst _ _ _
  have _ : IsClosedImmersion ι' := by
    have _ : IsClosedImmersion (ι' ≫ fst) := by rw [hι'_fst]; infer_instance
    exact IsClosedImmersion.of_comp ι' fst
  have hξr : ξ ∈ Set.range fst := hrange.symm ▸ hξ
  have hwr : w ∈ Set.range fst := hrange.symm ▸ hw
  obtain ⟨z₁, hz₁⟩ := hξr
  obtain ⟨z₂, hz₂⟩ := hwr
  have hι'_gen : ι' (genericPoint V) = z₁ :=
    fst.isClosedEmbedding.injective (by
      change (ι' ≫ fst) (genericPoint V) = fst z₁
      rw [hι'_fst, hgenV, hz₁])
  have hι'_range : Set.range ι' = closure ({z₁} : Set 𝒳s) := by
    have hcl_gen : closure ({genericPoint V} : Set V) = Set.univ := genericPoint_spec V
    rw [← Set.image_univ, ← hcl_gen,
      ← ι'.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous ι'.continuous]
    simp [hι'_gen]
  have hsp : w ⤳ ξ := Scheme.le_iff_specializes.mp hle
  have hsp_s : z₂ ⤳ z₁ := fst.isClosedEmbedding.isInducing.specializes_iff.mp (by
    rw [hz₁, hz₂]; exact hsp)
  have hsub_cl : closure ({z₁} : Set 𝒳s) ⊆ closure ({z₂} : Set 𝒳s) :=
    isClosed_closure.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp_s))
  by_contra hnot
  have hne_z : z₁ ≠ z₂ := fun h ↦ hnot (by
    have hwx : w = ξ := by rw [← hz₂, ← hz₁, h]
    rw [hwx])
  have hne_cl : closure ({z₁} : Set 𝒳s) ≠ closure ({z₂} : Set 𝒳s) := fun heq ↦
    hne_z <| by
      have hz₂_mem : z₂ ∈ closure ({z₁} : Set 𝒳s) := heq ▸ subset_closure rfl
      exact ((specializes_iff_mem_closure.mpr hz₂_mem).antisymm hsp_s).eq
  let C₂ : Set 𝒳s := closure ({z₂} : Set 𝒳s)
  have _ : IrreducibleSpace C₂ :=
    Subtype.irreducibleSpace isIrreducible_singleton.closure
  let K₁ : Closeds C₂ :=
    ⟨Subtype.val ⁻¹' closure ({z₁} : Set 𝒳s),
      isClosed_closure.preimage continuous_subtype_val⟩
  have hK₁_ne : (K₁ : Set C₂) ≠ Set.univ := fun heq ↦ hne_cl <| by
    refine subset_antisymm hsub_cl fun x hx ↦ ?_
    have hx_mem : (⟨x, hx⟩ : C₂) ∈ (K₁ : Set C₂) := by rw [heq]; trivial
    exact hx_mem
  have hm𝒳s : topologicalKrullDim 𝒳s ≤ (X.varietyDim K : WithBot ℕ∞) :=
    topologicalKrullDim_specialFiber_le K h𝒳 fst hpb_s
  have hC₂_le : topologicalKrullDim C₂ ≤ (X.varietyDim K : WithBot ℕ∞) :=
    (topologicalKrullDim_subspace_le 𝒳s C₂).trans hm𝒳s
  have hC₂_fin : topologicalKrullDim C₂ ≠ ⊤ := fun htop ↦ by
    have hle_d := hC₂_le
    rw [htop, top_le_iff] at hle_d
    exact ENat.natCast_ne_top _ (WithBot.coe_inj.mp hle_d)
  have hK₁_lt : topologicalKrullDim (K₁ : Set C₂) < (X.varietyDim K : WithBot ℕ∞) :=
    lt_of_lt_of_le (K₁.isClosed.topologicalKrullDim_lt hK₁_ne hC₂_fin) hC₂_le
  have hV_le_K₁ : topologicalKrullDim V ≤ topologicalKrullDim (K₁ : Set C₂) := by
    have hv_mem : ∀ v : V, ι' v ∈ closure ({z₁} : Set 𝒳s) := fun v ↦ by
      rw [← hι'_range]; exact ⟨v, rfl⟩
    let φ : V → (K₁ : Set C₂) := fun v ↦ ⟨⟨ι' v, hsub_cl (hv_mem v)⟩, hv_mem v⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk
      (Continuous.subtype_mk ι'.continuous _) _
    have hφ_inj : Function.Injective φ := fun v₁ v₂ hv ↦
      ι'.isClosedEmbedding.injective (congrArg (fun p : (K₁ : Set C₂) ↦ p.1.1) hv)
    have hφ_closed : IsClosedMap φ := fun s hs ↦ by
      have hs' : IsClosed (ι' '' s) := ι'.isClosedEmbedding.isClosedMap s hs
      have him : φ '' s = Subtype.val ⁻¹' (Subtype.val ⁻¹' (ι' '' s)) := by
        ext ⟨⟨x, hx₂⟩, hx₁⟩
        constructor
        · rintro ⟨v, hvs, hveq⟩
          have hvx : ι' v = x := congrArg (fun p : (K₁ : Set C₂) ↦ p.1.1) hveq
          exact ⟨v, hvs, hvx⟩
        · rintro ⟨v, hvs, rfl⟩
          exact ⟨v, hvs, rfl⟩
      rw [him]
      exact (hs'.preimage continuous_subtype_val).preimage continuous_subtype_val
    change Order.krullDim (IrreducibleCloseds V) ≤ topologicalKrullDim (K₁ : Set C₂)
    rw [Order.krullDim, iSup_le_iff]
    intro c
    let c' : LTSeries (IrreducibleCloseds (K₁ : Set C₂)) :=
      { length := c.length
        toFun := fun i ↦
          ⟨φ '' (c i : Set V), (c i).isIrreducible.image φ hφ_cont.continuousOn,
            hφ_closed _ (c i).isClosed⟩
        step := fun i ↦ by
          have hlt := c.strictMono (Fin.castSucc_lt_succ (n := c.length) (i := i))
          refine ⟨Set.image_mono hlt.le, fun hrev ↦ hlt.not_ge fun v hv ↦ ?_⟩
          have hv' : φ v ∈ φ '' (c i.castSucc : Set V) := hrev ⟨v, hv, rfl⟩
          obtain ⟨w, hw, hweq⟩ := hv'
          exact (hφ_inj hweq) ▸ hw }
    exact Order.LTSeries.length_le_krullDim c'
  have hV_dim : topologicalKrullDim V = (X.varietyDim K : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ]
    have hV_nat : (V.varietyDim κ : Cardinal) = (X.varietyDim K : Cardinal) := by
      let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      rw [hdimV, htr]
    rw [Nat.cast_injective hV_nat]
  rw [hV_dim] at hV_le_K₁
  exact lt_irrefl _ (hV_le_K₁.trans_lt hK₁_lt)

/-- Lifting a `K°`-morphism `ψ : 𝒴 ⟶ 𝒳` between proper flat models to the integral special-fiber
closed subschemes `W ⟶ V` over `Spec κ(K°)` with `deg(W ⟶ V) = [κ(η) : κ(ξ)]`. -/
theorem exists_lift_specialFiber_component_sf {R : Type u} [CommRing R] [IsLocalRing R]
    {𝒳 𝒴 V W : Scheme.{u}} [Scheme.Over 𝒳 (Spec (.of R))] [Scheme.Over 𝒴 (Spec (.of R))]
    [Scheme.Over V (Spec (.of (IsLocalRing.ResidueField R)))]
    [Scheme.Over W (Spec (.of (IsLocalRing.ResidueField R)))]
    [IsIntegral V] [IsIntegral W]
    (ψ : 𝒴 ⟶ 𝒳) (hψ_over : ψ ≫ (𝒳 ↘ Spec (.of R)) = 𝒴 ↘ Spec (.of R))
    (ιV : V ⟶ 𝒳) [IsClosedImmersion ιV] (ιW : W ⟶ 𝒴) [IsClosedImmersion ιW]
    (hfacV : ιV ≫ (𝒳 ↘ Spec (.of R)) =
      (V ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (hfacW : ιW ≫ (𝒴 ↘ Spec (.of R)) =
      (W ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    {ξ : 𝒳} {η : 𝒴} (hgenV : ιV (genericPoint V) = ξ) (hgenW : ιW (genericPoint W) = η)
    (hψη : ψ η = ξ) :
    ∃ (g : W ⟶ V),
      g.IsOver (Spec (.of (IsLocalRing.ResidueField R))) ∧
      IsDominant g ∧
      g ≫ ιV = ιW ≫ ψ ∧
      ∀ [IsDominant g],
        SchemeWeilDivisor.functionFieldDegree g =
          Module.finrank (ψ.residueFieldMap η).hom.fieldRange (𝒴.residueField η) := by
  have hker : ιV.ker ≤ (ιW ≫ ψ).ker := by
    have hgen : ιV (genericPoint V) = (ιW ≫ ψ) (genericPoint W) := by
      rw [Scheme.Hom.comp_apply, hgenW, hψη, hgenV]
    exact ker_le_comp_of_genericPoint_eq_sf (ιW ≫ ψ) ιV hgen.symm
  let g : W ⟶ V := IsClosedImmersion.lift ιV (ιW ≫ ψ) hker
  have hsq : g ≫ ιV = ιW ≫ ψ := IsClosedImmersion.lift_fac ιV (ιW ≫ ψ) hker
  let iκ : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hover : g.IsOver (Spec (.of (IsLocalRing.ResidueField R))) := by
    rw [Scheme.Hom.isOver_iff]
    apply (cancel_mono iκ).mp
    calc (g ≫ (V ↘ Spec (.of (IsLocalRing.ResidueField R)))) ≫ iκ
        = g ≫ ((V ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫ iκ) := Category.assoc _ _ _
      _ = g ≫ (ιV ≫ (𝒳 ↘ Spec (.of R))) := by rw [← hfacV]
      _ = (g ≫ ιV) ≫ (𝒳 ↘ Spec (.of R)) := (Category.assoc _ _ _).symm
      _ = (ιW ≫ ψ) ≫ (𝒳 ↘ Spec (.of R)) := by rw [hsq]
      _ = ιW ≫ (ψ ≫ (𝒳 ↘ Spec (.of R))) := Category.assoc _ _ _
      _ = ιW ≫ (𝒴 ↘ Spec (.of R)) := by rw [hψ_over]
      _ = (W ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫ iκ := hfacW
  have hgen_g : g (genericPoint W) = genericPoint V := by
    apply ιV.isClosedEmbedding.injective
    change (g ≫ ιV) (genericPoint W) = ιV (genericPoint V)
    rw [hsq, Scheme.Hom.comp_apply, hgenW, hψη, hgenV]
  have hdom : IsDominant g := ⟨by
    change Dense (Set.range g)
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro v
    have hsub : ({genericPoint V} : Set V) ⊆ Set.range g :=
      Set.singleton_subset_iff.mpr ⟨genericPoint W, hgen_g⟩
    exact closure_mono hsub (by rw [genericPoint_spec V]; trivial)⟩
  refine ⟨g, hover, hdom, hsq, ?_⟩
  intro _
  have h_ff_deg : SchemeWeilDivisor.functionFieldDegree g =
      Module.finrank (g.residueFieldMap (genericPoint W)).hom.fieldRange
        (W.residueField (genericPoint W)) := by
    rw [SchemeWeilDivisor.functionFieldDegree_def]
    have _ : IsIso (V.residue (genericPoint V)) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨(V.residue (genericPoint V)).hom.injective, Ideal.Quotient.mk_surjective⟩
    have _ : IsIso (W.residue (genericPoint W)) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨(W.residue (genericPoint W)).hom.injective, Ideal.Quotient.mk_surjective⟩
    let e₁ : V.functionField ≃+* V.residueField (g (genericPoint W)) :=
      (asIso (V.residue (genericPoint V)) ≪≫
        V.residueFieldCongr hgen_g.symm).commRingCatIsoToRingEquiv
    let e₂ : W.functionField ≃+* W.residueField (genericPoint W) :=
      (asIso (W.residue (genericPoint W))).commRingCatIsoToRingEquiv
    have hdef : V.presheaf.stalkSpecializes (specializes_of_eq hgen_g) ≫
        g.stalkMap (genericPoint W) = g.functionFieldMap := by
      rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
    have hcomp : g.functionFieldMap ≫ W.residue (genericPoint W) =
        V.residue (genericPoint V) ≫ (V.residueFieldCongr hgen_g.symm).hom ≫
          g.residueFieldMap (genericPoint W) := by
      have hst : ∀ {p : V} (hp : p = genericPoint V),
          V.presheaf.stalkSpecializes (specializes_of_eq hp) ≫ V.residue p =
            V.residue (genericPoint V) ≫ (V.residueFieldCongr hp.symm).hom := by
        rintro p rfl; simp
      rw [← hdef, Category.assoc, ← Scheme.residue_residueFieldMap g (genericPoint W),
        ← Category.assoc, hst hgen_g, Category.assoc]
    exact GaussLocalization.finrank_field_eq_of_ringEquiv_compat e₁ e₂
      g.functionFieldMap.hom (g.residueFieldMap (genericPoint W)).hom
      (ConcreteCategory.congr_hom hcomp)
  rw [h_ff_deg]
  have _ : IsIso (ιW.residueFieldMap (genericPoint W)) := inferInstance
  have _ : IsIso (ιV.residueFieldMap (g (genericPoint W))) := inferInstance
  have heq : ιV (g (genericPoint W)) = ψ (ιW (genericPoint W)) := by
    rw [hgen_g, hgenW, hgenV, hψη]
  have hres := Scheme.Hom.residueFieldMap_congr hsq.symm (genericPoint W)
  rw [Scheme.residueFieldMap_comp, Scheme.residueFieldMap_comp] at hres
  let e₁ : 𝒳.residueField (ψ (ιW (genericPoint W))) ≃+*
      V.residueField (g (genericPoint W)) :=
    (𝒳.residueFieldCongr heq.symm ≪≫
      asIso (ιV.residueFieldMap (g (genericPoint W)))).commRingCatIsoToRingEquiv
  let e₂ : 𝒴.residueField (ιW (genericPoint W)) ≃+* W.residueField (genericPoint W) :=
    (asIso (ιW.residueFieldMap (genericPoint W))).commRingCatIsoToRingEquiv
  have hfin1 : Module.finrank (g.residueFieldMap (genericPoint W)).hom.fieldRange
      (W.residueField (genericPoint W)) =
      Module.finrank (ψ.residueFieldMap (ιW (genericPoint W))).hom.fieldRange
        (𝒴.residueField (ιW (genericPoint W))) := by
    refine (GaussLocalization.finrank_field_eq_of_ringEquiv_compat e₁ e₂
      (ψ.residueFieldMap (ιW (genericPoint W))).hom
      (g.residueFieldMap (genericPoint W)).hom fun x ↦ ?_).symm
    exact ConcreteCategory.congr_hom hres x
  rw [hfin1, hgenW]

private lemma snapperIntersection_eq_sum_specialFiber_projective_of_dim_eq
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    {Y 𝒴 : Scheme.{u}} [Y.Over (Spec (.of K))]
    [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral Y] [IsIntegral 𝒴] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [𝒴.IsProjectiveOver (NormedField.valuationSubring K)]
    {jY : Y ⟶ 𝒴} (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    {d : ℕ} (hd : Y.varietyDim K = d)
    (ℒs : Fin d → InvertibleSheaf 𝒴) :
    let _ : IsProper (𝒴 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒴.isProper_model
    snapperIntersection K d (fun i ↦ (InvertibleSheaf.pullback jY).obj (ℒs i)) =
      ∑ ξ : (finite_maximal_specialFiber K 𝒴).toFinset,
        (((𝒴 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity
            ξ.1 : ℕ) : ℤ) *
          specialFiberPtSnapper K 𝒴
            ((finite_maximal_specialFiber K 𝒴).mem_toFinset.mp ξ.2).1 d ℒs := by
  subst hd
  exact snapperIntersection_eq_sum_specialFiber_projective K h𝒴 ℒs

private lemma snapperIntersection_pullback_eq_mul_left (k : Type u) [Field k]
    {Y X : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    [IsIntegral Y] [IsIntegral X] [IsProper (Y ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of k))] [IsDominant φ]
    {d : ℕ} (hY : Y.varietyDim k = d) (hX : X.varietyDim k = d)
    (Ls : Fin d → InvertibleSheaf X) :
    snapperIntersection k d (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i)) =
      (SchemeWeilDivisor.functionFieldDegree φ : ℤ) * snapperIntersection k d Ls := by
  subst hX
  exact snapperIntersection_pullback_eq_degree_mul k φ hY rfl Ls

private lemma functionFieldMap_isIso_of_openImmersion_sf {X Y : Scheme.{u}}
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

private lemma functionFieldMap_congr_sf {W Z : Scheme.{u}}
    [IrreducibleSpace W] [IrreducibleSpace Z] {f g : W ⟶ Z}
    [IsDominant f] [IsDominant g] (h : f = g) :
    f.functionFieldMap = g.functionFieldMap := by
  subst h; rfl

/-- **Special-Fiber Decomposition (General Case)**: for any integral proper flat model `(𝒳, j)`
of an integral proper `K`-variety `X` of dimension `d`, `snapperIntersection K d (j^* ℒs)` equals
`∑ ξ ∈ M_𝒳, mult(ξ) · specialFiberPtSnapper K 𝒳 ξ d ℒs`. -/
theorem snapperIntersection_eq_sum_specialFiber (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
    snapperIntersection K (X.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback j).obj (ℒs i)) =
      ∑ ξ : (finite_maximal_specialFiber K 𝒳).toFinset,
        (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity
            ξ.1 : ℕ) : ℤ) *
          specialFiberPtSnapper K 𝒳
            ((finite_maximal_specialFiber K 𝒳).mem_toFinset.mp ξ.2).1
            (X.varietyDim K) ℒs := by
  classical
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let gR := NormedField.specValuationSubringMap K
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  obtain ⟨𝒴, hOv𝒴, hInt𝒴, hProj𝒴, ψ, hψ_prop, hψ_over,
      U₀, hU₀_ne, hψ_iso⟩ :=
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
  have _ : IsProper (X ↘ Spec (.of K)) := h𝒳.isProper_over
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
  have _ : IsIntegral Y := isIntegral_of_isOpenImmersion jY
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
  have _ : IsIso j.functionFieldMap := functionFieldMap_isIso_of_openImmersion_sf j
  have _ : IsIso jY.functionFieldMap := functionFieldMap_isIso_of_openImmersion_sf jY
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
  have _ : IsDominant φ := hφ_dom
  have hφ_ff : IsIso φ.functionFieldMap := by
    have hcomp := functionFieldMap_congr_sf hφ_j
    rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at hcomp
    have h1 : IsIso (j.functionFieldMap ≫ φ.functionFieldMap) := by
      rw [hcomp]; infer_instance
    exact IsIso.of_isIso_comp_left j.functionFieldMap φ.functionFieldMap
  have hdeg_φ : SchemeWeilDivisor.functionFieldDegree φ = 1 := by
    rw [SchemeWeilDivisor.functionFieldDegree_def]
    have hrange_top : φ.functionFieldMap.hom.fieldRange = ⊤ := by
      ext x
      simp only [Subfield.mem_top, iff_true, RingHom.mem_fieldRange]
      exact (ConcreteCategory.bijective_of_isIso φ.functionFieldMap).2 x
    let eL : Y.functionField ≃ₗ[φ.functionFieldMap.hom.fieldRange]
        φ.functionFieldMap.hom.fieldRange :=
      { toFun := fun x ↦ ⟨x, hrange_top.symm ▸ trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eL.finrank_eq, Module.finrank_self]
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
  let d := X.varietyDim K
  have hcomp_pb : ∀ i,
      (InvertibleSheaf.pullback φ).obj ((InvertibleSheaf.pullback j).obj (ℒs i)) ≅
        (InvertibleSheaf.pullback jY).obj ((InvertibleSheaf.pullback ψ).obj (ℒs i)) :=
    fun i ↦
      let eM := ((Scheme.Modules.pullbackComp φ j).app (ℒs i).obj) ≪≫
        ((Scheme.Modules.pullbackCongr hφ_j).app (ℒs i).obj) ≪≫
        ((Scheme.Modules.pullbackComp jY ψ).app (ℒs i).obj).symm
      ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y) eM
  have hsnap_eq : snapperIntersection K d (fun i ↦ (InvertibleSheaf.pullback j).obj (ℒs i)) =
      snapperIntersection K d
        (fun i ↦ (InvertibleSheaf.pullback jY).obj
          ((InvertibleSheaf.pullback ψ).obj (ℒs i))) := by
    have h1 := snapperIntersection_pullback_eq_mul_left K φ hdim_Y rfl
      (fun i ↦ (InvertibleSheaf.pullback j).obj (ℒs i))
    rw [hdeg_φ, Nat.cast_one, one_mul, ← snapperIntersection_congr_iso K hcomp_pb] at h1
    exact h1.symm
  rw [hsnap_eq,
    snapperIntersection_eq_sum_specialFiber_projective_of_dim_eq K h𝒴 hdim_Y
      (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i))]
  let M𝒳 := (finite_maximal_specialFiber K 𝒳).toFinset
  let M𝒴 := (finite_maximal_specialFiber K 𝒴).toFinset
  have hM𝒳_eq : ∀ ξ ∈ M𝒳, p𝒳 ξ = IsLocalRing.closedPoint R := fun ξ hξ ↦
    ((finite_maximal_specialFiber K 𝒳).mem_toFinset.mp hξ).1
  have hM𝒴_eq : ∀ η ∈ M𝒴, p𝒴 η = IsLocalRing.closedPoint R := fun η hη ↦
    ((finite_maximal_specialFiber K 𝒴).mem_toFinset.mp hη).1
  let P𝒳 (ξ : 𝒳) (hξ : p𝒳 ξ = IsLocalRing.closedPoint R) : Prop :=
    let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
    Algebra.trdeg κ (𝒳.residueField ξ) = (d : Cardinal)
  let M𝒳_top := M𝒳.filter fun ξ ↦
    ∃ hξ : p𝒳 ξ = IsLocalRing.closedPoint R, P𝒳 ξ hξ
  let M𝒴_top := M𝒴.filter fun η ↦
    ∃ hξ : p𝒳 (ψ η) = IsLocalRing.closedPoint R, P𝒳 (ψ η) hξ
  have hψ_s : ∀ η ∈ M𝒴, p𝒳 (ψ η) = IsLocalRing.closedPoint R := fun η hη ↦ by
    change (ψ ≫ p𝒳) η = IsLocalRing.closedPoint R
    rw [hψ_over.comp_over]
    exact hM𝒴_eq η hη
  let f𝒳 : 𝒳 → ℤ := fun ξ ↦ ((p𝒳.fiberMultiplicity ξ : ℕ) : ℤ) *
    if hξ : p𝒳 ξ = IsLocalRing.closedPoint R then
      specialFiberPtSnapper K 𝒳 hξ d ℒs
    else 0
  let f𝒴 : 𝒴 → ℤ := fun η ↦ ((p𝒴.fiberMultiplicity η : ℕ) : ℤ) *
    if hη : p𝒴 η = IsLocalRing.closedPoint R then
      specialFiberPtSnapper K 𝒴 hη d (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i))
    else 0
  have hsum_𝒳 : ∑ ξ : M𝒳, ((p𝒳.fiberMultiplicity ξ.1 : ℕ) : ℤ) *
      specialFiberPtSnapper K 𝒳
        ((finite_maximal_specialFiber K 𝒳).mem_toFinset.mp ξ.2).1
        (X.varietyDim K) ℒs =
      ∑ ξ ∈ M𝒳_top, f𝒳 ξ := by
    have hcoe : (∑ ξ : M𝒳, ((p𝒳.fiberMultiplicity ξ.1 : ℕ) : ℤ) *
        specialFiberPtSnapper K 𝒳
          ((finite_maximal_specialFiber K 𝒳).mem_toFinset.mp ξ.2).1
          (X.varietyDim K) ℒs) = ∑ ξ : M𝒳, f𝒳 ξ.1 := by
      refine Fintype.sum_congr _ _ fun ξ ↦ ?_
      dsimp only [f𝒳]
      rw [dite_eq_left ((finite_maximal_specialFiber K 𝒳).mem_toFinset.mp ξ.2).1]
    have hsub𝒳 : M𝒳_top ⊆ M𝒳 := Finset.filter_subset _ M𝒳
    rw [hcoe, Finset.sum_coe_sort M𝒳 f𝒳, ← Finset.sum_subset hsub𝒳]
    · intro ξ hξ hnot
      have hξs := hM𝒳_eq ξ hξ
      have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
          Algebra.trdeg κ (𝒳.residueField ξ) < (d : Cardinal) := by
        refine lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳 hξs)
          fun heq ↦ ?_
        exact hnot (Finset.mem_filter.mpr ⟨hξ, hξs, heq⟩)
      dsimp only [f𝒳]
      rw [dite_eq_left hξs,
        specialFiberPtSnapper_eq_zero_of_trdeg_lt h𝒳 hξs le_rfl htr_lt ℒs, mul_zero]
  have hsum_𝒴 : ∑ η : M𝒴, ((p𝒴.fiberMultiplicity η.1 : ℕ) : ℤ) *
      specialFiberPtSnapper K 𝒴
        ((finite_maximal_specialFiber K 𝒴).mem_toFinset.mp η.2).1
        d (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i)) =
      ∑ η ∈ M𝒴_top, f𝒴 η := by
    have hcoe : (∑ η : M𝒴, ((p𝒴.fiberMultiplicity η.1 : ℕ) : ℤ) *
        specialFiberPtSnapper K 𝒴
          ((finite_maximal_specialFiber K 𝒴).mem_toFinset.mp η.2).1
          d (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i))) =
        ∑ η : M𝒴, f𝒴 η.1 := by
      refine Fintype.sum_congr _ _ fun η ↦ ?_
      dsimp only [f𝒴]
      rw [dite_eq_left ((finite_maximal_specialFiber K 𝒴).mem_toFinset.mp η.2).1]
    have hsub𝒴 : M𝒴_top ⊆ M𝒴 := Finset.filter_subset _ M𝒴
    rw [hcoe, Finset.sum_coe_sort M𝒴 f𝒴, ← Finset.sum_subset hsub𝒴]
    · intro η hη hnot
      have hηs := hM𝒴_eq η hη
      have hξs := hψ_s η hη
      have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
          Algebra.trdeg κ (𝒳.residueField (ψ η)) < (d : Cardinal) := by
        refine lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳 hξs)
          fun heq ↦ ?_
        exact hnot (Finset.mem_filter.mpr ⟨hη, hξs, heq⟩)
      obtain ⟨W, _, _, ιW, _, hpropW, hfacW, hgenW, htrW⟩ :=
        exists_integral_specialFiber_component K 𝒴 hηs
      obtain ⟨V, _, _, ιV, _, _, hfacV, hgenV, htrV⟩ :=
        exists_integral_specialFiber_component K 𝒳 hξs
      obtain ⟨g, _, _, hsq, _⟩ := exists_lift_specialFiber_component_sf
        ψ hψ_over.comp_over ιV ιW hfacV hfacW hgenV hgenW rfl
      have hW_le : W.varietyDim κ ≤ d := by
        let _ := (specialFiberResidueFieldHom K 𝒴 hηs).toAlgebra
        exact Nat.cast_le.mp (htrW.trans_le
          ((trdeg_residueField_le_varietyDim_of_model K h𝒴 hηs).trans_eq
            (congrArg Nat.cast hdim_Y)))
      have hV_lt : V.varietyDim κ < d := by
        let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
        exact Nat.cast_lt.mp (htrV.trans_lt htr_lt)
      have hsnap_van : snapperIntersection κ d
          (fun i ↦ (InvertibleSheaf.pullback g).obj
            ((InvertibleSheaf.pullback ιV).obj (ℒs i))) = 0 :=
        snapperIntersection_pullback_eq_zero_of_target_varietyDim_lt κ g hW_le hV_lt _
      have hcomp_W : ∀ i,
          (InvertibleSheaf.pullback ιW).obj ((InvertibleSheaf.pullback ψ).obj (ℒs i)) ≅
            (InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback ιV).obj (ℒs i)) :=
        fun i ↦
          let eM := ((Scheme.Modules.pullbackComp ιW ψ).app (ℒs i).obj) ≪≫
            ((Scheme.Modules.pullbackCongr hsq.symm).app (ℒs i).obj) ≪≫
            ((Scheme.Modules.pullbackComp g ιV).app (ℒs i).obj).symm
          ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W) eM
      have hsnap_zero : specialFiberPtSnapper K 𝒴 hηs d
          (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i)) = 0 := by
        rw [specialFiberPtSnapper_eq h𝒴 hηs ιW hpropW hfacW hgenW hdim_Y.le _,
          snapperIntersection_congr_iso κ fun i ↦ (hcomp_W i).symm, hsnap_van]
      dsimp only [f𝒴]
      rw [dite_eq_left hηs, hsnap_zero, mul_zero]
  change (∑ η : M𝒴, ((p𝒴.fiberMultiplicity η.1 : ℕ) : ℤ) *
      specialFiberPtSnapper K 𝒴 ((finite_maximal_specialFiber K 𝒴).mem_toFinset.mp η.2).1
        d (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i))) =
    ∑ ξ : M𝒳, ((p𝒳.fiberMultiplicity ξ.1 : ℕ) : ℤ) *
      specialFiberPtSnapper K 𝒳 ((finite_maximal_specialFiber K 𝒳).mem_toFinset.mp ξ.2).1
        (X.varietyDim K) ℒs
  rw [hsum_𝒳, hsum_𝒴]
  have hmaps : ∀ η ∈ M𝒴_top, ψ η ∈ M𝒳_top := fun η hη ↦ by
    obtain ⟨hηM, hξs, htr⟩ := Finset.mem_filter.mp hη
    refine Finset.mem_filter.mpr ⟨?_, hξs, htr⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨hξs, maximal_of_trdeg_eq_varietyDim h𝒳 hξs htr⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
  obtain ⟨hξM, hξs, htr⟩ := Finset.mem_filter.mp hξ
  have hpre := GraphCompactification.preimage_maximal_and_finite K φ hdim_Y h𝒳 h𝒴 ψ
    hψ_over.comp_over hφ_j.symm hξs htr
  have hdeg_mult := FiberMultiplicity.sum_fiberMultiplicity_mul_residueDegree_eq_degree_mul
    K φ hdim_Y h𝒳 h𝒴 ψ hψ_over.comp_over hφ_j.symm hξs htr
  let _ : Fintype (ψ ⁻¹' {ξ}) := hdeg_mult.1.fintype
  have hfib_eq : {η ∈ M𝒴_top | ψ η = ξ} = hdeg_mult.1.toFinset := by
    ext η
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage,
      Set.mem_singleton_iff, M𝒴_top, M𝒴]
    constructor
    · rintro ⟨_, rfl⟩; exact rfl
    · rintro rfl
      obtain ⟨hηs, hmaxη, _⟩ := hpre.2.2 η rfl
      exact ⟨⟨⟨hηs, hmaxη⟩, hξs, htr⟩, rfl⟩
  dsimp only [f𝒳]
  rw [hfib_eq, dite_eq_left hξs]
  obtain ⟨V, _, _, ιV, _, hpropV, hfacV, hgenV, htrV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξs
  have hVdim : V.varietyDim κ = d := by
    let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
    exact Nat.cast_injective (htrV.trans htr)
  have hterm : ∀ η ∈ hdeg_mult.1.toFinset, f𝒴 η =
      (((p𝒴.fiberMultiplicity η *
          Module.finrank (ψ.residueFieldMap η).hom.fieldRange
            (𝒴.residueField η) : ℕ) : ℤ) *
        specialFiberPtSnapper K 𝒳 hξs d ℒs) := fun η hη ↦ by
    have hη_pre : ψ η = ξ := (hdeg_mult.1.mem_toFinset.mp hη)
    obtain ⟨hηs, _, htrη⟩ := hpre.2.2 η hη_pre
    dsimp only [f𝒴]
    rw [dite_eq_left hηs]
    obtain ⟨W, _, _, ιW, _, hpropW, hfacW, hgenW, htrW⟩ :=
      exists_integral_specialFiber_component K 𝒴 hηs
    have hWdim : W.varietyDim κ = d := by
      let _ := (specialFiberResidueFieldHom K 𝒴 hηs).toAlgebra
      exact Nat.cast_injective (htrW.trans htrη)
    obtain ⟨g, _, hdom_g, hsq, hdeg_g⟩ := exists_lift_specialFiber_component_sf
      ψ hψ_over.comp_over ιV ιW hfacV hfacW hgenV hgenW hη_pre
    have hcomp_W : ∀ i,
        (InvertibleSheaf.pullback ιW).obj ((InvertibleSheaf.pullback ψ).obj (ℒs i)) ≅
          (InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback ιV).obj (ℒs i)) :=
      fun i ↦
        let eM := ((Scheme.Modules.pullbackComp ιW ψ).app (ℒs i).obj) ≪≫
          ((Scheme.Modules.pullbackCongr hsq.symm).app (ℒs i).obj) ≪≫
          ((Scheme.Modules.pullbackComp g ιV).app (ℒs i).obj).symm
        ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W) eM
    rw [specialFiberPtSnapper_eq h𝒴 hηs ιW hpropW hfacW hgenW hdim_Y.le _,
      snapperIntersection_congr_iso κ fun i ↦ (hcomp_W i).symm,
      snapperIntersection_pullback_eq_degree_mul κ g hWdim hVdim, hdeg_g,
      ← specialFiberPtSnapper_eq h𝒳 hξs ιV hpropV hfacV hgenV le_rfl ℒs, Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum]
  have hsum_nat : (∑ η ∈ hdeg_mult.1.toFinset,
      p𝒴.fiberMultiplicity η *
        Module.finrank (ψ.residueFieldMap η).hom.fieldRange (𝒴.residueField η)) =
      p𝒳.fiberMultiplicity ξ := by
    have h1 := hdeg_mult.2
    rw [hdeg_φ, one_mul] at h1
    rw [← Finset.sum_coe_sort hdeg_mult.1.toFinset]
    exact (Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun _ ↦ hdeg_mult.1.mem_toFinset) _ _ fun _ ↦ rfl).trans h1
  rw [hsum_nat]

end ArbitrarySpecialFiber

end AlgebraicGeometry
