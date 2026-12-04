module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Envelope
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.MeasureFamily
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Orthogonality
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveLelongMain
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefBase

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ShilovPoint
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveBranchSep
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveDegree
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveLelong
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveLelongEval
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveLelongProof
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveNormalize
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveProjective
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BerkovichRegular
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GraphCompactification
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefCurve
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefInduct
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence

/-!
# Local Semipositivity for Proper Curves and Gubler's Theorem

Proves:
1. `specialFiberComponentDeg_nonneg_of_isVerticallyNefOver` and
   `specialFiberComponentDeg_pullback_eq_zero_or_le_of_neg`: special-fiber component degree
   behavior under vertical nefness and proper model pullback.
2. `isVerticallyNefOver_of_isLocallyGloballySemipositive_branchSep` and
   `isVerticallyNefOver_of_isLocallyGloballySemipositive_curve`: vertical nefness of a model
   inducing a locally globally semipositive metric on a proper integral curve.
3. `gubler_local_semipositivity_proof`: complete proof of
   `AlgebraicGeometry.gubler_local_semipositivity`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry
open AlgebraicGeometry.CurveBranchSep AlgebraicGeometry.CurveDegree
open AlgebraicGeometry.CurveLelong AlgebraicGeometry.CurveLelongEval
open AlgebraicGeometry.CurveLelongMain AlgebraicGeometry.CurveLelongProof
open AlgebraicGeometry.FiberMultiplicity AlgebraicGeometry.ModelMetric
open scoped BigOperators

namespace AlgebraicGeometry.LocalNefProof

private lemma exists_lift_verticalCurve {R : Type u} [CommRing R] [IsLocalRing R]
    {𝒳 V C : Scheme.{u}} [𝒳.Over (Spec (.of R))]
    [hV_over : Scheme.Over V (Spec (.of (IsLocalRing.ResidueField R)))]
    [hC_over : Scheme.Over C (Spec (.of (IsLocalRing.ResidueField R)))]
    [IsIntegral V] [IsIntegral C]
    (ιV : V ⟶ 𝒳) [IsClosedImmersion ιV]
    (hfacV : ιV ≫ (𝒳 ↘ Spec (.of R)) =
      (V ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (f : C ⟶ 𝒳)
    (hf : f ≫ (𝒳 ↘ Spec (.of R)) =
      (C ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (hgen : ιV (genericPoint V) = f (genericPoint C)) :
    ∃ (g : C ⟶ V), g ≫ ιV = f ∧ g.IsOver (Spec (.of (IsLocalRing.ResidueField R))) ∧
      g (genericPoint C) = genericPoint V := by
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hker : ιV.ker ≤ f.ker := by
    refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U s hs ↦ ?_
    rw [RingHom.mem_ker]
    have hs0 : ιV.app U.1 s = 0 := RingHom.mem_ker.mp (ιV.ideal_ker_le U hs)
    by_cases hξU : f (genericPoint C) ∈ U.1
    · have hgV : ιV (genericPoint V) ∈ U.1 := hgen.symm ▸ hξU
      have hstV : ιV.stalkMap (genericPoint V)
          (𝒳.presheaf.germ U.1 (ιV (genericPoint V)) hgV s) = 0 := by
        rw [Scheme.Hom.germ_stalkMap_apply, hs0, map_zero]
      have hnuV : ¬ IsUnit (𝒳.presheaf.germ U.1 (ιV (genericPoint V)) hgV s) := fun hu ↦
        not_isUnit_zero (hstV ▸ hu.map (ιV.stalkMap (genericPoint V)).hom)
      have hnuC : ¬ IsUnit (𝒳.presheaf.germ U.1 (f (genericPoint C)) hξU s) := by
        intro hu
        apply hnuV
        have hgerm_eq : ∀ {a b : 𝒳} (hab : a = b) (ha : a ∈ U.1) (hb : b ∈ U.1),
            IsUnit (𝒳.presheaf.germ U.1 b hb s) → IsUnit (𝒳.presheaf.germ U.1 a ha s) := by
          rintro a _ rfl _ _; exact id
        exact hgerm_eq hgen hgV hξU hu
      have hstC : f.stalkMap (genericPoint C)
          (𝒳.presheaf.germ U.1 (f (genericPoint C)) hξU s) = 0 := by
        by_contra hne
        exact hnuC (isUnit_of_map_unit (f.stalkMap (genericPoint C)).hom _
          (isUnit_iff_ne_zero.mpr hne))
      rw [Scheme.Hom.germ_stalkMap_apply] at hstC
      exact germ_injective_of_isIntegral (X := C) (genericPoint C) hξU
        (hstC.trans (map_zero _).symm)
    · have hbot : f ⁻¹ᵁ U.1 = ⊥ := by
        apply Opens.ext
        exact Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ hξU
          (((genericPoint_spec C).mem_open_set_iff (f ⁻¹ᵁ U.1).isOpen).mpr ⟨c, trivial, hc⟩)
      have _ : Subsingleton Γ(C, f ⁻¹ᵁ U.1) := hbot ▸ inferInstance
      exact Subsingleton.elim _ 0
  let g : C ⟶ V := IsClosedImmersion.lift ιV f hker
  have hg_comp : g ≫ ιV = f := IsClosedImmersion.lift_fac ιV f hker
  have hg_over : g.IsOver (Spec (.of κ)) := by
    rw [Scheme.Hom.isOver_iff]
    apply (cancel_mono iκ).mp
    rw [Category.assoc, ← hfacV, ← Category.assoc, hg_comp, hf]
  have hg_gen : g (genericPoint C) = genericPoint V := by
    apply ιV.isClosedEmbedding.injective
    change (g ≫ ιV) (genericPoint C) = _
    rw [hg_comp, hgen]
  exact ⟨g, hg_comp, hg_over, hg_gen⟩

private lemma isDominant_of_genericPoint_eq {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    (g : A ⟶ B) (hg : g (genericPoint A) = genericPoint B) : IsDominant g := ⟨by
  change Dense (Set.range g)
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro b
  exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range.mpr ⟨genericPoint A, hg⟩))
    ((genericPoint_spec B).symm ▸ Set.mem_univ b)⟩

private lemma isDominant_of_isModification {A B : Scheme.{u}}
    (ν : A ⟶ B) [IsModification ν] : IsDominant ν := ⟨by
  obtain ⟨U, hU_dense, _, hU_iso⟩ := IsModification.exists_isIso_morphismRestrict (f := ν)
  refine hU_dense.mono fun x hx ↦ ?_
  have _ := hU_iso
  let y := (asIso (ν ∣_ U)).inv ⟨x, hx⟩
  refine ⟨(ν ⁻¹ᵁ U).ι y, ?_⟩
  change ((ν ⁻¹ᵁ U).ι ≫ ν) y = x
  rw [← morphismRestrict_ι ν U, Scheme.Hom.comp_apply]
  exact congrArg U.ι (congrArg (fun φ : U.toScheme ⟶ U.toScheme ↦ φ ⟨x, hx⟩)
    (IsIso.inv_hom_id (ν ∣_ U)))⟩

/-- Every top-dimensional special-fiber component has non-negative degree for a vertically nef
invertible sheaf `ℒ` on a proper `K°`-model `𝒳`. -/
theorem specialFiberComponentDeg_nonneg_of_isVerticallyNefOver {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (ℒ : InvertibleSheaf 𝒳) (hnef : IsVerticallyNefOver K 𝒳 ℒ)
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) :
    0 ≤ specialFiberComponentDeg K 𝒳 hη.choose ℒ := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let hcomp := exists_integral_specialFiber_component K 𝒳 hη.choose
  let V := hcomp.choose
  let spec1 := hcomp.choose_spec
  let _ : V.Over (Spec (.of κ)) := spec1.choose
  let _ : IsIntegral V := spec1.choose_spec.choose
  let ι := spec1.choose_spec.choose_spec.choose
  let spec2 := spec1.choose_spec.choose_spec.choose_spec
  let _ : IsClosedImmersion ι := spec2.choose
  have _ : IsProper (V ↘ Spec (.of κ)) := spec2.choose_spec.1
  have hfacV : ι ≫ (𝒳 ↘ Spec (.of R)) = (V ↘ Spec (.of κ)) ≫ iκ := spec2.choose_spec.2.1
  have hVdim : V.varietyDim κ = 1 :=
    Nat.cast_injective (spec2.choose_spec.2.2.2.trans hη.choose_spec)
  obtain ⟨Vtilde, _, hVt_int, hVt_reg, hVt_var, νV, _, _, hνV_mod, hVt_dim⟩ :=
    exists_regular_curve_normalization_base κ hVdim
  have _ : IsDominant νV := isDominant_of_isModification νV
  have _ : IsProper (νV ≫ (V ↘ Spec (.of κ))) := by
    rw [(inferInstance : νV.IsOver (Spec (.of κ))).1]; exact hVt_var.toIsProper
  have _ : IsProper νV := IsProper.of_comp νV (V ↘ Spec (.of κ))
  have hfacVt : (νV ≫ ι) ≫ (𝒳 ↘ Spec (.of R)) = (Vtilde ↘ Spec (.of κ)) ≫ iκ := by
    rw [Category.assoc, hfacV, ← Category.assoc, (inferInstance : νV.IsOver (Spec (.of κ))).1]
  have h0 : 0 ≤ LineBundleClass.intersectionNumber κ (νV ≫ ι) (LineBundleClass.mk ℒ) :=
    (isVerticallyNefOver_iff K ℒ).mp hnef Vtilde hVt_dim (νV ≫ ι) hfacVt
  rw [← LineBundleClass.intersectionNumber_pullback, LineBundleClass.pullback_mk,
    LineBundleClass.intersectionNumber_mk, ← snapperIntersection_one_eq_eulerDegree κ hVt_dim,
    snapperIntersection_pullback_eq_degree_mul κ νV hVt_dim hVdim,
    snapperIntersection_one_eq_eulerDegree κ hVdim] at h0
  have hdeg_pos : (0 : ℤ) < SchemeWeilDivisor.functionFieldDegree νV :=
    Int.natCast_pos.mpr (functionFieldDegree_pos_of_equal_dim_one κ νV (hVt_dim.trans hVdim.symm))
  change 0 ≤ InvertibleSheaf.eulerDegree κ ((InvertibleSheaf.pullback ι).obj ℒ)
  nlinarith

/-- On a proper model morphism `π₁ : 𝒳' ⟶ 𝒳` between curve models, if `deg(ℒ, V_{η₀}) < 0` for
`η₀ ∈ topSpecialFiberPoints K 𝒳`, then for every `η' ∈ topSpecialFiberPoints K 𝒳'`:
1. if `π₁ η'.1 = η₀.1`, then `deg(π₁^* ℒ, V_{η'}) ≤ deg(ℒ, V_{η₀})`;
2. if `π₁ η'.1 ∉ topSpecialFiberPoints K 𝒳`, then `deg(π₁^* ℒ, V_{η'}) = 0`. -/
theorem specialFiberComponentDeg_pullback_eq_zero_or_le_of_neg {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {X 𝒳 𝒳' : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [h𝒳_over : Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    [h𝒳'_over : Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (hdim : X.varietyDim K = 1) (π₁ : 𝒳' ⟶ 𝒳)
    (hπ₁_over : π₁ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳' ↘ Spec (.of (NormedField.valuationSubring K)))
    (ℒ : InvertibleSheaf 𝒳)
    {η₀ : topSpecialFiberPoints K 𝒳}
    (hneg : @specialFiberComponentDeg K _ _ 𝒳 _ h𝒳.isProper_model η₀.1 η₀.2.choose ℒ < 0)
    (η' : topSpecialFiberPoints K 𝒳') :
    (π₁ η'.1 = η₀.1 →
      @specialFiberComponentDeg K _ _ 𝒳' _ h𝒳'.isProper_model η'.1 η'.2.choose
          ((InvertibleSheaf.pullback π₁).obj ℒ) ≤
        @specialFiberComponentDeg K _ _ 𝒳 _ h𝒳.isProper_model η₀.1 η₀.2.choose ℒ) ∧
    (π₁ η'.1 ∉ topSpecialFiberPoints K 𝒳 →
      @specialFiberComponentDeg K _ _ 𝒳' _ h𝒳'.isProper_model η'.1 η'.2.choose
        ((InvertibleSheaf.pullback π₁).obj ℒ) = 0) := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have _ : IsProper (𝒳' ↘ Spec (.of R)) := h𝒳'.isProper_model
  let hcomp' := exists_integral_specialFiber_component K 𝒳' η'.2.choose
  let V' := hcomp'.choose
  let spec1' := hcomp'.choose_spec
  let _ : V'.Over (Spec (.of κ)) := spec1'.choose
  let _ : IsIntegral V' := spec1'.choose_spec.choose
  let ι' := spec1'.choose_spec.choose_spec.choose
  let spec2' := spec1'.choose_spec.choose_spec.choose_spec
  let _ : IsClosedImmersion ι' := spec2'.choose
  have _ : IsProper (V' ↘ Spec (.of κ)) := spec2'.choose_spec.1
  have hfac' : ι' ≫ (𝒳' ↘ Spec (.of R)) = (V' ↘ Spec (.of κ)) ≫ iκ := spec2'.choose_spec.2.1
  have hgen' : ι' (genericPoint V') = η'.1 := spec2'.choose_spec.2.2.1
  have hV'dim : V'.varietyDim κ = 1 :=
    Nat.cast_injective (spec2'.choose_spec.2.2.2.trans η'.2.choose_spec)
  have hcomp_fac : (ι' ≫ π₁) ≫ (𝒳 ↘ Spec (.of R)) = (V' ↘ Spec (.of κ)) ≫ iκ := by
    rw [Category.assoc, hπ₁_over, hfac']
  have hdeg_pb : specialFiberComponentDeg K 𝒳' η'.2.choose ((InvertibleSheaf.pullback π₁).obj ℒ) =
      InvertibleSheaf.eulerDegree κ ((InvertibleSheaf.pullback (ι' ≫ π₁)).obj ℒ) := by
    have he : (InvertibleSheaf.pullback ι').obj ((InvertibleSheaf.pullback π₁).obj ℒ) ≅
        (InvertibleSheaf.pullback (ι' ≫ π₁)).obj ℒ :=
      ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V')
        ((Scheme.Modules.pullbackComp ι' π₁).app ℒ.obj)
    exact InvertibleSheaf.eulerDegree_congr κ
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V').ι.mapIso he)
  refine ⟨fun heq ↦ ?_, fun hnot ↦ ?_⟩
  · let hcomp₀ := exists_integral_specialFiber_component K 𝒳 η₀.2.choose
    let V₀ := hcomp₀.choose
    let spec1₀ := hcomp₀.choose_spec
    let _ : V₀.Over (Spec (.of κ)) := spec1₀.choose
    let _ : IsIntegral V₀ := spec1₀.choose_spec.choose
    let ι₀ := spec1₀.choose_spec.choose_spec.choose
    let spec2₀ := spec1₀.choose_spec.choose_spec.choose_spec
    let _ : IsClosedImmersion ι₀ := spec2₀.choose
    have _ : IsProper (V₀ ↘ Spec (.of κ)) := spec2₀.choose_spec.1
    have hfac₀ : ι₀ ≫ (𝒳 ↘ Spec (.of R)) = (V₀ ↘ Spec (.of κ)) ≫ iκ := spec2₀.choose_spec.2.1
    have hgen₀ : ι₀ (genericPoint V₀) = η₀.1 := spec2₀.choose_spec.2.2.1
    have hV₀dim : V₀.varietyDim κ = 1 :=
      Nat.cast_injective (spec2₀.choose_spec.2.2.2.trans η₀.2.choose_spec)
    have hgen_eq : ι₀ (genericPoint V₀) = (ι' ≫ π₁) (genericPoint V') := by
      change ι₀ (genericPoint V₀) = π₁ (ι' (genericPoint V'))
      rw [hgen₀, hgen', heq]
    obtain ⟨g, hg_comp, _, hg_gen⟩ := exists_lift_verticalCurve ι₀ hfac₀ (ι' ≫ π₁) hcomp_fac hgen_eq
    have _ : IsDominant g := isDominant_of_genericPoint_eq g hg_gen
    have _ : IsProper (g ≫ (V₀ ↘ Spec (.of κ))) := by
      rw [(inferInstance : g.IsOver (Spec (.of κ))).1]; infer_instance
    have _ : IsProper g := IsProper.of_comp g (V₀ ↘ Spec (.of κ))
    have hpb_iso : (InvertibleSheaf.pullback (ι' ≫ π₁)).obj ℒ ≅
        (InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback ι₀).obj ℒ) :=
      ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V')
        (((Scheme.Modules.pullbackCongr hg_comp.symm).app ℒ.obj) ≪≫
          ((Scheme.Modules.pullbackComp g ι₀).app ℒ.obj).symm)
    rw [hdeg_pb, InvertibleSheaf.eulerDegree_congr κ
        ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V').ι.mapIso hpb_iso),
      ← snapperIntersection_one_eq_eulerDegree κ hV'dim,
      snapperIntersection_pullback_eq_degree_mul κ g hV'dim hV₀dim,
      snapperIntersection_one_eq_eulerDegree κ hV₀dim]
    have hdeg_pos : 1 ≤ SchemeWeilDivisor.functionFieldDegree g :=
      functionFieldDegree_pos_of_equal_dim_one κ g (hV'dim.trans hV₀dim.symm)
    have hneg' : InvertibleSheaf.eulerDegree κ ((InvertibleSheaf.pullback ι₀).obj ℒ) < 0 := hneg
    change _ ≤ InvertibleSheaf.eulerDegree κ ((InvertibleSheaf.pullback ι₀).obj ℒ)
    nlinarith
  · obtain ⟨Vtilde, _, _, hVt_reg, hVt_var, νV', _, _, hνV'_mod, hVt_dim⟩ :=
      exists_regular_curve_normalization_base κ hV'dim
    have _ : IsDominant νV' := isDominant_of_isModification νV'
    have _ : IsProper (νV' ≫ (V' ↘ Spec (.of κ))) := by
      rw [(inferInstance : νV'.IsOver (Spec (.of κ))).1]; exact hVt_var.toIsProper
    have _ : IsProper νV' := IsProper.of_comp νV' (V' ↘ Spec (.of κ))
    have hfac_t : (νV' ≫ ι' ≫ π₁) ≫ (𝒳 ↘ Spec (.of R)) = (Vtilde ↘ Spec (.of κ)) ≫ iκ := by
      rw [Category.assoc, hcomp_fac, ← Category.assoc,
        (inferInstance : νV'.IsOver (Spec (.of κ))).1]
    have hξ_sp : (𝒳 ↘ Spec (.of R)) ((νV' ≫ ι' ≫ π₁) (genericPoint Vtilde)) =
        IsLocalRing.closedPoint R := by
      change ((νV' ≫ ι' ≫ π₁) ≫ (𝒳 ↘ Spec (.of R))) (genericPoint Vtilde) = _
      rw [hfac_t, Scheme.Hom.comp_apply]
      have hpt : (Vtilde ↘ Spec (.of κ)) (genericPoint Vtilde) = IsLocalRing.closedPoint κ :=
        Subsingleton.elim _ _
      rw [hpt]
      exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
    have hgen_ξ : (νV' ≫ ι' ≫ π₁) (genericPoint Vtilde) = π₁ η'.1 := by
      have hν_gen : νV' (genericPoint Vtilde) = genericPoint V' :=
        νV'.genericPoint_eq_of_isDominant
      change π₁ (ι' (νV' (genericPoint Vtilde))) = π₁ η'.1
      rw [hν_gen, hgen']
    have htr_le : (let _ := (specialFiberResidueFieldHom K 𝒳 hξ_sp).toAlgebra;
        Algebra.trdeg κ (𝒳.residueField ((νV' ≫ ι' ≫ π₁) (genericPoint Vtilde))) ≤ 1) := by
      have hle := trdeg_residueField_le_varietyDim_of_model K h𝒳 hξ_sp
      rw [hdim] at hle
      exact hle
    have htr_ne : (let _ := (specialFiberResidueFieldHom K 𝒳 hξ_sp).toAlgebra;
        Algebra.trdeg κ (𝒳.residueField ((νV' ≫ ι' ≫ π₁) (genericPoint Vtilde))) ≠ 1) := by
      have himp : (let _ := (specialFiberResidueFieldHom K 𝒳 hξ_sp).toAlgebra;
          Algebra.trdeg κ (𝒳.residueField ((νV' ≫ ι' ≫ π₁) (genericPoint Vtilde))) = 1) →
          False := by
        intro htr1
        apply hnot
        refine ⟨by rw [← hgen_ξ]; exact hξ_sp, ?_⟩
        have hξ' : (𝒳 ↘ Spec (.of R)) (π₁ η'.1) = IsLocalRing.closedPoint R := by
          rw [← hgen_ξ]; exact hξ_sp
        have h_eq : ∀ {a b : 𝒳} (hab : a = b)
            (ha : (𝒳 ↘ Spec (.of R)) a = IsLocalRing.closedPoint R)
            (hb : (𝒳 ↘ Spec (.of R)) b = IsLocalRing.closedPoint R),
            (let _ := (specialFiberResidueFieldHom K 𝒳 ha).toAlgebra;
              Algebra.trdeg κ (𝒳.residueField a) = 1) →
            (let _ := (specialFiberResidueFieldHom K 𝒳 hb).toAlgebra;
              Algebra.trdeg κ (𝒳.residueField b) = 1) := by
          rintro a _ rfl _ _ h; exact h
        exact h_eq hgen_ξ hξ_sp hξ' htr1
      exact himp
    have htr_zero : (let _ := (specialFiberResidueFieldHom K 𝒳 hξ_sp).toAlgebra;
        Algebra.trdeg κ (𝒳.residueField ((νV' ≫ ι' ≫ π₁) (genericPoint Vtilde))) = 0) :=
      Cardinal.lt_one_iff.mp (lt_of_le_of_ne htr_le htr_ne)
    have hint0 : LineBundleClass.intersectionNumber κ (νV' ≫ ι' ≫ π₁) (LineBundleClass.mk ℒ) =
        0 :=
      intersectionNumber_eq_zero_of_trdeg_eq_zero h𝒳 (νV' ≫ ι' ≫ π₁) hfac_t htr_zero ℒ
    have hpb_eq : LineBundleClass.intersectionNumber κ (νV' ≫ ι' ≫ π₁) (LineBundleClass.mk ℒ) =
        (SchemeWeilDivisor.functionFieldDegree νV' : ℤ) *
          InvertibleSheaf.eulerDegree κ ((InvertibleSheaf.pullback (ι' ≫ π₁)).obj ℒ) := by
      rw [← LineBundleClass.intersectionNumber_pullback, LineBundleClass.pullback_mk,
        LineBundleClass.intersectionNumber_mk, ← snapperIntersection_one_eq_eulerDegree κ hVt_dim,
        snapperIntersection_pullback_eq_degree_mul κ νV' hVt_dim hV'dim,
        snapperIntersection_one_eq_eulerDegree κ hV'dim]
    rw [hint0] at hpb_eq
    have hdeg_pos : 0 < SchemeWeilDivisor.functionFieldDegree νV' :=
      functionFieldDegree_pos_of_equal_dim_one κ νV' (hVt_dim.trans hV'dim.symm)
    rw [hdeg_pb]
    exact (mul_eq_zero.mp hpb_eq.symm).resolve_left (Int.natCast_ne_zero.mpr hdeg_pos.ne')

/-- Vertical nefness of a model metric on a branch-separated projective regular curve model
follows from being locally globally semipositive. -/
theorem isVerticallyNefOver_of_isLocallyGloballySemipositive_branchSep {K : Type u}
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X] [IsRegular X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (hsep : ∀ η' ∈ topSpecialFiberPoints K 𝒳, ∀ p q : X.BerkovichAnalytification K,
      reductionCenter h𝒳 p = η' → reductionCenter h𝒳 q = η' → p = q)
    {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    {ℒ : InvertibleSheaf 𝒳} {e : (InvertibleSheaf.pullback j).obj ℒ ≅ L}
    (hind : IsInducedByModel h𝒳 ℒ e m)
    (hloc : IsLocallyGloballySemipositive K m) :
    IsVerticallyNefOver K 𝒳 ℒ := by
  classical
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have _ : IsProper (X ↘ Spec (.of K)) := h𝒳.isProper_over
  have _ : LocallyOfFiniteType (X ↘ Spec (.of K)) := h𝒳.isProper_over.toLocallyOfFiniteType
  have _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  have _ : Fintype (topSpecialFiberPoints K 𝒳) := (finite_topSpecialFiberPoints h𝒳 hdim).fintype
  refine isVerticallyNefOver_of_forall_specialFiberComponentDeg_nonneg h𝒳 hdim ℒ fun η₀ ↦ ?_
  by_contra! hneg
  have hshilov : ∀ η : topSpecialFiberPoints K 𝒳, ∃ p : X.BerkovichAnalytification K,
      p.point = genericPoint X ∧ reductionCenter h𝒳 p = η.1 := fun η ↦
    exists_shilovPoint_of_trdeg_eq h𝒳 η.2.1 (by dsimp only; rw [η.2.2, hdim, Nat.cast_one])
  let p₀ : X.BerkovichAnalytification K := (hshilov η₀).choose
  have hp₀_spec := (hshilov η₀).choose_spec
  let pPre : topSpecialFiberPoints K 𝒳 → X.BerkovichAnalytification K :=
    fun η ↦ (hshilov η).choose
  have hpPre_spec : ∀ η, (pPre η).point = genericPoint X ∧
      reductionCenter h𝒳 (pPre η) = η.1 := fun η ↦ (hshilov η).choose_spec
  obtain ⟨_, hloc'⟩ := (isLocallyGloballySemipositive_iff K m).mp hloc
  obtain ⟨W₀, mp, hW₀_open, hp₀W₀, hmp_sp, hmp_eq⟩ := hloc' p₀
  obtain ⟨W', hW'_open, hp₀W', hW'_sub, hW'_avoid⟩ :=
    exists_open_shrink_avoid_other_shilov h𝒳 hW₀_open hp₀W₀ hp₀_spec.2 pPre
      (fun η ↦ (hpPre_spec η).2)
  obtain ⟨ψ_pos, 𝒴_ψ, _, _, j_ψ, h𝒴_ψ, ℒ_ψ, e_ψ, A_ψ, n_bd, hψ_nonneg, hψ_pos,
      hψ_zero, hm_ψ, hA_ψ, hgen₁, hgen₂, hdeg_ψ_out⟩ :=
    exists_testBlowup_model hdim hW'_open hp₀W'
  let C : ℝ := max 0 ((n_bd : ℝ) *
    (InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j_ψ).obj A_ψ) : ℝ))
  have hC_nonneg : 0 ≤ C := le_max_left 0 _
  let ε : ℝ := ψ_pos p₀ / (2 * (C + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨m₀, hm₀_sp, hm₀_dist⟩ := hmp_sp ε hε_pos
  obtain ⟨k, hk, 𝒳₀₀, _, j₀₀, h𝒳₀₀, ℒ₀₀, e₀₀, hnef₀₀, hind₀₀⟩ := hm₀_sp
  obtain ⟨𝒳₀, _, _, j₀, h𝒳₀, π₀₀, _, hπ₀₀_over, hπ₀₀_comm⟩ :=
    exists_common_integral_model K (fun _ : Unit ↦ 𝒳₀₀) (fun _ ↦ inferInstance)
      (fun _ ↦ j₀₀) (fun _ ↦ h𝒳₀₀)
  let ℒ₀ := (InvertibleSheaf.pullback (π₀₀ ())).obj ℒ₀₀
  have hnef₀ : IsVerticallyNefOver K 𝒳₀ ℒ₀ :=
    IsVerticallyNefOver.pullback (π₀₀ ()) (hπ₀₀_over ()) hnef₀₀
  obtain ⟨e₀, hind₀⟩ := hind₀₀.pullback_self h𝒳₀₀ h𝒳₀ (π₀₀ ()) (hπ₀₀_over ()) (hπ₀₀_comm ())
  obtain ⟨𝒳', _, _, j', h𝒳', A', π₁, π₀, π_ψ, _, _, _, hπ₁_over, hπ₀_over, hπψ_over,
      hj₁, hj₀, hjψ, hA'_ample, hsep'⟩ :=
    exists_common_branchSeparated_projectiveModel_three h𝒳 h𝒳₀ h𝒴_ψ hdim
  let _ : IsProper (𝒳' ↘ Spec (.of R)) := h𝒳'.isProper_model
  let _ : Fintype (topSpecialFiberPoints K 𝒳') := (finite_topSpecialFiberPoints h𝒳' hdim).fintype
  let ℒ_k : InvertibleSheaf 𝒳 := ℒ.npow k
  obtain ⟨e_k, hind_k⟩ := hind.pow k
  obtain ⟨e₂', hind₂'⟩ := hind_k.pullback_self h𝒳 h𝒳' π₁ hπ₁_over hj₁
  let ℒ₂' := (InvertibleSheaf.pullback π₁).obj ℒ_k
  obtain ⟨e₀', hind₀'⟩ := hind₀.pullback_self h𝒳₀ h𝒳' π₀ hπ₀_over hj₀
  let ℒ₀' := (InvertibleSheaf.pullback π₀).obj ℒ₀
  have hnef₀' : IsVerticallyNefOver K 𝒳' ℒ₀' := IsVerticallyNefOver.pullback π₀ hπ₀_over hnef₀
  obtain ⟨e₁', hind₁'⟩ := hm_ψ.pullback_self h𝒴_ψ h𝒳' π_ψ hπψ_over hjψ
  let M₁ := (InvertibleSheaf.pullback π_ψ).obj ℒ_ψ
  obtain ⟨e₂'', hind₂''⟩ := exists_iso_tensorDual_isInducedByModel h𝒳' hind₀' hind₂'
  let M₂ := ℒ₂'.tensorProduct ℒ₀'.dual
  let φ₂ : C(X.BerkovichAnalytification K, ℝ) := (m₀.pow k).relPotential (m.pow k)
  obtain ⟨m_A', hm_A'⟩ := exists_continuousMetric_isInducedByModel h𝒳' A'
    (Iso.refl ((InvertibleSheaf.pullback j').obj A'))
  obtain ⟨pOf, hpOf_spec, hweil⟩ := weil_log_identity h𝒳' hdim hsep' A' M₁ M₂ hA'_ample
    hm_A' e₁' e₂'' ψ_pos φ₂ hind₁' hind₂''
  have hred_p₀_top : reductionCenter h𝒳' p₀ ∈ topSpecialFiberPoints K 𝒳' := by
    refine ⟨reductionCenter_over_eq_closedPoint h𝒳' p₀, ?_⟩
    have htr_le : (let _ := (specialFiberResidueFieldHom K 𝒳'
          (reductionCenter_over_eq_closedPoint h𝒳' p₀)).toAlgebra;
        Algebra.trdeg (IsLocalRing.ResidueField R) (𝒳'.residueField (reductionCenter h𝒳' p₀)) ≤
          1) := by
      have h := trdeg_residueField_le_varietyDim_of_model K h𝒳'
        (reductionCenter_over_eq_closedPoint h𝒳' p₀)
      rw [hdim] at h
      exact h
    have hpi_red : π₁ (reductionCenter h𝒳' p₀) = η₀.1 := by
      rw [reductionCenter_comp_of_modelHom_self h𝒳 h𝒳' π₁ hπ₁_over hj₁ p₀, hp₀_spec.2]
    have htr_ge : (let _ := (specialFiberResidueFieldHom K 𝒳'
          (reductionCenter_over_eq_closedPoint h𝒳' p₀)).toAlgebra;
        1 ≤ Algebra.trdeg (IsLocalRing.ResidueField R)
          (𝒳'.residueField (reductionCenter h𝒳' p₀))) := by
      have htr_η₀ : (let _ := (specialFiberResidueFieldHom K 𝒳 η₀.2.1).toAlgebra;
          Algebra.trdeg (IsLocalRing.ResidueField R) (𝒳.residueField η₀.1) = 1) := η₀.2.2
      have hπ_sp : (𝒳 ↘ Spec (.of R)) (π₁ (reductionCenter h𝒳' p₀)) =
          IsLocalRing.closedPoint R := by
        rw [hpi_red]; exact η₀.2.1
      have hle := GraphCompactification.trdeg_le_of_hom_specialFiber K π₁ hπ₁_over
        (reductionCenter_over_eq_closedPoint h𝒳' p₀) hπ_sp
      have h_eq : ∀ {a b : 𝒳} (hab : a = b)
          (ha : (𝒳 ↘ Spec (.of R)) a = IsLocalRing.closedPoint R)
          (hb : (𝒳 ↘ Spec (.of R)) b = IsLocalRing.closedPoint R),
          (let _ := (specialFiberResidueFieldHom K 𝒳 ha).toAlgebra;
            Algebra.trdeg (IsLocalRing.ResidueField R) (𝒳.residueField a) = 1) →
          (let _ := (specialFiberResidueFieldHom K 𝒳 hb).toAlgebra;
            Algebra.trdeg (IsLocalRing.ResidueField R) (𝒳.residueField b) = 1) := by
        rintro a _ rfl _ _ h; exact h
      have h1 : (let _ := (specialFiberResidueFieldHom K 𝒳 hπ_sp).toAlgebra;
          Algebra.trdeg (IsLocalRing.ResidueField R)
            (𝒳.residueField (π₁ (reductionCenter h𝒳' p₀))) = 1) :=
        h_eq hpi_red.symm η₀.2.1 hπ_sp htr_η₀
      rw [h1] at hle
      exact hle
    exact le_antisymm htr_le htr_ge
  let η'₀ : topSpecialFiberPoints K 𝒳' := ⟨reductionCenter h𝒳' p₀, hred_p₀_top⟩
  have hpOf_η'₀ : pOf η'₀ = p₀ :=
    hsep' η'₀.1 η'₀.2 (pOf η'₀) p₀ (hpOf_spec η'₀).2 rfl
  have hdeg_pb := specialFiberComponentDeg_pullback_eq_zero_or_le_of_neg h𝒳 h𝒳' hdim π₁
    hπ₁_over ℒ hneg
  have hdeg_M₂_le : ∀ η' : topSpecialFiberPoints K 𝒳',
      specialFiberComponentDeg K 𝒳' η'.2.choose M₂ ≤
        (k : ℤ) * specialFiberComponentDeg K 𝒳' η'.2.choose ((InvertibleSheaf.pullback π₁).obj ℒ) :=
    fun η' ↦ by
      have hL₀'_nn := specialFiberComponentDeg_nonneg_of_isVerticallyNefOver ℒ₀' hnef₀' η'.2
      have hmk₂ : LineBundleClass.mk ℒ₂' =
          LineBundleClass.mk (((InvertibleSheaf.pullback π₁).obj ℒ).npow k) := by
        dsimp only [ℒ₂', ℒ_k]
        rw [← LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
          ← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply, map_pow,
          LineBundleClass.pullbackHom_apply]
      rw [specialFiberComponentDeg_tensorProduct 𝒳' η'.2 ℒ₂' ℒ₀'.dual,
        specialFiberComponentDeg_dual 𝒳' η'.2 ℒ₀',
        specialFiberComponentDeg_congr_mk 𝒳' η'.2.choose hmk₂,
        specialFiberComponentDeg_npow 𝒳' η'.2 ((InvertibleSheaf.pullback π₁).obj ℒ) k]
      omega
  have hlhs_le : ∑ η' : topSpecialFiberPoints K 𝒳',
      (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
        (specialFiberComponentDeg K 𝒳' η'.2.choose M₂ : ℝ) * ψ_pos (pOf η') ≤
      -(k : ℝ) * ψ_pos p₀ := by
    have hterm_le : ∀ η' : topSpecialFiberPoints K 𝒳',
        (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳' η'.2.choose M₂ : ℝ) * ψ_pos (pOf η') ≤
        if η' = η'₀ then -(k : ℝ) * ψ_pos p₀ else 0 := fun η' ↦ by
      have hmult_ge1 : (1 : ℝ) ≤ ((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt
          (fiberMultiplicity_pos_of_mem_topSpecialFiberPoints h𝒳' hdim A' hA'_ample η'.2)
      have hmult_nn : (0 : ℝ) ≤ ((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) := by positivity
      have hψ_nn : 0 ≤ ψ_pos (pOf η') := hψ_nonneg (pOf η')
      split_ifs with heq
      · subst heq
        have hpi_η'₀ : π₁ η'₀.1 = η₀.1 := by
          change π₁ (reductionCenter h𝒳' p₀) = η₀.1
          rw [reductionCenter_comp_of_modelHom_self h𝒳 h𝒳' π₁ hπ₁_over hj₁ p₀, hp₀_spec.2]
        have hdeg_le1 : specialFiberComponentDeg K 𝒳' η'₀.2.choose
            ((InvertibleSheaf.pullback π₁).obj ℒ) ≤ -1 :=
          le_trans ((hdeg_pb η'₀).1 hpi_η'₀) (by omega)
        have hM₂_le_k : (specialFiberComponentDeg K 𝒳' η'₀.2.choose M₂ : ℝ) ≤ -(k : ℝ) := by
          have h1 : specialFiberComponentDeg K 𝒳' η'₀.2.choose M₂ ≤ -(k : ℤ) := by
            have hk_nn : (0 : ℤ) ≤ k := Int.natCast_nonneg k
            nlinarith [hdeg_M₂_le η'₀]
          exact_mod_cast h1
        have hM₂_mult :
            (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'₀.1 : ℕ) : ℝ) *
              (specialFiberComponentDeg K 𝒳' η'₀.2.choose M₂ : ℝ) ≤ -(k : ℝ) := by
          nlinarith
        rw [hpOf_η'₀]
        nlinarith [hψ_pos, hM₂_mult]
      · by_cases hmem : π₁ η'.1 ∈ topSpecialFiberPoints K 𝒳
        · let η : topSpecialFiberPoints K 𝒳 := ⟨π₁ η'.1, hmem⟩
          by_cases hη_eq : η = η₀
          · have hpi_eq : π₁ η'.1 = η₀.1 := congrArg Subtype.val hη_eq
            have hdeg_le0 : (specialFiberComponentDeg K 𝒳' η'.2.choose M₂ : ℝ) ≤ 0 := by
              have h1 : specialFiberComponentDeg K 𝒳' η'.2.choose M₂ ≤ 0 := by
                have hk_nn : (0 : ℤ) ≤ k := Int.natCast_nonneg k
                nlinarith [hdeg_M₂_le η', (hdeg_pb η').1 hpi_eq]
              exact_mod_cast h1
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos hmult_nn hdeg_le0) hψ_nn
          · have hred_p : reductionCenter h𝒳 (pOf η') = η.1 := by
              rw [← reductionCenter_comp_of_modelHom_self h𝒳 h𝒳' π₁ hπ₁_over hj₁ (pOf η'),
                (hpOf_spec η').2]
            by_cases hp_in : pOf η' ∈ W'
            · have hp_not0 : pOf η' ∉ W' := by
                intro hpW'
                have h_not_W' := hW'_avoid η hη_eq
                have h_p_eq : pOf η' = pPre η := hsep η.1 η.2 (pOf η') (pPre η) hred_p
                  (hpPre_spec η).2
                exact h_not_W' (h_p_eq ▸ hpW')
              exact absurd hp_in hp_not0
            · rw [hψ_zero (pOf η') hp_in, mul_zero]
        · have hdeg0 := (hdeg_pb η').2 hmem
          have hM₂_le0 : (specialFiberComponentDeg K 𝒳' η'.2.choose M₂ : ℝ) ≤ 0 := by
            have h1 := hdeg_M₂_le η'
            rw [hdeg0, mul_zero] at h1
            exact_mod_cast h1
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hmult_nn hM₂_le0) hψ_nn
    calc ∑ η' : topSpecialFiberPoints K 𝒳',
          (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
            (specialFiberComponentDeg K 𝒳' η'.2.choose M₂ : ℝ) * ψ_pos (pOf η')
        ≤ ∑ η' : topSpecialFiberPoints K 𝒳', if η' = η'₀ then -(k : ℝ) * ψ_pos p₀ else 0 :=
          Finset.sum_le_sum fun η' _ ↦ hterm_le η'
      _ = -(k : ℝ) * ψ_pos p₀ := by simp
  have hrhs_bound : |∑ η' : topSpecialFiberPoints K 𝒳',
      (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
        (specialFiberComponentDeg K 𝒳' η'.2.choose M₁ : ℝ) * φ₂ (pOf η')| ≤
      (k : ℝ) * ε * C := by
    have hterm_bd : ∀ η' : topSpecialFiberPoints K 𝒳',
        |(((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳' η'.2.choose M₁ : ℝ) * φ₂ (pOf η')| ≤
        (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
          |(specialFiberComponentDeg K 𝒳' η'.2.choose M₁ : ℝ)| * ((k : ℝ) * ε) := fun η' ↦ by
      have hmult_nn : (0 : ℝ) ≤ ((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) := by positivity
      by_cases hpW' : pOf η' ∈ W'
      · have hpW₀ : pOf η' ∈ W₀ := hW'_sub hpW'
        have hφ₂_eq : φ₂ (pOf η') = (k : ℝ) * m₀.relPotential mp (pOf η') := by
          dsimp only [φ₂]
          rw [← ContinuousMetric.relPotential_add_relPotential (m₀.pow k) (mp.pow k) (m.pow k),
            ContinuousMetric.relPotential_pow m₀ mp k, ContinuousMetric.relPotential_pow mp m k,
            ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
            nsmul_eq_mul, nsmul_eq_mul, ContinuousMetric.relPotential_symm m mp,
            ContinuousMap.neg_apply, hmp_eq (pOf η') hpW₀, neg_zero, mul_zero, add_zero]
        have hφ₂_abs : |φ₂ (pOf η')| ≤ (k : ℝ) * ε := by
          rw [hφ₂_eq, abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left
            ((ContinuousMetric.abs_relPotential_le_metricDist m₀ mp (pOf η')).trans hm₀_dist.le)
            (Nat.cast_nonneg k)
        rw [abs_mul, abs_mul, abs_of_nonneg hmult_nn]
        exact mul_le_mul_of_nonneg_left hφ₂_abs (by positivity)
      · have hM₁_zero : specialFiberComponentDeg K 𝒳' η'.2.choose M₁ = 0 :=
          hdeg_ψ_out h𝒳' π_ψ hπψ_over hjψ η' (pOf η') (hpOf_spec η').2 hpW'
        rw [hM₁_zero, Int.cast_zero, mul_zero, zero_mul, abs_zero]
        positivity
    have hsum_deg := specialFiberComponentDeg_pullback_bound h𝒴_ψ h𝒳' hdim π_ψ hjψ A_ψ ℒ_ψ A'
      hA'_ample n_bd hgen₁ hgen₂
    have hsum_deg_real : ∑ η' : topSpecialFiberPoints K 𝒳',
        (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
          |(specialFiberComponentDeg K 𝒳' η'.2.choose M₁ : ℝ)| ≤ C := by
      have h1 : (∑ η' : topSpecialFiberPoints K 𝒳',
          ((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℤ) *
            |specialFiberComponentDeg K 𝒳' η'.2.choose M₁| : ℝ) ≤
          ((n_bd : ℤ) *
            InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j_ψ).obj A_ψ) : ℝ) :=
        by exact_mod_cast hsum_deg
      push_cast at h1
      exact h1.trans (le_max_right 0 _)
    calc |∑ η' : topSpecialFiberPoints K 𝒳',
          (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
            (specialFiberComponentDeg K 𝒳' η'.2.choose M₁ : ℝ) * φ₂ (pOf η')|
        ≤ ∑ η' : topSpecialFiberPoints K 𝒳',
            |(((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
              (specialFiberComponentDeg K 𝒳' η'.2.choose M₁ : ℝ) * φ₂ (pOf η')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ η' : topSpecialFiberPoints K 𝒳',
            (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
              |(specialFiberComponentDeg K 𝒳' η'.2.choose M₁ : ℝ)| * ((k : ℝ) * ε) :=
          Finset.sum_le_sum fun η' _ ↦ hterm_bd η'
      _ = (∑ η' : topSpecialFiberPoints K 𝒳',
            (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
              |(specialFiberComponentDeg K 𝒳' η'.2.choose M₁ : ℝ)|) * ((k : ℝ) * ε) := by
          rw [← Finset.sum_mul]
      _ ≤ C * ((k : ℝ) * ε) := mul_le_mul_of_nonneg_right hsum_deg_real (by positivity)
      _ = (k : ℝ) * ε * C := by ring
  have hweil_split : ∑ η' : topSpecialFiberPoints K 𝒳',
      (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
        (specialFiberComponentDeg K 𝒳' η'.2.choose M₂ : ℝ) * ψ_pos (pOf η') =
      ∑ η' : topSpecialFiberPoints K 𝒳',
        (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳' η'.2.choose M₁ : ℝ) * φ₂ (pOf η') := by
    have h1 := congrArg (fun x ↦ x + ∑ η' : topSpecialFiberPoints K 𝒳',
        (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳' η'.2.choose M₁ : ℝ) * φ₂ (pOf η')) hweil
    simp only [zero_add] at h1
    rw [← h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η' _ ↦ ?_
    ring
  have hge_neg : -((k : ℝ) * ε * C) ≤ ∑ η' : topSpecialFiberPoints K 𝒳',
      (((𝒳' ↘ Spec (.of R)).fiberMultiplicity η'.1 : ℕ) : ℝ) *
        (specialFiberComponentDeg K 𝒳' η'.2.choose M₂ : ℝ) * ψ_pos (pOf η') := by
    rw [hweil_split]
    exact (abs_le.mp hrhs_bound).1
  have hmain : (k : ℝ) * ψ_pos p₀ ≤ (k : ℝ) * ε * C := by linarith
  have hk_pos_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hεC_lt : ε * C < ψ_pos p₀ := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [hψ_pos]
  nlinarith

/-- On any proper regular curve `X` over `K`, a model `𝒳` inducing a locally globally
semipositive metric `m` is vertically nef. -/
theorem isVerticallyNefOver_of_isLocallyGloballySemipositive_curve {K : Type u}
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X] [IsRegular X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
    (L : InvertibleSheaf X) (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L)
    (m : ContinuousMetric K L) (hdim : X.varietyDim K = 1)
    (hind : IsInducedByModel h𝒳 ℒ e m) (hloc : IsLocallyGloballySemipositive K m) :
    IsVerticallyNefOver K 𝒳 ℒ := by
  let R := NormedField.valuationSubring K
  have _ : IsProper (X ↘ Spec (.of K)) := h𝒳.isProper_over
  obtain ⟨𝒴', _, _, jY, h𝒴', g, hg_prop, hg_over, hjg, hYproj⟩ :=
    exists_projective_dominating_model_of_curve h𝒳 hdim
  obtain ⟨A_Y, hA_Y⟩ := @exists_ample_on_projectiveModel R _ 𝒴' _ hYproj
  obtain ⟨𝒳', _, _, π', _, j', h𝒳', A', _, _, hπ'_over, hjπ', _, hsep'⟩ :=
    exists_branchSeparated_projectiveModel h𝒴' hdim A_Y (InvertibleSheaf.isAmple_iff.mp hA_Y)
  obtain ⟨e', hind'⟩ := hind.pullback_self h𝒳 h𝒳' (π' ≫ g)
    (by rw [Category.assoc, hg_over, hπ'_over]) (by rw [← Category.assoc, hjπ', hjg])
  have hnef' : IsVerticallyNefOver K 𝒳' ((InvertibleSheaf.pullback (π' ≫ g)).obj ℒ) :=
    isVerticallyNefOver_of_isLocallyGloballySemipositive_branchSep h𝒳' hdim hsep' hind' hloc
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have _ : IsProper (𝒳' ↘ Spec (.of R)) := h𝒳'.isProper_model
  have _ : IsModification (𝟙 X) := IsModification.of_isIso (𝟙 X)
  have _ : IsProper (π' ≫ g) := inferInstance
  exact isVerticallyNefOver_descent_of_normalization K h𝒳 h𝒳' (𝟙 X) (π' ≫ g)
    (by rw [Category.assoc, hg_over, hπ'_over])
    (by rw [Category.id_comp, ← Category.assoc, hjπ', hjg]) hdim hnef'

/-- Proof of `AlgebraicGeometry.gubler_local_semipositivity` under standard Lean axioms. -/
theorem gubler_local_semipositivity_proof (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [hX : X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) (hm : IsModelMetric K m)
    (hloc : IsLocallyGloballySemipositive K m) :
    IsContinuousSemipositive K m := by
  have _ : IsProper (X ↘ Spec (.of K)) := hX.toIsProper
  have _ : IsIntegral X := hX.toIsVarietyOver.toIsIntegral
  obtain ⟨k, hk, 𝒳, _, _, j, h𝒳, ℒ, e, hind⟩ := exists_integral_algebraicModelMetric K hm
  have hloc_pow : IsLocallyGloballySemipositive K (m.pow k) :=
    isLocallyGloballySemipositive_pow K hloc hk
  have hcurve : ∀ (Y 𝒴 : Scheme.{u}) [Y.Over (Spec (.of K))] [IsIntegral Y]
      [Y.IsProperVarietyOver K] [CompactSpace (Y.BerkovichAnalytification K)]
      [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒴]
      (jY : Y ⟶ 𝒴) (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY), Y.varietyDim K = 1 →
      ∀ (L_Y : InvertibleSheaf Y) (m_Y : ContinuousMetric K L_Y)
        (ℒ_𝒴 : InvertibleSheaf 𝒴) (e_Y : (InvertibleSheaf.pullback jY).obj ℒ_𝒴 ≅ L_Y),
        IsInducedByModel h𝒴 ℒ_𝒴 e_Y m_Y →
        IsLocallyGloballySemipositive K m_Y →
        IsVerticallyNefOver K 𝒴 ℒ_𝒴 :=
    fun Y 𝒴 _ _ _ _ _ _ jY h𝒴 hYdim L_Y m_Y ℒ_𝒴 e_Y hind_Y hloc_Y ↦
      isVerticallyNefOver_curve_of_regular K
        (fun Z _ _ _ _ _ 𝒵 _ _ jZ h𝒵 ℒ_Z L_Z e_Z m_Z hZdim hind_Z hloc_Z ↦
          isVerticallyNefOver_of_isLocallyGloballySemipositive_curve Z 𝒵 jZ h𝒵 ℒ_Z L_Z e_Z m_Z
            hZdim hind_Z hloc_Z)
        h𝒴 e_Y hYdim hind_Y hloc_Y
  have hnef : IsVerticallyNefOver K 𝒳 ℒ :=
    isVerticallyNefOver_of_isLocallyGloballySemipositive_of_curveCase K hcurve
      (X.varietyDim K) X 𝒳 j h𝒳 rfl (L.npow k) (m.pow k) ℒ e hind hloc_pow
  exact isContinuousSemipositive_of_isVerticallyNefOver K hk hind hnef

end AlgebraicGeometry.LocalNefProof
