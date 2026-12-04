module

public import PaperLib.AlgebraicGeometry.Curves.ArithmeticCurve.SectionMultiplicity
public import PaperLib.AlgebraicGeometry.NodalCurveSpecialization.SpecialFiberType
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NumericalType.Genus.Zero

import TauCeti.AlgebraicGeometry.Cohomology.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Section Multidegrees, Generic-Fiber Specialization, and Cohomology Witnesses

Proves section multidegree localization, unit weight, and numerical degree `1`; constructs
`genericFiberSpecializeMultidegree` over a DVR; and exhibits `[Nontrivial]` witnesses.

## Main declarations

* `weilSpecialFiberMultidegree_ofPoint_eq_single_of_section`, `genericFiberSpecializeMultidegree`,
  `degree_specialFiberNumericalType_of_section_closure`,
  `not_hasFiniteSpecialFiberCohomology_affineLine_powerSeries`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped Matrix TensorProduct
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal
  isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
  isEffectiveCartier_comap_subschemeι_vanishingIdeal_closure_singleton_of_isRegular)
open PaperLib.AlgebraicGeometry (coheight_le_two_projectiveLine_powerSeries
  projectiveLine_powerSeries_infinitySection_specialFiber
  range_genericFiberι_vertical_divisor genericFiberDivisorClosure
  genericFiberDivisorClosure_def genericFiberDivisorClosure_restrict
  genericFiberDivisorRestrict coeff_genericFiberDivisorRestrict
  coe_genericFiberCodimensionOneEquivHorizontal_apply
  openImmersionDivisorPushforward_nonneg_iff range_genericFiberDivisorClosure)
open PaperLib.AlgebraicGeometry.Scheme.Hom (IsHorizontalPrime isHorizontalPrime_iff
  verticalPart horizontalPart_add_verticalPart verticalPart_mem_verticalDivisors
  comap_vanishingIdeal_eq_comap_ker_specialFiberι_of_section
  eq_of_section_mem_closure_specialFiberComponent
  specialFiberMultiplicity_eq_one_of_section)

universe u

namespace AlgebraicGeometry.Scheme.Hom

section SectionMultidegree

variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X] [IsProper toBase]
  [TauCeti.AlgebraicGeometry.IsRegular X]
  (hX : ∀ x : X, Order.coheight x ≤ 2) (hη : toBase (genericPoint X) ≠ closedPoint R)
  (hfin : toBase.HasFiniteSpecialFiberCohomology)
  {π : R} (hπ : maximalIdeal R = Ideal.span {π}) (hreg : IsSMulRegular R π)

omit [IsNoetherian X] [IsProper toBase] [TauCeti.AlgebraicGeometry.IsRegular X] in
private lemma isDomain_base_of_genericPoint_ne_closedPoint
    (hη : toBase (genericPoint X) ≠ closedPoint R) : IsDomain R := by
  have hp := (toBase (genericPoint X)).isPrime
  have : (⊥ : Ideal R).IsPrime := (Decidable.byContradiction fun hne ↦
    hη (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (hp.isMaximal hne)))) ▸ hp
  exact IsDomain.of_bot_isPrime R

omit [IsNoetherian X] [TauCeti.AlgebraicGeometry.IsRegular X] in
private lemma section_closure_point_ne_closedPoint
    (hη : toBase (genericPoint X) ≠ closedPoint R) {σ : Spec (.of R) ⟶ X}
    (hσ : σ ≫ toBase = 𝟙 (Spec (.of R))) {ξ : CodimensionOnePoint X}
    (himg : Set.range σ = closure {(ξ : X)}) : toBase ξ ≠ closedPoint R := by
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id hσ
  obtain ⟨w, hw⟩ : (ξ : X) ∈ Set.range σ := himg ▸ subset_closure rfl
  intro hξc
  rw [← hw] at hξc
  have hwc : w = closedPoint R := by
    simpa [Scheme.Hom.comp_apply] using
      (congrArg (fun f : Spec (.of R) ⟶ Spec (.of R) ↦ f w) hσ).symm.trans hξc
  subst hwc
  have : IsDomain R := toBase.isDomain_base_of_genericPoint_ne_closedPoint hη
  have hgen_ne : genericPoint (Spec (.of R)) ≠ closedPoint R :=
    genericPoint_eq_bot_of_affine (.of R) ▸ fun hbot ↦
      toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη
        (congrArg PrimeSpectrum.asIdeal hbot).symm
  have hspec1 : (ξ : X) ⤳ σ (genericPoint (Spec (.of R))) :=
    specializes_iff_mem_closure.mpr (himg ▸ ⟨_, rfl⟩)
  have hspec2 : σ (genericPoint (Spec (.of R))) ⤳ (ξ : X) :=
    hw ▸ (IsLocalRing.specializes_closedPoint _).map σ.continuous
  exact hgen_ne (σ.isClosedEmbedding.injective ((hspec2.antisymm hspec1).eq.trans hw.symm))

include hX hfin

omit [Ring.DimensionLEOne R] [IsIntegral X] [IsNoetherian X] in
private lemma intersectionNumber_ofPoint_eq_zero_of_disjoint {η ξ : CodimensionOnePoint X}
    (hηc : toBase η = closedPoint R) (hne : η ≠ ξ)
    (hdisj : closure {(η : X)} ∩ closure {(ξ : X)} = ∅) :
    let _ := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hηc)
    LineBundleClass.intersectionNumber (ResidueField R)
      (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subschemeι
      (LineBundleClass.mk
        (isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
          hX ξ.2).toInvertibleSheaf)⁻¹ = 0 := by
  dsimp only []
  let _ := subschemeOverResidueField
    (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hηc)
  obtain ⟨_, _, _, _⟩ := toBase.specialFiberComponent_curve_props hX hfin hηc
  refine le_antisymm (not_lt.mp ?_)
    (LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg_of_ne (ResidueField R) hX
      hne)
  rw [LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff (ResidueField R) _
    (isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular hX ξ.2)
    (isEffectiveCartier_comap_subschemeι_vanishingIdeal_closure_singleton_of_isRegular hX hne),
    ← Set.image_nonempty, Set.image_preimage_eq_range_inter,
    Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk, Closeds.coe_mk, hdisj]
  exact Set.not_nonempty_empty

include hη hπ hreg

private lemma intersectionNumber_ofPoint_eq_one_of_section {σ : Spec (.of R) ⟶ X}
    (hσ : σ ≫ toBase = 𝟙 (Spec (.of R))) {ξ : CodimensionOnePoint X}
    (himg : Set.range σ = closure {(ξ : X)}) {η : CodimensionOnePoint X}
    (hηc : toBase η = closedPoint R) (hmem : σ (closedPoint R) ∈ closure {(η : X)}) :
    let _ := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hηc)
    LineBundleClass.intersectionNumber (ResidueField R)
      (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subschemeι
      (LineBundleClass.mk
        (isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
          hX ξ.2).toInvertibleSheaf)⁻¹ = 1 := by
  dsimp only []
  have : IsDomain R := toBase.isDomain_base_of_genericPoint_ne_closedPoint hη
  have : IsReduced (Spec (.of R)) := inferInstance
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id hσ
  let Iξ := vanishingIdeal ⟨closure {(ξ : X)}, isClosed_closure⟩
  let Iη := vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩
  have hle_Iξ : Iξ ≤ σ.ker := Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset σ
    (Z := ⟨closure {(ξ : X)}, isClosed_closure⟩) (by rw [himg]; exact subset_rfl)
  let σLift : Spec (.of R) ⟶ Iξ.subscheme :=
    IsClosedImmersion.lift Iξ.subschemeι σ (Iξ.ker_subschemeι.trans_le hle_Iξ)
  have hσLift_fac : σLift ≫ Iξ.subschemeι = σ := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion σLift :=
    have : IsClosedImmersion (σLift ≫ Iξ.subschemeι) := hσLift_fac.symm ▸ inferInstance
    .of_comp_isClosedImmersion σLift Iξ.subschemeι
  have : Surjective σLift := ⟨fun z ↦ by
    have hmemz : Iξ.subschemeι z ∈ Set.range Iξ.subschemeι := ⟨z, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_mk, ← himg] at hmemz
    obtain ⟨w, hw⟩ := hmemz
    exact ⟨w, Iξ.subschemeι.isClosedEmbedding.injective
      ((Scheme.Hom.comp_apply _ _ w).symm.trans (by rw [hσLift_fac, hw]))⟩⟩
  have : IsIso σLift := isIso_of_isClosedImmersion_of_surjective σLift
  have hne : η ≠ ξ := fun h ↦ toBase.section_closure_point_ne_closedPoint hη hσ himg (h ▸ hηc)
  let hle := toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hηc
  let _ := subschemeOverResidueField hle
  obtain ⟨_, _, _, _⟩ := toBase.specialFiberComponent_curve_props hX hfin hηc
  rw [LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf (ResidueField R) Iη.subschemeι
    (isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular hX ξ.2)
    (isEffectiveCartier_comap_subschemeι_vanishingIdeal_closure_singleton_of_isRegular hX hne)
    default]
  let res := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let τ_s : Spec (.of (ResidueField R)) ⟶ (specialFiber R toBase).left :=
    pullback.lift (res ≫ σ) (𝟙 _) (by
      change (res ≫ σ) ≫ toBase = 𝟙 _ ≫ res; rw [Category.assoc, hσ, Category.comp_id,
        Category.id_comp])
  have hτ_s_ι : τ_s ≫ specialFiberι R toBase = res ≫ σ := pullback.lift_fst _ _ _
  have hker_res_σ : Iη.subschemeι.ker ≤ (res ≫ σ).ker := by
    rw [Iη.ker_subschemeι, Scheme.Hom.ker_comp, Scheme.IdealSheafData.le_map_iff_comap_le,
      comap_vanishingIdeal_eq_comap_ker_specialFiberι_of_section toBase hX hη hπ hreg hσ hηc hmem,
      ← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, ← hτ_s_ι]
    exact τ_s.le_ker_comp (specialFiberι R toBase)
  let τ_η : Spec (.of (ResidueField R)) ⟶ Iη.subscheme :=
    IsClosedImmersion.lift Iη.subschemeι (res ≫ σ) hker_res_σ
  have hτ_η_ι : τ_η ≫ Iη.subschemeι = res ≫ σ := IsClosedImmersion.lift_fac _ _ _
  have hτ_η_over : τ_η ≫ (Iη.subscheme ↘ Spec (.of (ResidueField R))) = 𝟙 _ := by
    change τ_η ≫ subschemeToSpecialFiber hle ≫ (specialFiber R toBase).hom = 𝟙 _
    have := isClosedImmersion_specialFiberι R toBase
    have h1 : τ_η ≫ subschemeToSpecialFiber hle = τ_s := by
      rw [← cancel_mono (specialFiberι R toBase), Category.assoc,
        subschemeToSpecialFiber_specialFiberι, hτ_η_ι, hτ_s_ι]
    rw [← Category.assoc, h1]; exact pullback.lift_snd _ _ _
  have hker_τ_η : (Iξ.comap Iη.subschemeι).subschemeι.ker ≤ τ_η.ker := by
    rw [(Iξ.comap Iη.subschemeι).ker_subschemeι, ← Scheme.IdealSheafData.le_map_iff_comap_le,
      ← Scheme.Hom.ker_comp, hτ_η_ι]
    exact hle_Iξ.trans (res.le_ker_comp σ)
  let τ : Spec (.of (ResidueField R)) ⟶ (Iξ.comap Iη.subschemeι).subscheme :=
    IsClosedImmersion.lift (Iξ.comap Iη.subschemeι).subschemeι τ_η hker_τ_η
  have hτ_ι : τ ≫ (Iξ.comap Iη.subschemeι).subschemeι = τ_η := IsClosedImmersion.lift_fac _ _ _
  have hg_inv : (((Iξ.comap Iη.subschemeι).subschemeι ≫
      (Iη.subscheme ↘ Spec (.of (ResidueField R)))) ≫ τ) = 𝟙 _ := by
    rw [← cancel_mono (Iξ.comap Iη.subschemeι).subschemeι, ← cancel_mono Iη.subschemeι]
    have hpull : (Iη.subscheme ↘ Spec (.of (ResidueField R))) ≫ res = Iη.subschemeι ≫ toBase := by
      change (subschemeToSpecialFiber hle ≫ (specialFiber R toBase).hom) ≫ res = _
      have hw : (specialFiber R toBase).hom ≫ res = specialFiberι R toBase ≫ toBase := by
        simpa only [res, ResidueField.algebraMap_eq] using (isPullback_specialFiber R toBase).w.symm
      rw [Category.assoc, hw, ← Category.assoc, subschemeToSpecialFiber_specialFiberι]
    have hfac : (Iξ.comap Iη.subschemeι).subschemeι ≫ Iη.subschemeι =
        ((Iξ.comapIso Iη.subschemeι).hom ≫ pullback.snd Iη.subschemeι Iξ.subschemeι ≫
          inv σLift) ≫ σ := by
      rw [Category.assoc, Category.assoc, ← hσLift_fac, IsIso.inv_hom_id_assoc,
        ← pullback.condition, ← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]
    calc ((((Iξ.comap Iη.subschemeι).subschemeι ≫
          (Iη.subscheme ↘ Spec (.of (ResidueField R)))) ≫ τ) ≫
            (Iξ.comap Iη.subschemeι).subschemeι) ≫ Iη.subschemeι
        = ((Iξ.comap Iη.subschemeι).subschemeι ≫ Iη.subschemeι) ≫ toBase ≫ σ := by
          simp only [Category.assoc]; rw [reassoc_of% hτ_ι, hτ_η_ι, ← reassoc_of% hpull]
      _ = (((Iξ.comapIso Iη.subschemeι).hom ≫ pullback.snd Iη.subschemeι Iξ.subschemeι ≫
            inv σLift) ≫ σ) ≫ toBase ≫ σ := by rw [hfac]
      _ = (𝟙 _ ≫ (Iξ.comap Iη.subschemeι).subschemeι) ≫ Iη.subschemeι := by
          simp only [Category.assoc] at hfac ⊢; rw [reassoc_of% hσ, Category.id_comp, ← hfac]
  have : IsIso ((Iξ.comap Iη.subschemeι).subschemeι ≫ (Iη.subscheme ↘ _)) :=
    ⟨⟨τ, hg_inv, by rw [← Category.assoc, hτ_ι, hτ_η_over]⟩⟩
  rw [Scheme.Hom.finrank_eq_one_of_isIso]; rfl

/-- A section `σ` cutting out `closure {ξ}` specializes to `1` at `i_σ` and `0` at `i ≠ i_σ`. -/
theorem weilSpecialFiberMultidegree_ofPoint_eq_single_of_section [DecidableEq
    (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset]
    {σ : Spec (.of R) ⟶ X} (hσ : σ ≫ toBase = 𝟙 (Spec (.of R))) {ξ : CodimensionOnePoint X}
    (himg : Set.range σ = closure {(ξ : X)})
    {iσ : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset}
    (hmem : σ (closedPoint R) ∈ closure {(iσ.1 : X)})
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    toBase.weilSpecialFiberMultidegree hX hη hfin (WeilDivisor.ofPoint ξ) i =
      if i = iσ then 1 else 0 := by
  have hi : toBase i.1 = closedPoint R := (Set.Finite.mem_toFinset _).mp i.2
  have hiσ : toBase iσ.1 = closedPoint R := (Set.Finite.mem_toFinset _).mp iσ.2
  rw [weilSpecialFiberMultidegree_apply, picSpecialFiberMultidegree_apply, toMul_ofMul,
    toLineBundleClass_equivWeilDivisorOfIsRegular_symm_ofPoint hX ξ]
  split_ifs with heq
  · subst heq
    exact toBase.intersectionNumber_ofPoint_eq_one_of_section hX hη hfin hπ hreg hσ himg hiσ hmem
  · have hne : i.1 ≠ ξ := fun h ↦ toBase.section_closure_point_ne_closedPoint hη hσ himg (h ▸ hi)
    refine toBase.intersectionNumber_ofPoint_eq_zero_of_disjoint hX hfin hi hne ?_
    refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzi, hzξ⟩ ↦ heq ?_
    obtain ⟨w, rfl⟩ : z ∈ Set.range σ := himg ▸ hzξ
    have hwc : w = closedPoint R := by
      simpa [Scheme.Hom.comp_apply] using (congrArg (fun f : Spec (.of R) ⟶ _ ↦ f w)
        hσ).symm.trans ((closure_minimal (Set.singleton_subset_iff.mpr hi)
          ((isClosed_singleton_closedPoint R).preimage toBase.continuous)) hzi)
    subst hwc
    exact Subtype.ext (eq_of_section_mem_closure_specialFiberComponent toBase hX hη hπ hreg hσ
      hi hiσ hzi hmem)

/-- The component `C_{i_σ}` met by a section `σ` cutting out `closure {ξ}` has weight `1`. -/
theorem specialFiberWeight_eq_one_of_section_closure {σ : Spec (.of R) ⟶ X}
    (hσ : σ ≫ toBase = 𝟙 (Spec (.of R))) {ξ : CodimensionOnePoint X}
    (himg : Set.range σ = closure {(ξ : X)})
    {iσ : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset}
    (hmem : σ (closedPoint R) ∈ closure {(iσ.1 : X)}) :
    toBase.specialFiberWeight ((Set.Finite.mem_toFinset _).mp iσ.2) = 1 := by
  classical
  have hdvd := toBase.specialFiberWeight_dvd_picSpecialFiberMultidegree hX hη hfin
    (Scheme.CartierDivisor.toLineBundleClassHom
      ((Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).symm (WeilDivisor.ofPoint ξ))) iσ
  have heq : toBase.picSpecialFiberMultidegree hX hη hfin
      (Scheme.CartierDivisor.toLineBundleClassHom
        ((Scheme.CartierDivisor.equivWeilDivisorOfIsRegular hX).symm (WeilDivisor.ofPoint ξ))) iσ =
      1 :=
    (congrFun (toBase.weilSpecialFiberMultidegree_def hX hη hfin (WeilDivisor.ofPoint ξ)) iσ).symm
      |>.trans <| (toBase.weilSpecialFiberMultidegree_ofPoint_eq_single_of_section
        hX hη hfin hπ hreg hσ himg hmem iσ).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  rw [heq] at hdvd; exact Nat.dvd_one.mp (by exact_mod_cast hdvd)

/-- Weight-normalized multidegree of an integral section cutting out `closure {ξ}`. -/
theorem weilWeightedSpecialFiberMultidegree_ofPoint_eq_single_of_section [DecidableEq
    (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset]
    {σ : Spec (.of R) ⟶ X} (hσ : σ ≫ toBase = 𝟙 (Spec (.of R))) {ξ : CodimensionOnePoint X}
    (himg : Set.range σ = closure {(ξ : X)})
    {iσ : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset}
    (hmem : σ (closedPoint R) ∈ closure {(iσ.1 : X)})
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    toBase.weilWeightedSpecialFiberMultidegree hX hη hfin (WeilDivisor.ofPoint ξ) i =
      if i = iσ then 1 else 0 := by
  rw [weilWeightedSpecialFiberMultidegree_apply,
    toBase.weilSpecialFiberMultidegree_ofPoint_eq_single_of_section
      hX hη hfin hπ hreg hσ himg hmem i]
  split_ifs with heq
  · subst heq; simp [toBase.specialFiberWeight_eq_one_of_section_closure
      hX hη hfin hπ hreg hσ himg hmem]
  · simp

/-- **Total numerical degree `1` of an integral section** in `Pic(T(X/R, π))`. -/
theorem degree_specialFiberNumericalType_of_section_closure [Flat toBase]
    (hconn : _root_.IsPreconnected (toBase ⁻¹' {closedPoint R})) {σ : Spec (.of R) ⟶ X}
    (hσ : σ ≫ toBase = 𝟙 (Spec (.of R))) {ξ : CodimensionOnePoint X}
    (himg : Set.range σ = closure {(ξ : X)})
    {iσ : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset}
    (hmem : σ (closedPoint R) ∈ closure {(iσ.1 : X)}) :
    (PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType toBase hX hη hπ hreg hconn
      hfin.cohomology_zero hfin.cohomology_one).degree
      (toBase.classGroupWeightedSpecialFiberMultidegree hX hη hfin hπ hreg hconn
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass (WeilDivisor.ofPoint ξ))) = 1 := by
  let T := PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType toBase hX hη hπ hreg
    hconn hfin.cohomology_zero hfin.cohomology_one
  let _ : DecidableEq (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset :=
    Classical.typeDecidableEq _
  have hsingle : (toBase.weilWeightedSpecialFiberMultidegree hX hη hfin (WeilDivisor.ofPoint ξ) :
      T.Component → ℤ) = Pi.single (M := fun _ : T.Component ↦ ℤ) iσ 1 := funext fun i ↦ by
    rw [toBase.weilWeightedSpecialFiberMultidegree_ofPoint_eq_single_of_section
      hX hη hfin hπ hreg hσ himg hmem i]
    by_cases hi : i = iσ
    · subst hi; exact (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).trans
        (Pi.single_eq_same (M := fun _ : T.Component ↦ ℤ) i 1).symm
    · exact (ite_eq_right_iff.mpr fun h ↦ absurd h hi).trans
        (Pi.single_eq_of_ne (M := fun _ : T.Component ↦ ℤ) hi 1).symm
  refine (congrArg T.degree (toBase.classGroupWeightedSpecialFiberMultidegree_divisorClass
    hX hη hfin hπ hreg hconn _)).trans ?_
  refine (congrArg (fun d : T.Component → ℤ ↦ T.degree (Submodule.Quotient.mk d)) hsingle).trans <|
    (T.degree_mk_single iσ).trans ?_
  have hm1 : (T.multiplicity iσ : ℕ) = 1 :=
    specialFiberMultiplicity_eq_one_of_section toBase hX hη hπ hreg hσ
      ((Set.Finite.mem_toFinset _).mp iσ.2) hmem
  have hw1 : (T.weight iσ : ℕ) = 1 :=
    toBase.specialFiberWeight_eq_one_of_section_closure hX hη hfin hπ hreg hσ himg hmem
  rw [Nat.cast_inj.mpr hm1, Nat.cast_inj.mpr hw1]; rfl

end SectionMultidegree

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti

section GenericFiberSpecialization

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X]

/-- For `toBase η_X ≠ closedPoint R`, `(genericFiber R K toBase).left` is integral, Noetherian. -/
theorem isIntegral_and_isNoetherian_genericFiber (hη : toBase (genericPoint X) ≠ closedPoint R) :
    IsIntegral (genericFiber R K toBase).left ∧ IsNoetherian (genericFiber R K toBase).left := by
  let j := genericFiberι R K toBase
  have : IsOpenImmersion j := isOpenImmersion_genericFiberι R K toBase
  obtain ⟨x₀, _⟩ : genericPoint X ∈ Set.range j := by
    rw [range_genericFiberι_vertical_divisor R K toBase, Set.mem_preimage, Set.mem_singleton_iff,
      genericPoint_eq_bot_of_affine]
    exact (IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top (toBase (genericPoint X))).resolve_right hη
  have : Nonempty (genericFiber R K toBase).left := ⟨x₀⟩
  let U : X.Opens := j.opensRange; have : IsNoetherian U.toScheme := inferInstance
  have := isLocallyNoetherian_of_isOpenImmersion j
  have : CompactSpace (genericFiber R K toBase).left := isCompact_univ_iff.mp <| by
    simpa [j.isoOpensRange.inv.surjective.range_eq] using
      (isCompact_univ (X := U.toScheme)).image j.isoOpensRange.inv.continuous
  exact ⟨isIntegral_of_isOpenImmersion j, ⟨⟩⟩

section RegularProper

variable [TauCeti.AlgebraicGeometry.IsRegular X] [IsProper toBase]
  (hX : ∀ x : X, Order.coheight x ≤ 2) (hη : toBase (genericPoint X) ≠ closedPoint R)
  (hfin : toBase.HasFiniteSpecialFiberCohomology)
include hX hfin

/-- The generic-fiber specialization multidegree `ρ_K : Div(X_K) →ₗ[ℤ] ℤ^{I_s}` over a DVR. -/
def genericFiberSpecializeMultidegree :
    SchemeWeilDivisor (pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap R K)))) →ₗ[ℤ]
      ((toBase.finite_setOf_base_eq_closedPoint
        (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset → ℤ) :=
  (toBase.weilSpecialFiberMultidegree hX hη hfin).comp (genericFiberDivisorClosure R K toBase)

/-- Definitional formula for `genericFiberSpecializeMultidegree`. -/
theorem genericFiberSpecializeMultidegree_def
    (D : SchemeWeilDivisor (genericFiber R K toBase).left) :
    genericFiberSpecializeMultidegree R K toBase hX hη hfin D =
      toBase.weilSpecialFiberMultidegree hX hη hfin (genericFiberDivisorClosure R K toBase D) := rfl

/-- Component evaluation formula for `genericFiberSpecializeMultidegree`. -/
@[simp, grind =]
theorem genericFiberSpecializeMultidegree_apply
    (D : SchemeWeilDivisor (pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    genericFiberSpecializeMultidegree R K toBase hX hη hfin D i =
      toBase.weilSpecialFiberMultidegree hX hη hfin
        (genericFiberDivisorClosure R K toBase D) i := rfl

/-- **Effectivity preservation**: `0 ≤ D` implies `0 ≤ genericFiberSpecializeMultidegree ... D`. -/
theorem genericFiberSpecializeMultidegree_nonneg
    {D : SchemeWeilDivisor (genericFiber R K toBase).left} (hD : 0 ≤ D) :
    0 ≤ genericFiberSpecializeMultidegree R K toBase hX hη hfin D := by
  let _ : IsOpenImmersion (genericFiberι R K toBase) := isOpenImmersion_genericFiberι R K toBase
  have hcl_eff : 0 ≤ genericFiberDivisorClosure R K toBase D := by
    rw [genericFiberDivisorClosure_def]
    exact (openImmersionDivisorPushforward_nonneg_iff _ D).mpr hD
  exact toBase.weilSpecialFiberMultidegree_nonneg_of_mem_horizontalDivisors hX hη hfin hcl_eff
    (range_genericFiberDivisorClosure R K toBase ▸ LinearMap.mem_range_self _ D)

/-- Every generic principal divisor `div_{X_K}(g)` specializes to `i ↦ -∑ j, a_{i, j} * v j`. -/
theorem exists_vertical_vec_genericFiberSpecializeMultidegree_principalDivisor
    [IsIntegral (genericFiber R K toBase).left] [IsNoetherian (genericFiber R K toBase).left]
    (g : Additive (genericFiber R K toBase).left.functionFieldˣ) :
    ∃ v : (toBase.finite_setOf_base_eq_closedPoint
        (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset → ℤ,
      genericFiberSpecializeMultidegree R K toBase hX hη hfin
          ((WeilDivisor.OrderSystem.ofScheme (genericFiber R K toBase).left).principalDivisor g) =
        fun i ↦ -∑ j, toBase.specialFiberIntersectionMatrix hX hη i j * v j := by
  let j := genericFiberι R K toBase
  have : IsOpenImmersion j := isOpenImmersion_genericFiberι R K toBase
  have : IsDominant j := isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion j)
  have hbij : Function.Bijective j.functionFieldMap.hom := ⟨j.functionFieldMap.hom.injective,
    fun z ↦ by
      have : IsIso (j.stalkMap (genericPoint (genericFiber R K toBase).left)) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
      obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
        (j.stalkMap (genericPoint (genericFiber R K toBase).left))).surjective z
      refine ⟨algebraMap _ X.functionField y, ?_⟩
      rw [j.functionFieldMap_algebraMap_stalk]
      change ((genericFiber R K toBase).left.presheaf.stalkSpecializes _).hom _ = _; simp⟩
  let eRing := RingEquiv.ofBijective j.functionFieldMap.hom hbij
  let gX := Additive.ofMul ((Units.mapEquiv eRing.toMulEquiv).symm (Additive.toMul g))
  let P : SchemeWeilDivisor X := (WeilDivisor.OrderSystem.ofScheme X).principalDivisor gX
  have hres : genericFiberDivisorRestrict R K toBase P =
      (WeilDivisor.OrderSystem.ofScheme (genericFiber R K toBase).left).principalDivisor g :=
    WeilDivisor.ext fun u ↦ by
      rw [coeff_genericFiberDivisorRestrict, WeilDivisor.OrderSystem.coeff_principalDivisor,
        WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
        WeilDivisor.OrderSystem.ofScheme_ord, SchemeWeilDivisor.orderAt_apply,
        SchemeWeilDivisor.orderAt_apply, ← congrArg Units.val
          ((Units.mapEquiv eRing.toMulEquiv).apply_symm_apply (Additive.toMul g)),
        coe_genericFiberCodimensionOneEquivHorizontal_apply]
      exact (Scheme.ord_functionFieldMap j _ u).symm
  have hcl := hres ▸ (genericFiberDivisorClosure_restrict R K toBase P).trans
    (eq_sub_of_add_eq (horizontalPart_add_verticalPart toBase P))
  refine ⟨fun c ↦ WeilDivisor.coeff (verticalPart toBase P) c.1, funext fun i ↦ ?_⟩
  rw [genericFiberSpecializeMultidegree_apply, hcl, map_sub, Pi.sub_apply,
    toBase.weilSpecialFiberMultidegree_principalDivisor hX hη hfin gX, Pi.zero_apply, zero_sub]
  congr 1
  conv_lhs => rw [toBase.eq_sum_specialFiberFinset_of_mem_verticalDivisors hη
    (verticalPart_mem_verticalDivisors toBase P)]
  simp only [map_sum, Finset.sum_apply, map_zsmul, Pi.smul_apply, smul_eq_mul,
    toBase.weilSpecialFiberMultidegree_ofPoint_vertical, mul_comm]

end RegularProper

end GenericFiberSpecialization

end TauCeti

namespace TauCeti.AlgebraicGeometry

section Witnesses

private lemma isIso_subschemeToSpecialFiber_comp {R : Type u} [CommRing R] [IsLocalRing R]
    {X Y : Scheme.{u}} [IsReduced Y] {toBase : X ⟶ Spec (.of R)} {η₀ : CodimensionOnePoint X}
    (hη₀ : toBase η₀ = closedPoint R)
    (hcovers : ∀ y : X, toBase y = closedPoint R → y ∈ closure {(η₀ : X)})
    (e_sf : (specialFiber R toBase).left ≅ Y) :
    IsIso (subschemeToSpecialFiber
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hη₀) ≫ e_sf.hom) := by
  let hle := toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hη₀
  have := isClosedImmersion_subschemeToSpecialFiber hle
  let g := subschemeToSpecialFiber hle ≫ e_sf.hom
  have : IsClosedImmersion g := inferInstance
  have : Surjective g := ⟨fun z ↦ by
    let y : X := specialFiberι R toBase (e_sf.inv z)
    obtain ⟨w, hw⟩ :
        y ∈ Set.range (vanishingIdeal ⟨closure {(η₀ : X)}, isClosed_closure⟩).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]
      exact hcovers y (Set.mem_singleton_iff.mp ((range_specialFiberι R toBase).le ⟨_, rfl⟩))
    have := isClosedImmersion_specialFiberι R toBase
    refine ⟨w, e_sf.inv.isOpenEmbedding.injective <|
      (specialFiberι R toBase).isClosedEmbedding.injective ?_⟩
    change ((subschemeToSpecialFiber hle ≫ e_sf.hom) ≫ e_sf.inv ≫
      specialFiberι R toBase) w = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, subschemeToSpecialFiber_specialFiberι, hw]⟩
  exact isIso_of_isClosedImmersion_of_surjective g

private lemma isPullback_id_base {k : Type u} [Field k] {C Y : Scheme.{u}}
    {pC : C ⟶ Spec (.of k)} {pY : Y ⟶ Spec (.of k)} {g : C ⟶ Y} [IsIso g]
    (hg_over : g ≫ pY = pC) :
    IsPullback g pC pY (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
  have hId : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by simp
  exact hId ▸ IsPullback.of_horiz_isIso ⟨by rw [hg_over, Category.comp_id]⟩

variable (F : Type u) [Field F]

/-- Positive witness for `HasFiniteSpecialFiberCohomology` on `ℙ¹_{F⟦X⟧}` (`[Nontrivial]`). -/
theorem hasFiniteSpecialFiberCohomology_projectiveLine_powerSeries :
    Nontrivial (projectiveLine (PowerSeries F)) ∧
      (projectiveLine (PowerSeries F) ↘
        Spec (.of (PowerSeries F))).HasFiniteSpecialFiberCohomology := by
  refine ⟨⟨⟨projectiveLine.polynomialChartι (PowerSeries F) 0
      (genericPoint (Spec (.of (Polynomial (PowerSeries F))))),
    projectiveLine.infinitySection (PowerSeries F) (closedPoint (PowerSeries F)),
    fun h ↦ projectiveLine.infinitySection_notMem_range_polynomialChartι (PowerSeries F)
      (closedPoint (PowerSeries F)) (h ▸ ⟨_, rfl⟩)⟩⟩, fun η hc n ↦ ?_⟩
  let toBase := projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))
  let k := ResidueField (PowerSeries F)
  let hle := toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc
  let _ := subschemeOverResidueField hle
  let f := subschemeToSpecialFiber hle ≫ ((isPullback_specialFiber (PowerSeries F)
    toBase).isoIsPullback _ _ (projectiveLine.isPullback_baseChangeProjection (PowerSeries F)
      k)).hom
  have := isClosedImmersion_subschemeToSpecialFiber hle
  have : IsFinite f := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : f.IsOver (Spec (.of k)) := ⟨(Category.assoc _ _ _).trans <| congrArg
    (subschemeToSpecialFiber hle ≫ ·) ((isPullback_specialFiber (PowerSeries F)
      toBase).isoIsPullback_hom_snd _ _
      (projectiveLine.isPullback_baseChangeProjection (PowerSeries F) k))⟩
  let L := InvertibleSheaf.trivial
    (vanishingIdeal ⟨closure {(η : projectiveLine (PowerSeries F))}, isClosed_closure⟩).subscheme
  have := L.property; let Fmod : _root_.SheafOfModules _ := L.obj
  have : L.obj.IsFiniteType := inferInstanceAs Fmod.IsFiniteType
  exact Scheme.Modules.finite_cohomology_of_isFinite_to_projectiveLine k f L.obj n

private lemma weight_and_genus_projectiveLine_powerSeries
    (η₀ : CodimensionOnePoint (projectiveLine (PowerSeries F)))
    (hη₀ : (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))) η₀ =
      closedPoint (PowerSeries F))
    (huniq : {η : CodimensionOnePoint (projectiveLine (PowerSeries F)) |
      (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))) η =
        closedPoint (PowerSeries F)} = {η₀}) :
    (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))).specialFiberWeight hη₀ = 1 ∧
      (projectiveLine (PowerSeries F)).closureComponentGenus η₀ = 0 := by
  let toBase := projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))
  let k := ResidueField (PowerSeries F)
  let e_sf := (isPullback_specialFiber (PowerSeries F) toBase).isoIsPullback _ _
    (projectiveLine.isPullback_baseChangeProjection (PowerSeries F) k)
  let hle := toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hη₀
  let _ := subschemeOverResidueField hle
  let g := subschemeToSpecialFiber hle ≫ e_sf.hom
  have : Flat toBase := by have := SmoothOfRelativeDimension.smooth 1 toBase; infer_instance
  have : IsNoetherian (projectiveLine (PowerSeries F)) := isNoetherian_of_finiteType toBase
  have : IsIso g := isIso_subschemeToSpecialFiber_comp hη₀ (fun y hy ↦ by
    have hyu : y ∈ ⋃ η ∈ {η : CodimensionOnePoint (projectiveLine (PowerSeries F)) |
        toBase η = closedPoint (PowerSeries F)},
          closure {(η : projectiveLine (PowerSeries F))} := by
      rwa [toBase.biUnion_closure_eq_preimage_closedPoint
        (toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field _))]
    rwa [huniq, Set.biUnion_singleton] at hyu) e_sf
  have Hpb := isPullback_id_base (pC := _ ↘ Spec (.of k)) (pY := projectiveLine k ↘ Spec (.of k))
    (g := g) ((Category.assoc _ _ _).trans <| congrArg (subschemeToSpecialFiber hle ≫ ·)
      ((isPullback_specialFiber (PowerSeries F) toBase).isoIsPullback_hom_snd _ _
        (projectiveLine.isPullback_baseChangeProjection (PowerSeries F) k)))
  have : IsNoetherian (projectiveLine k) := isNoetherian_of_finiteType (_ ↘ Spec (.of k))
  have hw : toBase.specialFiberWeight hη₀ = 1 := by
    rw [Scheme.Hom.specialFiberWeight_def, finrank_cohomology_zero_trivial_eq_of_isPullback Hpb,
      (projectiveLine.cohomologyZeroTrivialLinearEquiv k).finrank_eq]; exact Module.finrank_self k
  refine ⟨hw, ?_⟩
  have hmul := toBase.specialFiberWeight_mul_closureComponentGenus hη₀; dsimp only [] at hmul
  rw [hw, one_mul, finrank_cohomology_one_trivial_eq_of_isPullback Hpb
    (projectiveLine.isAffineOpen_basicOpen_coord k 0)
    (projectiveLine.isAffineOpen_basicOpen_coord k 1)
    (projectiveLine.basicOpen_coord_sup_eq_top k)] at hmul
  exact hmul.trans Module.finrank_zero_of_subsingleton

private lemma exists_infinitySection_closure_projectiveLine_powerSeries :
    ∃ ξ : CodimensionOnePoint (projectiveLine (PowerSeries F)),
      IsHorizontalPrime (projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))) ξ ∧
        Set.range (projectiveLine.infinitySection (PowerSeries F)) =
          closure {(ξ : projectiveLine (PowerSeries F))} := by
  let toBase := projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))
  let σ := projectiveLine.infinitySection (PowerSeries F)
  have : IsNoetherian (projectiveLine (PowerSeries F)) := isNoetherian_of_finiteType toBase
  let x := σ (genericPoint (Spec (.of (PowerSeries F))))
  have hgen_ne : genericPoint (Spec (.of (PowerSeries F))) ≠ closedPoint (PowerSeries F) :=
    genericPoint_eq_bot_of_affine (.of (PowerSeries F)) ▸ fun hbot ↦
      IsDiscreteValuationRing.not_a_field _ (congrArg PrimeSpectrum.asIdeal hbot).symm
  have hxy : x ⤳ σ (closedPoint (PowerSeries F)) :=
    (IsLocalRing.specializes_closedPoint _).map σ.continuous
  have hy_lt_x : σ (closedPoint (PowerSeries F)) < x :=
    lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy)
      (mt Scheme.le_iff_specializes.mp fun hyx ↦
        hgen_ne (σ.isClosedEmbedding.injective (hxy.antisymm hyx).eq))
  have hgen_chart : genericPoint (projectiveLine (PowerSeries F)) ∈
      Set.range (projectiveLine.polynomialChartι (PowerSeries F) 0) :=
    ⟨genericPoint _, genericPoint_eq_of_isOpenImmersion _⟩
  have hx_lt_gen : x < genericPoint (projectiveLine (PowerSeries F)) :=
    lt_of_le_not_ge (Scheme.le_iff_specializes.mpr (genericPoint_specializes x))
      (mt Scheme.le_iff_specializes.mp fun hxg ↦
        projectiveLine.infinitySection_notMem_range_polynomialChartι (PowerSeries F) _ <| by
          rw [← Scheme.Hom.coe_opensRange] at hgen_chart ⊢
          exact hxg.mem_open (Scheme.Hom.opensRange _).isOpen hgen_chart)
  have hx_cod : Order.coheight x = 1 := by
    have h0 := Order.coheight_add_one_le hx_lt_gen
    rw [Order.coheight_eq_zero.mpr fun z _ ↦
      Scheme.le_iff_specializes.mpr (genericPoint_specializes z)] at h0
    have h2 := (Order.coheight_add_one_le hy_lt_x).trans
      (coheight_le_two_projectiveLine_powerSeries F _)
    exact le_antisymm ((WithTop.add_le_add_iff_right ENat.one_ne_top).mp h2) (by simpa using h0)
  refine ⟨⟨x, hx_cod⟩, ?_, le_antisymm
    (fun _ ⟨z, hz⟩ ↦ hz ▸ specializes_iff_mem_closure.mp ((genericPoint_specializes z).map
      σ.continuous))
    (closure_minimal (Set.singleton_subset_iff.mpr ⟨_, rfl⟩) σ.isClosedEmbedding.isClosed_range)⟩
  rw [isHorizontalPrime_iff]
  change (σ ≫ toBase) (genericPoint (Spec (.of (PowerSeries F)))) = _
  rw [projectiveLine.infinitySection_over]; rfl

/-- `specialFiberNumericalType` of `ℙ¹_{F⟦X⟧}` is equivalent to `NumericalType.genusZeroType`. -/
theorem nonempty_equiv_genusZeroType_projectiveLine_powerSeries :
    let toBase := projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))
    ∃ (hFlat : Flat toBase) (hNoeth : IsNoetherian (projectiveLine (PowerSeries F)))
      (hReg : TauCeti.AlgebraicGeometry.IsRegular (projectiveLine (PowerSeries F)))
      (hη : toBase (genericPoint (projectiveLine (PowerSeries F))) ≠ closedPoint (PowerSeries F))
      (hconn : _root_.IsPreconnected (toBase ⁻¹' {closedPoint (PowerSeries F)})),
      Nonempty ((@PaperLib.AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType _ _ _ _ _
        toBase _ hFlat _ hNoeth hReg
        (coheight_le_two_projectiveLine_powerSeries F) hη
        (PowerSeries.X : PowerSeries F) PowerSeries.maximalIdeal_eq_span_X
        (IsSMulRegular.of_ne_zero PowerSeries.X_ne_zero) hconn
        (hasFiniteSpecialFiberCohomology_projectiveLine_powerSeries F).2.cohomology_zero
        (hasFiniteSpecialFiberCohomology_projectiveLine_powerSeries F).2.cohomology_one).Equiv
        NumericalType.genusZeroType) := by
  let toBase := projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))
  have hFlat : Flat toBase := by have := SmoothOfRelativeDimension.smooth 1 toBase; infer_instance
  obtain ⟨hNoeth, hReg, η₀, hη₀, huniq, -, hm1, -⟩ :=
    projectiveLine_powerSeries_infinitySection_specialFiber F
  let _ := hNoeth; let _ := hReg
  have hη := toBase.base_genericPoint_ne_closedPoint
    (IsDiscreteValuationRing.not_a_field (PowerSeries F))
  have hconn : _root_.IsPreconnected (toBase ⁻¹' {closedPoint (PowerSeries F)}) := by
    rw [← toBase.biUnion_closure_eq_preimage_closedPoint hη, huniq, Set.biUnion_singleton]
    exact isPreconnected_singleton.closure
  obtain ⟨hw1, hg0⟩ := weight_and_genus_projectiveLine_powerSeries F η₀ hη₀ huniq
  refine ⟨hFlat, hNoeth, hReg, hη, hconn, ?_⟩
  rw [NumericalType.nonempty_equiv_genusZeroType_iff,
    NumericalType.isMinimal_and_arithmeticGenus_eq_zero_iff]
  refine ⟨Fintype.card_eq_one_iff.mpr ⟨⟨η₀, (Set.Finite.mem_toFinset _).mpr hη₀⟩, fun c ↦
      Subtype.ext (Set.mem_singleton_iff.mp (huniq ▸ (Set.Finite.mem_toFinset _).mp c.2))⟩,
    fun c ↦ ?_⟩
  obtain ⟨cval, hcprop⟩ := c
  rcases Set.mem_singleton_iff.mp (huniq ▸ (Set.Finite.mem_toFinset _).mp hcprop) with rfl
  exact ⟨PNat.eq hm1, PNat.eq hw1,
    (toBase.specialFiberGenus_eq_closureComponentGenus
      ((Set.Finite.mem_toFinset _).mp hcprop)).trans hg0⟩

/-- On `ℙ¹_{F⟦X⟧}`, `infinitySection` has multidegree `1`, whereas `[C_{i₀}] ≠ 0` has `0`. -/
theorem exists_section_and_vertical_multidegree_projectiveLine_powerSeries :
    let toBase := projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))
    ∃ (hNoeth : IsNoetherian (projectiveLine (PowerSeries F)))
      (hReg : TauCeti.AlgebraicGeometry.IsRegular (projectiveLine (PowerSeries F)))
      (hη : toBase (genericPoint (projectiveLine (PowerSeries F))) ≠ closedPoint (PowerSeries F))
      (i₀ : (@Scheme.Hom.finite_setOf_base_eq_closedPoint _ _ _ _ _ toBase _ hNoeth
        (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset)
      (ξ : CodimensionOnePoint (projectiveLine (PowerSeries F))),
      IsHorizontalPrime toBase ξ ∧ WeilDivisor.ofPoint i₀.1 ≠ 0 ∧
      (let mdeg := @Scheme.Hom.weilSpecialFiberMultidegree _ _ _ _ _ toBase _ hNoeth _
          (coheight_le_two_projectiveLine_powerSeries F) hη
          (hasFiniteSpecialFiberCohomology_projectiveLine_powerSeries F).2 hReg;
        mdeg (WeilDivisor.ofPoint ξ) i₀ = 1 ∧ mdeg (WeilDivisor.ofPoint i₀.1) i₀ = 0) := by
  classical
  let toBase := projectiveLine (PowerSeries F) ↘ Spec (.of (PowerSeries F))
  have : Flat toBase := by have := SmoothOfRelativeDimension.smooth 1 toBase; infer_instance
  obtain ⟨hNoeth, hReg, η₀, hη₀, -, hmem, -, hself0⟩ :=
    projectiveLine_powerSeries_infinitySection_specialFiber F
  let _ := hNoeth; let _ := hReg
  have hη := toBase.base_genericPoint_ne_closedPoint
    (IsDiscreteValuationRing.not_a_field (PowerSeries F))
  let i₀ : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset :=
    ⟨η₀, (Set.Finite.mem_toFinset _).mpr hη₀⟩
  obtain ⟨ξ, hhor, himg⟩ := exists_infinitySection_closure_projectiveLine_powerSeries F
  refine ⟨hNoeth, hReg, hη, i₀, ξ, hhor, fun h0 ↦ one_ne_zero
    ((WeilDivisor.coeff_ofPoint_self i₀.1).symm.trans (by rw [h0, WeilDivisor.coeff_zero])),
    ?_, ?_⟩
  · exact (toBase.weilSpecialFiberMultidegree_ofPoint_eq_single_of_section _ hη
      (hasFiniteSpecialFiberCohomology_projectiveLine_powerSeries F).2
      PowerSeries.maximalIdeal_eq_span_X (IsSMulRegular.of_ne_zero PowerSeries.X_ne_zero)
      (projectiveLine.infinitySection_over _) himg (iσ := i₀) hmem i₀).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  · exact (congrFun (toBase.weilSpecialFiberMultidegree_ofPoint_vertical
      (coheight_le_two_projectiveLine_powerSeries F) hη
      (hasFiniteSpecialFiberCohomology_projectiveLine_powerSeries F).2 i₀) i₀).trans
      ((toBase.specialFiberIntersectionMatrix_apply
        (coheight_le_two_projectiveLine_powerSeries F) hη i₀ i₀).trans hself0)

private lemma not_hasFiniteSpecialFiberCohomology_affineLine_dvr
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    Nontrivial (Spec (.of (Polynomial R))) ∧
      ¬ (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))).HasFiniteSpecialFiberCohomology
      := by
  let k := ResidueField R; let X : Scheme.{u} := Spec (.of (Polynomial R))
  let toBase : X ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))
  refine ⟨⟨⟨(⟨⊥, inferInstance⟩ : PrimeSpectrum (Polynomial R)),
    ⟨Ideal.span {(Polynomial.X : Polynomial R)},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩, fun h ↦ by
      have heq : (⊥ : Ideal (Polynomial R)) = Ideal.span {Polynomial.X} :=
        congrArg PrimeSpectrum.asIdeal h
      exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (heq.symm ▸ Ideal.mem_span_singleton_self _))⟩⟩,
    fun hfin ↦ ?_⟩
  have : Flat toBase := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hR : maximalIdeal R ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  have hη : toBase (genericPoint X) ≠ closedPoint R := toBase.base_genericPoint_ne_closedPoint hR
  let eOver := pullbackSpecIsoOfAlgEquiv R (Polynomial R) k (Polynomial k)
    (polyEquivTensor' R k).symm
  let e_sf : (specialFiber R toBase).left ≅ Spec (.of (Polynomial k)) :=
    (CategoryTheory.Over.forget _).mapIso eOver
  have : Nonempty (specialFiber R toBase).left := ⟨e_sf.inv (genericPoint _)⟩
  have : IrreducibleSpace (specialFiber R toBase).left :=
    e_sf.hom.isOpenEmbedding.irreducibleSpace
  let x₀ : X := specialFiberι R toBase (genericPoint (specialFiber R toBase).left)
  have hx₀ : toBase x₀ = closedPoint R :=
    Set.mem_singleton_iff.mp ((range_specialFiberι R toBase).le ⟨_, rfl⟩)
  have hspec : ∀ y : X, toBase y = closedPoint R → x₀ ⤳ y := fun y hy ↦ by
    obtain ⟨z, rfl⟩ : y ∈ Set.range (specialFiberι R toBase) := by rwa [range_specialFiberι]
    exact (genericPoint_specializes z).map (specialFiberι R toBase).continuous
  let η₀ : CodimensionOnePoint X := ⟨x₀, ((toBase.maximal_base_eq_closedPoint_iff hR hη).mp
    ⟨hx₀, fun y hy _ ↦ Scheme.le_iff_specializes.mpr (hspec y hy)⟩).2⟩
  let hle := toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hx₀
  let _ := subschemeOverResidueField hle
  let C := (vanishingIdeal ⟨closure {(η₀ : X)}, isClosed_closure⟩).subscheme
  let g : C ⟶ Spec (.of (Polynomial k)) := subschemeToSpecialFiber hle ≫ e_sf.hom
  have : IsIso g := isIso_subschemeToSpecialFiber_comp hx₀
    (fun y hy ↦ specializes_iff_mem_closure.mp (hspec y hy)) e_sf
  have hg_over : g ≫ (Spec (.of (Polynomial k)) ↘ Spec (.of k)) = (C ↘ Spec (.of k)) := by
    change (subschemeToSpecialFiber hle ≫ eOver.hom.left) ≫ Spec.algebraMap k (Polynomial k) =
      subschemeToSpecialFiber hle ≫ (specialFiber R toBase).hom
    rw [Category.assoc]; congr 1; exact Over.w eOver.hom
  have Hpb := isPullback_id_base hg_over
  obtain ⟨elin⟩ := nonempty_linearEquiv_tensor_cohomology_zero_trivial Hpb
  have := hfin.cohomology_zero η₀ hx₀
  have : FiniteDimensional k (Polynomial k) := Module.Finite.equiv <| elin.symm.trans
    ((TensorProduct.lid k _).trans (cohomologyZeroTrivialSpecLinearEquiv k (.of (Polynomial k))))
  let : Fintype ℕ := FiniteDimensional.fintypeBasisIndex (Polynomial.basisMonomials k)
  exact Infinite.not_finite (Finite.of_fintype ℕ)

/-- Negative witness for `HasFiniteSpecialFiberCohomology` on `𝔸¹_{F⟦X⟧}` (`[Nontrivial]`). -/
theorem not_hasFiniteSpecialFiberCohomology_affineLine_powerSeries :
    Nontrivial (Spec (.of (Polynomial (PowerSeries F)))) ∧
      ¬ (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries F)
          (Polynomial (PowerSeries F))))).HasFiniteSpecialFiberCohomology :=
  not_hasFiniteSpecialFiberCohomology_affineLine_dvr (PowerSeries F)

end Witnesses

end TauCeti.AlgebraicGeometry

end
