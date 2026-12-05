module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ModelMeasure
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValEvaluation
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Induced

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FiberMultiplicity
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelSeparation
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence
import PaperLib.AlgebraicGeometry.Picard.Ample
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Valuation-Theoretic Evaluation of `valSnapperSheaf` for Cokernel Sheaves

Establishes:
1. Integral-closure identification at top special-fiber stalks over a separating dominating model
   (`integralClosure_stalk_eq_valuationSubring`).
2. Valuation-theoretic evaluation of `valSnapperSheaf K 𝒴 d (cokernel Φ) htΦ ℒs` for a
   monomorphism `Φ : 𝒜₁.obj ⟶ 𝒜₂.obj` between invertible sheaves with base-torsion
   cokernel, via Case B (`specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt`) and
   Case A (rational integral-closure bounds and `n → ∞`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre AlgebraicGeometry.ValLength
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentEval AlgebraicGeometry.ValComponentExact
open AlgebraicGeometry.CokernelSnapper AlgebraicGeometry.ValEvaluation
open scoped BigOperators Cardinal TensorProduct ZeroObject

namespace AlgebraicGeometry.CokernelEval

section IntegralClosure

private lemma primeSpectrum_asIdeal_eq_bot_of_ne_closedPoint {K : Type u} [NormedField K]
    [IsUltrametricDist K] (z : PrimeSpectrum (NormedField.valuationSubring K))
    (hz : z ≠ IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    z.asIdeal = ⊥ := by
  let R := NormedField.valuationSubring K
  have hlt : z.asIdeal ≠ IsLocalRing.maximalIdeal R := fun heq ↦
    hz (PrimeSpectrum.ext heq)
  have hle : z.asIdeal ≤ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal z.isPrime.ne_top
  obtain ⟨r, hr_max, hr_not⟩ :
      ∃ r : R, r ∈ IsLocalRing.maximalIdeal R ∧ r ∉ z.asIdeal := by
    by_contra hno
    push Not at hno
    exact hlt (le_antisymm hle fun a ha ↦ hno a ha)
  have hr_norm : ‖(r : K)‖ < 1 :=
    (NormedField.mem_nonunits_valuationSubring_iff (K := K)).mp
      ((IsLocalRing.mem_maximalIdeal r).mp hr_max)
  refine eq_bot_iff.mpr fun a ha ↦ ?_
  by_contra ha0
  have haK : (a : K) ≠ 0 := fun h0 ↦ ha0 (Subtype.ext h0)
  have ha_pos : 0 < ‖(a : K)‖ := norm_pos_iff.mpr haK
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha_pos hr_norm
  let q : R := ⟨(r : K) ^ n / (a : K), by
    change ‖(r : K) ^ n / (a : K)‖ ≤ 1
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ hn.le ha_pos.le⟩
  have hmul : r ^ n = a * q := by
    apply Subtype.ext
    change (r : K) ^ n = (a : K) * ((r : K) ^ n / (a : K))
    field_simp [haK]
  have hpow : r ^ n ∈ z.asIdeal := hmul ▸ z.asIdeal.mul_mem_right q ha
  exact hr_not (z.isPrime.mem_of_pow_mem n hpow)

private lemma algebraMap_stalkSpecializes {R : Type u} [CommRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))] {y ξ : 𝒳} (hsp : y ⤳ ξ) (c : R) :
    𝒳.presheaf.stalkSpecializes hsp (algebraMap R (𝒳.presheaf.stalk ξ) c) =
      algebraMap R (𝒳.presheaf.stalk y) c := by
  have hspec :
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk ξ)) ≫
          𝒳.presheaf.stalkSpecializes hsp) =
        Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk y))) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_comp_over R 𝒳 ξ, ← Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.fromSpecStalk_comp_over]
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) c

private lemma algebraMap_stalkMap_model {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (x : X) (c : NormedField.valuationSubring K) :
    j.stalkMap x (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk (j x)) c) =
      algebraMap K (X.presheaf.stalk x) (c : K) := by
  let R := NormedField.valuationSubring K
  have hspec :
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk (j x))) ≫ j.stalkMap x) =
        Spec.map (CommRingCat.ofHom ((algebraMap K (X.presheaf.stalk x)).comp R.subtype)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_comp_over R 𝒳 (j x),
      Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, h𝒳.isPullback.w, ← Category.assoc,
      Scheme.fromSpecStalk_comp_over K X x, NormedField.specValuationSubringMap_def,
      ← Spec.map_comp]
    rfl
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) c

private lemma residueFieldCongr_residue_algebraMap {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {y z : 𝒳} (h : y = z) (c : R) :
    (𝒳.residueFieldCongr h).hom ((𝒳.residue y).hom (algebraMap R (𝒳.presheaf.stalk y) c)) =
      (𝒳.residue z).hom (algebraMap R (𝒳.presheaf.stalk z) c) := by
  subst h
  simp

private lemma residueFieldCongr_algebraMap {k : Type u} [Field k] {V : Scheme.{u}}
    [V.Over (Spec (.of k))] {x y : V} (h : x = y) (c : k) :
    (V.residueFieldCongr h).hom (algebraMap k (V.residueField x) c) =
      algebraMap k (V.residueField y) c := by
  subst h
  simp

private lemma stalk_prime_eq_bot_or_maximalIdeal_of_trdeg_eq {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htr : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) = (X.varietyDim K : Cardinal))
    (p : PrimeSpectrum (𝒳.presheaf.stalk ξ))
    (hp : p.asIdeal < IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ξ)) :
    p.asIdeal = ⊥ := by
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let B := 𝒳.presheaf.stalk ξ
  obtain ⟨_, ⟨U, hU, rfl⟩, hξU, -⟩ :=
    𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ξ) isOpen_univ
  have _ : Nonempty U := ⟨⟨ξ, hξU⟩⟩
  let η : U := ⟨ξ, hξU⟩
  let p_ξ : Ideal Γ(𝒳, U) := (hU.primeIdealOf η).asIdeal
  let g_ξ : Γ(𝒳, U) →+* B := (𝒳.presheaf.germ U ξ hξU).hom
  let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf η
  have hloc_ξ : IsLocalization.AtPrime B p_ξ := hU.isLocalization_stalk η
  let q : Ideal Γ(𝒳, U) := p.asIdeal.comap g_ξ
  have hq_prime : q.IsPrime := p.isPrime.comap g_ξ
  have hq_le : q ≤ p_ξ := fun a ha ↦ by
    by_contra ha_not
    have hu : IsUnit (g_ξ a) :=
      IsLocalization.map_units B (⟨a, ha_not⟩ : p_ξ.primeCompl)
    have hm : g_ξ a ∈ IsLocalRing.maximalIdeal B := hp.le ha
    exact (IsLocalRing.mem_maximalIdeal _).mp hm hu
  have hq_lt : q < p_ξ := lt_of_le_of_ne hq_le fun hq_eq ↦ by
    have hle_m : IsLocalRing.maximalIdeal B ≤ p.asIdeal := fun b hb ↦ by
      obtain ⟨⟨a, s⟩, hrs⟩ := IsLocalization.surj p_ξ.primeCompl b
      change b * g_ξ s.1 = g_ξ a at hrs
      have hs_u : IsUnit (g_ξ s.1) := IsLocalization.map_units B s
      have hga_m : g_ξ a ∈ IsLocalRing.maximalIdeal B := by
        rw [← hrs]
        exact (IsLocalRing.maximalIdeal B).mul_mem_right (g_ξ s.1) hb
      have ha_pξ : a ∈ p_ξ := by
        by_contra ha_not
        exact (IsLocalRing.mem_maximalIdeal _).mp hga_m
          (IsLocalization.map_units B (⟨a, ha_not⟩ : p_ξ.primeCompl))
      have ha_q : a ∈ q := hq_eq.symm ▸ ha_pξ
      have hm : g_ξ a ∈ p.asIdeal := ha_q
      rw [← hrs] at hm
      have hmul := p.asIdeal.mul_mem_right ((hs_u.unit⁻¹ : Bˣ) : B) hm
      simpa [mul_assoc] using hmul
    exact hp.not_ge hle_m
  let q_pt : PrimeSpectrum Γ(𝒳, U) := ⟨q, hq_prime⟩
  let ηy : U := hU.isoSpec.inv q_pt
  let y : 𝒳 := ηy.1
  have hyU : y ∈ U := ηy.2
  have hq_pt_eq : hU.primeIdealOf ηy = q_pt := by
    change (hU.isoSpec.inv ≫ hU.isoSpec.hom) q_pt = q_pt
    rw [Iso.inv_hom_id]
    rfl
  have hsp_y : y ⤳ ξ := by
    have hsp_pt : q_pt ⤳ hU.primeIdealOf η :=
      (PrimeSpectrum.le_iff_specializes _ _).mp hq_le
    have hsp_U : ηy ⤳ η := by
      have h1 : hU.isoSpec.inv q_pt ⤳ hU.isoSpec.inv (hU.primeIdealOf η) :=
        hsp_pt.map hU.isoSpec.inv.continuous
      have h2 : hU.isoSpec.inv (hU.primeIdealOf η) = η := by
        change (hU.isoSpec.hom ≫ hU.isoSpec.inv) η = η
        rw [Iso.hom_inv_id]
        rfl
      rwa [h2] at h1
    exact hsp_U.map continuous_subtype_val
  have hy_ne : y ≠ ξ := fun h ↦ by
    have heq_η : ηy = η := Subtype.ext h
    have hpeq : q_pt = hU.primeIdealOf η := hq_pt_eq ▸ congrArg hU.primeIdealOf heq_η
    exact hq_lt.ne (congrArg PrimeSpectrum.asIdeal hpeq)
  have hy_not_sf : (𝒳 ↘ Spec (.of R)) y ≠ IsLocalRing.closedPoint R := fun hy_sf ↦ by
    have hmax := GraphCompactification.maximal_specialFiber_of_trdeg_ge K 𝒳 (X.varietyDim K)
      (fun w hw ↦ trdeg_residueField_le_varietyDim_of_model K h𝒳 hw) hξ htr.ge
    have hle_ξy : ξ ≤ y := Scheme.le_iff_specializes.mpr hsp_y
    have hle_yξ : y ≤ ξ := hmax.2 hy_sf hle_ξy
    exact hy_ne ((hsp_y.antisymm (Scheme.le_iff_specializes.mp hle_yξ)).eq)
  have hy_range : y ∈ j.opensRange := by
    have hz_bot : ((𝒳 ↘ Spec (.of R)) y).asIdeal = ⊥ :=
      primeSpectrum_asIdeal_eq_bot_of_ne_closedPoint _ hy_not_sf
    have hz_in_range : (𝒳 ↘ Spec (.of R)) y ∈
        Set.range (NormedField.specValuationSubringMap K) := by
      refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
      change Ideal.comap R.subtype ⊥ = ((𝒳 ↘ Spec (.of R)) y).asIdeal
      rw [hz_bot]
      ext r
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    let isoPB : X ≅ pullback (𝒳 ↘ Spec (.of R)) (NormedField.specValuationSubringMap K) :=
      h𝒳.isPullback.isoPullback
    have hj_eq : j = isoPB.hom ≫
        pullback.fst (𝒳 ↘ Spec (.of R)) (NormedField.specValuationSubringMap K) :=
      (IsPullback.isoPullback_hom_fst h𝒳.isPullback).symm
    have hy_pb : y ∈ Set.range
        (pullback.fst (𝒳 ↘ Spec (.of R)) (NormedField.specValuationSubringMap K)) := by
      rw [Scheme.Pullback.range_fst]
      exact hz_in_range
    obtain ⟨w, hw⟩ := hy_pb
    rw [← hw]
    change pullback.fst (𝒳 ↘ Spec (.of R)) (NormedField.specValuationSubringMap K) w ∈
      (j.opensRange : Set 𝒳)
    rw [Scheme.Hom.coe_opensRange]
    have hhom : isoPB.inv ≫ j =
        pullback.fst (𝒳 ↘ Spec (.of R)) (NormedField.specValuationSubringMap K) := by
      rw [hj_eq, Iso.inv_hom_id_assoc]
    exact ⟨isoPB.inv w, by rw [← Scheme.Hom.comp_apply, hhom, hw]⟩
  obtain ⟨x, hxj⟩ := hy_range
  by_contra hp_ne
  obtain ⟨b0, hb0_mem, hb0_ne⟩ : ∃ b : B, b ∈ p.asIdeal ∧ b ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hp_ne (eq_bot_iff.mpr hno)
  obtain ⟨⟨a0, s0⟩, hrs0⟩ := IsLocalization.surj p_ξ.primeCompl b0
  change b0 * g_ξ s0.1 = g_ξ a0 at hrs0
  have ha0_q : a0 ∈ q := by
    change g_ξ a0 ∈ p.asIdeal
    rw [← hrs0]
    exact p.asIdeal.mul_mem_right (g_ξ s0.1) hb0_mem
  have ha0_ne : a0 ≠ 0 := fun ha0_zero ↦ by
    have hb0s : b0 * g_ξ s0.1 = 0 := by rw [hrs0, ha0_zero, map_zero]
    have hs_u : IsUnit (g_ξ s0.1) := IsLocalization.map_units B s0
    exact hb0_ne (hs_u.mul_left_eq_zero.mp hb0s)
  have hx_ne : x ≠ genericPoint X := fun hx_gen ↦ by
    have hy_gen : y = genericPoint 𝒳 := by
      rw [← hxj, hx_gen, j.genericPoint_eq_of_isDominant]
    let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf ηy
    have hloc_y : IsLocalization.AtPrime (𝒳.presheaf.stalk y) q := by
      have h := hU.isLocalization_stalk ηy
      rwa [hq_pt_eq] at h
    have hinj_y : Function.Injective (𝒳.presheaf.germ U y hyU).hom :=
      @IsLocalization.injective Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _ hloc_y
        fun r (hr : r ∉ q) ↦ mem_nonZeroDivisors_of_ne_zero fun hr0 ↦ hr (hr0 ▸ q.zero_mem)
    have hgb_ne : (𝒳.presheaf.germ U y hyU).hom a0 ≠ 0 := fun h0 ↦
      ha0_ne (hinj_y (h0.trans (map_zero _).symm))
    let e_gen : (𝒳.presheaf.stalk y) ≃+* 𝒳.functionField :=
      (𝒳.presheaf.stalkCongr (.of_eq hy_gen)).commRingCatIsoToRingEquiv
    have hgb_u : IsUnit ((𝒳.presheaf.germ U y hyU).hom a0) := by
      have hu_ff : IsUnit (e_gen ((𝒳.presheaf.germ U y hyU).hom a0)) :=
        isUnit_iff_ne_zero.mpr
          (fun h0 ↦ hgb_ne (e_gen.injective (h0.trans (map_zero e_gen).symm)))
      simpa using hu_ff.map e_gen.symm.toRingHom
    obtain ⟨u, hu⟩ := hgb_u
    obtain ⟨⟨c, t⟩, hct⟩ :=
      @IsLocalization.surj Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _ hloc_y
        (u⁻¹ : (𝒳.presheaf.stalk y)ˣ).1
    change (u⁻¹ : (𝒳.presheaf.stalk y)ˣ).1 * (𝒳.presheaf.germ U y hyU).hom t.1 =
      (𝒳.presheaf.germ U y hyU).hom c at hct
    have hca0 :
        (𝒳.presheaf.germ U y hyU).hom (c * a0) =
          (𝒳.presheaf.germ U y hyU).hom t.1 := by
      rw [map_mul, ← hct, mul_assoc, mul_comm ((𝒳.presheaf.germ U y hyU).hom t.1),
        ← mul_assoc, ← hu]
      simp
    have ht_q : t.1 ∈ q := by
      rw [← hinj_y hca0]
      exact q.mul_mem_left c ha0_q
    exact t.2 ht_q
  let V := closedSubschemePt X x
  let ι : V ⟶ X := closedSubschemePtι X x
  let _ : V.Over (Spec (.of K)) := ⟨ι ≫ (X ↘ Spec (.of K))⟩
  have _ : IsIntegral V := isIntegral_closedSubschemePt X x
  have _ : IsClosedImmersion ι := isClosedImmersion_closedSubschemePtι X x
  have _ : ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have _ : LocallyOfFiniteType (V ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (ι ≫ (X ↘ Spec (.of K)))
    infer_instance
  have hrange_V : Set.range ι ≠ Set.univ := fun heq ↦ by
    have hgen_mem : genericPoint X ∈ Set.range ι := heq.symm ▸ Set.mem_univ _
    have hcl : Set.range ι = closure ({x} : Set X) := by
      have hcl_v : closure ({genericPoint V} : Set V) = Set.univ := genericPoint_spec V
      rw [← Set.image_univ, ← hcl_v,
        ← ι.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous ι.continuous,
        Set.image_singleton, closedSubschemePtι_genericPoint]
    rw [hcl] at hgen_mem
    have hsp1 : x ⤳ genericPoint X := specializes_iff_mem_closure.mpr hgen_mem
    have hsp2 : genericPoint X ⤳ x := genericPoint_specializes x
    exact hx_ne (hsp1.antisymm hsp2).eq
  have hdimV_lt : V.varietyDim K < X.varietyDim K :=
    Scheme.varietyDim_lt_of_isClosedImmersion K ι hrange_V
  let _ : IsIso (j.residueFieldMap x) := inferInstance
  let res_to_y : B →+* 𝒳.residueField y :=
    (𝒳.residue y).hom.comp (𝒳.presheaf.stalkSpecializes hsp_y).hom
  have hker_res : RingHom.ker res_to_y = p.asIdeal := by
    ext b
    simp only [RingHom.mem_ker, res_to_y, RingHom.comp_apply]
    obtain ⟨⟨a, s⟩, hrs⟩ := IsLocalization.surj p_ξ.primeCompl b
    change b * g_ξ s.1 = g_ξ a at hrs
    have hs_nq : s.1 ∉ q := fun hs_q ↦ s.2 (hq_le hs_q)
    let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf ηy
    have hloc_y : IsLocalization.AtPrime (𝒳.presheaf.stalk y) q := by
      have h := hU.isLocalization_stalk ηy
      rwa [hq_pt_eq] at h
    have hinj_y : Function.Injective (𝒳.presheaf.germ U y hyU).hom :=
      @IsLocalization.injective Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _ hloc_y
        fun r (hr : r ∉ q) ↦ mem_nonZeroDivisors_of_ne_zero fun hr0 ↦ hr (hr0 ▸ q.zero_mem)
    have hs_uy : IsUnit ((𝒳.presheaf.germ U y hyU).hom s.1) :=
      @IsLocalization.map_units Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _ hloc_y
        ⟨s.1, hs_nq⟩
    have hs_spec :
        (𝒳.presheaf.stalkSpecializes hsp_y).hom (g_ξ s.1) =
          (𝒳.presheaf.germ U y hyU).hom s.1 :=
      congrFun (congrArg DFunLike.coe
        (congrArg ConcreteCategory.hom (𝒳.presheaf.germ_stalkSpecializes hξU hsp_y))) s.1
    have ha_spec :
        (𝒳.presheaf.stalkSpecializes hsp_y).hom (g_ξ a) =
          (𝒳.presheaf.germ U y hyU).hom a :=
      congrFun (congrArg DFunLike.coe
        (congrArg ConcreteCategory.hom (𝒳.presheaf.germ_stalkSpecializes hξU hsp_y))) a
    have hmul_y :
        res_to_y b * (𝒳.residue y).hom ((𝒳.presheaf.germ U y hyU).hom s.1) =
          (𝒳.residue y).hom ((𝒳.presheaf.germ U y hyU).hom a) := by
      have := congrArg res_to_y hrs
      simpa [res_to_y, hs_spec, ha_spec] using this
    have hs_res_nz : (𝒳.residue y).hom ((𝒳.presheaf.germ U y hyU).hom s.1) ≠ 0 := fun hz ↦
      not_isUnit_zero (hz ▸ hs_uy.map (𝒳.residue y).hom)
    have h_iff_a :
        res_to_y b = 0 ↔ (𝒳.residue y).hom ((𝒳.presheaf.germ U y hyU).hom a) = 0 := by
      constructor
      · intro hb0; simp [hb0] at hmul_y; exact hmul_y.symm
      · intro ha0; rw [ha0, mul_eq_zero] at hmul_y; exact hmul_y.resolve_right hs_res_nz
    have ha_iff_q :
        (𝒳.residue y).hom ((𝒳.presheaf.germ U y hyU).hom a) = 0 ↔ a ∈ q := by
      change IsLocalRing.residue (𝒳.presheaf.stalk y)
          ((𝒳.presheaf.germ U y hyU).hom a) = 0 ↔ a ∈ q
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
      constructor
      · intro hnu
        by_contra ha_nq
        exact hnu (@IsLocalization.map_units Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _
          hloc_y ⟨a, ha_nq⟩)
      · intro ha_q ⟨u, hu⟩
        obtain ⟨⟨c, t⟩, hct⟩ :=
          @IsLocalization.surj Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _ hloc_y
            (u⁻¹ : (𝒳.presheaf.stalk y)ˣ).1
        change (u⁻¹ : (𝒳.presheaf.stalk y)ˣ).1 * (𝒳.presheaf.germ U y hyU).hom t.1 =
          (𝒳.presheaf.germ U y hyU).hom c at hct
        have hca :
            (𝒳.presheaf.germ U y hyU).hom (c * a) =
              (𝒳.presheaf.germ U y hyU).hom t.1 := by
          rw [map_mul, ← hct, mul_assoc,
            mul_comm ((𝒳.presheaf.germ U y hyU).hom t.1), ← mul_assoc, ← hu]
          simp
        exact t.2 (hinj_y hca ▸ q.mul_mem_left c ha_q)
    have hga_iff : b ∈ p.asIdeal ↔ a ∈ q := by
      constructor
      · intro hb
        change g_ξ a ∈ p.asIdeal
        rw [← hrs]
        exact p.asIdeal.mul_mem_right (g_ξ s.1) hb
      · intro ha
        have hga : g_ξ a ∈ p.asIdeal := ha
        rw [← hrs] at hga
        have hs_u : IsUnit (g_ξ s.1) := IsLocalization.map_units B s
        have hmul := p.asIdeal.mul_mem_right ((hs_u.unit⁻¹ : Bˣ) : B) hga
        simpa [mul_assoc] using hmul
    exact h_iff_a.trans (ha_iff_q.trans hga_iff.symm)
  let B' := B ⧸ p.asIdeal
  have _ : IsIso (V.residue (genericPoint V)) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(V.residue (genericPoint V)).hom.injective, Ideal.Quotient.mk_surjective⟩
  let e_y_x : 𝒳.residueField y →+* X.residueField x :=
    (j.residueFieldMap x).hom.comp (𝒳.residueFieldCongr hxj.symm).hom.hom
  let φ_x_V : X.residueField x →+* V.functionField :=
    (inv (V.residue (genericPoint V))).hom.comp
      ((ι.residueFieldMap (genericPoint V)).hom.comp
        (X.residueFieldCongr (closedSubschemePtι_genericPoint X x).symm).hom.hom)
  let ψ_B_V : B →+* V.functionField := φ_x_V.comp (e_y_x.comp res_to_y)
  have hker_ψ : RingHom.ker ψ_B_V = p.asIdeal := by
    ext b
    change φ_x_V (e_y_x (res_to_y b)) = 0 ↔ b ∈ p.asIdeal
    rw [(RingHom.injective φ_x_V).eq_iff' (map_zero φ_x_V),
      (RingHom.injective e_y_x).eq_iff' (map_zero e_y_x), ← RingHom.mem_ker, hker_res]
  let iB' : B' →+* V.functionField :=
    Ideal.Quotient.lift p.asIdeal ψ_B_V fun b hb ↦ by
      rw [← RingHom.mem_ker, hker_ψ]; exact hb
  have hiB' : Function.Injective iB' := by
    rw [RingHom.injective_iff_ker_eq_bot]
    ext z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    change ψ_B_V b = 0 ↔ Ideal.Quotient.mk p.asIdeal b = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← RingHom.mem_ker, hker_ψ]
  let rB' : R →+* B' := (Ideal.Quotient.mk p.asIdeal).comp (algebraMap R B)
  have hL : ∀ c : R, iB' (rB' c) = algebraMap K V.functionField (c : K) := fun c ↦ by
    have h1 : (𝒳.residue y).hom ((𝒳.presheaf.stalkSpecializes hsp_y).hom (algebraMap R B c)) =
        (𝒳.residue y).hom (algebraMap R (𝒳.presheaf.stalk y) c) :=
      congrArg (𝒳.residue y).hom (algebraMap_stalkSpecializes 𝒳 hsp_y c)
    have h2 : (𝒳.residueFieldCongr hxj.symm).hom
        ((𝒳.residue y).hom (algebraMap R (𝒳.presheaf.stalk y) c)) =
        (𝒳.residue (j x)).hom (algebraMap R (𝒳.presheaf.stalk (j x)) c) :=
      residueFieldCongr_residue_algebraMap hxj.symm c
    have h3 : (j.residueFieldMap x).hom
        ((𝒳.residue (j x)).hom (algebraMap R (𝒳.presheaf.stalk (j x)) c)) =
        (X.residue x).hom (algebraMap K (X.presheaf.stalk x) (c : K)) := by
      rw [← algebraMap_stalkMap_model h𝒳 x c]
      exact (ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap j x)
        (algebraMap R (𝒳.presheaf.stalk (j x)) c)).symm
    have h4 : (X.residue x).hom (algebraMap K (X.presheaf.stalk x) (c : K)) =
        algebraMap K (X.residueField x) (c : K) := by
      rw [Scheme.algebraMap_stalk_eq_baseRingToStalk,
        Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk]
      rfl
    have h5 : (X.residueFieldCongr (closedSubschemePtι_genericPoint X x).symm).hom
        (algebraMap K (X.residueField x) (c : K)) =
        algebraMap K (X.residueField (ι (genericPoint V))) (c : K) :=
      residueFieldCongr_algebraMap (closedSubschemePtι_genericPoint X x).symm (c : K)
    have h6 : (ι.residueFieldMap (genericPoint V)).hom
        (algebraMap K (X.residueField (ι (genericPoint V))) (c : K)) =
        algebraMap K (V.residueField (genericPoint V)) (c : K) :=
      ι.residueFieldMap_algebraMap K (genericPoint V) (c : K)
    have h7 : (V.residue (genericPoint V)).hom (algebraMap K V.functionField (c : K)) =
        algebraMap K (V.residueField (genericPoint V)) (c : K) := by
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_apply,
        Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
        RingHom.comp_apply, Scheme.residue_baseRingToStalk]
      rfl
    have h8 : (inv (V.residue (genericPoint V))).hom
        (algebraMap K (V.residueField (genericPoint V)) (c : K)) =
        algebraMap K V.functionField (c : K) := by
      rw [← h7]
      exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (V.residue (genericPoint V)))
        (algebraMap K V.functionField (c : K))
    change (inv (V.residue (genericPoint V))).hom ((ι.residueFieldMap (genericPoint V)).hom
      ((X.residueFieldCongr (closedSubschemePtι_genericPoint X x).symm).hom.hom
        ((j.residueFieldMap x).hom ((𝒳.residueFieldCongr hxj.symm).hom.hom
          ((𝒳.residue y).hom ((𝒳.presheaf.stalkSpecializes hsp_y).hom
            (algebraMap R B c))))))) = _
    rw [h1]
    change (inv (V.residue (genericPoint V))).hom ((ι.residueFieldMap (genericPoint V)).hom
      ((X.residueFieldCongr (closedSubschemePtι_genericPoint X x).symm).hom.hom
        ((j.residueFieldMap x).hom ((𝒳.residueFieldCongr hxj.symm).hom
          ((𝒳.residue y).hom (algebraMap R (𝒳.presheaf.stalk y) c)))))) = _
    rw [h2, h3, h4]
    change (inv (V.residue (genericPoint V))).hom ((ι.residueFieldMap (genericPoint V)).hom
      ((X.residueFieldCongr (closedSubschemePtι_genericPoint X x).symm).hom
        (algebraMap K (X.residueField x) (c : K)))) = _
    rw [h5, h6, h8]
  let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
  let ρ : B' →+* 𝒳.residueField ξ :=
    Ideal.Quotient.lift p.asIdeal (𝒳.residue ξ).hom fun b hb ↦ by
      have hb_m : b ∈ IsLocalRing.maximalIdeal B := hp.le hb
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hb_m
  have hρ : Function.Surjective ρ := fun z ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk p.asIdeal b, rfl⟩
  have hF : ∀ c : R, ρ (rB' c) =
      algebraMap κ (𝒳.residueField ξ) (IsLocalRing.residue R c) := fun c ↦ by
    change (𝒳.residue ξ).hom (algebraMap R B c) =
      specialFiberResidueFieldHom K 𝒳 hξ (IsLocalRing.residue R c)
    rw [specialFiberResidueFieldHom_residue]
    rfl
  have htr_le := trdeg_le_of_valuationSubring R iB' hiB' rB' hL ρ hρ hF
  rw [htr, ← Scheme.cast_varietyDim_eq_trdeg_functionField K (X := V)] at htr_le
  exact hdimV_lt.not_ge (Nat.cast_le.mp htr_le)

private lemma functionFieldMap_isIso_of_openImmersion_ce {X Y : Scheme.{u}}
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

private lemma isFractionRing_stalk_functionField_of_model {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {Y 𝒴 : Scheme.{u}} [Y.Over (Spec (.of K))]
    [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral Y]
    {jY : Y ⟶ 𝒴} (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY) (η : 𝒴) :
    let _ : IsIntegral 𝒴 := isIntegral_of_isProperFlatModelOver K h𝒴
    let _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴
    let iB : 𝒴.presheaf.stalk η →+* Y.functionField :=
      jY.functionFieldMap.hom.comp (algebraMap (𝒴.presheaf.stalk η) 𝒴.functionField)
    ∀ z : Y.functionField, ∃ a b : 𝒴.presheaf.stalk η, b ≠ 0 ∧ z = iB a / iB b := by
  intro _ _ iB z
  have _ : IsDominant jY := inferInstance
  have _ : IsIso jY.functionFieldMap := functionFieldMap_isIso_of_openImmersion_ce jY
  let z' : 𝒴.functionField := (inv jY.functionFieldMap).hom z
  obtain ⟨a, b, hb, hz'⟩ :=
    IsFractionRing.div_surjective (A := 𝒴.presheaf.stalk η) z'
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  have heq : z = jY.functionFieldMap.hom z' := by
    change z = (inv jY.functionFieldMap ≫ jY.functionFieldMap).hom z
    rw [IsIso.inv_hom_id]
    rfl
  rw [heq, ← hz', map_div₀]
  rfl

private lemma isIso_residueFieldMap_of_isIso_functionFieldMap {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (φ : Y ⟶ X) [IsDominant φ] [IsIso φ.functionFieldMap] :
    IsIso (φ.residueFieldMap (genericPoint Y)) := by
  have _ : IsIso (X.residue (genericPoint X)) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(X.residue (genericPoint X)).hom.injective, Ideal.Quotient.mk_surjective⟩
  have _ : IsIso (Y.residue (genericPoint Y)) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(Y.residue (genericPoint Y)).hom.injective, Ideal.Quotient.mk_surjective⟩
  have _ : IsIso (X.presheaf.stalkSpecializes
      (specializes_of_eq φ.genericPoint_eq_of_isDominant)) :=
    ⟨X.presheaf.stalkSpecializes (specializes_of_eq φ.genericPoint_eq_of_isDominant.symm),
      by simp, by simp⟩
  have hdef : X.presheaf.stalkSpecializes
        (specializes_of_eq φ.genericPoint_eq_of_isDominant) ≫
      φ.stalkMap (genericPoint Y) = φ.functionFieldMap := by
    rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have _ : IsIso (φ.stalkMap (genericPoint Y)) := by
    have : IsIso (X.presheaf.stalkSpecializes
        (specializes_of_eq φ.genericPoint_eq_of_isDominant) ≫
        φ.stalkMap (genericPoint Y)) := by rw [hdef]; infer_instance
    exact IsIso.of_isIso_comp_left
      (X.presheaf.stalkSpecializes (specializes_of_eq φ.genericPoint_eq_of_isDominant)) _
  have hres : (X.residue (φ (genericPoint Y))) ≫ φ.residueFieldMap (genericPoint Y) =
      φ.stalkMap (genericPoint Y) ≫ Y.residue (genericPoint Y) :=
    Scheme.residue_residueFieldMap φ (genericPoint Y)
  have _ : IsIso (X.residue (φ (genericPoint Y))) := by
    have hgen : φ (genericPoint Y) = genericPoint X := φ.genericPoint_eq_of_isDominant
    have hIso : IsIso (X.residue (genericPoint X)) := inferInstance
    rw [hgen]
    exact hIso
  have : IsIso (X.residue (φ (genericPoint Y)) ≫ φ.residueFieldMap (genericPoint Y)) := by
    rw [hres]; infer_instance
  exact IsIso.of_isIso_comp_left (X.residue (φ (genericPoint Y))) _

private lemma berkovichMap_inj_on_genericPoint {K : Type u} [NormedField K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral X] [IsIntegral Y] (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    [IsDominant φ] [IsIso φ.functionFieldMap]
    {p₁ p₂ : Y.BerkovichAnalytification K}
    (hp₁ : p₁.point = genericPoint Y) (hp₂ : p₂.point = genericPoint Y)
    (heq : φ.berkovichMap K p₁ = φ.berkovichMap K p₂) : p₁ = p₂ := by
  have _ : IsIso (φ.residueFieldMap (genericPoint Y)) :=
    isIso_residueFieldMap_of_isIso_functionFieldMap φ
  rcases p₁ with ⟨pt₁, sn₁, hu₁, he₁⟩
  rcases p₂ with ⟨pt₂, sn₂, hu₂, he₂⟩
  dsimp only at hp₁ hp₂
  subst hp₁ hp₂
  have hsn : sn₁ = sn₂ := by
    ext z
    obtain ⟨w, hw⟩ :=
      (ConcreteCategory.bijective_of_isIso (φ.residueFieldMap (genericPoint Y))).2 z
    rw [← hw]
    have hcongr : ∀ {q₁ q₂ : X.BerkovichAnalytification K} (_ : q₁ = q₂)
        (hq₁ : q₁.point = φ (genericPoint Y)) (hq₂ : q₂.point = φ (genericPoint Y)),
        q₁.seminorm ((X.residueFieldCongr hq₁.symm).hom w) =
          q₂.seminorm ((X.residueFieldCongr hq₂.symm).hom w) := by
      rintro q₁ _ rfl _ _; simp
    exact hcongr heq rfl rfl
  subst hsn
  rfl

private lemma stalk_seminorm_le_one_of_reductionCenter {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {Y 𝒴 : Scheme.{u}} [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral Y] [IsIntegral 𝒴] {jY : Y ⟶ 𝒴} (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    [IsOpenImmersion jY] {p : Y.BerkovichAnalytification K} (hp : p.point = genericPoint Y)
    (q : 𝒴.presheaf.stalk (reductionCenter h𝒴 p)) :
    p.seminorm ((Y.residueFieldCongr hp.symm).hom ((Y.residue (genericPoint Y)).hom
      (jY.functionFieldMap (algebraMap (𝒴.presheaf.stalk (reductionCenter h𝒴 p))
        𝒴.functionField q)))) ≤ 1 := by
  obtain ⟨𝒰, hξ𝒰, s, hs⟩ := 𝒴.presheaf.exists_germ_eq q
  have heval := evalNorm_pullback_le_one_of_reductionCenter_mem h𝒴 p s hξ𝒰
  have hp_mem : p.point ∈ jY ⁻¹ᵁ 𝒰 := mem_of_reductionCenter_mem h𝒴 hξ𝒰
  rw [Y.evalNorm_of_mem _ hp_mem] at heval
  have hgen_mem : genericPoint Y ∈ jY ⁻¹ᵁ 𝒰 := hp ▸ hp_mem
  have _ : Nonempty 𝒰 := ⟨⟨reductionCenter h𝒴 p, hξ𝒰⟩⟩
  have _ : Nonempty (jY ⁻¹ᵁ 𝒰) := ⟨⟨genericPoint Y, hgen_mem⟩⟩
  have hgerm : jY.functionFieldMap (algebraMap (𝒴.presheaf.stalk (reductionCenter h𝒴 p))
      𝒴.functionField q) =
      Y.presheaf.germ (jY ⁻¹ᵁ 𝒰) (genericPoint Y) hgen_mem (jY.app 𝒰 s) := by
    rw [← hs, Scheme.algebraMap_germ_eq_germToFunctionField 𝒴 hξ𝒰 s]
    exact ConcreteCategory.congr_hom (jY.germToFunctionField_functionFieldMap 𝒰) s
  rw [hgerm]
  have hev : (Y.residueFieldCongr hp.symm).hom
      ((Y.residue (genericPoint Y)).hom
        (Y.presheaf.germ (jY ⁻¹ᵁ 𝒰) (genericPoint Y) hgen_mem (jY.app 𝒰 s))) =
      Y.evaluation (jY ⁻¹ᵁ 𝒰) p.point hp_mem (jY.app 𝒰 s) := by
    have hgen : ∀ {x y : Y} (h : x = y) (hx : x ∈ jY ⁻¹ᵁ 𝒰)
        (hy : y ∈ jY ⁻¹ᵁ 𝒰),
        (Y.residueFieldCongr h).hom (Y.evaluation (jY ⁻¹ᵁ 𝒰) x hx (jY.app 𝒰 s)) =
          Y.evaluation (jY ⁻¹ᵁ 𝒰) y hy (jY.app 𝒰 s) := by
      rintro x _ rfl _ _; simp
    exact hgen hp.symm hgen_mem hp_mem
  rw [hev]
  exact heval

private lemma trdeg_congr_sf_ce {K : Type u} [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    {a b : 𝒳} (hab : a = b)
    (ha : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) a =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hb : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) b =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    {c : Cardinal}
    (h : let _ := (specialFiberResidueFieldHom K 𝒳 ha).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField a) = c) :
    let _ := (specialFiberResidueFieldHom K 𝒳 hb).toAlgebra
    Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (𝒳.residueField b) = c := by
  subst hab; exact h

theorem integralClosure_stalk_eq_valuationSubring {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Y 𝒳₀ 𝒳₁ 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒴]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀)
    (hπ₁₀_over : π₁₀ ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀ : j₁ ≫ π₁₀ = j₀)
    (hInj : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳₀))
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ] [IsIso φ.functionFieldMap]
    (ψ : 𝒴 ⟶ 𝒳₁)
    (hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hjψ : jY ≫ ψ = φ ≫ j₁)
    (η : topSpecialFiberPoints K Y 𝒴 h𝒴)
    (hη₀ : π₁₀ (ψ η.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀) :
    let _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴
    let iB : 𝒴.presheaf.stalk η.1 →+* Y.functionField :=
      jY.functionFieldMap.hom.comp (algebraMap (𝒴.presheaf.stalk η.1) 𝒴.functionField)
    let _ := iB.toAlgebra
    let hη_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 η.2
    let hη_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 η.2
    let q_η := (exists_shilovPoint_of_trdeg_eq h𝒴 hη_sf hη_tr).choose
    let hq_gen : q_η.point = genericPoint Y :=
      (exists_shilovPoint_of_trdeg_eq h𝒴 hη_sf hη_tr).choose_spec.1
    ∀ z : Y.functionField, _root_.IsIntegral (𝒴.presheaf.stalk η.1) z ↔
      q_η.seminorm ((Y.residueFieldCongr hq_gen.symm).hom
        ((Y.residue (genericPoint Y)).hom z)) ≤ 1 := by
  intro _ iB _ hη_sf hη_tr q_η hq_gen z
  let _ : Algebra (𝒴.presheaf.stalk η.1) Y.functionField := iB.toAlgebra
  have hq_rc : reductionCenter h𝒴 q_η = η.1 :=
    (exists_shilovPoint_of_trdeg_eq h𝒴 hη_sf hη_tr).choose_spec.2
  let toRes : Y.functionField →+* Y.residueField q_η.point :=
    (Y.residueFieldCongr hq_gen.symm).hom.hom.comp (Y.residue (genericPoint Y)).hom
  let V_η : ValuationSubring Y.functionField := q_η.valuationSubring.comap toRes
  have hV_η_iff : ∀ w : Y.functionField, w ∈ V_η ↔
      q_η.seminorm ((Y.residueFieldCongr hq_gen.symm).hom
        ((Y.residue (genericPoint Y)).hom w)) ≤ 1 := fun w ↦ by
    change toRes w ∈ q_η.valuationSubring ↔ _
    exact q_η.mem_valuationSubring_iff
  have hiB_mem : ∀ b : 𝒴.presheaf.stalk η.1, iB b ∈ V_η := fun b ↦ by
    rw [hV_η_iff]
    have h := stalk_seminorm_le_one_of_reductionCenter h𝒴 hq_gen (hq_rc.symm ▸ b)
    have hcompat : ∀ {x y : 𝒴} (hxy : x = y) (b' : 𝒴.presheaf.stalk x),
        jY.functionFieldMap (algebraMap (𝒴.presheaf.stalk x) 𝒴.functionField b') =
          jY.functionFieldMap
            (algebraMap (𝒴.presheaf.stalk y) 𝒴.functionField (hxy ▸ b')) := by
      rintro x _ rfl b'; rfl
    rw [← hcompat hq_rc.symm b] at h
    exact h
  have hV_eq : ∀ V : ValuationSubring Y.functionField,
      (iB.range : Set Y.functionField) ⊆ V.toSubring → V ≠ ⊤ → V = V_η := by
    intro V hsub hne_top
    have hV_mem : ∀ b : 𝒴.presheaf.stalk η.1, iB b ∈ V := fun b ↦ hsub ⟨b, rfl⟩
    let ιV : 𝒴.presheaf.stalk η.1 →+* V := iB.codRestrict V.toSubring hV_mem
    let p_ideal : Ideal (𝒴.presheaf.stalk η.1) := (IsLocalRing.maximalIdeal V).comap ιV
    have hp_prime : p_ideal.IsPrime :=
      (Ideal.IsMaximal.isPrime (IsLocalRing.maximalIdeal.isMaximal V)).comap ιV
    have hp_le : p_ideal ≤ IsLocalRing.maximalIdeal (𝒴.presheaf.stalk η.1) :=
      IsLocalRing.le_maximalIdeal hp_prime.ne_top
    have hp_eq : p_ideal = IsLocalRing.maximalIdeal (𝒴.presheaf.stalk η.1) := by
      rcases lt_or_eq_of_le hp_le with hlt | heq
      · exfalso
        have hbot := stalk_prime_eq_bot_or_maximalIdeal_of_trdeg_eq h𝒴 hη_sf hη_tr
          ⟨p_ideal, hp_prime⟩ hlt
        apply hne_top
        ext w
        simp only [ValuationSubring.mem_top, iff_true]
        obtain ⟨a, b, hb0, rfl⟩ := isFractionRing_stalk_functionField_of_model h𝒴 η.1 w
        have hb_np : b ∉ p_ideal := fun hb ↦ by
          change b ∈ (⟨p_ideal, hp_prime⟩ : PrimeSpectrum _).asIdeal at hb
          rw [hbot, Ideal.mem_bot] at hb
          exact hb0 hb
        have hbu : IsUnit (ιV b) :=
          IsLocalRing.notMem_maximalIdeal.mp (fun hm ↦ hb_np hm)
        have hbinv : (iB b)⁻¹ ∈ V := by
          obtain ⟨u, hu⟩ := hbu
          have hu_eq : (u : V).1 = iB b := congrArg Subtype.val hu
          have hinv_eq : ((u⁻¹ : Vˣ) : V).1 = (iB b)⁻¹ := by
            rw [← hu_eq]
            exact (inv_eq_of_mul_eq_one_right (congrArg Subtype.val u.mul_inv)).symm
          rw [← hinv_eq]
          exact ((u⁻¹ : Vˣ) : V).2
        rw [div_eq_mul_inv]
        exact V.toSubring.mul_mem (hV_mem a) hbinv
      · exact heq
    have hloc : IsLocalHom ιV := by
      refine ⟨fun b hb ↦ ?_⟩
      by_contra hnu
      have hmem : b ∈ IsLocalRing.maximalIdeal (𝒴.presheaf.stalk η.1) :=
        (IsLocalRing.mem_maximalIdeal b).mpr hnu
      rw [← hp_eq] at hmem
      exact (IsLocalRing.mem_maximalIdeal (ιV b)).mp hmem hb
    obtain ⟨q, hq_gen', hq_val, hq_rc'⟩ :=
      exists_shilovPoint_of_valuationSubring h𝒴 hη_sf hη_tr V hV_mem hloc
    have hmem_top : ∀ r : Y.BerkovichAnalytification K,
        reductionCenter h𝒴 r = η.1 →
        φ.berkovichMap K r ∈ topDimReductionSet K h𝒳₀ := by
      intro r hr
      have hrc1 : reductionCenter h𝒳₁ (φ.berkovichMap K r) = ψ η.1 := by
        rw [← hr]
        exact (reductionCenter_comp_of_modelHom φ h𝒳₁ h𝒴 ψ hψ_over hjψ r).symm
      have hrc0 : reductionCenter h𝒳₀ (φ.berkovichMap K r) = π₁₀ (ψ η.1) := by
        rw [← hrc1]
        exact (reductionCenter_comp_of_modelHom_self
          h𝒳₀ h𝒳₁ π₁₀ hπ₁₀_over hj₁₀ (φ.berkovichMap K r)).symm
      refine ⟨?_, ?_⟩
      · rw [hrc0]; exact maximal_of_mem_topSpecialFiberPoints h𝒳₀ hη₀
      · exact trdeg_congr_sf_ce 𝒳₀ hrc0.symm
          (closedPoint_of_mem_topSpecialFiberPoints h𝒳₀ hη₀) _
          (trdeg_of_mem_topSpecialFiberPoints h𝒳₀ hη₀)
    have hphi_eq : φ.berkovichMap K q = φ.berkovichMap K q_η := by
      apply hInj (hmem_top q hq_rc') (hmem_top q_η hq_rc)
      rw [← reductionCenter_comp_of_modelHom φ h𝒳₁ h𝒴 ψ hψ_over hjψ q,
        ← reductionCenter_comp_of_modelHom φ h𝒳₁ h𝒴 ψ hψ_over hjψ q_η, hq_rc', hq_rc]
    have hqq : q = q_η := berkovichMap_inj_on_genericPoint φ hq_gen' hq_gen hphi_eq
    have hcongr_val : ∀ {x : Y} (hx : x = genericPoint Y)
        (a : Y.residueField (genericPoint Y)),
        (hx ▸ a : Y.residueField x) = (Y.residueFieldCongr hx.symm).hom a := by
      rintro _ rfl a; rfl
    ext w
    rw [← hq_val w, hcongr_val hq_gen', hV_η_iff w]
    subst hqq
    exact q_η.mem_valuationSubring_iff
  have hiInf : (_root_.integralClosure (Subring.closure (iB.range : Set Y.functionField))
      Y.functionField).toSubring = V_η.toSubring := by
    rw [← iInf_valuationSubring_superset]
    apply le_antisymm
    · exact iInf_le_of_le ⟨V_η, fun x ⟨b, hb⟩ ↦ hb ▸ hiB_mem b⟩ le_rfl
    · refine le_iInf fun ⟨V, hV⟩ ↦ ?_
      by_cases htop : V = ⊤
      · subst htop; exact fun _ _ ↦ trivial
      · exact (hV_eq V hV htop).symm ▸ le_rfl
  have hcl : Subring.closure (iB.range : Set Y.functionField) = iB.range :=
    Subring.closure_eq iB.range
  have hint_iff : _root_.IsIntegral (𝒴.presheaf.stalk η.1) z ↔
      z ∈ _root_.integralClosure (Subring.closure (iB.range : Set Y.functionField))
        Y.functionField := by
    rw [hcl]
    constructor
    · rintro ⟨p, hp, hpz⟩
      refine ⟨p.map iB.rangeRestrict, hp.map iB.rangeRestrict, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hpz
    · rintro ⟨q, hq, hqz⟩
      choose f hf using fun n : ℕ ↦ iB.rangeRestrict_surjective (q.coeff n)
      let p : Polynomial (𝒴.presheaf.stalk η.1) :=
        Polynomial.X ^ q.natDegree +
          ∑ i ∈ Finset.range q.natDegree, Polynomial.C (f i) * Polynomial.X ^ i
      have hp_map : p.map iB.rangeRestrict = q := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ Subtype.ext ?_)
        rw [Polynomial.coeff_map]
        rcases lt_trichotomy n q.natDegree with hn | rfl | hn
        · have hcoeff : p.coeff n = f n := by
            simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow,
              Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
              Finset.sum_ite_eq, Finset.mem_range]
            simp [hn, hn.ne]
          rw [hcoeff]
          exact congrArg Subtype.val (hf n)
        · have hcoeff : p.coeff q.natDegree = 1 := by
            simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow,
              Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
              Finset.sum_ite_eq, Finset.mem_range]
            simp
          rw [hcoeff, map_one]
          exact congrArg Subtype.val hq.leadingCoeff.symm
        · have hcoeff : p.coeff n = 0 := by
            simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow,
              Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
              Finset.sum_ite_eq, Finset.mem_range]
            simp [hn.ne', hn.not_gt]
          rw [hcoeff, map_zero]
          exact (congrArg Subtype.val (Polynomial.coeff_eq_zero_of_natDegree_lt hn)).symm
      have hp_monic : p.Monic := by
        have hdeg : p.natDegree ≤ q.natDegree := by
          refine Polynomial.natDegree_le_of_degree_le ?_
          refine (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_X_pow_le _) ?_)
          refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
          exact (Polynomial.degree_C_mul_X_pow_le _ _).trans
            (WithBot.coe_le_coe.mpr (Finset.mem_range.mp hi).le)
        rw [Polynomial.Monic, Polynomial.leadingCoeff]
        have hcf : p.coeff q.natDegree = 1 := by
          simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
            Finset.sum_ite_eq, Finset.mem_range]
          simp
        have hdeg_ge : q.natDegree ≤ p.natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [hcf]; exact one_ne_zero)
        rw [le_antisymm hdeg hdeg_ge, hcf]
      refine ⟨p, hp_monic, ?_⟩
      change Polynomial.eval₂ iB z p = 0
      have hiB_eq : iB = (Subring.subtype iB.range).comp iB.rangeRestrict := rfl
      rw [hiB_eq, ← Polynomial.eval₂_map, hp_map]
      exact hqz
  exact (hint_iff.trans (by
    change z ∈ (_root_.integralClosure (Subring.closure (iB.range : Set Y.functionField))
      Y.functionField).toSubring ↔ z ∈ V_η.toSubring
    rw [hiInf])).trans (hV_η_iff z)

end IntegralClosure

section CokernelTensorPower

/-- Pullback vanishing of `specialFiberPtSnapper` for a morphism of models `ψ : 𝒴 ⟶ 𝒳` over a
morphism of varieties `φ : Y ⟶ X` whenever the target point `ψ η` has special-fiber
transcendence degree strictly less than `Y.varietyDim K`. -/
theorem specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X Y 𝒳 𝒴 : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral Y] [IsIntegral 𝒴]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {j𝒳 : X ⟶ 𝒳} {j𝒴 : Y ⟶ 𝒴}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j𝒳) (h𝒴 : IsProperFlatModelOver K Y 𝒴 j𝒴)
    (ψ : 𝒴 ⟶ 𝒳) (hψ_over : ψ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    {η : 𝒴} (hη : (𝒴 ↘ Spec (.of (NormedField.valuationSubring K))) η =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (ψ η) =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField (ψ η)) < (Y.varietyDim K : Cardinal))
    (ℒs : Fin (Y.varietyDim K) → InvertibleSheaf 𝒳) :
    let _ := h𝒴.isProper_model
    specialFiberPtSnapper K 𝒴 hη (Y.varietyDim K)
      (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i)) = 0 := by
  let _ := h𝒳.isProper_model
  let _ := h𝒴.isProper_model
  let κ := IsLocalRing.ResidueField (NormedField.valuationSubring K)
  let d := Y.varietyDim K
  obtain ⟨W, _, _, ιW, _, hpropW, hfacW, hgenW, htrW⟩ :=
    exists_integral_specialFiber_component K 𝒴 hη
  obtain ⟨V, _, _, ιV, _, _, hfacV, hgenV, htrV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξ
  obtain ⟨g, _, _, hsq, _⟩ := exists_lift_specialFiber_component_sf
    ψ hψ_over ιV ιW hfacV hfacW hgenV hgenW rfl
  have hW_le : W.varietyDim κ ≤ d := by
    let _ := (specialFiberResidueFieldHom K 𝒴 hη).toAlgebra
    exact Nat.cast_le.mp (htrW.trans_le (trdeg_residueField_le_varietyDim_of_model K h𝒴 hη))
  have hV_lt : V.varietyDim κ < d := by
    let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
    exact Nat.cast_lt.mp (htrV.trans_lt htr_lt)
  have hcomp_W : ∀ i,
      (InvertibleSheaf.pullback ιW).obj ((InvertibleSheaf.pullback ψ).obj (ℒs i)) ≅
        (InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback ιV).obj (ℒs i)) :=
    fun i ↦
      let eM := ((Scheme.Modules.pullbackComp ιW ψ).app (ℒs i).obj) ≪≫
        ((Scheme.Modules.pullbackCongr hsq.symm).app (ℒs i).obj) ≪≫
        ((Scheme.Modules.pullbackComp g ιV).app (ℒs i).obj).symm
      ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W) eM
  have hsp := specialFiberPtSnapper_eq h𝒴 hη ιW hpropW hfacW hgenW le_rfl
    (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i))
  exact hsp.trans ((snapperIntersection_congr_iso κ fun i ↦ (hcomp_W i).symm).trans
    (snapperIntersection_pullback_eq_zero_of_target_varietyDim_lt κ g hW_le hV_lt _))

/-- In an abelian category, the image of an epimorphism followed by a monomorphism `p ≫ m` is
isomorphic to the intermediate object `B`. -/
noncomputable def abelianImageOfEpiCompMono {C : Type*} [Category C] [Abelian C]
    {A B D : C} (p : A ⟶ B) (m : B ⟶ D) [Epi p] [Mono m] :
    Abelian.image (p ≫ m) ≅ B :=
  let hS := TauCeti.cokernelSequence_shortExact m
  let hK := hS.fIsKernel
  let descCok : cokernel (p ≫ m) ⟶ cokernel m :=
    cokernel.desc (p ≫ m) (cokernel.π m) (by
      rw [Category.assoc, cokernel.condition, Limits.comp_zero])
  let fk : KernelFork (ShortComplex.cokernelSequence m).g :=
    KernelFork.ofι (Abelian.image.ι (p ≫ m)) (by
      change Abelian.image.ι (p ≫ m) ≫ cokernel.π m = 0
      have hfac : cokernel.π (p ≫ m) ≫ descCok = cokernel.π m :=
        cokernel.π_desc _ _ _
      rw [← hfac, ← Category.assoc, kernel.condition, Limits.zero_comp])
  let u : Abelian.image (p ≫ m) ⟶ B := hK.lift fk
  let v : B ⟶ Abelian.image (p ≫ m) :=
    kernel.lift (cokernel.π (p ≫ m)) m ((cancel_epi p).mp (by
      rw [← Category.assoc, cokernel.condition, Limits.comp_zero]))
  have hum : u ≫ m = Abelian.image.ι (p ≫ m) :=
    hK.fac fk WalkingParallelPair.zero
  { hom := u
    inv := v
    hom_inv_id := (cancel_mono (Abelian.image.ι (p ≫ m))).mp (by
      rw [Category.assoc, kernel.lift_ι, hum, Category.id_comp])
    inv_hom_id := (cancel_mono m).mp (by
      rw [Category.assoc, hum, kernel.lift_ι, Category.id_comp]) }

lemma mono_tensorLeft_invertible {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {M N : 𝒳.Modules} (f : M ⟶ N) [Mono f] :
    Mono (L.obj ◁ f) :=
  (Scheme.Modules.shortExact_map_tensorLeft L.obj
    (TauCeti.cokernelSequence_shortExact f)).mono_f

lemma epi_tensorLeft_invertible {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {M N : 𝒳.Modules} (p : M ⟶ N) [Epi p] :
    Epi (L.obj ◁ p) :=
  (Scheme.Modules.shortExact_map_tensorLeft L.obj
    (TauCeti.kernelSequence_shortExact p)).epi_g

private lemma multSectionMor_tensorLeft_comm {𝒳 : Scheme.{u}} (M : InvertibleSheaf 𝒳)
    (F : Γ(M.obj, ⊤)) (L : InvertibleSheaf 𝒳) (𝒬 : 𝒳.Modules) :
    ((α_ M.dual.obj L.obj 𝒬).inv ≫ ((β_ M.dual.obj L.obj).hom ▷ 𝒬) ≫
        (α_ L.obj M.dual.obj 𝒬).hom) ≫ (L.obj ◁ multSectionMor M F 𝒬) =
      multSectionMor M F (L.obj ⊗ 𝒬) := by
  let e : M.dual.obj ⟶ 𝟙_ 𝒳.Modules := InvertibleSheaf.dualEvaluationHom M F
  have h1 : (α_ L.obj M.dual.obj 𝒬).hom ≫ (L.obj ◁ (e ▷ 𝒬)) =
      ((L.obj ◁ e) ▷ 𝒬) ≫ (α_ L.obj (𝟙_ 𝒳.Modules) 𝒬).hom := by
    simp
  have h2 : (α_ M.dual.obj L.obj 𝒬).inv ≫ ((e ▷ L.obj) ▷ 𝒬) =
      (e ▷ (L.obj ⊗ 𝒬)) ≫ (α_ (𝟙_ 𝒳.Modules) L.obj 𝒬).inv := by
    simp
  calc ((α_ M.dual.obj L.obj 𝒬).inv ≫ ((β_ M.dual.obj L.obj).hom ▷ 𝒬) ≫
        (α_ L.obj M.dual.obj 𝒬).hom) ≫ (L.obj ◁ multSectionMor M F 𝒬)
      = ((α_ M.dual.obj L.obj 𝒬).inv ≫ ((β_ M.dual.obj L.obj).hom ▷ 𝒬) ≫
          (α_ L.obj M.dual.obj 𝒬).hom) ≫
            ((L.obj ◁ (e ▷ 𝒬)) ≫ (L.obj ◁ (λ_ 𝒬).hom)) := by
        change ((α_ M.dual.obj L.obj 𝒬).inv ≫ ((β_ M.dual.obj L.obj).hom ▷ 𝒬) ≫
            (α_ L.obj M.dual.obj 𝒬).hom) ≫
            (L.obj ◁ ((e ⊗ₘ 𝟙 𝒬) ≫ (λ_ 𝒬).hom)) = _
        rw [MonoidalCategory.tensorHom_id, MonoidalCategory.whiskerLeft_comp]
    _ = (α_ M.dual.obj L.obj 𝒬).inv ≫ ((β_ M.dual.obj L.obj).hom ▷ 𝒬) ≫
          ((L.obj ◁ e) ▷ 𝒬) ≫
            ((α_ L.obj (𝟙_ 𝒳.Modules) 𝒬).hom ≫ (L.obj ◁ (λ_ 𝒬).hom)) := by
        simp only [Category.assoc]
        congr 2
        rw [← Category.assoc, h1, Category.assoc]
    _ = (α_ M.dual.obj L.obj 𝒬).inv ≫
          (((β_ M.dual.obj L.obj).hom ≫ (L.obj ◁ e)) ▷ 𝒬) ≫
            ((ρ_ L.obj).hom ▷ 𝒬) := by
        rw [MonoidalCategory.triangle, MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (α_ M.dual.obj L.obj 𝒬).inv ≫ ((e ▷ L.obj) ▷ 𝒬) ≫
          (((β_ (𝟙_ 𝒳.Modules) L.obj).hom ≫ (ρ_ L.obj).hom) ▷ 𝒬) := by
        rw [← BraidedCategory.braiding_naturality_left, MonoidalCategory.comp_whiskerRight,
          MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = ((α_ M.dual.obj L.obj 𝒬).inv ≫ ((e ▷ L.obj) ▷ 𝒬)) ≫
          ((λ_ L.obj).hom ▷ 𝒬) := by
        rw [← Category.assoc]
        congr 1
        exact congrArg (· ▷ 𝒬) (by simp)
    _ = (e ▷ (L.obj ⊗ 𝒬)) ≫
          ((α_ (𝟙_ 𝒳.Modules) L.obj 𝒬).inv ≫ ((λ_ L.obj).hom ▷ 𝒬)) := by
        rw [h2, Category.assoc]
    _ = multSectionMor M F (L.obj ⊗ 𝒬) := by
        change _ = (e ⊗ₘ 𝟙 (L.obj ⊗ 𝒬)) ≫ (λ_ (L.obj ⊗ 𝒬)).hom
        rw [MonoidalCategory.tensorHom_id, ← MonoidalCategory.leftUnitor_tensor_hom]

/-- `locComp M F` commutes with tensoring on the left by an invertible sheaf `L`. -/
noncomputable def locCompTensorIso {𝒳 : Scheme.{u}} (M : InvertibleSheaf 𝒳)
    (F : Γ(M.obj, ⊤)) (L : InvertibleSheaf 𝒳) (𝒬 : 𝒳.Modules) :
    locComp M F (L.obj ⊗ 𝒬) ≅ L.obj ⊗ locComp M F 𝒬 :=
  let g := multSectionMor M F 𝒬
  let p := Abelian.factorThruImage g
  let m := Abelian.image.ι g
  let _ : Epi (L.obj ◁ p) := epi_tensorLeft_invertible L p
  let _ : Mono (L.obj ◁ m) := mono_tensorLeft_invertible L m
  let σ := (α_ M.dual.obj L.obj 𝒬).inv ≫ ((β_ M.dual.obj L.obj).hom ▷ 𝒬) ≫
    (α_ L.obj M.dual.obj 𝒬).hom
  have _ : IsIso σ := inferInstance
  have hfac : multSectionMor M F (L.obj ⊗ 𝒬) =
      (σ ≫ (L.obj ◁ p)) ≫ (L.obj ◁ m) := by
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Abelian.image.fac]
    exact (multSectionMor_tensorLeft_comm M F L 𝒬).symm
  let _ : Epi (σ ≫ (L.obj ◁ p)) := epi_comp _ _
  (eqToIso (congrArg
      (fun k : M.dual.obj ⊗ (L.obj ⊗ 𝒬) ⟶ L.obj ⊗ 𝒬 ↦ Abelian.image k) hfac) :
      locComp M F (L.obj ⊗ 𝒬) ≅
        Abelian.image ((σ ≫ (L.obj ◁ p)) ≫ (L.obj ◁ m))) ≪≫
    abelianImageOfEpiCompMono (σ ≫ (L.obj ◁ p)) (L.obj ◁ m)

theorem valSnapperSheaf_locComp_tensor_invertible_eq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤)) (L : InvertibleSheaf 𝒳)
    (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht𝒬 : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    let R := NormedField.valuationSubring K
    let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : (L.obj ⊗ 𝒬).IsCoherent := isCoherent_tensor_invertible_proj (R := R) L 𝒬
    let _ : (locComp M F (L.obj ⊗ 𝒬)).IsCoherent := isCoherent_locComp M F (L.obj ⊗ 𝒬)
    let _ : (locComp M F 𝒬).IsCoherent := isCoherent_locComp M F 𝒬
    let htLQ := isBaseTorsion_sub_mono_eval (Abelian.image.ι _)
      (isBaseTorsion_tensor_invertible L ht𝒬)
    let htQ := isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬
    valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (L.obj ⊗ 𝒬)) htLQ ℒs =
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F 𝒬) htQ ℒs := by
  intro R _ _ _ _ htLQ htQ
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  have _ : (L.obj ⊗ locComp M F 𝒬).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) L (locComp M F 𝒬)
  have e := locCompTensorIso M F L 𝒬
  have h1 := valSnapperSheaf_congr_iso K 𝒳 (X.varietyDim K) e htLQ
    (isBaseTorsion_tensor_invertible L htQ) ℒs
  have hdim : topologicalKrullDim (specialFiberSupport R (locComp M F 𝒬) :
        Set (specialFiber R 𝒳)) ≤ (X.varietyDim K : WithBot ℕ∞) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le).trans
      (topologicalKrullDim_specialFiber_le K h𝒳
        (specialFiberFst R 𝒳) (IsPullback.of_hasPullback _ _))
  have h2 := valSnapperSheaf_tensor_invertible_eq K 𝒳 L (locComp M F 𝒬) htQ hdim ℒs
  exact h1.trans h2

/-- Independence of the isolating pair `(M, F)` for `valSnapperSheaf` of `locComp M F 𝒬`. -/
theorem valSnapperSheaf_locComp_indep_mf {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (M₁ M₂ : InvertibleSheaf 𝒳) (F₁ : Γ(M₁.obj, ⊤)) (F₂ : Γ(M₂.obj, ⊤))
    (ξ : topSpecialFiberPoints K X 𝒳 h𝒳)
    (hξ₁ : ξ.1 ∈ M₁.obj.nonvanishingLocus F₁)
    (hξ₂ : ξ.1 ∈ M₂.obj.nonvanishingLocus F₂)
    (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht𝒬 : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (hη₁ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M₁ F₁ 𝒬) = 0)
    (hη₂ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M₂ F₂ 𝒬) = 0)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    let R := NormedField.valuationSubring K
    let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : (locComp M₁ F₁ 𝒬).IsCoherent := isCoherent_locComp M₁ F₁ 𝒬
    let _ : (locComp M₂ F₂ 𝒬).IsCoherent := isCoherent_locComp M₂ F₂ 𝒬
    let ht₁ := isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬
    let ht₂ := isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬
    valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M₁ F₁ 𝒬) ht₁ ℒs =
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M₂ F₂ 𝒬) ht₂ ℒs := by
  intro R _ _ _ ht₁ ht₂
  let 𝒬₁ := locComp M₁ F₁ 𝒬
  let 𝒬₂₁ := locComp M₂ F₂ 𝒬₁
  have _ : 𝒬₂₁.IsCoherent := isCoherent_locComp M₂ F₂ 𝒬₁
  have ht₂₁ :=
    isBaseTorsion_sub_mono_eval (Abelian.image.ι (multSectionMor M₂ F₂ 𝒬₁)) ht₁
  have h1 : valSnapperSheaf K 𝒳 (X.varietyDim K) 𝒬₂₁ ht₂₁ ℒs =
      valSnapperSheaf K 𝒳 (X.varietyDim K) 𝒬₁ ht₁ ℒs := by
    refine valSnapperSheaf_congr_of_stalk_bijective h𝒳 ht₂₁ ht₁
      (Abelian.image.ι (multSectionMor M₂ F₂ 𝒬₁)) (fun η ↦ ?_) ℒs
    by_cases hη : η = ξ
    · subst hη; exact stalkMapLinear_locComp_iota_bijective η.1 M₂ F₂ 𝒬₁ hξ₂
    · have _ := stalkMapLinear_locComp_subsingleton η.1 M₁ F₁ 𝒬 (hη₁ η hη)
      have _ := (stalkMapLinear_injective_of_mono η.1
        (Abelian.image.ι (multSectionMor M₂ F₂ 𝒬₁))).subsingleton
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hη₂₁ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M₂ F₂ 𝒬₁) = 0 := fun η hne ↦ by
    have _ := stalkMapLinear_locComp_subsingleton η.1 M₁ F₁ 𝒬 (hη₁ η hne)
    ext z
    exact Subsingleton.elim _ _
  have h2 : valSnapperSheaf K 𝒳 (X.varietyDim K) 𝒬₂₁ ht₂₁ ℒs =
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M₂ F₂ 𝒬) ht₂ ℒs :=
    @valSnapperSheaf_locComp_congr_of_stalk_bijective K _ _ X 𝒳 _ _ _ _ _ _ h𝒳 _
      M₂ F₂ ξ hξ₂ 𝒬₁ 𝒬 _ _ _ _ ht₁ ht𝒬 hη₂₁ hη₂
      (Abelian.image.ι (multSectionMor M₁ F₁ 𝒬))
      (stalkMapLinear_locComp_iota_bijective ξ.1 M₁ F₁ 𝒬 hξ₁) ℒs
  exact h1.symm.trans h2

end CokernelTensorPower

end AlgebraicGeometry.CokernelEval
