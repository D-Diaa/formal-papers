module

public import PaperLib.MeasureTheory.Measure.Atomless
public import PaperLib.MeasureTheory.OptimalTransport.GeometricTangent.Basic

import PaperLib.MeasureTheory.OptimalTransport.GeometricTangent.MonotoneRigidity
import PaperLib.MeasureTheory.OptimalTransport.GeometricTangent.RampApproximation
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.OptimalTransport.Cost.NoCrossing
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Duality.CyclicalMonotonicity

/-!
# One-Dimensional Characterization of the Geometric Tangent Cone

Establishes the explicit real-line atomic–atomless decomposition and proves the Sedjro–Aussedat
characterization of Gigli's geometric tangent cone `MeasureTheory.MeasureField.geometricTangentCone`
for Borel probability measures on `ℝ`.

## Main declarations

- **1D atomic–atomless decomposition**:
  `MeasureTheory.Measure.countable_setOf_measure_singleton_pos_real`,
  `MeasureTheory.Measure.purelyAtomicPart_eq_restrict_pos_singleton_real`,
  `MeasureTheory.Measure.atomlessPart_eq_restrict_zero_singleton_real`,
  `MeasureTheory.Measure.purelyAtomicSupport_ae_eq_pos_singleton_real`.
- **Fiberwise map stability and 1D tangent cone characterization**:
  `MeasureTheory.MeasureField.eLpNorm_sub_le_fieldEDist_of_restrict_eq`,
  `MeasureTheory.MeasureField.mem_geometricTangentCone_iff_real`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. 1D atomic–atomless decomposition -/

namespace MeasureTheory.Measure

/-- For any `SFinite` Borel measure `μ` on `ℝ`, the set `{x | 0 < μ {x}}` is countable. -/
theorem countable_setOf_measure_singleton_pos_real (μ : Measure ℝ) [SFinite μ] :
    Set.Countable {x : ℝ | 0 < μ {x}} := by
  have heq : {x : ℝ | 0 < μ {x}} = {t : ℝ | 0 < μ {a : ℝ | id a = t}} := by ext x; simp
  rw [heq]; exact countable_meas_level_set_pos (μ := μ) measurable_id

/-- For any finite Borel measure `μ` on `ℝ`, `μ.purelyAtomicPart` equals
`μ.restrict {x | 0 < μ {x}}`. -/
theorem purelyAtomicPart_eq_restrict_pos_singleton_real (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.purelyAtomicPart = μ.restrict {x : ℝ | 0 < μ {x}} := by
  let P : Set ℝ := {x : ℝ | 0 < μ {x}}
  have hPm : MeasurableSet P := (countable_setOf_measure_singleton_pos_real μ).measurableSet
  have hpa : IsPurelyAtomic (μ.restrict P) := by
    refine ⟨fun A hA hpos ↦ ?_⟩
    rw [restrict_apply hA] at hpos
    have hcnt : (A ∩ P).Countable :=
      (countable_setOf_measure_singleton_pos_real μ).mono inter_subset_right
    have hex : ∃ x ∈ A ∩ P, 0 < μ {x} := by
      by_contra hno
      push Not at hno
      have h0 : μ (A ∩ P) = 0 := by
        rw [← biUnion_of_singleton (A ∩ P), measure_biUnion_null_iff hcnt]
        intro x hx; exact nonpos_iff_eq_zero.1 (hno x hx)
      exact hpos.ne' h0
    obtain ⟨x, hxAP, _⟩ := hex
    refine ⟨{x}, singleton_subset_iff.2 hxAP.1,
      (isAtom_iff _ _).2 ⟨measurableSet_singleton x, ?_, ?_⟩⟩
    · rwa [restrict_apply (measurableSet_singleton x), singleton_inter_of_mem hxAP.2]
    · intro B hBx _
      rcases subset_singleton_iff_eq.1 hBx with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr rfl
  have hna : IsAtomless (μ.restrict Pᶜ) := by
    refine isAtomless_iff_nullSingletonClass.2 ⟨fun x ↦ ?_⟩
    rw [restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ P
    · simp [hx]
    · have hx0 : μ {x} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hx)
      exact nonpos_iff_eq_zero.1 ((measure_mono inter_subset_left).trans_eq hx0)
  have hadd : μ.restrict P + μ.restrict Pᶜ = μ := restrict_add_restrict_compl hPm
  exact (eq_purelyAtomicPart_and_atomlessPart hadd).1.symm

/-- For any finite Borel measure `μ` on `ℝ`, `μ.atomlessPart` equals
`μ.restrict {x | μ {x} = 0}`. -/
theorem atomlessPart_eq_restrict_zero_singleton_real (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.atomlessPart = μ.restrict {x : ℝ | μ {x} = 0} := by
  let P : Set ℝ := {x : ℝ | 0 < μ {x}}
  have hPm : MeasurableSet P := (countable_setOf_measure_singleton_pos_real μ).measurableSet
  have hPc : Pᶜ = {x : ℝ | μ {x} = 0} := by ext x; simp [P, pos_iff_ne_zero]
  rw [← hPc]
  have hadd : μ.restrict P + μ.restrict Pᶜ = μ := restrict_add_restrict_compl hPm
  have hna : IsAtomless (μ.restrict Pᶜ) := by
    refine isAtomless_iff_nullSingletonClass.2 ⟨fun x ↦ ?_⟩
    rw [restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ P
    · simp [hx]
    · exact nonpos_iff_eq_zero.1 ((measure_mono inter_subset_left).trans_eq
        (nonpos_iff_eq_zero.1 (not_lt.1 hx)))
  have hpa : IsPurelyAtomic (μ.restrict P) := by
    rw [← purelyAtomicPart_eq_restrict_pos_singleton_real μ]
    exact instIsPurelyAtomicPurelyAtomicPart μ
  exact (eq_purelyAtomicPart_and_atomlessPart hadd).2.symm

/-- The purely atomic support `μ.purelyAtomicSupport` of a finite Borel measure on `ℝ` agrees
`μ`-almost everywhere with `{x | 0 < μ {x}}`. -/
theorem purelyAtomicSupport_ae_eq_pos_singleton_real (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.purelyAtomicSupport =ᵐ[μ] {x : ℝ | 0 < μ {x}} := by
  let U := μ.purelyAtomicSupport
  let P : Set ℝ := {x : ℝ | 0 < μ {x}}
  have hUm : MeasurableSet U := measurableSet_purelyAtomicSupport μ
  have hPm : MeasurableSet P := (countable_setOf_measure_singleton_pos_real μ).measurableSet
  have hpa_eq : μ.restrict U = μ.restrict P := by
    rw [← purelyAtomicPart_def, purelyAtomicPart_eq_restrict_pos_singleton_real]
  have h1 : μ (U \ P) = 0 := by
    have := congrArg (· (U \ P)) hpa_eq
    rw [restrict_apply (hUm.diff hPm), restrict_apply (hUm.diff hPm),
      inter_eq_left.2 sdiff_subset,
      show (U \ P) ∩ P = ∅ from by ext x; simp, measure_empty] at this
    exact this
  have h2 : μ (P \ U) = 0 := by
    have := congrArg (· (P \ U)) hpa_eq
    rw [restrict_apply (hPm.diff hUm), restrict_apply (hPm.diff hUm),
      show (P \ U) ∩ U = ∅ from by ext x; simp,
      inter_eq_left.2 sdiff_subset, measure_empty] at this
    exact this.symm
  refine ae_iff.2 ?_
  have hdiff : {a : ℝ | ¬ (a ∈ μ.purelyAtomicSupport ↔ a ∈ P)} ⊆ (U \ P) ∪ (P \ U) :=
    fun x _ ↦ by by_cases hxU : x ∈ U <;> by_cases hxP : x ∈ P <;> simp_all [U]
  exact measure_mono_null hdiff (measure_union_null h1 h2)

end MeasureTheory.Measure

/-! ### 2. Forward cone inclusion -/

namespace MeasureTheory.MeasureField

private lemma ae_snd_eq_of_restrict_eq_map {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ξ : MeasureField μ} {f : ℝ → ℝ} (hf : Measurable f)
    (hres : (ξ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ) =
      μ.atomlessPart.map (fun x ↦ (x, f x))) :
    ∀ᵐ p : ℝ × ℝ ∂((ξ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ)),
      p.2 = f p.1 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 = f p.1}ᶜ :=
    (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)).compl
  refine ae_iff.2 ?_
  change (ξ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ)
    {p : ℝ × ℝ | p.2 = f p.1}ᶜ = 0
  rw [hres, Measure.map_apply (measurable_id'.prodMk hf) hmeas]
  have hemp : (fun x ↦ (x, f x)) ⁻¹' {p : ℝ × ℝ | p.2 = f p.1}ᶜ = ∅ := by ext x; simp
  rw [hemp, measure_empty]

/-- Fiberwise stability of diffuse map representations under `W_μ`: if `ξ₁` and `ξ₂` restrict on
the atomless support to `f₁` and `f₂`, then `‖f₁ - f₂‖_{L²(μ^d)} ≤ W_μ(ξ₁, ξ₂)`. -/
theorem eLpNorm_sub_le_fieldEDist_of_restrict_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ξ₁ ξ₂ : MeasureField μ} {f₁ f₂ : ℝ → ℝ} (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (h₁ : (ξ₁ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ) =
      μ.atomlessPart.map (fun x ↦ (x, f₁ x)))
    (h₂ : (ξ₂ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ) =
      μ.atomlessPart.map (fun x ↦ (x, f₂ x))) :
    eLpNorm (f₁ - f₂) 2 μ.atomlessPart ≤ fieldEDist ξ₁ ξ₂ := by
  refine le_fieldEDist fun η hη ↦ ?_
  have _ : IsProbabilityMeasure η := hη.isProbabilityMeasure
  obtain ⟨hη1, hη2⟩ := (isFieldCoupling_def η ξ₁ ξ₂).1 hη
  let Pc := μ.purelyAtomicSupportᶜ
  have hPcm : MeasurableSet Pc := (Measure.measurableSet_purelyAtomicSupport μ).compl
  let ηd := η.restrict (Pc ×ˢ univ)
  let f₁_proj : ℝ × ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2.1)
  let f₂_proj : ℝ × ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2.2)
  have hm1 : Measurable f₁_proj := measurable_fst.prodMk measurable_snd.fst
  have hm2 : Measurable f₂_proj := measurable_fst.prodMk measurable_snd.snd
  have hmap1 : ηd.map f₁_proj = (ξ₁ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ) := by
    ext E hE
    rw [Measure.map_apply hm1 hE, Measure.restrict_apply (hm1 hE),
      Measure.restrict_apply hE, ← hη1, Measure.map_apply hm1 (hE.inter (hPcm.prod .univ))]
    congr 1
  have hmap2 : ηd.map f₂_proj = (ξ₂ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ) := by
    ext E hE
    rw [Measure.map_apply hm2 hE, Measure.restrict_apply (hm2 hE),
      Measure.restrict_apply hE, ← hη2, Measure.map_apply hm2 (hE.inter (hPcm.prod .univ))]
    congr 1
  have hae1 : ∀ᵐ w : ℝ × ℝ × ℝ ∂ηd, w.2.1 = f₁ w.1 :=
    (ae_map_iff hm1.aemeasurable
      (measurableSet_eq_fun measurable_snd (hf₁m.comp measurable_fst))).1
      (hmap1 ▸ ae_snd_eq_of_restrict_eq_map hf₁m h₁)
  have hae2 : ∀ᵐ w : ℝ × ℝ × ℝ ∂ηd, w.2.2 = f₂ w.1 :=
    (ae_map_iff hm2.aemeasurable
      (measurableSet_eq_fun measurable_snd (hf₂m.comp measurable_fst))).1
      (hmap2 ▸ ae_snd_eq_of_restrict_eq_map hf₂m h₂)
  have hfst : ηd.map Prod.fst = μ.atomlessPart := by
    ext B hB
    rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
      Measure.atomlessPart_apply hB]
    have heq : (Prod.fst : ℝ × ℝ × ℝ → ℝ) ⁻¹' B ∩ (Pc ×ˢ univ) =
        f₁_proj ⁻¹' ((B ∩ Pc) ×ˢ univ) := by
      ext w; simp [f₁_proj, and_comm]
    rw [heq, ← Measure.map_apply hm1 ((hB.inter hPcm).prod .univ), hη1]
    have hpre : (B ∩ Pc) ×ˢ (univ : Set ℝ) = Prod.fst ⁻¹' (B ∩ Pc) := by ext p; simp
    rw [hpre, ← Measure.map_apply measurable_fst (hB.inter hPcm), ξ₁.map_fst]
  calc
    eLpNorm (f₁ - f₂) 2 μ.atomlessPart
      = eLpNorm (fun w : ℝ × ℝ × ℝ ↦ f₁ w.1 - f₂ w.1) 2 ηd := by
          rw [← hfst, eLpNorm_map_measure (hf₁m.sub hf₂m).aestronglyMeasurable
            measurable_fst.aemeasurable]; rfl
    _ = eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.1 w.2.2) 2 ηd := by
          refine eLpNorm_congr_eNorm_ae ((hf₁m.sub hf₂m).comp measurable_fst).aestronglyMeasurable
            (by fun_prop) ?_
          filter_upwards [hae1, hae2] with w hw1 hw2
          simp [hw1, hw2, eDist_eq_eNorm_sub]
    _ ≤ eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.1 w.2.2) 2 η := eLpNorm_restrict_le _ _ _ _

private def extractDiracKernelValue (κ : ProbabilityTheory.Kernel ℝ ℝ) (x : ℝ) : ℝ :=
  (⨆ q : ℚ, if κ x (Iio (q : ℝ)) < 1 / 2 then ((q : ℝ) : EReal) else ⊥).toReal

private lemma measurable_extractDiracKernelValue (κ : ProbabilityTheory.Kernel ℝ ℝ) :
    Measurable (extractDiracKernelValue κ) := by
  refine measurable_ereal_toReal.comp (Measurable.iSup fun q ↦ ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt (κ.measurable_coe measurableSet_Iio) measurable_const

private lemma extractDiracKernelValue_eq_of_eq_dirac {κ : ProbabilityTheory.Kernel ℝ ℝ}
    {x y : ℝ} (hκ : κ x = Measure.dirac y) :
    extractDiracKernelValue κ x = y := by
  dsimp only [extractDiracKernelValue]
  have hsup : (⨆ q : ℚ, if κ x (Iio (q : ℝ)) < 1 / 2 then ((q : ℝ) : EReal) else ⊥) =
      (y : EReal) := by
    refine le_antisymm (iSup_le fun q ↦ ?_) ?_
    · split_ifs with h
      · exact EReal.coe_le_coe_iff.2 (not_lt.1 fun hlt ↦ by
          rw [hκ, Measure.dirac_apply_of_mem hlt] at h; norm_num at h)
      · exact bot_le
    · refine le_of_forall_lt fun z hz ↦ ?_
      have hzq : ∃ q : ℚ, z < ((q : ℝ) : EReal) ∧ (q : ℝ) < y := by
        rcases eq_or_ne z ⊥ with rfl | hzbot
        · obtain ⟨q, hq⟩ := exists_rat_lt y
          exact ⟨q, EReal.bot_lt_coe q, hq⟩
        · have hz_eq : ((z.toReal : ℝ) : EReal) = z := EReal.coe_toReal hz.ne_top hzbot
          have hzlt : z.toReal < y := EReal.coe_lt_coe_iff.1 (hz_eq.symm ▸ hz)
          obtain ⟨q, h1, h2⟩ := exists_rat_btwn hzlt
          exact ⟨q, hz_eq ▸ EReal.coe_lt_coe_iff.2 h1, h2⟩
      obtain ⟨q, hzq, hqy⟩ := hzq
      refine lt_of_lt_of_le hzq (le_iSup_of_le q ?_)
      have hnot : y ∉ Iio (q : ℝ) := not_lt.2 hqy.le
      rw [hκ, Measure.dirac_apply' y measurableSet_Iio, indicator_of_notMem hnot]
      norm_num
  rw [hsup, EReal.toReal_coe]

private lemma exists_memLp_atomlessPart_of_isOptimalCoupling {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (ζ : MeasureField μ)
    (hopt : IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      ((ζ : Measure (ℝ × ℝ)).map fun p ↦ (p.1, p.1 + p.2)) μ (exp 1 ζ)) :
    ∃ f : ℝ → ℝ, Measurable f ∧ MemLp f 2 μ.atomlessPart ∧
      (ζ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ) =
        μ.atomlessPart.map (fun x ↦ (x, f x)) := by
  have _ : IsProbabilityMeasure (exp 1 ζ) := instIsProbabilityMeasureExp 1 ζ
  let π₀ : Measure (ℝ × ℝ) := (ζ : Measure (ℝ × ℝ)).map fun p ↦ (p.1, p.1 + p.2)
  have hfin : ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π₀ ≠ ∞ := by
    have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
    have hm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ edist z.1 z.2) π₀ :=
      measurable_edist.aestronglyMeasurable
    have hlp : eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 2 π₀ ≠ ∞ := by
      have hm_map : Measurable fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2) :=
        measurable_fst.prodMk (measurable_fst.add measurable_snd)
      dsimp only [π₀]
      rw [eLpNorm_map_measure hm hm_map.aemeasurable]
      have heq : ((fun z : ℝ × ℝ ↦ edist z.1 z.2) ∘ fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) =
          fun p : ℝ × ℝ ↦ ‖p.2‖ₑ := funext fun p ↦ by simp [eDist_eq_eNorm_sub]
      rw [heq]
      have hnorm : eLpNorm (fun p : ℝ × ℝ ↦ ‖p.2‖ₑ) 2 (ζ : Measure (ℝ × ℝ)) =
          eLpNorm (Prod.snd : ℝ × ℝ → ℝ) 2 (ζ : Measure (ℝ × ℝ)) :=
        eLpNorm_congr_eNorm_ae (by fun_prop) measurable_snd.aestronglyMeasurable
          (.of_forall fun p ↦ by simp)
      rw [hnorm]; exact (ζ.memLp_snd.eLpNorm_lt_top).ne
    have hpow := ENNReal.rpow_ne_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2) hlp
    rwa [h2, eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hm.aemeasurable,
      ENNReal.toReal_ofNat] at hpow
  have hc_lsc : LowerSemicontinuous fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ) := by
    have hcont : Continuous fun z : ℝ × ℝ ↦ ENNReal.ofReal (dist z.1 z.2 ^ (2 : ℝ)) :=
      ENNReal.continuous_ofReal.comp (continuous_dist.rpow_const fun _ ↦ Or.inr zero_le_two)
    have heq : (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) =
        fun z : ℝ × ℝ ↦ ENNReal.ofReal (dist z.1 z.2 ^ (2 : ℝ)) := funext fun z ↦ by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two]
    rw [heq]; exact hcont.lowerSemicontinuous
  obtain ⟨S, _, hScyc, hS0⟩ :=
    hopt.exists_isCyclicallyMonotone_of_lowerSemicontinuous hc_lsc (hopt.lintegral_eq ▸ hfin)
  have hSae : ∀ᵐ z ∂π₀, z ∈ S := ae_iff.2 hS0
  have hSmono : ∀ ⦃q₁ q₂ : ℝ × ℝ⦄, q₁ ∈ S → q₂ ∈ S → q₁.1 < q₂.1 → q₁.2 ≤ q₂.2 := by
    intro q₁ q₂ h₁ h₂ hx
    by_contra hy
    have hylt : q₂.2 < q₁.2 := lt_of_not_ge hy
    have hden : 0 < (q₂.1 - q₁.1) + (q₁.2 - q₂.2) := add_pos (sub_pos.2 hx) (sub_pos.2 hylt)
    let t : ℝ := (q₂.1 - q₁.1) / ((q₂.1 - q₁.1) + (q₁.2 - q₂.2))
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.2 hx) hden,
      (div_lt_one hden).2 (lt_add_of_pos_right _ (sub_pos.2 hylt))⟩
    have hmeet : (1 - t) • q₁.1 + t • q₁.2 = (1 - t) • q₂.1 + t • q₂.2 := by
      dsimp only [t, smul_eq_mul]; field_simp [hden.ne']; ring
    have hswap := hScyc.add_le_add_swap h₁ h₂
    simp only [edist_dist, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two] at hswap
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hswap
    exact hx.ne (eq_and_eq_of_smul_add_smul_eq one_lt_two ht
      (by simpa only [Real.norm_eq_abs] using hswap) hmeet).1
  let C : Set ℝ := {x : ℝ | ¬ {y : ℝ | (x, y) ∈ S}.Subsingleton}
  have hCcnt : C.Countable := by
    have hinj : ∃ q : C → ℚ, Function.Injective q := by
      have hpick : ∀ x : C, ∃ q : ℚ, ∃ y₁ y₂ : ℝ,
          (x.1, y₁) ∈ S ∧ (x.1, y₂) ∈ S ∧ y₁ < (q : ℝ) ∧ (q : ℝ) < y₂ := fun ⟨x, hx⟩ ↦ by
        change ¬ {y : ℝ | (x, y) ∈ S}.Subsingleton at hx
        simp only [Set.Subsingleton, not_forall] at hx
        obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hx
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt; exact ⟨q, y₁, y₂, hy₁, hy₂, hq1, hq2⟩
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt; exact ⟨q, y₂, y₁, hy₂, hy₁, hq1, hq2⟩
      choose q y₁ y₂ hy₁ hy₂ hq1 hq2 using hpick
      refine ⟨q, fun x₁ x₂ hqeq ↦ ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hne) with hx | hx
      · have hle := hSmono (hy₂ x₁) (hy₁ x₂) hx
        have : (q x₁ : ℝ) < (q x₂ : ℝ) := lt_of_lt_of_le (hq2 x₁) (hle.trans (hq1 x₂).le)
        rw [hqeq] at this; exact lt_irrefl _ this
      · have hle := hSmono (hy₂ x₂) (hy₁ x₁) hx
        have : (q x₂ : ℝ) < (q x₁ : ℝ) := lt_of_lt_of_le (hq2 x₂) (hle.trans (hq1 x₁).le)
        rw [hqeq] at this; exact lt_irrefl _ this
    obtain ⟨q, hqinj⟩ := hinj
    have hcnt_type : Countable C :=
      Function.Injective.countable (f := fun x ↦ Encodable.encode (q x))
        (Encodable.encode_injective.comp hqinj)
    exact Set.countable_coe_iff.1 hcnt_type
  have hCnull : μ.atomlessPart C = 0 := hCcnt.measure_zero _
  let κ := π₀.condKernel
  have hae_comp : ∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), (x, y) ∈ S := by
    have hcomp : μ ⊗ₘ κ = π₀ := hopt.toIsCoupling.compProd_condKernel
    rw [← hcomp] at hSae
    exact Measure.ae_ae_of_ae_compProd hSae
  have hae_d : ∀ᵐ x ∂μ.atomlessPart, ∀ᵐ y ∂(κ x), (x, y) ∈ S := by
    rw [Measure.atomlessPart_def]; exact ae_restrict_of_ae hae_comp
  have hCae : ∀ᵐ x ∂μ.atomlessPart, {y : ℝ | (x, y) ∈ S}.Subsingleton :=
    ae_iff.2 (by simpa [C] using hCnull)
  let g := extractDiracKernelValue κ
  have hgm : Measurable g := measurable_extractDiracKernelValue κ
  have hae_dirac : ∀ᵐ x ∂μ.atomlessPart, κ x = Measure.dirac (g x) := by
    filter_upwards [hae_d, hCae] with x hx hsub
    obtain ⟨y, hy⟩ := hx.exists
    have hfinset : ∀ᵐ y' ∂(κ x), y' ∈ ({y} : Finset ℝ) :=
      hx.mono fun y' hy' ↦ Finset.mem_singleton.2 (hsub hy' hy)
    rw [Measure.ae_mem_finset_iff, Finset.sum_singleton] at hfinset
    have hy1 : κ x {y} = 1 := by
      simpa using (congrArg (fun m : Measure ℝ ↦ m univ) hfinset).symm
    have hκdir : κ x = Measure.dirac y := by rw [hfinset, hy1, one_smul]
    change κ x = Measure.dirac (extractDiracKernelValue κ x)
    rw [hκdir, extractDiracKernelValue_eq_of_eq_dirac hκdir]
  let Pc := μ.purelyAtomicSupportᶜ
  have hPcm : MeasurableSet Pc := (Measure.measurableSet_purelyAtomicSupport μ).compl
  have hπ₀res : π₀.restrict (Pc ×ˢ univ) = μ.atomlessPart.map (fun x ↦ (x, g x)) := by
    ext E hE
    have hcomp : μ ⊗ₘ κ = π₀ := hopt.toIsCoupling.compProd_condKernel
    rw [Measure.restrict_apply hE, ← hcomp,
      Measure.compProd_apply (hE.inter (hPcm.prod .univ)),
      Measure.map_apply (measurable_id'.prodMk hgm) hE]
    have hind : (fun x : ℝ ↦ κ x (Prod.mk x ⁻¹' (E ∩ (Pc ×ˢ univ)))) =
        Pc.indicator (fun x ↦ κ x (Prod.mk x ⁻¹' E)) := funext fun x ↦ by
      by_cases hx : x ∈ Pc
      · simp only [indicator_of_mem hx]; congr 1; ext y; simp [hx]
      · simp only [indicator_of_notMem hx]
        have hemp : Prod.mk x ⁻¹' (E ∩ (Pc ×ˢ univ)) = ∅ := by ext y; simp [hx]
        rw [hemp, measure_empty]
    rw [hind, lintegral_indicator hPcm, ← Measure.atomlessPart_def]
    have hl : ∫⁻ x, κ x (Prod.mk x ⁻¹' E) ∂μ.atomlessPart =
        ∫⁻ x, (Measure.dirac (g x)) (Prod.mk x ⁻¹' E) ∂μ.atomlessPart :=
      lintegral_congr_ae (hae_dirac.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hl]
    have hdir : (fun x : ℝ ↦ (Measure.dirac (g x)) (Prod.mk x ⁻¹' E)) =
        ((fun x ↦ (x, g x)) ⁻¹' E).indicator (1 : ℝ → ℝ≥0∞) := funext fun x ↦ by
      rw [Measure.dirac_apply' _ (hE.preimage measurable_prodMk_left)]; rfl
    change ∫⁻ x, (Measure.dirac (g x)) (Prod.mk x ⁻¹' E) ∂μ.atomlessPart = _
    rw [hdir, lintegral_indicator_one ((measurable_id'.prodMk hgm) hE)]
  let f : ℝ → ℝ := fun x ↦ g x - x
  have hfm : Measurable f := hgm.sub measurable_id
  have hinv_π₀ : (π₀.restrict (Pc ×ˢ univ)).map (fun z : ℝ × ℝ ↦ (z.1, z.2 - z.1)) =
      (ζ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ) := by
    ext E hE
    have hinv_m : Measurable fun z : ℝ × ℝ ↦ (z.1, z.2 - z.1) :=
      measurable_fst.prodMk (measurable_snd.sub measurable_fst)
    have hfwd_m : Measurable fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2) :=
      measurable_fst.prodMk (measurable_fst.add measurable_snd)
    rw [Measure.map_apply hinv_m hE, Measure.restrict_apply (hinv_m hE),
      Measure.restrict_apply hE]
    dsimp only [π₀]
    rw [Measure.map_apply hfwd_m ((hinv_m hE).inter (hPcm.prod .univ))]
    congr 1; ext p; simp
  have hζres : (ζ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ) =
      μ.atomlessPart.map (fun x ↦ (x, f x)) := by
    have hcomp_map : ((fun z : ℝ × ℝ ↦ (z.1, z.2 - z.1)) ∘ fun x : ℝ ↦ (x, g x)) =
        fun x ↦ (x, f x) := rfl
    rw [← hinv_π₀, hπ₀res, Measure.map_map (by fun_prop) (measurable_id'.prodMk hgm), hcomp_map]
  have hfL2 : MemLp f 2 μ.atomlessPart := by
    have hmem_snd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 ((ζ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ)) :=
      ζ.memLp_snd.restrict _
    rwa [hζres, memLp_map_measure_iff measurable_snd.aestronglyMeasurable
      (measurable_id'.prodMk hfm).aemeasurable] at hmem_snd
  exact ⟨f, hfm, hfL2, hζres⟩

private lemma eLpNorm_edist_eq_zero_of_seq_approx {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ξ : MeasureField μ) (ξseq : ℕ → MeasureField μ)
    (hξdist : ∀ n : ℕ, dist ξ (ξseq n) < 1 / ((n : ℝ) + 1))
    (fseq : ℕ → ℝ → ℝ) (hfmseq : ∀ n, Measurable (fseq n))
    (hfL2seq : ∀ n, MemLp (fseq n) 2 μ.atomlessPart)
    (hresseq : ∀ n, (ξseq n : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ) =
      μ.atomlessPart.map (fun x ↦ (x, fseq n x)))
    {F : Lp ℝ 2 μ.atomlessPart}
    (hFtend : Tendsto (fun n ↦ (hfL2seq n).toLp (fseq n)) atTop (𝓝 F)) :
    eLpNorm (fun p : ℝ × ℝ ↦ edist p.2 ((F : ℝ → ℝ) p.1)) 2
      ((ξ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ)) = 0 := by
  let f : ℝ → ℝ := F
  have hfm : Measurable f := (Lp.stronglyMeasurable F).measurable
  let Fseq : ℕ → Lp ℝ 2 μ.atomlessPart := fun n ↦ (hfL2seq n).toLp (fseq n)
  let Pc := μ.purelyAtomicSupportᶜ
  have hPcm : MeasurableSet Pc := (Measure.measurableSet_purelyAtomicSupport μ).compl
  have hc_tend : Tendsto (fun _ : ℕ ↦ eLpNorm (fun p : ℝ × ℝ ↦ edist p.2 (f p.1)) 2
      ((ξ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ))) atTop
      (𝓝 (eLpNorm (fun p : ℝ × ℝ ↦ edist p.2 (f p.1)) 2
        ((ξ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ)))) := tendsto_const_nhds
  refine le_antisymm (le_of_tendsto_of_tendsto' hc_tend
    (g := fun n : ℕ ↦ ENNReal.ofReal (dist (Fseq n) F) + fieldEDist (ξseq n) ξ +
      ENNReal.ofReal (1 / ((n : ℝ) + 1))) ?_ fun n ↦ ?_) bot_le
  · have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (dist (Fseq n) F)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.1 hFtend)
    have h2 : Tendsto (fun n : ℕ ↦ fieldEDist (ξseq n) ξ) atTop (𝓝 0) := by
      have hdt : Tendsto (fun n : ℕ ↦ dist (ξseq n) ξ) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (fun _ ↦ dist_nonneg) fun n ↦ by rw [dist_comm]; exact (hξdist n).le
      have heq : (fun n : ℕ ↦ fieldEDist (ξseq n) ξ) =
          fun n ↦ ENNReal.ofReal (dist (ξseq n) ξ) := funext fun n ↦ by
        rw [dist_eq_fieldDist, fieldDist_def, ENNReal.ofReal_toReal (fieldEDist_ne_top _ _)]
      rw [heq, ← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal hdt
    have h3 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using (h1.add h2).add h3
  · have hlt : fieldEDist (ξseq n) ξ <
        fieldEDist (ξseq n) ξ + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.lt_add_right (fieldEDist_ne_top _ _)
        (ENNReal.ofReal_pos.2 Nat.one_div_pos_of_nat).ne'
    obtain ⟨η, hη, hηlt⟩ := fieldEDist_lt_iff.1 hlt
    have _ : IsProbabilityMeasure η := hη.isProbabilityMeasure
    obtain ⟨hη1, hη2⟩ := (isFieldCoupling_def η (ξseq n) ξ).1 hη
    let ηd := η.restrict (Pc ×ˢ univ)
    let f₁_proj : ℝ × ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2.1)
    let f₂_proj : ℝ × ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2.2)
    have hm1 : Measurable f₁_proj := measurable_fst.prodMk measurable_snd.fst
    have hm2 : Measurable f₂_proj := measurable_fst.prodMk measurable_snd.snd
    have hmap1 : ηd.map f₁_proj =
        (ξseq n : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ) := by
      ext E hE
      rw [Measure.map_apply hm1 hE, Measure.restrict_apply (hm1 hE),
        Measure.restrict_apply hE, ← hη1, Measure.map_apply hm1 (hE.inter (hPcm.prod .univ))]
      congr 1
    have hmap2 : ηd.map f₂_proj =
        (ξ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ) := by
      ext E hE
      rw [Measure.map_apply hm2 hE, Measure.restrict_apply (hm2 hE),
        Measure.restrict_apply hE, ← hη2, Measure.map_apply hm2 (hE.inter (hPcm.prod .univ))]
      congr 1
    have hae1 : ∀ᵐ w : ℝ × ℝ × ℝ ∂ηd, w.2.1 = fseq n w.1 :=
      (ae_map_iff hm1.aemeasurable
        (measurableSet_eq_fun measurable_snd ((hfmseq n).comp measurable_fst))).1
        (hmap1 ▸ ae_snd_eq_of_restrict_eq_map (hfmseq n) (hresseq n))
    have hfst : ηd.map Prod.fst = μ.atomlessPart := by
      ext B hB
      rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
        Measure.atomlessPart_apply hB]
      have heq : (Prod.fst : ℝ × ℝ × ℝ → ℝ) ⁻¹' B ∩ (Pc ×ˢ univ) =
          f₂_proj ⁻¹' ((B ∩ Pc) ×ˢ univ) := by
        ext w; simp [f₂_proj, and_comm]
      rw [heq, ← Measure.map_apply hm2 ((hB.inter hPcm).prod .univ), hη2]
      have hpre : (B ∩ Pc) ×ˢ (univ : Set ℝ) = Prod.fst ⁻¹' (B ∩ Pc) := by ext p; simp
      rw [hpre, ← Measure.map_apply measurable_fst (hB.inter hPcm), ξ.map_fst]
    have htri : eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.2 (f w.1)) 2 ηd ≤
        eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.2 w.2.1) 2 ηd +
          eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.1 (f w.1)) 2 ηd := by
      refine (eLpNorm_mono_eNorm (by fun_prop) fun w ↦ ?_).trans
        (eLpNorm_add_le (f := fun w : ℝ × ℝ × ℝ ↦ edist w.2.2 w.2.1)
          (g := fun w : ℝ × ℝ × ℝ ↦ edist w.2.1 (f w.1)) one_le_two)
      simpa [eNorm_eq_self, Pi.add_apply] using edist_triangle w.2.2 w.2.1 (f w.1)
    have hLHS : eLpNorm (fun p : ℝ × ℝ ↦ edist p.2 (f p.1)) 2
        ((ξ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ)) =
        eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.2 (f w.1)) 2 ηd := by
      rw [← hmap2, eLpNorm_map_measure (by fun_prop) hm2.aemeasurable]; rfl
    have hT1 : eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.2 w.2.1) 2 ηd ≤
        fieldEDist (ξseq n) ξ + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      have hc : eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.2 w.2.1) 2 ηd =
          eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.1 w.2.2) 2 ηd :=
        eLpNorm_congr_ae (.of_forall fun w ↦ edist_comm _ _)
      rw [hc]
      exact (eLpNorm_restrict_le _ _ _ _).trans hηlt.le
    have hT2 : eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.1 (f w.1)) 2 ηd =
        ENNReal.ofReal (dist (Fseq n) F) := by
      have hc : eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.1 (f w.1)) 2 ηd =
          eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist (fseq n w.1) (f w.1)) 2 ηd :=
        eLpNorm_congr_ae (hae1.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw])
      have hmap_lp : eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist (fseq n w.1) (f w.1)) 2 ηd =
          eLpNorm (fun x : ℝ ↦ edist (fseq n x) (f x)) 2 μ.atomlessPart := by
        rw [← hfst, eLpNorm_map_measure (by fun_prop) measurable_fst.aemeasurable]; rfl
      rw [hc, hmap_lp, ← edist_dist, Lp.edist_def]
      refine eLpNorm_congr_eNorm_ae ((hfmseq n).edist hfm).aestronglyMeasurable
        ((Lp.aestronglyMeasurable (Fseq n)).sub (Lp.aestronglyMeasurable F)) ?_
      filter_upwards [(hfL2seq n).coeFn_toLp] with x hx
      dsimp only [Fseq, f] at hx ⊢
      rw [eDist_eq_eNorm_sub, eNorm_eq_self, Pi.sub_apply, hx]
    rw [hLHS]; refine htri.trans ?_
    calc
      eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.2 w.2.1) 2 ηd +
          eLpNorm (fun w : ℝ × ℝ × ℝ ↦ edist w.2.1 (f w.1)) 2 ηd
        ≤ (fieldEDist (ξseq n) ξ + ENNReal.ofReal (1 / ((n : ℝ) + 1))) +
            ENNReal.ofReal (dist (Fseq n) F) := add_le_add hT1 hT2.le
      _ = ENNReal.ofReal (dist (Fseq n) F) + fieldEDist (ξseq n) ξ +
            ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by ring

private lemma mem_geometricTangentCone_imp_exists_memLp_atomlessPart_real {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {ξ : MeasureField μ} (hξ : ξ ∈ geometricTangentCone μ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ MemLp f 2 μ.atomlessPart ∧
      (ξ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ) =
        μ.atomlessPart.map (fun x ↦ (x, f x)) := by
  let S_gen : Set (MeasureField μ) :=
    {ξ₀ : MeasureField μ | ∃ (c : ℝ) (ζ : MeasureField μ), 0 ≤ c ∧ ξ₀ = c • ζ ∧
      IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
        ((ζ : Measure (ℝ × ℝ)).map fun p ↦ (p.1, p.1 + p.2)) μ (exp 1 ζ)}
  have hS_gen : ∀ ξ₀ ∈ S_gen, ∃ f : ℝ → ℝ, Measurable f ∧ MemLp f 2 μ.atomlessPart ∧
      (ξ₀ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ) =
        μ.atomlessPart.map (fun x ↦ (x, f x)) := by
    rintro ξ₀ ⟨c, ζ, _, rfl, hopt⟩
    obtain ⟨g, hgm, hgL2, hres⟩ := exists_memLp_atomlessPart_of_isOptimalCoupling ζ hopt
    refine ⟨fun x ↦ c * g x, hgm.const_mul c, hgL2.const_mul c, ?_⟩
    ext E hE
    have hsm_m : Measurable fun p : ℝ × ℝ ↦ (p.1, c • p.2) :=
      measurable_fst.prodMk (measurable_snd.const_smul c)
    rw [Measure.restrict_apply hE, coe_smul,
      Measure.map_apply hsm_m (hE.inter ((Measure.measurableSet_purelyAtomicSupport μ).compl.prod
        .univ)),
      Measure.map_apply (measurable_id'.prodMk (hgm.const_mul c)) hE]
    have hpre : (fun p : ℝ × ℝ ↦ (p.1, c • p.2)) ⁻¹'
          (E ∩ (μ.purelyAtomicSupportᶜ ×ˢ univ)) =
        ((fun p : ℝ × ℝ ↦ (p.1, c • p.2)) ⁻¹' E) ∩ (μ.purelyAtomicSupportᶜ ×ˢ univ) := by
      ext p; simp
    rw [hpre, ← Measure.restrict_apply (hsm_m hE), hres,
      Measure.map_apply (measurable_id'.prodMk hgm) (hsm_m hE)]
    rfl
  have hseq : ∀ n : ℕ, ∃ ξₙ ∈ S_gen, dist ξ ξₙ < 1 / ((n : ℝ) + 1) := fun n ↦
    Metric.mem_closure_iff.1 ((mem_geometricTangentCone_iff).1 hξ)
      (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose ξseq hξmem hξdist using hseq
  choose fseq hfmseq hfL2seq hresseq using fun n ↦ hS_gen (ξseq n) (hξmem n)
  let Fseq : ℕ → Lp ℝ 2 μ.atomlessPart := fun n ↦ (hfL2seq n).toLp (fseq n)
  have hFcauchy : CauchySeq Fseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist_mn : dist (ξseq m) (ξseq n) < ε := by
      have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      calc dist (ξseq m) (ξseq n) ≤ dist (ξseq m) ξ + dist ξ (ξseq n) := dist_triangle _ _ _
        _ = dist ξ (ξseq m) + dist ξ (ξseq n) := by rw [dist_comm (ξseq m) ξ]
        _ < 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add (hξdist m) (hξdist n)
        _ ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_le_add hm1 hn1
        _ < ε / 2 + ε / 2 := add_lt_add hN hN
        _ = ε := add_halves ε
    have hlp_le : eLpNorm (fseq m - fseq n) 2 μ.atomlessPart ≤ fieldEDist (ξseq m) (ξseq n) :=
      eLpNorm_sub_le_fieldEDist_of_restrict_eq (hfmseq m) (hfmseq n) (hresseq m) (hresseq n)
    have hF_le : dist (Fseq m) (Fseq n) ≤ dist (ξseq m) (ξseq n) := by
      rw [Lp.dist_def, dist_eq_fieldDist, fieldDist_def, eLpNorm_congr_ae
        ((hfL2seq m).coeFn_toLp.sub (hfL2seq n).coeFn_toLp)]
      exact ENNReal.toReal_mono (fieldEDist_ne_top _ _) hlp_le
    exact hF_le.trans_lt hdist_mn
  obtain ⟨F, hFtend⟩ := cauchySeq_tendsto_of_complete hFcauchy
  let f : ℝ → ℝ := F
  have hfm : Measurable f := (Lp.stronglyMeasurable F).measurable
  have hzero_lp := eLpNorm_edist_eq_zero_of_seq_approx ξ ξseq hξdist fseq hfmseq hfL2seq hresseq
    hFtend
  let Pc := μ.purelyAtomicSupportᶜ
  have hPcm : MeasurableSet Pc := (Measure.measurableSet_purelyAtomicSupport μ).compl
  have hae_eq : ∀ᵐ p : ℝ × ℝ ∂((ξ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ)), p.2 = f p.1 := by
    have h0 := (eLpNorm_eq_zero_iff two_ne_zero).1 hzero_lp
    exact h0.mono fun p hp ↦ edist_eq_zero.1 hp
  have hres : (ξ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ) =
      μ.atomlessPart.map (fun x ↦ (x, f x)) := by
    have h1 : (ξ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ) =
        ((ξ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ)).map (fun p : ℝ × ℝ ↦ (p.1, f p.1)) := by
      symm
      refine (Measure.map_congr (hae_eq.mono fun p hp ↦ ?_)).trans Measure.map_id
      ext <;> [rfl; exact hp.symm]
    have hfst_ξ : ((ξ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ)).map Prod.fst = μ.atomlessPart := by
      ext B hB
      rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
        Measure.atomlessPart_apply hB]
      have heq : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' B ∩ (Pc ×ˢ univ) =
          (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' (B ∩ Pc) := by
        ext p; simp [and_comm]
      rw [heq, ← Measure.map_apply measurable_fst (hB.inter hPcm), ξ.map_fst]
    rw [h1, show (fun p : ℝ × ℝ ↦ (p.1, f p.1)) = (fun x ↦ (x, f x)) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_id'.prodMk hfm) measurable_fst, hfst_ξ]
  exact ⟨f, hfm, Lp.memLp F, hres⟩

/-! ### 3. Backward cone inclusion and full characterization -/

private lemma exists_finset_pos_singleton_exhaust (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ξ : MeasureField μ) {R : ℝ} {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ {x : ℝ | 0 < μ {x}} ∧
      eLpNorm (fun p : ℝ × ℝ ↦ p.2) 2
        ((ξ : Measure (ℝ × ℝ)).restrict (({x : ℝ | 0 < μ {x}} \ (F : Set ℝ)) ×ˢ univ)) < δ ∧
      ENNReal.ofReal R * (μ ({x : ℝ | 0 < μ {x}} \ (F : Set ℝ))) ^ ((2 : ℝ)⁻¹) < δ := by
  let P₀ : Set ℝ := {x : ℝ | 0 < μ {x}}
  have hP₀cnt : P₀.Countable := Measure.countable_setOf_measure_singleton_pos_real μ
  rcases P₀.eq_empty_or_nonempty with hP₀e | hP₀ne
  · refine ⟨∅, by simp [P₀, hP₀e], ?_, ?_⟩
    · change eLpNorm (fun p : ℝ × ℝ ↦ p.2) 2
        ((ξ : Measure (ℝ × ℝ)).restrict ((P₀ \ (∅ : Finset ℝ)) ×ˢ univ)) < δ
      rw [Finset.coe_empty, sdiff_empty, hP₀e, empty_prod, Measure.restrict_empty,
        eLpNorm_measure_zero]
      exact hδ
    · change ENNReal.ofReal R * (μ (P₀ \ (∅ : Finset ℝ))) ^ (2 : ℝ)⁻¹ < δ
      rw [Finset.coe_empty, sdiff_empty, hP₀e, measure_empty,
        ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹), mul_zero]
      exact hδ
  · obtain ⟨e, he⟩ := hP₀cnt.exists_eq_range hP₀ne
    let F : ℕ → Finset ℝ := fun N ↦ (Finset.range N).image e
    let D : ℕ → Set ℝ := fun N ↦ P₀ \ (F N : Set ℝ)
    have hDsub : ∀ N, (F N : Set ℝ) ⊆ P₀ := fun N x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨n, _, rfl⟩
      exact he ▸ mem_range_self n
    have hDanti : Antitone D := fun m n hmn ↦
      sdiff_subset_sdiff_right (Finset.coe_subset.2 (Finset.image_subset_image
        (Finset.range_mono hmn)))
    have hDinter : (⋂ N : ℕ, D N) = ∅ := by
      ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      by_cases hxP : x ∈ P₀
      · obtain ⟨n, rfl⟩ := he ▸ hxP
        exact ⟨n + 1, fun h ↦ h.2 (Finset.mem_coe.2 (Finset.mem_image.2
          ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), rfl⟩))⟩
      · exact ⟨0, fun h ↦ hxP h.1⟩
    have hm_D : ∀ N, NullMeasurableSet (D N) μ := fun N ↦
      (hP₀cnt.measurableSet.diff (F N).finite_toSet.measurableSet).nullMeasurableSet
    have htend_μ : Tendsto (fun N : ℕ ↦ μ (D N)) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop hm_D hDanti ⟨0, measure_ne_top μ _⟩
      rwa [hDinter, measure_empty] at ht
    have htend_mul : Tendsto (fun N : ℕ ↦ ENNReal.ofReal R * (μ (D N)) ^ (2 : ℝ)⁻¹)
        atTop (𝓝 0) := by
      have ht_pow : Tendsto (fun N : ℕ ↦ (μ (D N)) ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
        have ht0 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0).comp htend_μ
        rwa [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)] at ht0
      rw [← mul_zero (ENNReal.ofReal R)]
      exact ENNReal.Tendsto.const_mul ht_pow (Or.inr ENNReal.ofReal_ne_top)
    have htend_lp : Tendsto (fun N : ℕ ↦
        ∫⁻ p : ℝ × ℝ, (D N ×ˢ univ).indicator (fun p ↦ ‖p.2‖ₑ ^ (2 : ℝ)) p ∂(ξ : Measure (ℝ × ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_lintegral_of_dominated_convergence (f := fun _ ↦ 0)
        (fun p : ℝ × ℝ ↦ ‖p.2‖ₑ ^ (2 : ℝ))
        (fun N ↦ (measurable_snd.eNorm.pow_const (2 : ℝ)).indicator
          (((hP₀cnt.measurableSet.diff (F N).finite_toSet.measurableSet).prod .univ)))
        (fun N ↦ .of_forall fun p ↦ Set.indicator_le_self _ _ p)
        (by
          have hnorm : eLpNorm (fun p : ℝ × ℝ ↦ ‖p.2‖ₑ) 2 (ξ : Measure (ℝ × ℝ)) =
              eLpNorm (Prod.snd : ℝ × ℝ → ℝ) 2 (ξ : Measure (ℝ × ℝ)) :=
            eLpNorm_congr_eNorm_ae (by fun_prop) measurable_snd.aestronglyMeasurable
              (.of_forall fun p ↦ by simp)
          have hlt := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2)
            (hnorm.symm ▸ ξ.memLp_snd.eLpNorm_ne_top)
          have heq_l := eLpNorm_rpow_eq_lintegral (μ := (ξ : Measure (ℝ × ℝ))) two_ne_zero
            ENNReal.ofNat_ne_top measurable_snd.eNorm.aemeasurable
          rw [ENNReal.toReal_ofNat] at heq_l
          rw [heq_l] at hlt
          exact hlt.ne)
        (.of_forall fun p ↦ by
          have hzero : ∃ N, p ∉ D N ×ˢ (univ : Set ℝ) := by
            by_cases hp : p.1 ∈ P₀
            · obtain ⟨n, hn⟩ := he ▸ hp
              exact ⟨n + 1, fun hmem ↦ hmem.1.2 (Finset.mem_coe.2 (Finset.mem_image.2
                ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), hn⟩))⟩
            · exact ⟨0, fun hmem ↦ hp hmem.1.1⟩
          obtain ⟨N, hN⟩ := hzero
          exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun k hk ↦ by
            have hnot : p ∉ D k ×ˢ (univ : Set ℝ) := fun hm ↦
              hN ⟨hDanti hk hm.1, mem_univ _⟩
            exact (indicator_of_notMem hnot _).symm⟩))
    have hδ'pos : 0 < min δ 1 := lt_min hδ zero_lt_one
    have hδ'ne : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hδ2 : 0 < (min δ 1) ^ (2 : ℝ) := ENNReal.rpow_pos hδ'pos hδ'ne
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (htend_lp.eventually (gt_mem_nhds hδ2))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (htend_mul.eventually (gt_mem_nhds hδ'pos))
    let N := max N₁ N₂
    refine ⟨F N, hDsub N, ?_, (hN₂ N (le_max_right N₁ N₂)).trans_le (min_le_left _ _)⟩
    have hm_D : MeasurableSet (D N ×ˢ (univ : Set ℝ)) :=
      (hP₀cnt.measurableSet.diff (F N).finite_toSet.measurableSet).prod .univ
    have hlp_eq : eLpNorm (fun p : ℝ × ℝ ↦ p.2) 2
        ((ξ : Measure (ℝ × ℝ)).restrict (D N ×ˢ univ)) =
        (∫⁻ p : ℝ × ℝ, (D N ×ˢ univ).indicator (fun p ↦ ‖p.2‖ₑ ^ (2 : ℝ)) p
          ∂(ξ : Measure (ℝ × ℝ))) ^ (2 : ℝ)⁻¹ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        measurable_snd.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
        ← lintegral_indicator hm_D]
    rw [hlp_eq]
    have hlt := ENNReal.rpow_lt_rpow (hN₁ N (le_max_left N₁ N₂))
      (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one] at hlt
    exact hlt.trans_le (min_le_left _ _)

private lemma exists_vel_tail_lt (μ : Measure ℝ) (ξ : MeasureField μ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧
      eLpNorm (fun p : ℝ × ℝ ↦ if R₀ < |p.2| then p.2 else 0) 2 (ξ : Measure (ℝ × ℝ)) < δ := by
  have hδ'pos : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hδ'ne : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδ2 : 0 < (min δ 1) ^ (2 : ℝ) := ENNReal.rpow_pos hδ'pos hδ'ne
  let fn : ℕ → ℝ × ℝ → ℝ≥0∞ := fun N p ↦ ‖if (N : ℝ) < |p.2| then p.2 else 0‖ₑ ^ (2 : ℝ)
  have htend : Tendsto (fun N : ℕ ↦ ∫⁻ p : ℝ × ℝ, fn N p ∂(ξ : Measure (ℝ × ℝ))) atTop (𝓝 0) := by
    have h0 := tendsto_lintegral_of_dominated_convergence (μ := (ξ : Measure (ℝ × ℝ)))
      (F := fn) (f := fun _ ↦ 0) (fun p : ℝ × ℝ ↦ ‖p.2‖ₑ ^ (2 : ℝ))
      (fun N ↦ (Measurable.ite (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp measurable_snd)) measurable_snd
        measurable_const).eNorm.pow_const (2 : ℝ))
      (fun N ↦ .of_forall fun p ↦ by
        dsimp only [fn]; split_ifs
        · exact le_rfl
        · simp [ENNReal.zero_rpow_of_pos zero_lt_two])
      (by
        have hnorm : eLpNorm (fun p : ℝ × ℝ ↦ ‖p.2‖ₑ) 2 (ξ : Measure (ℝ × ℝ)) =
            eLpNorm (Prod.snd : ℝ × ℝ → ℝ) 2 (ξ : Measure (ℝ × ℝ)) :=
          eLpNorm_congr_eNorm_ae (by fun_prop) measurable_snd.aestronglyMeasurable
            (.of_forall fun p ↦ by simp)
        have hlt := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2)
          (hnorm.symm ▸ ξ.memLp_snd.eLpNorm_ne_top)
        have heq_l := eLpNorm_rpow_eq_lintegral (μ := (ξ : Measure (ℝ × ℝ))) two_ne_zero
          ENNReal.ofNat_ne_top measurable_snd.eNorm.aemeasurable
        rw [ENNReal.toReal_ofNat] at heq_l
        rw [heq_l] at hlt
        exact hlt.ne)
      (.of_forall fun p ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |p.2|
        exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ by
          dsimp only [fn]
          have hnot : ¬ (n : ℝ) < |p.2| := not_lt.2 (hN.le.trans (by exact_mod_cast hn))
          simp only [hnot, ↓reduceIte, eNorm_zero, ENNReal.zero_rpow_of_pos zero_lt_two]⟩))
    simpa using h0
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hδ2)).exists
  refine ⟨N, Nat.cast_nonneg N, ?_⟩
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ if (N : ℝ) < |p.2| then p.2 else 0)
      (ξ : Measure (ℝ × ℝ)) :=
    (Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp measurable_snd)) measurable_snd
      measurable_const).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    ENNReal.toReal_ofNat, one_div]
  have hlt := ENNReal.rpow_lt_rpow hN (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one] at hlt
  exact hlt.trans_le (min_le_left _ _)

private def clampR (R v : ℝ) : ℝ := max (-R) (min R v)

private lemma measurable_clampR (R : ℝ) : Measurable (clampR R) :=
  measurable_const.max (measurable_const.min measurable_id)

private lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (v : ℝ) : |clampR R v| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clampR_le {R : ℝ} (hR : 0 ≤ R) (v : ℝ) :
    |v - clampR R v| ≤ if R < |v| then |v| else 0 := by
  by_cases hv : R < |v|
  · simp only [hv, ↓reduceIte]
    rcases le_or_gt 0 v with hv0 | hv0
    · have hvR : R < v := by rwa [abs_of_nonneg hv0] at hv
      have hcm : clampR R v = R := by
        dsimp only [clampR]; rw [min_eq_left hvR.le, max_eq_right (by linarith)]
      rw [hcm, abs_of_nonneg (sub_nonneg.2 hvR.le), abs_of_nonneg hv0]; linarith
    · have hvR : v < -R := by rw [abs_of_neg hv0] at hv; linarith
      have hcm : clampR R v = -R := by
        dsimp only [clampR]; rw [min_eq_right (by linarith), max_eq_left hvR.le]
      rw [hcm, sub_neg_eq_add, abs_of_nonpos (by linarith), abs_of_neg hv0]; linarith
  · simp only [hv, ↓reduceIte]
    have hvb := abs_le.1 (not_lt.1 hv)
    have hcm : clampR R v = v := by
      dsimp only [clampR]; rw [min_eq_right hvb.2, max_eq_right hvb.1]
    simp [hcm]

private lemma eLpNorm_clampRamp_pieces {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ξ : MeasureField μ) {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hres : (ξ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ) =
      μ.atomlessPart.map (fun x ↦ (x, f x)))
    {T F : Finset ℝ} (hFT : (F : Set ℝ) ⊆ T) {R₀ R : ℝ} (hR0 : 0 ≤ R) (hRR₀ : R₀ ≤ R)
    {δ : ℝ≥0∞} (hR₀_lt : eLpNorm (fun p : ℝ × ℝ ↦ if R₀ < |p.2| then p.2 else 0) 2
      (ξ : Measure (ℝ × ℝ)) < δ)
    (hF_lp : eLpNorm (fun p : ℝ × ℝ ↦ p.2) 2
      ((ξ : Measure (ℝ × ℝ)).restrict (({x : ℝ | 0 < μ {x}} \ (F : Set ℝ)) ×ˢ univ)) < δ)
    (hF_mass : ENNReal.ofReal R * (μ ({x : ℝ | 0 < μ {x}} \ (F : Set ℝ))) ^ (2 : ℝ)⁻¹ < δ)
    (hfg_lp : eLpNorm (f - g) 2 μ.atomlessPart < 3 * δ)
    (hg_abs : ∀ x ∉ (T : Set ℝ), |g x| ≤ R) :
    let Ψ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦
      if p.1 ∈ (T : Set ℝ) then (p.1, p.2, clampR R p.2) else (p.1, p.2, g p.1)
    let err : ℝ × ℝ → ℝ≥0∞ := fun p ↦ edist (Ψ p).2.1 (Ψ p).2.2
    eLpNorm err 2 (ξ : Measure (ℝ × ℝ)) ≤ 7 * δ := by
  intro Ψ err
  have hΨ_m : Measurable Ψ :=
    Measurable.ite (T.finite_toSet.measurableSet.preimage measurable_fst)
      (measurable_fst.prodMk (measurable_snd.prodMk ((measurable_clampR R).comp measurable_snd)))
      (measurable_fst.prodMk (measurable_snd.prodMk (hgm.comp measurable_fst)))
  let P₀ : Set ℝ := {x : ℝ | 0 < μ {x}}
  have hP₀m : MeasurableSet P₀ :=
    (Measure.countable_setOf_measure_singleton_pos_real μ).measurableSet
  let D_F : Set ℝ := P₀ \ (F : Set ℝ)
  have hD_F_m : MeasurableSet D_F := hP₀m.diff F.finite_toSet.measurableSet
  let E₁ : Set (ℝ × ℝ) := F ×ˢ univ
  let E₂ : Set (ℝ × ℝ) := ((T : Set ℝ) \ F) ×ˢ univ
  let E₃ : Set (ℝ × ℝ) := ((T : Set ℝ)ᶜ ∩ P₀) ×ˢ univ
  let E₄ : Set (ℝ × ℝ) := ((T : Set ℝ)ᶜ ∩ P₀ᶜ) ×ˢ univ
  have hi_m : ∀ (S : Set (ℝ × ℝ)), MeasurableSet S →
      AEStronglyMeasurable (S.indicator err) (ξ : Measure (ℝ × ℝ)) := fun S hS ↦
    ((measurable_snd.fst.comp hΨ_m).edist (measurable_snd.snd.comp hΨ_m)).indicator hS
      |>.aestronglyMeasurable
  have h1 : eLpNorm (E₁.indicator err) 2 (ξ : Measure (ℝ × ℝ)) < δ := by
    refine (eLpNorm_mono_eNorm (hi_m E₁ (F.finite_toSet.measurableSet.prod .univ))
      fun p ↦ ?_).trans_lt hR₀_lt
    by_cases hp : p ∈ E₁
    · have hpT : p.1 ∈ (T : Set ℝ) := hFT hp.1
      simp only [eNorm_eq_self, indicator_of_mem hp, err, Ψ, hpT, ↓reduceIte,
        edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs]
      split_ifs with hr₀
      · by_cases hvR : R < |p.2|
        · simpa [hvR] using ENNReal.ofReal_le_ofReal (abs_sub_clampR_le hR0 p.2)
        · have h0 : |p.2 - clampR R p.2| = 0 :=
            le_antisymm (by simpa [hvR] using abs_sub_clampR_le hR0 p.2) (abs_nonneg _)
          simp [h0]
      · have hvR : ¬ R < |p.2| := fun h ↦ hr₀ (hRR₀.trans_lt h)
        have h0 : |p.2 - clampR R p.2| = 0 :=
          le_antisymm (by simpa [hvR] using abs_sub_clampR_le hR0 p.2) (abs_nonneg _)
        simp [h0]
    · simp [indicator_of_notMem hp]
  have h2 : eLpNorm (E₂.indicator err) 2 (ξ : Measure (ℝ × ℝ)) < δ := by
    have hE₂_null : (ξ : Measure (ℝ × ℝ)) (E₂ \ (D_F ×ˢ univ)) = 0 := by
      have hsub : E₂ \ (D_F ×ˢ univ) ⊆ Prod.fst ⁻¹' (((T : Set ℝ) \ F) ∩ P₀ᶜ) := by
        rintro ⟨x, v⟩ ⟨⟨⟨hxT, hxF⟩, _⟩, hxDF⟩
        exact ⟨⟨hxT, hxF⟩, fun hxP₀ ↦ hxDF ⟨⟨hxP₀, hxF⟩, mem_univ _⟩⟩
      have hμ0 : μ (((T : Set ℝ) \ F) ∩ P₀ᶜ) = 0 := by
        rw [← biUnion_of_singleton (((T : Set ℝ) \ F) ∩ P₀ᶜ),
          measure_biUnion_null_iff ((T.finite_toSet.sdiff).inter_of_left _).countable]
        intro x hx; exact nonpos_iff_eq_zero.1 (not_lt.1 hx.2)
      refine measure_mono_null hsub ?_
      have hmap := congrArg (· (((T : Set ℝ) \ F) ∩ P₀ᶜ)) ξ.map_fst
      rw [Measure.map_apply measurable_fst
        ((T.finite_toSet.measurableSet.diff F.finite_toSet.measurableSet).inter hP₀m.compl)] at hmap
      exact hmap.trans hμ0
    have hae : ∀ᵐ p : ℝ × ℝ ∂(ξ : Measure (ℝ × ℝ)),
        ‖E₂.indicator err p‖ₑ ≤ ‖(D_F ×ˢ univ).indicator (fun p : ℝ × ℝ ↦ ‖p.2‖ₑ) p‖ₑ := by
      have hnot : ∀ᵐ p : ℝ × ℝ ∂(ξ : Measure (ℝ × ℝ)), p ∉ E₂ \ (D_F ×ˢ univ) :=
        compl_mem_ae_iff.2 hE₂_null
      refine hnot.mono fun p hp ↦ ?_
      by_cases hp2 : p ∈ E₂
      · have hpDF : p ∈ D_F ×ˢ univ := by_contra fun hnot ↦ hp ⟨hp2, hnot⟩
        simp only [eNorm_eq_self, indicator_of_mem hp2, indicator_of_mem hpDF, err, Ψ,
          hp2.1.1, ↓reduceIte, edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_or_gt |p.2| R with hvR | hvR
        · have h0 : |p.2 - clampR R p.2| = 0 :=
            le_antisymm (by simpa [not_lt.2 hvR] using abs_sub_clampR_le hR0 p.2) (abs_nonneg _)
          rw [h0]; exact abs_nonneg _
        · simpa [hvR] using abs_sub_clampR_le hR0 p.2
      · simp [indicator_of_notMem hp2]
    refine (eLpNorm_mono_eNorm_ae (hi_m E₂ ((T.finite_toSet.measurableSet.diff
      F.finite_toSet.measurableSet).prod .univ)) hae).trans_lt ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hD_F_m.prod .univ).nullMeasurableSet]
    have hnorm : eLpNorm (fun p : ℝ × ℝ ↦ ‖p.2‖ₑ) 2 ((ξ : Measure (ℝ × ℝ)).restrict (D_F ×ˢ univ)) =
        eLpNorm (fun p : ℝ × ℝ ↦ p.2) 2 ((ξ : Measure (ℝ × ℝ)).restrict (D_F ×ˢ univ)) :=
      eLpNorm_congr_eNorm_ae (by fun_prop) measurable_snd.aestronglyMeasurable
        (.of_forall fun p ↦ by simp)
    rw [hnorm]; exact hF_lp
  have h3 : eLpNorm (E₃.indicator err) 2 (ξ : Measure (ℝ × ℝ)) < 2 * δ := by
    have hE₃_sub : E₃ ⊆ D_F ×ˢ univ := fun ⟨_, _⟩ ⟨⟨hxT, hxP⟩, _⟩ ↦
      ⟨⟨hxP, fun hxF ↦ hxT (hFT hxF)⟩, mem_univ _⟩
    let g₁ : ℝ × ℝ → ℝ≥0∞ := (D_F ×ˢ univ).indicator (fun p ↦ ‖p.2‖ₑ)
    let g₂ : ℝ × ℝ → ℝ≥0∞ := (D_F ×ˢ univ).indicator (fun _ ↦ ENNReal.ofReal R)
    have hae : ∀ p : ℝ × ℝ, ‖E₃.indicator err p‖ₑ ≤ ‖(g₁ + g₂) p‖ₑ := fun p ↦ by
      by_cases hp3 : p ∈ E₃
      · have hpDF : p ∈ D_F ×ˢ univ := hE₃_sub hp3
        have hnT : p.1 ∉ (T : Set ℝ) := hp3.1.1
        simp only [eNorm_eq_self, Pi.add_apply, g₁, g₂, indicator_of_mem hp3, indicator_of_mem hpDF,
          err, Ψ, hnT, ↓reduceIte, edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs]
        rw [← ENNReal.ofReal_add (abs_nonneg _) hR0]
        exact ENNReal.ofReal_le_ofReal
          ((abs_sub _ _).trans (add_le_add_right (hg_abs p.1 hnT) |p.2|))
      · simp [indicator_of_notMem hp3]
    have hconst : eLpNorm g₂ 2 (ξ : Measure (ℝ × ℝ)) = ENNReal.ofReal R * (μ D_F) ^ (2 : ℝ)⁻¹ := by
      dsimp only [g₂]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (hD_F_m.prod .univ).nullMeasurableSet,
        eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top]
      simp only [Measure.restrict_apply_univ, eNorm_eq_self, ENNReal.toReal_ofNat, one_div]
      have hfst_DF : (ξ : Measure (ℝ × ℝ)) (D_F ×ˢ univ) = μ D_F := by
        have hmap := congrArg (· D_F) ξ.map_fst
        rw [Measure.map_apply measurable_fst hD_F_m] at hmap
        have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' D_F = D_F ×ˢ univ := by ext p; simp
        rwa [hpre] at hmap
      rw [hfst_DF]
    refine (eLpNorm_mono_eNorm (hi_m E₃ ((T.finite_toSet.measurableSet.compl.inter hP₀m).prod
      .univ)) hae).trans_lt ((eLpNorm_add_le (f := g₁) (g := g₂) one_le_two).trans_lt ?_)
    dsimp only [g₁]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hD_F_m.prod .univ).nullMeasurableSet,
      hconst, two_mul]
    have hnorm :
        eLpNorm (fun p : ℝ × ℝ ↦ ‖p.2‖ₑ) 2 ((ξ : Measure (ℝ × ℝ)).restrict (D_F ×ˢ univ)) =
        eLpNorm (fun p : ℝ × ℝ ↦ p.2) 2 ((ξ : Measure (ℝ × ℝ)).restrict (D_F ×ˢ univ)) :=
      eLpNorm_congr_eNorm_ae (by fun_prop) measurable_snd.aestronglyMeasurable
        (.of_forall fun p ↦ by simp)
    rw [hnorm]
    exact ENNReal.add_lt_add hF_lp hF_mass
  have h4 : eLpNorm (E₄.indicator err) 2 (ξ : Measure (ℝ × ℝ)) < 3 * δ := by
    let Pc := μ.purelyAtomicSupportᶜ
    have hPcm : MeasurableSet Pc := (Measure.measurableSet_purelyAtomicSupport μ).compl
    have hPc_ae : μ (P₀ᶜ \ Pc) = 0 := by
      have hae : ∀ᵐ x ∂μ, x ∈ P₀ ↔ x ∈ μ.purelyAtomicSupport :=
        (Measure.purelyAtomicSupport_ae_eq_pos_singleton_real μ).symm
      rw [ae_iff] at hae
      refine measure_mono_null (fun x hx ↦ ?_) hae
      have hx1 : x ∉ P₀ := hx.1
      have hx2 : x ∈ μ.purelyAtomicSupport := not_not.1 hx.2
      simp [hx1, hx2]
    have hE₄_null : (ξ : Measure (ℝ × ℝ)) (E₄ \ (Pc ×ˢ univ)) = 0 := by
      refine measure_mono_null (t := Prod.fst ⁻¹' (P₀ᶜ \ Pc)) (fun ⟨x, v⟩ ⟨hx4, hxPc⟩ ↦
        ⟨hx4.1.2, fun hxPc' ↦ hxPc ⟨hxPc', mem_univ _⟩⟩) ?_
      have hmap := congrArg (· (P₀ᶜ \ Pc)) ξ.map_fst
      rw [Measure.map_apply measurable_fst (hP₀m.compl.diff hPcm)] at hmap
      exact hmap.trans hPc_ae
    have hae_fg : ∀ᵐ p : ℝ × ℝ ∂(ξ : Measure (ℝ × ℝ)), p ∈ Pc ×ˢ univ → p.2 = f p.1 := by
      have hae_r := ae_snd_eq_of_restrict_eq_map hfm hres
      rwa [ae_restrict_iff' (hPcm.prod .univ)] at hae_r
    have hae : ∀ᵐ p : ℝ × ℝ ∂(ξ : Measure (ℝ × ℝ)),
        ‖E₄.indicator err p‖ₑ ≤
          ‖(Pc ×ˢ univ).indicator (fun p : ℝ × ℝ ↦ edist (f p.1) (g p.1)) p‖ₑ := by
      have hnot : ∀ᵐ p : ℝ × ℝ ∂(ξ : Measure (ℝ × ℝ)), p ∉ E₄ \ (Pc ×ˢ univ) :=
        compl_mem_ae_iff.2 hE₄_null
      filter_upwards [hnot, hae_fg] with p hp hpf
      by_cases hp4 : p ∈ E₄
      · have hpPc : p ∈ Pc ×ˢ univ := by_contra fun hnot ↦ hp ⟨hp4, hnot⟩
        have hnT : p.1 ∉ (T : Set ℝ) := hp4.1.1
        simp only [eNorm_eq_self, indicator_of_mem hp4, indicator_of_mem hpPc, err, Ψ,
          hnT, ↓reduceIte, hpf hpPc, le_refl]
      · simp [indicator_of_notMem hp4]
    refine (eLpNorm_mono_eNorm_ae (hi_m E₄ ((T.finite_toSet.measurableSet.compl.inter
      hP₀m.compl).prod .univ)) hae).trans_lt ?_
    have heq_f : eLpNorm ((Pc ×ˢ (univ : Set ℝ)).indicator fun p : ℝ × ℝ ↦ edist (f p.1) (g p.1))
        2 (ξ : Measure (ℝ × ℝ)) = eLpNorm (f - g) 2 μ.atomlessPart := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (hPcm.prod .univ).nullMeasurableSet]
      have hfst : ((ξ : Measure (ℝ × ℝ)).restrict (Pc ×ˢ univ)).map Prod.fst = μ.atomlessPart := by
        ext B hB
        rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
          Measure.atomlessPart_apply hB]
        have heq : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' B ∩ (Pc ×ˢ univ) =
            (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' (B ∩ Pc) := by
          ext p; simp [and_comm]
        rw [heq, ← Measure.map_apply measurable_fst (hB.inter hPcm), ξ.map_fst]
      rw [← hfst, eLpNorm_map_measure (hfm.sub hgm).aestronglyMeasurable
        measurable_fst.aemeasurable]
      exact eLpNorm_congr_eNorm_ae ((hfm.comp measurable_fst).edist
        (hgm.comp measurable_fst)).aestronglyMeasurable
        ((hfm.sub hgm).comp measurable_fst).aestronglyMeasurable
        (.of_forall fun p ↦ by simp [eDist_eq_eNorm_sub, Pi.sub_apply])
    rwa [heq_f]
  have herr_split : ∀ p : ℝ × ℝ, ‖err p‖ₑ ≤
      ‖(E₁.indicator err + E₂.indicator err + E₃.indicator err + E₄.indicator err) p‖ₑ := by
    intro p; simp only [eNorm_eq_self, Pi.add_apply]
    by_cases hpT : p.1 ∈ (T : Set ℝ)
    · by_cases hpF : p.1 ∈ (F : Set ℝ)
      · have hm : p ∈ E₁ := ⟨hpF, mem_univ _⟩
        rw [indicator_of_mem hm]; exact le_add_of_le_of_nonneg
          (le_add_of_le_of_nonneg (le_add_of_nonneg_right bot_le) bot_le) bot_le
      · have hm : p ∈ E₂ := ⟨⟨hpT, hpF⟩, mem_univ _⟩
        rw [indicator_of_mem hm]; exact le_add_of_le_of_nonneg
          (le_add_of_le_of_nonneg (le_add_of_nonneg_left bot_le) bot_le) bot_le
    · by_cases hpP : p.1 ∈ P₀
      · have hm : p ∈ E₃ := ⟨⟨hpT, hpP⟩, mem_univ _⟩
        rw [indicator_of_mem hm]; exact le_add_of_le_of_nonneg
          (le_add_of_nonneg_left bot_le) bot_le
      · have hm : p ∈ E₄ := ⟨⟨hpT, hpP⟩, mem_univ _⟩
        rw [indicator_of_mem hm]; exact le_add_of_nonneg_left bot_le
  have herr_m : AEStronglyMeasurable err (ξ : Measure (ℝ × ℝ)) :=
    ((measurable_snd.fst.comp hΨ_m).edist (measurable_snd.snd.comp hΨ_m)).aestronglyMeasurable
  have hsplit_le : eLpNorm err 2 (ξ : Measure (ℝ × ℝ)) ≤
      eLpNorm (E₁.indicator err) 2 (ξ : Measure (ℝ × ℝ)) +
        eLpNorm (E₂.indicator err) 2 (ξ : Measure (ℝ × ℝ)) +
        eLpNorm (E₃.indicator err) 2 (ξ : Measure (ℝ × ℝ)) +
        eLpNorm (E₄.indicator err) 2 (ξ : Measure (ℝ × ℝ)) :=
    (eLpNorm_mono_eNorm herr_m herr_split).trans
      ((eLpNorm_add_le (f := E₁.indicator err + E₂.indicator err + E₃.indicator err)
        (g := E₄.indicator err) one_le_two).trans (add_le_add
        ((eLpNorm_add_le (f := E₁.indicator err + E₂.indicator err)
          (g := E₃.indicator err) one_le_two).trans (add_le_add
          (eLpNorm_add_le (f := E₁.indicator err) (g := E₂.indicator err) one_le_two) le_rfl))
        le_rfl))
  calc eLpNorm err 2 (ξ : Measure (ℝ × ℝ))
      ≤ eLpNorm (E₁.indicator err) 2 (ξ : Measure (ℝ × ℝ)) +
          eLpNorm (E₂.indicator err) 2 (ξ : Measure (ℝ × ℝ)) +
          eLpNorm (E₃.indicator err) 2 (ξ : Measure (ℝ × ℝ)) +
          eLpNorm (E₄.indicator err) 2 (ξ : Measure (ℝ × ℝ)) := hsplit_le
    _ ≤ δ + δ + 2 * δ + 3 * δ := add_le_add (add_le_add (add_le_add h1.le h2.le) h3.le) h4.le
    _ = 7 * δ := by ring

private lemma fieldEDist_clampRamp_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ξ : MeasureField μ) {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hres : (ξ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ) =
      μ.atomlessPart.map (fun x ↦ (x, f x)))
    {T F : Finset ℝ} (hFT : (F : Set ℝ) ⊆ T) {R₀ R : ℝ} (hR0 : 0 ≤ R) (hRR₀ : R₀ ≤ R)
    {δ : ℝ≥0∞} (hR₀_lt : eLpNorm (fun p : ℝ × ℝ ↦ if R₀ < |p.2| then p.2 else 0) 2
      (ξ : Measure (ℝ × ℝ)) < δ)
    (hF_lp : eLpNorm (fun p : ℝ × ℝ ↦ p.2) 2
      ((ξ : Measure (ℝ × ℝ)).restrict (({x : ℝ | 0 < μ {x}} \ (F : Set ℝ)) ×ˢ univ)) < δ)
    (hF_mass : ENNReal.ofReal R * (μ ({x : ℝ | 0 < μ {x}} \ (F : Set ℝ))) ^ (2 : ℝ)⁻¹ < δ)
    (hfg_lp : eLpNorm (f - g) 2 μ.atomlessPart < 3 * δ)
    (hg_abs : ∀ x ∉ (T : Set ℝ), |g x| ≤ R) :
    ∃ ξ₀ : MeasureField μ,
      (∀ᵐ z : ℝ × ℝ ∂(ξ₀ : Measure (ℝ × ℝ)),
        (z.1 ∈ (T : Set ℝ) ∧ |z.2| ≤ R) ∨ (z.1 ∉ (T : Set ℝ) ∧ z.2 = g z.1)) ∧
      fieldEDist ξ ξ₀ ≤ 7 * δ := by
  let Ψ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦
    if p.1 ∈ (T : Set ℝ) then (p.1, p.2, clampR R p.2) else (p.1, p.2, g p.1)
  have hΨ_m : Measurable Ψ :=
    Measurable.ite (T.finite_toSet.measurableSet.preimage measurable_fst)
      (measurable_fst.prodMk (measurable_snd.prodMk ((measurable_clampR R).comp measurable_snd)))
      (measurable_fst.prodMk (measurable_snd.prodMk (hgm.comp measurable_fst)))
  let ηc : Measure (ℝ × ℝ × ℝ) := (ξ : Measure (ℝ × ℝ)).map Ψ
  have _ : IsProbabilityMeasure ηc :=
    (Measure.isProbabilityMeasure_map_iff hΨ_m.aemeasurable).2 ξ.instIsProbabilityMeasure
  let ξ₀_meas : Measure (ℝ × ℝ) := ηc.map fun w : ℝ × ℝ × ℝ ↦ (w.1, w.2.2)
  have _ : IsProbabilityMeasure ξ₀_meas :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hξ₀_fst : ξ₀_meas.fst = μ := by
    rw [Measure.fst]; dsimp only [ξ₀_meas, ηc]
    rw [Measure.map_map (by fun_prop) hΨ_m, Measure.map_map measurable_fst (by fun_prop)]
    have hcomp : (Prod.fst ∘ (fun w : ℝ × ℝ × ℝ ↦ (w.1, w.2.2)) ∘ Ψ) = Prod.fst := funext fun p ↦ by
      dsimp only [Ψ, Function.comp_apply]; split_ifs <;> rfl
    rw [hcomp]; exact ξ.map_fst
  have hξ₀_bd : ∀ᵐ z : ℝ × ℝ ∂ξ₀_meas, |z.2| ≤ R := by
    refine (ae_map_iff (by fun_prop) (measurableSet_le (continuous_abs.measurable.comp
      measurable_snd) measurable_const)).2 ?_
    dsimp only [ηc]
    refine (ae_map_iff hΨ_m.aemeasurable (measurableSet_le (continuous_abs.measurable.comp
      measurable_snd.snd) measurable_const)).2 (.of_forall fun p ↦ ?_)
    dsimp only [Ψ]
    split_ifs with hp
    · exact abs_clampR_le hR0 p.2
    · exact hg_abs p.1 hp
  have hξ₀_fin : HasFiniteMoment 2 ξ₀_meas := by
    rw [hasFiniteMoment_iff_memLp_edist (x := (0, 0)) measurable_edist_right.aestronglyMeasurable]
    have hm_fst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 ξ₀_meas :=
      memLp_of_hasFiniteMoment_map measurable_fst.aemeasurable
        (by rw [← Measure.fst, hξ₀_fst]; exact ξ.hasFiniteMoment_base)
    have hm_snd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 ξ₀_meas :=
      MemLp.of_bound measurable_snd.aestronglyMeasurable R
        (hξ₀_bd.mono fun z hz ↦ by simpa [Real.norm_eq_abs] using hz)
    refine (hm_fst.norm.add hm_snd.norm).of_le_eNorm measurable_edist_right.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    simp only [eNorm_eq_self, edist_dist, Prod.dist_eq, dist_zero_left, Pi.add_apply,
      Real.eNorm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
  let ξ₀ : MeasureField μ := ofMeasure ξ₀_meas hξ₀_fin hξ₀_fst
  have hηc : IsFieldCoupling ηc ξ ξ₀ := (isFieldCoupling_def ηc ξ ξ₀).2 ⟨by
    dsimp only [ηc]; rw [Measure.map_map (by fun_prop) hΨ_m]
    have hcomp : ((fun w : ℝ × ℝ × ℝ ↦ (w.1, w.2.1)) ∘ Ψ) = id := funext fun p ↦ by
      dsimp only [Ψ, Function.comp_apply, id_eq]; split_ifs <;> rfl
    rw [hcomp, Measure.map_id], by simp [ξ₀, ξ₀_meas]⟩
  have hsupp : ∀ᵐ z : ℝ × ℝ ∂(ξ₀ : Measure (ℝ × ℝ)),
      (z.1 ∈ (T : Set ℝ) ∧ |z.2| ≤ R) ∨ (z.1 ∉ (T : Set ℝ) ∧ z.2 = g z.1) := by
    simp only [ξ₀, coe_ofMeasure, ξ₀_meas, ηc]
    let p₂ : ℝ × ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2.2)
    have hp₂_m : Measurable p₂ := measurable_fst.prodMk measurable_snd.snd
    let C_cond : Set (ℝ × ℝ) := {z : ℝ × ℝ |
        (z.1 ∈ (T : Set ℝ) ∧ |z.2| ≤ R) ∨ (z.1 ∉ (T : Set ℝ) ∧ z.2 = g z.1)}
    have hm_cond : MeasurableSet C_cond :=
      (T.finite_toSet.measurableSet.preimage measurable_fst |>.inter
        (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)).union
        (T.finite_toSet.measurableSet.compl.preimage measurable_fst |>.inter
          (measurableSet_eq_fun measurable_snd (hgm.comp measurable_fst)))
    refine (ae_map_iff hp₂_m.aemeasurable hm_cond).2 ?_
    refine (ae_map_iff hΨ_m.aemeasurable (hm_cond.preimage hp₂_m)).2 (.of_forall fun p ↦ ?_)
    dsimp only [mem_preimage, C_cond, p₂, Ψ]
    split_ifs with hpT
    · exact Or.inl ⟨hpT, abs_clampR_le hR0 p.2⟩
    · exact Or.inr ⟨hpT, rfl⟩
  refine ⟨ξ₀, hsupp, (fieldEDist_le hηc).trans ?_⟩
  dsimp only [ηc]
  rw [eLpNorm_map_measure (by fun_prop) hΨ_m.aemeasurable]
  exact eLpNorm_clampRamp_pieces ξ hfm hgm hres hFT hR0 hRR₀ hR₀_lt hF_lp hF_mass hfg_lp hg_abs

private lemma mem_geometricTangentCone_of_restrict_atomlessPart_eq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {ξ : MeasureField μ} {f : ℝ → ℝ} (hfm : Measurable f)
    (hfL2 : MemLp f 2 μ.atomlessPart)
    (hres : (ξ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ) =
      μ.atomlessPart.map (fun x ↦ (x, f x))) :
    ξ ∈ geometricTangentCone μ := by
  have _ : IsFiniteMeasure μ.atomlessPart := by
    rw [Measure.atomlessPart_def]; infer_instance
  have _ : NullSingletonClass μ.atomlessPart :=
    isAtomless_iff_nullSingletonClass.1 (Measure.instIsAtomlessAtomlessPart μ)
  rw [mem_geometricTangentCone_iff, Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ≥0∞ := min (ENNReal.ofReal (ε / 10)) 1
  have hδpos : 0 < δ := lt_min (ENNReal.ofReal_pos.2 (by positivity)) zero_lt_one
  have hδne : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨s, hs_lt, _⟩ := hfL2.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top hδpos.ne'
  let B := s.range.erase 0
  let M := ∑ r ∈ B, |r|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨R₀, _, hR₀_lt⟩ := exists_vel_tail_lt μ ξ hδpos
  let R := max R₀ (M + 1)
  have hR0 : 0 ≤ R := zero_le_one.trans ((le_add_of_nonneg_left hM0).trans (le_max_right _ _))
  have hRM : M ≤ R := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have hRR₀ : R₀ ≤ R := le_max_left _ _
  obtain ⟨F, _, hF_lp, hF_mass⟩ := exists_finset_pos_singleton_exhaust μ ξ hδpos
  obtain ⟨T, _, _, η, g, _, hFT, _, hη, hgm, hg_abs, hsg_lp, hg_mono⟩ :=
    exists_piecewiseRamp_approx_of_simpleFunc μ.atomlessPart s F hR0 hRM hδpos hδne
  have hfg_lp : eLpNorm (f - g) 2 μ.atomlessPart < 3 * δ := by
    have htri : eLpNorm (f - g) 2 μ.atomlessPart ≤
        eLpNorm (f - ⇑s) 2 μ.atomlessPart + eLpNorm (⇑s - g) 2 μ.atomlessPart := by
      simpa only [sub_add_sub_cancel] using eLpNorm_add_le (f := f - ⇑s) (g := ⇑s - g) one_le_two
    calc eLpNorm (f - g) 2 μ.atomlessPart
        ≤ eLpNorm (f - ⇑s) 2 μ.atomlessPart + eLpNorm (⇑s - g) 2 μ.atomlessPart := htri
      _ < δ + 2 * δ := ENNReal.add_lt_add hs_lt hsg_lp
      _ = 3 * δ := by ring
  obtain ⟨ξ₀, hsupp, hdist_le⟩ := fieldEDist_clampRamp_le ξ hfm hgm hres hFT hR0 hRR₀
    hR₀_lt hF_lp hF_mass hfg_lp hg_abs
  have hdist_lt : dist ξ ξ₀ < ε := by
    rw [dist_eq_fieldDist, fieldDist_def]
    have hle_real : fieldEDist ξ ξ₀ < ENNReal.ofReal ε := by
      refine hdist_le.trans_lt ?_
      have h7 : 7 * δ ≤ 7 * ENNReal.ofReal (ε / 10) := by gcongr; exact min_le_left _ _
      refine h7.trans_lt ?_
      rw [show (7 : ℝ≥0∞) = ENNReal.ofReal 7 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
    exact ENNReal.toReal_lt_of_lt_ofReal hle_real
  let ε₁ : ℝ := η / (2 * R + 1)
  have hε₁ : 0 < ε₁ := div_pos hη (by positivity)
  have hε₁R : ε₁ * (2 * R) < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * R + 1)]; nlinarith
  let ζ := ε₁ • ξ₀
  have hξ₀_smul : ξ₀ = ε₁⁻¹ • ζ := by
    apply toMeasure_injective
    rw [coe_smul, coe_smul, Measure.map_map (by fun_prop) (by fun_prop)]
    symm; refine (Measure.map_congr (.of_forall fun p ↦ ?_)).trans Measure.map_id
    dsimp only [Function.comp_apply, smul_eq_mul]
    ext <;> [rfl; exact inv_mul_cancel_left₀ hε₁.ne' p.2]
  have hopt_ζ : IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      ((ζ : Measure (ℝ × ℝ)).map fun p ↦ (p.1, p.1 + p.2)) μ (exp 1 ζ) := by
    let π : Measure (ℝ × ℝ) := (ζ : Measure (ℝ × ℝ)).map fun p ↦ (p.1, p.1 + p.2)
    have hπ : IsCoupling π μ (exp 1 ζ) := ⟨by
      rw [Measure.fst]; dsimp only [π]
      rw [Measure.map_map measurable_fst (by fun_prop)]; exact ζ.map_fst, by
      rw [Measure.snd]; dsimp only [π]
      rw [Measure.map_map measurable_snd (by fun_prop), exp_def]
      congr 1; ext p; simp⟩
    let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | ∃ x v : ℝ,
      ((x ∈ (T : Set ℝ) ∧ |v| ≤ R) ∨ (x ∉ (T : Set ℝ) ∧ v = g x)) ∧ z = (x, x + ε₁ * v)}
    have hSae : ∀ᵐ z : ℝ × ℝ ∂π, z ∈ S := by
      dsimp only [π, ζ]; rw [coe_smul, Measure.map_map (by fun_prop) (by fun_prop)]
      let φ₁ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.1 + ε₁ * p.2)
      have hφ₁_m : Measurable φ₁ := measurable_fst.prodMk
        (measurable_fst.add (measurable_snd.const_mul ε₁))
      have hcomp_map : ((fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ∘ fun p : ℝ × ℝ ↦ (p.1, ε₁ • p.2)) =
          φ₁ := rfl
      rw [hcomp_map]
      have hmS : MeasurableSet Sᶜ := by
        have hS_eq : S = {z : ℝ × ℝ |
            (z.1 ∈ (T : Set ℝ) ∧ |z.2 - z.1| ≤ ε₁ * R) ∨
              (z.1 ∉ (T : Set ℝ) ∧ z.2 = z.1 + ε₁ * g z.1)} := by
          ext ⟨x, y⟩; simp only [S, Set.mem_ofPred_eq, Prod.mk.injEq]
          refine ⟨fun ⟨x', v, hv, hx, hy⟩ ↦ ?_, fun h ↦ ?_⟩
          · subst hx hy
            rcases hv with ⟨hxt, hvR⟩ | ⟨hxt, rfl⟩
            · exact Or.inl ⟨hxt, by simp [abs_mul, abs_of_pos hε₁]; nlinarith⟩
            · exact Or.inr ⟨hxt, rfl⟩
          · rcases h with ⟨hxt, hbd⟩ | ⟨hxt, rfl⟩
            · refine ⟨x, (y - x) / ε₁, Or.inl ⟨hxt, ?_⟩, rfl,
                by field_simp [hε₁.ne']; ring⟩
              rw [abs_div, abs_of_pos hε₁, div_le_iff₀ hε₁]; linarith
            · exact ⟨x, g x, Or.inr ⟨hxt, rfl⟩, rfl, rfl⟩
        rw [hS_eq]
        exact ((T.finite_toSet.measurableSet.preimage measurable_fst |>.inter
          (measurableSet_le (continuous_abs.measurable.comp (measurable_snd.sub measurable_fst))
            measurable_const)).union
          (T.finite_toSet.measurableSet.compl.preimage measurable_fst |>.inter
            (measurableSet_eq_fun measurable_snd
              (measurable_fst.add ((hgm.comp measurable_fst).const_mul ε₁))))).compl
      change ∀ᵐ z ∂(ξ₀ : Measure (ℝ × ℝ)).map φ₁, z ∈ S
      rw [ae_iff, show {a : ℝ × ℝ | a ∉ S} = Sᶜ from rfl, Measure.map_apply hφ₁_m hmS]
      have hsub : φ₁ ⁻¹' Sᶜ ⊆ {z : ℝ × ℝ | (z.1 ∈ (T : Set ℝ) ∧ |z.2| ≤ R) ∨
          (z.1 ∉ (T : Set ℝ) ∧ z.2 = g z.1)}ᶜ := fun p hp hp' ↦ hp ⟨p.1, p.2, hp', rfl⟩
      exact measure_mono_null hsub (ae_iff.1 hsupp)
    have hopt := Measure.isOptimalCoupling_restrict_of_ae_monotone hπ (hg_mono hε₁ hε₁R) hSae
      MeasurableSet.univ one_le_two
    rw [univ_prod_univ, Measure.restrict_univ, Measure.restrict_univ, hπ.snd_eq] at hopt
    exact hopt
  exact ⟨ξ₀, ⟨ε₁⁻¹, ζ, (inv_pos.2 hε₁).le, hξ₀_smul, hopt_ζ⟩, hdist_lt⟩

/-- **1D characterization of the geometric tangent cone** (`\label{thm:gt-1d-characterization}`):
a measure field `ξ ∈ P₂(Tℝ)_μ` lies in `Tan_μ` if and only if its restriction to the atomless
support is induced by a square-integrable map `f ∈ L²(μ^d; ℝ)`. -/
theorem mem_geometricTangentCone_iff_real {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ξ : MeasureField μ} :
    ξ ∈ geometricTangentCone μ ↔ ∃ f : ℝ → ℝ, MemLp f 2 μ.atomlessPart ∧
      (ξ : Measure (ℝ × ℝ)).restrict (μ.purelyAtomicSupportᶜ ×ˢ univ) =
        μ.atomlessPart.map (fun x ↦ (x, f x)) := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hfL2, hres⟩ ↦ ?_⟩
  · obtain ⟨f, _, hfL2, hres⟩ := mem_geometricTangentCone_imp_exists_memLp_atomlessPart_real h
    exact ⟨f, hfL2, hres⟩
  · let P : Lp ℝ 2 μ.atomlessPart := hfL2.toLp f
    let f' : ℝ → ℝ := P
    have hf'm : Measurable f' := (Lp.stronglyMeasurable P).measurable
    have hf'L2 : MemLp f' 2 μ.atomlessPart := Lp.memLp P
    have hae : f =ᵐ[μ.atomlessPart] f' := hfL2.coeFn_toLp.symm
    have hmap_eq : μ.atomlessPart.map (fun x ↦ (x, f x)) =
        μ.atomlessPart.map (fun x ↦ (x, f' x)) :=
      Measure.map_congr (hae.mono fun x hx ↦ by simp [hx])
    exact mem_geometricTangentCone_of_restrict_atomlessPart_eq hf'm hf'L2 (hres.trans hmap_eq)

end MeasureTheory.MeasureField
