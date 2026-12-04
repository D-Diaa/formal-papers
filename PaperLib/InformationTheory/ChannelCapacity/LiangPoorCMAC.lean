module

public import PaperLib.InformationTheory.ChannelCapacity.CMACConfidential

import PaperLib.InformationTheory.ChannelCapacity.CMACRandomCoding
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Liang–Poor Achievable Secrecy Region for Cognitive Multiple-Access Channels

Unconditional proof of the Liang–Poor (2008) single-letter achievability theorem for discrete
memoryless Cognitive Multiple-Access Channels with Confidential Messages (CMAC-CM), its topological
closure corollary, and base-case and secrecy-penalty sharpness theorems, all proved under standard
Lean axioms.

## Main results

- `InformationTheory.liangPoor_cmac_achievability`: Liang–Poor (2008), Corollary 3, showing
  `cmacSingleLetterRegion W ⊆ operationalCMACSecrecyRegion W`.
- `InformationTheory.closure_cmacSingleLetterRegion_subset_operationalCMACSecrecyRegion`: closure of
  `cmacSingleLetterRegion W` is contained in `operationalCMACSecrecyRegion W`.
- `InformationTheory.zero_mem_cmacSingleLetterRegion_and_operational`: unconditional zero-rate
  membership in both regions for every finite CMAC-CM with nonempty input alphabets.
- `InformationTheory.eq_zero_of_mem_cmacSingleLetterRegion_fullEavesBool`: single-letter converse
  `R.2 = 0` on the full-eavesdropper channel `cmacFullEavesBool`.
- `InformationTheory.not_mem_cmacSingleLetterRegion_and_operational_fullEavesBool`:
  `(0, Real.log 2)` belongs to neither region on `cmacFullEavesBool`.
- `InformationTheory.exists_fullEavesBool_unpenalized_condMutualInfo_eq_log_two`: sharpness of
  the `- I(U; Y₂ | X₂, Q)` secrecy penalty on `cmacFullEavesBool`.

## References

- Y. Liang and H. V. Poor, *"Multiple-Access Channels With Confidential Messages"*,
  *IEEE Trans. Inf. Theory* 54(3), 976–1002, 2008, DOI: 10.1109/TIT.2007.915706.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InformationTheory

universe u in
/-- **Liang–Poor CMAC-CM Achievability Theorem** (Y. Liang and H. V. Poor,
*"Multiple-Access Channels With Confidential Messages"*, *IEEE Trans. Inf. Theory*, vol. 54,
no. 3, pp. 976–1002, Mar. 2008, DOI: 10.1109/TIT.2007.915706, Corollary 3): for every finite
discrete memoryless cognitive multiple-access channel with confidential messages `W`, every
rate pair in the single-letter region `cmacSingleLetterRegion W` is operationally achievable. -/
theorem liangPoor_cmac_achievability
    {X₁ X₂ Y Y₂ : Type u}
    [Finite X₁] [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    cmacSingleLetterRegion W ⊆ operationalCMACSecrecyRegion W :=
  PaperLib.InformationTheory.cmacSingleLetterRegion_subset_operationalCMACSecrecyRegion W

universe u in
/-- Closure corollary of the Liang–Poor CMAC-CM achievability theorem: because the operational
secrecy rate region is closed in `ℝ × ℝ`, the closure of `cmacSingleLetterRegion W` is contained
in `operationalCMACSecrecyRegion W`. -/
theorem closure_cmacSingleLetterRegion_subset_operationalCMACSecrecyRegion
    {X₁ X₂ Y Y₂ : Type u}
    [Finite X₁] [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    closure (cmacSingleLetterRegion W) ⊆ operationalCMACSecrecyRegion W :=
  (isClosed_operationalCMACSecrecyRegion W).closure_subset_iff.mpr
    (liangPoor_cmac_achievability W)

/-! ### Unconditional Base-Case and Sharpness Theorems (Standard Lean Axioms) -/

universe u in
/-- Unconditional base case: for every finite discrete memoryless CMAC-CM `W` with nonempty
input alphabets, the zero rate pair `(0, 0)` belongs to both `cmacSingleLetterRegion W` and
`operationalCMACSecrecyRegion W`. -/
theorem zero_mem_cmacSingleLetterRegion_and_operational
    {X₁ X₂ Y Y₂ : Type u}
    [Nonempty X₁] [Nonempty X₂]
    [Fintype X₂] [Fintype Y] [Fintype Y₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    ((0 : ℝ), (0 : ℝ)) ∈ cmacSingleLetterRegion W ∧
    ((0 : ℝ), (0 : ℝ)) ∈ operationalCMACSecrecyRegion W := by
  refine ⟨?_, zero_mem_operationalCMACSecrecyRegion W⟩
  obtain ⟨x₁₀⟩ := ‹Nonempty X₁›
  obtain ⟨x₂₀⟩ := ‹Nonempty X₂›
  rw [cmacSingleLetterRegion_def]
  let pQX₂ : PMF (PUnit.{u + 1} × X₂) := PMF.pure (PUnit.unit, x₂₀)
  let pU : PUnit.{u + 1} → PMF PUnit.{u + 1} := fun _ ↦ PMF.pure PUnit.unit
  let pX₁ : PUnit.{u + 1} → PMF X₁ := fun _ ↦ PMF.pure x₁₀
  refine ⟨le_rfl, le_rfl, PUnit.{u + 1}, PUnit.{u + 1}, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, pQX₂, pU, pX₁, ?_⟩
  let Ω := PUnit.{u + 1} × PUnit.{u + 1} × X₁ × X₂ × Y × Y₂
  let P : Measure Ω := cmacSingleLetterMeasure pQX₂ pU pX₁ W
  have hU_eq : (fun ω : Ω ↦ ω.2.1) = fun _ ↦ PUnit.unit :=
    funext fun _ ↦ Subsingleton.elim _ _
  have hQ_m : Measurable (fun ω : Ω ↦ ω.1) := measurable_fst
  have hU_m : Measurable (fun ω : Ω ↦ ω.2.1) := measurable_fst.comp measurable_snd
  have hX₂_m : Measurable (fun ω : Ω ↦ ω.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hY_m : Measurable (fun ω : Ω ↦ ω.2.2.2.2.1) :=
    measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hY₂_m : Measurable (fun ω : Ω ↦ ω.2.2.2.2.2) :=
    measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hZ_m : Measurable (fun ω : Ω ↦ (ω.2.2.2.1, ω.1)) := hX₂_m.prodMk hQ_m
  have hI_Y : condMutualInfoRVReal (fun ω : Ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.1)
      (fun ω ↦ (ω.2.2.2.1, ω.1)) P = 0 := by
    rw [condMutualInfoRVReal_eq_cond_sub hU_m.aemeasurable hY_m.aemeasurable hZ_m.aemeasurable,
      hU_eq, condEntropyRVReal_const_left PUnit.unit hZ_m.aemeasurable,
      condEntropyRVReal_const_left PUnit.unit (hY_m.prodMk hZ_m).aemeasurable, sub_self]
  have hI_Y₂ : condMutualInfoRVReal (fun ω : Ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
      (fun ω ↦ (ω.2.2.2.1, ω.1)) P = 0 := by
    rw [condMutualInfoRVReal_eq_cond_sub hU_m.aemeasurable hY₂_m.aemeasurable hZ_m.aemeasurable,
      hU_eq, condEntropyRVReal_const_left PUnit.unit hZ_m.aemeasurable,
      condEntropyRVReal_const_left PUnit.unit (hY₂_m.prodMk hZ_m).aemeasurable, sub_self]
  dsimp only [P] at hI_Y hI_Y₂ ⊢
  rw [hI_Y, hI_Y₂]
  exact ⟨by norm_num, by simp [ENNReal.toReal_nonneg]⟩

/-- Single-letter converse for `cmacFullEavesBool`: because `Y = Y₂` almost surely under every
single-letter joint law induced by `cmacFullEavesBool`, the eavesdropper penalty cancels the
confidential-rate term identically and forces `R.2 = 0`. -/
theorem eq_zero_of_mem_cmacSingleLetterRegion_fullEavesBool {R : ℝ × ℝ}
    (hR : R ∈ cmacSingleLetterRegion cmacFullEavesBool) : R.2 = 0 := by
  rw [cmacSingleLetterRegion_def] at hR
  rcases hR with ⟨_, hR₁, Q, U, hFQ, hFU, hMQ, hMSQ, hMU, hMSU, pQX₂, pU, pX₁, hsec, _⟩
  let Ω := Q × U × Bool × Bool × (Bool × Bool) × (Bool × Bool)
  let P : Measure Ω := cmacSingleLetterMeasure pQX₂ pU pX₁ cmacFullEavesBool
  have h_ae : (fun ω : Ω ↦ ω.2.2.2.2.1) =ᵐ[P] (fun ω : Ω ↦ ω.2.2.2.2.2) := by
    rw [Filter.EventuallyEq, ae_iff]
    dsimp only [P]
    rw [cmacSingleLetterMeasure_def, PMF.toMeasure_apply _ (Set.toFinite _).measurableSet]
    refine tsum_eq_zero_iff.mpr fun z ↦ ?_
    by_cases hz : z.2.2.2.2.1 = z.2.2.2.2.2
    · exact Set.indicator_of_notMem (not_not.mpr hz) _
    · rw [Set.indicator_of_mem hz, cmacSingleLetterPMF_apply, cmacFullEavesBool_apply,
        PMF.pure_apply]
      split_ifs with h'
      · exact False.elim (hz ((congrArg Prod.fst h').trans (congrArg Prod.snd h').symm))
      · exact mul_zero _
  have hI_eq :
      condMutualInfoRVReal (fun ω : Ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.1)
        (fun ω ↦ (ω.2.2.2.1, ω.1)) P =
      condMutualInfoRVReal (fun ω : Ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
        (fun ω ↦ (ω.2.2.2.1, ω.1)) P := by
    simp only [condMutualInfoRVReal_def, condEntropyRVReal_def]
    have hmap₁ : P.map (fun ω : Ω ↦ (ω.2.2.2.2.1, (ω.2.2.2.1, ω.1))) =
        P.map (fun ω : Ω ↦ (ω.2.2.2.2.2, (ω.2.2.2.1, ω.1))) :=
      Measure.map_congr (h_ae.mono fun ω hω ↦ by simp [hω])
    have hmap₂ : P.map (fun ω : Ω ↦ ((ω.2.1, ω.2.2.2.2.1), (ω.2.2.2.1, ω.1))) =
        P.map (fun ω : Ω ↦ ((ω.2.1, ω.2.2.2.2.2), (ω.2.2.2.1, ω.1))) :=
      Measure.map_congr (h_ae.mono fun ω hω ↦ by simp [hω])
    rw [hmap₁, hmap₂]
  dsimp only [P] at hI_eq
  linarith

/-- Negative sharpness witness: on the full-eavesdropper channel `cmacFullEavesBool`, the rate
pair `(0, log 2)` lies in neither the single-letter region nor the operational secrecy region. -/
theorem not_mem_cmacSingleLetterRegion_and_operational_fullEavesBool :
    ((0 : ℝ), Real.log 2) ∉ cmacSingleLetterRegion cmacFullEavesBool ∧
    ((0 : ℝ), Real.log 2) ∉ operationalCMACSecrecyRegion cmacFullEavesBool :=
  ⟨fun hmem ↦ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
      (eq_zero_of_mem_cmacSingleLetterRegion_fullEavesBool hmem),
    not_mem_operationalCMACSecrecyRegion_fullEavesBool⟩

private lemma pmf_uniformFintype_bool_prod_toMeasure :
    (PMF.uniformFintype (Bool × Bool)).toMeasure =
      (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

private lemma pmf_uniformFintype_bool_prod_bind :
    (PMF.uniformFintype Bool).bind (fun a ↦ (PMF.uniformFintype Bool).map (fun b ↦ (a, b))) =
      PMF.uniformFintype (Bool × Bool) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, PMF.uniformFintype_apply]
  simp only [PMF.uniformFintype_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool]
  cases a <;> cases b <;>
    simp [← ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))] <;>
    norm_num

/-- Sharpness of the eavesdropper leakage penalty `- I(U; Y₂ | X₂, Q)`: on `cmacFullEavesBool`
there exists a valid single-letter input distribution `(pQX₂, pU, pX₁)` achieving unpenalized
destination mutual informations `I(U; Y | X₂, Q) = log 2` and `I(U, X₂, Q; Y) = 2 log 2`,
whereas `(0, log 2)` is not operationally achievable. -/
theorem exists_fullEavesBool_unpenalized_condMutualInfo_eq_log_two :
    ∃ (pQX₂ : PMF (Unit × Bool)) (pU : Unit → PMF Bool) (pX₁ : Bool → PMF Bool),
      let P := cmacSingleLetterMeasure pQX₂ pU pX₁ cmacFullEavesBool
      condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.1)
        (fun ω ↦ (ω.2.2.2.1, ω.1)) P = Real.log 2 ∧
      (mutualInfoRV (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1))
        (fun ω ↦ ω.2.2.2.2.1) P).toReal = 2 * Real.log 2 ∧
      ((0 : ℝ), Real.log 2) ∉ operationalCMACSecrecyRegion cmacFullEavesBool := by
  let pQX₂ : PMF (Unit × Bool) := (PMF.uniformFintype Bool).map fun x₂ ↦ ((), x₂)
  let pU : Unit → PMF Bool := fun _ ↦ PMF.uniformFintype Bool
  let pX₁ : Bool → PMF Bool := fun u ↦ PMF.pure u
  refine ⟨pQX₂, pU, pX₁, ?_, ?_, not_mem_operationalCMACSecrecyRegion_fullEavesBool⟩
  · let P := cmacSingleLetterMeasure pQX₂ pU pX₁ cmacFullEavesBool
    let f : Bool × Bool → Unit × Bool × Bool × Bool × (Bool × Bool) × (Bool × Bool) :=
      fun p ↦ ((), p.2, p.2, p.1, (p.2, p.1), (p.2, p.1))
    let Q₀ : Measure (Bool × Bool) := (PMF.uniformFintype (Bool × Bool)).toMeasure
    have hP : P = Q₀.map f := by
      have hpmf : cmacSingleLetterPMF pQX₂ pU pX₁ cmacFullEavesBool =
          (PMF.uniformFintype (Bool × Bool)).map f := by
        rw [cmacSingleLetterPMF_def, ← pmf_uniformFintype_bool_prod_bind]
        simp only [pQX₂, pU, pX₁, cmacFullEavesBool_apply, PMF.bind_map, PMF.pure_bind,
          PMF.pure_map, PMF.map_bind, PMF.map_comp, Function.comp_def, f]; congr 1
      dsimp only [P, Q₀]
      rw [cmacSingleLetterMeasure_def, hpmf, ← PMF.toMeasure_map f _ (measurable_of_countable f)]
    have hmap_comp : ∀ {α : Type} [MeasurableSpace α] (g : _ → α), P.map g = Q₀.map (g ∘ f) :=
      fun g ↦ by rw [hP, Measure.map_map (measurable_of_countable g) (measurable_of_countable f)]
    have hQswap : Q₀.map (fun p : Bool × Bool ↦ (p.2, p.1)) = Q₀ := by
      dsimp only [Q₀]; rw [pmf_uniformFintype_bool_prod_toMeasure]; exact Measure.prod_swap
    have hae : ∀ {α : Type} [MeasurableSpace α] (g : _ → α), AEMeasurable g P := fun g ↦
      (measurable_of_countable g).aemeasurable
    dsimp only [P] at hmap_comp hae ⊢
    rw [condMutualInfoRVReal_eq_cond_sub (hae _) (hae _) (hae _)]
    have hH1 : condEntropyRVReal (fun ω ↦ ω.2.1) (fun ω ↦ (ω.2.2.2.1, ω.1)) P = Real.log 2 := by
      rw [condEntropyRVReal_def, hmap_comp]
      change condEntropyRVReal Prod.snd
        ((MeasurableEquiv.prodPUnit (α := Bool)).symm ∘ Prod.fst) Q₀ = Real.log 2
      rw [condEntropyRVReal_comp_equiv_right (MeasurableEquiv.prodPUnit (α := Bool)).symm
        measurable_snd.aemeasurable measurable_fst.aemeasurable, condEntropyRVReal_def, hQswap]
      dsimp only [Q₀]
      rw [pmf_uniformFintype_bool_prod_toMeasure, condEntropyReal_prod,
        (shannonEntropyReal_eq_log_card_iff _).2 fun x ↦ by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            PMF.uniformFintype_apply],
        Fintype.card_bool]
      norm_num
    have hH2 : condEntropyRVReal (fun ω ↦ ω.2.1)
        (fun ω ↦ (ω.2.2.2.2.1, (ω.2.2.2.1, ω.1))) P = 0 := by
      rw [condEntropyRVReal_def, hmap_comp, ← condEntropyRVReal_def]
      exact condEntropyRVReal_comp_self (g := fun z : (Bool × Bool) × (Bool × Unit) ↦ z.1.1)
        (V := fun p : Bool × Bool ↦ ((p.2, p.1), (p.1, ())))
        (measurable_of_countable _) (measurable_of_countable _).aemeasurable
    rw [hH1, hH2, sub_zero]
  · let P := cmacSingleLetterMeasure pQX₂ pU pX₁ cmacFullEavesBool
    let f : Bool × Bool → Unit × Bool × Bool × Bool × (Bool × Bool) × (Bool × Bool) :=
      fun p ↦ ((), p.2, p.2, p.1, (p.2, p.1), (p.2, p.1))
    let Q₀ : Measure (Bool × Bool) := (PMF.uniformFintype (Bool × Bool)).toMeasure
    have hP : P = Q₀.map f := by
      have hpmf : cmacSingleLetterPMF pQX₂ pU pX₁ cmacFullEavesBool =
          (PMF.uniformFintype (Bool × Bool)).map f := by
        rw [cmacSingleLetterPMF_def, ← pmf_uniformFintype_bool_prod_bind]
        simp only [pQX₂, pU, pX₁, cmacFullEavesBool_apply, PMF.bind_map, PMF.pure_bind,
          PMF.pure_map, PMF.map_bind, PMF.map_comp, Function.comp_def, f]; congr 1
      dsimp only [P, Q₀]
      rw [cmacSingleLetterMeasure_def, hpmf, ← PMF.toMeasure_map f _ (measurable_of_countable f)]
    have hmap_comp : ∀ {α : Type} [MeasurableSpace α] (g : _ → α), P.map g = Q₀.map (g ∘ f) :=
      fun g ↦ by rw [hP, Measure.map_map (measurable_of_countable g) (measurable_of_countable f)]
    have hQswap : Q₀.map (fun p : Bool × Bool ↦ (p.2, p.1)) = Q₀ := by
      dsimp only [Q₀]; rw [pmf_uniformFintype_bool_prod_toMeasure]; exact Measure.prod_swap
    have hae : ∀ {α : Type} [MeasurableSpace α] (g : _ → α), AEMeasurable g P := fun g ↦
      (measurable_of_countable g).aemeasurable
    dsimp only [P] at hmap_comp hae ⊢
    rw [mutualInfoRV_comm (hae _) (hae _),
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hae _) (hae _)]
    have hHY : shannonEntropyRVReal (fun ω ↦ ω.2.2.2.2.1) P = 2 * Real.log 2 := by
      rw [shannonEntropyRVReal_def, hmap_comp,
        show ((fun ω ↦ ω.2.2.2.2.1) ∘ f) = fun p : Bool × Bool ↦ (p.2, p.1) from rfl, hQswap]
      dsimp only [Q₀]
      rw [(shannonEntropyReal_eq_log_card_iff _).2 fun x ↦ by
            rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
              PMF.uniformFintype_apply],
        show ((Fintype.card (Bool × Bool) : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_pow]
      norm_num
    have hHcond : condEntropyRVReal (fun ω ↦ ω.2.2.2.2.1)
        (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1)) P = 0 := by
      rw [condEntropyRVReal_def, hmap_comp, ← condEntropyRVReal_def]
      exact condEntropyRVReal_comp_self (g := fun z : Bool × Bool × Unit ↦ (z.1, z.2.1))
        (V := fun p : Bool × Bool ↦ (p.2, p.1, ()))
        (measurable_of_countable _) (measurable_of_countable _).aemeasurable
    rw [hHY, hHcond, sub_zero]

end InformationTheory
