module

public import PaperLib.Statistics.Causal.ProximalCausal

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Characterizations of Proximal Causal Inference Bridges

This module establishes moment-restriction and conditional-expectation / inverse-propensity
characterizations of observed action and outcome bridge functions in proximal causal inference.

## Main Results

* `ProbabilityTheory.integral_actionBridge_test_eq_zero` and
  `ProbabilityTheory.isObservedActionBridge_iff_forall_integral_eq_zero`: moment restrictions and
  characterization of observed action bridges via bounded measurable test functions.
* `ProbabilityTheory.isObservedOutcomeBridge_iff_condExp` and
  `ProbabilityTheory.condExp_outcomeBridge_sub_eq_zero`: conditional-expectation and residual
  characterizations of observed outcome bridges.
* `ProbabilityTheory.isObservedActionBridge_iff_condExp` and
  `ProbabilityTheory.isObservedActionBridge_iff_condExp_of_pos`: equivalence of observed action
  bridges with positivity of conditional propensities and the inverse-propensity formula.
-/

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Private Measure-Theoretic Helpers -/

section Helpers

private lemma setIntegral_comap_pair_eq {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] [Finite 𝒜] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} {X : Ω → 𝒳} {A : Ω → 𝒜} (hX : Measurable X) (hA : Measurable A)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hSlice : ∀ (a : 𝒜) (s : Set Ω),
      MeasurableSet[MeasurableSpace.comap X inferInstance] s →
      ∫ ω in s, (A ⁻¹' {a}).indicator f ω ∂P = ∫ ω in s, (A ⁻¹' {a}).indicator g ω ∂P) :
    ∀ u : Set Ω,
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ (X ω, A ω)) inferInstance] u →
      ∫ ω in u, f ω ∂P = ∫ ω in u, g ω ∂P := by
  let _ := Fintype.ofFinite 𝒜
  rintro u ⟨B, hB, rfl⟩
  have hpart : (fun ω ↦ (X ω, A ω)) ⁻¹' B =
      ⋃ a ∈ (Finset.univ : Finset 𝒜), (X ⁻¹' {x | (x, a) ∈ B} ∩ A ⁻¹' {a}) := by
    ext ω
    simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset 𝒜)
      (fun a ↦ X ⁻¹' {x | (x, a) ∈ B} ∩ A ⁻¹' {a}) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hmeas_piece : ∀ a : 𝒜, MeasurableSet (X ⁻¹' {x | (x, a) ∈ B} ∩ A ⁻¹' {a}) := fun a ↦
    (hX (hB.preimage (measurable_id.prodMk measurable_const))).inter
      (hA (measurableSet_singleton a))
  rw [hpart, integral_biUnion_finset (Finset.univ : Finset 𝒜) (fun a _ ↦ hmeas_piece a) hdisj
      (fun a _ ↦ hf.integrableOn),
    integral_biUnion_finset (Finset.univ : Finset 𝒜) (fun a _ ↦ hmeas_piece a) hdisj
      (fun a _ ↦ hg.integrableOn)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hs_comap : MeasurableSet[MeasurableSpace.comap X inferInstance]
      (X ⁻¹' {x | (x, a) ∈ B}) :=
    ⟨{x | (x, a) ∈ B}, hB.preimage (measurable_id.prodMk measurable_const), rfl⟩
  have hA_meas : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
  rw [← setIntegral_indicator hA_meas, ← setIntegral_indicator hA_meas]
  exact hSlice a _ hs_comap

private lemma integrable_indicator_propensity_inv_and_setIntegral {Ω 𝒳 𝒜 : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {A : Ω → 𝒜}
    (hX : Measurable X) (hA : Measurable A) (a : 𝒜) :
    Integrable (fun ω ↦ (A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) ω *
        (condPropensity P X A a ω)⁻¹) P ∧
      ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap X inferInstance] s →
        ∫ ω in s, (A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) ω * (condPropensity P X A a ω)⁻¹ ∂P =
          P.real (s ∩ {ω | 0 < condPropensity P X A a ω}) := by
  set p := condPropensity P X A a
  set ind := (A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ))
  have hmX : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hA_meas : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
  have hind_meas : Measurable ind := measurable_const.indicator hA_meas
  have hind_int : Integrable ind P := (integrable_const (1 : ℝ)).indicator hA_meas
  have hp_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] p :=
    stronglyMeasurable_condExp
  have hp_meas_mX : Measurable[MeasurableSpace.comap X inferInstance] p := hp_sm.measurable
  have hp_meas : Measurable p := hp_meas_mX.mono hmX le_rfl
  have hp_nonneg : 0 ≤ᵐ[P] p := condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hzero_ae : ∀ᵐ ω ∂P, p ω ≤ 0 → ind ω = 0 := by
    set Z₀ := {ω | p ω ≤ 0}
    have hZ₀_mX : MeasurableSet[MeasurableSpace.comap X inferInstance] Z₀ :=
      hp_meas_mX measurableSet_Iic
    have hZ₀ : MeasurableSet Z₀ := hmX Z₀ hZ₀_mX
    have hint_le : ∫ ω in Z₀, ind ω ∂P ≤ 0 := by
      rw [← setIntegral_condExp hmX hind_int hZ₀_mX]
      exact setIntegral_nonpos hZ₀ fun ω hω ↦ hω
    have hint_nonneg : 0 ≤ ∫ ω in Z₀, ind ω ∂P :=
      setIntegral_nonneg hZ₀ fun ω _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hint_eq : ∫ ω in Z₀, ind ω ∂P = 0 := le_antisymm hint_le hint_nonneg
    have hZ_ae : ∀ᵐ ω ∂P.restrict Z₀, ind ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        hind_int.integrableOn).mp hint_eq
    rw [ae_restrict_iff' hZ₀] at hZ_ae
    filter_upwards [hZ_ae] with ω hω hle
    exact hω hle
  let E : ℕ → Set Ω := fun n ↦ {ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ p ω}
  have hE_mX : ∀ n, MeasurableSet[MeasurableSpace.comap X inferInstance] (E n) := fun n ↦
    hp_meas_mX measurableSet_Ici
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ hmX _ (hE_mX n)
  have hE_mono : Monotone E := by
    intro m n hmn ω hω
    change (1 : ℝ) / ((n : ℝ) + 1) ≤ p ω
    refine le_trans ?_ hω
    gcongr
  have hE_union : (⋃ n : ℕ, E n) = {ω | 0 < p ω} := by
    ext ω
    simp only [Set.mem_iUnion, E]
    change (∃ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≤ p ω) ↔ 0 < p ω
    constructor
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (by positivity) hn
    · intro hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, le_of_lt hn⟩
  have htrunc_setInt : ∀ (s : Set Ω), MeasurableSet[MeasurableSpace.comap X inferInstance] s →
      ∀ n : ℕ, ∫ ω in s ∩ E n, ind ω * (p ω)⁻¹ ∂P = P.real (s ∩ E n) := by
    intro s hs n
    have hsE_mX : MeasurableSet[MeasurableSpace.comap X inferInstance] (s ∩ E n) :=
      hs.inter (hE_mX n)
    have hsE : MeasurableSet (s ∩ E n) := hmX _ hsE_mX
    let w : Ω → ℝ := (s ∩ E n).indicator (fun ω ↦ (p ω)⁻¹)
    have hw_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] w :=
      (hp_meas_mX.inv.indicator hsE_mX).stronglyMeasurable
    have hw_bdd : ∀ ω, ‖w ω‖ ≤ (n : ℝ) + 1 := by
      intro ω
      by_cases hω : ω ∈ s ∩ E n
      · have hpos : (1 : ℝ) / ((n : ℝ) + 1) ≤ p ω := hω.2
        have hppos : 0 < p ω := lt_of_lt_of_le (by positivity) hpos
        simp only [w, Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hppos)]
        rw [inv_le_comm₀ hppos (by positivity)]
        simpa [one_div] using hpos
      · simp only [w, Set.indicator_of_notMem hω, norm_zero]; positivity
    have hwind_int : Integrable (fun ω ↦ w ω * ind ω) P := by
      refine Integrable.bdd_mul hind_int (hw_sm.mono hmX).aestronglyMeasurable
        (Filter.Eventually.of_forall hw_bdd)
    have hpull : P[fun ω ↦ w ω * ind ω | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω ↦ w ω * p ω :=
      condExp_mul_of_stronglyMeasurable_left hw_sm hwind_int hind_int
    have h1 : ∫ ω in s ∩ E n, ind ω * (p ω)⁻¹ ∂P = ∫ ω, w ω * ind ω ∂P := by
      rw [← integral_indicator hsE]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ s ∩ E n <;> simp [w, hω, mul_comm]
    rw [h1, ← integral_condExp hmX, integral_congr_ae hpull]
    have h2 : ∫ ω, w ω * p ω ∂P = ∫ ω, (s ∩ E n).indicator (1 : Ω → ℝ) ω ∂P := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ s ∩ E n
      · have hpne : p ω ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hω.2)
        simp [w, hω, inv_mul_cancel₀ hpne]
      · simp [w, hω]
    rw [h2, integral_indicator_one hsE]
  let g : Ω → ℝ := fun ω ↦ ind ω * (p ω)⁻¹
  have hg_meas : Measurable g := hind_meas.mul hp_meas.inv
  have hg_nonneg : ∀ᵐ ω ∂P, 0 ≤ g ω := by
    filter_upwards [hp_nonneg] with ω hω
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (inv_nonneg.mpr hω)
  have hlint_eq : ∀ (s : Set Ω), MeasurableSet[MeasurableSpace.comap X inferInstance] s →
      ∫⁻ ω in s, ENNReal.ofReal (g ω) ∂P = P (s ∩ {ω | 0 < p ω}) := by
    intro s hs
    have hs_meas : MeasurableSet s := hmX s hs
    have hEq_ae : (fun ω ↦ ENNReal.ofReal (g ω)) =ᵐ[P.restrict s]
        fun ω ↦ ⨆ n : ℕ, (E n).indicator (fun ω' ↦ ENNReal.ofReal (g ω')) ω := by
      filter_upwards [ae_restrict_of_ae hzero_ae] with ω hω
      by_cases hpos : 0 < p ω
      · obtain ⟨n₀, hn₀⟩ : ∃ n, ω ∈ E n := by
          have : ω ∈ ⋃ n, E n := hE_union.symm ▸ hpos
          simpa [Set.mem_iUnion] using this
        refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
        · exact le_iSup_of_le n₀ (by simp [hn₀])
        · by_cases hmem : ω ∈ E n <;> simp [hmem]
      · have hle : p ω ≤ 0 := not_lt.mp hpos
        have hgi : g ω = 0 := by simp [g, hω hle]
        have hnot : ∀ n, ω ∉ E n := fun n hmem ↦ hpos (lt_of_lt_of_le (by positivity) hmem)
        simp [hgi, hnot]
    rw [lintegral_congr_ae hEq_ae, lintegral_iSup]
    · have hterm : ∀ n : ℕ,
          ∫⁻ ω in s, (E n).indicator (fun ω' ↦ ENNReal.ofReal (g ω')) ω ∂P = P (s ∩ E n) := by
        intro n
        rw [lintegral_indicator (hE_meas n), Measure.restrict_restrict (hE_meas n), Set.inter_comm]
        have hg_int_n : IntegrableOn g (s ∩ E n) P := by
          have hswap : IntegrableOn (fun ω ↦ (p ω)⁻¹ * ind ω) (s ∩ E n) P := by
            refine Integrable.bdd_mul (c := (n : ℝ) + 1) hind_int.integrableOn
              hp_meas.inv.aestronglyMeasurable.restrict ?_
            rw [ae_restrict_iff' (hs_meas.inter (hE_meas n))]
            filter_upwards with ω hω
            have hpos : (1 : ℝ) / ((n : ℝ) + 1) ≤ p ω := hω.2
            have hppos : 0 < p ω := lt_of_lt_of_le (by positivity) hpos
            rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hppos),
              inv_le_comm₀ hppos (by positivity)]
            simpa [one_div] using hpos
          exact hswap.congr_fun (fun ω _ ↦ mul_comm _ _) (hs_meas.inter (hE_meas n))
        have hofReal := ofReal_integral_eq_lintegral_ofReal hg_int_n
          (ae_restrict_of_ae hg_nonneg)
        rw [← hofReal, htrunc_setInt s hs n, Measure.real_def,
          ENNReal.ofReal_toReal (measure_ne_top P _)]
      simp_rw [hterm]
      have hmono : Monotone (fun n ↦ s ∩ E n) := fun m n hmn ↦
        Set.inter_subset_inter_right s (hE_mono hmn)
      rw [← hmono.measure_iUnion, ← Set.inter_iUnion, hE_union]
    · intro n
      exact (hg_meas.ennreal_ofReal).indicator (hE_meas n)
    · intro m n hmn ω
      by_cases hm : ω ∈ E m
      · simp [hm, hE_mono hmn hm]
      · simp [hm]
  have hg_int : Integrable g P := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ ‖g ω‖ₑ) =ᵐ[P] fun ω ↦ ENNReal.ofReal (g ω) := by
      filter_upwards [hg_nonneg] with ω hω
      rw [Real.eNorm_eq_ofReal hω]
    rw [lintegral_congr_ae hnorm]
    have huniv := hlint_eq Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at huniv
    rw [huniv]
    exact measure_lt_top P _
  refine ⟨hg_int, fun s hs ↦ ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal (hg_int.integrableOn (s := s))
    (ae_restrict_of_ae (s := s) hg_nonneg)
  have h2 := hlint_eq s hs
  have hnonneg_int : 0 ≤ ∫ ω in s, g ω ∂P :=
    integral_nonneg_of_ae (ae_restrict_of_ae hg_nonneg)
  have h3 : ENNReal.ofReal (∫ ω in s, g ω ∂P) = P (s ∩ {ω | 0 < p ω}) := h1.trans h2
  have h4 := congrArg ENNReal.toReal h3
  rw [ENNReal.toReal_ofReal hnonneg_int] at h4
  rw [Measure.real_def]
  exact h4

end Helpers

public section

/-! ### 2. Moment Restrictions and Propensity-Inverse Equivalences -/

section Characterizations

variable {Ω 𝒵 𝒲 𝒜 : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Moment restriction satisfied by every observed action bridge against any measurable test
function `g : 𝒲 × 𝒜 → ℝ`: `E[g(W, A) q(Z, A) - ∑ a, g(W, a)] = 0`. -/
theorem integral_actionBridge_test_eq_zero [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒜] [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [IsProbabilityMeasure P]
    {W : Ω → 𝒲} {Z : Ω → 𝒵} {A : Ω → 𝒜} {q : 𝒵 × 𝒜 → ℝ} {g : 𝒲 × 𝒜 → ℝ}
    (hW : Measurable W) (hA : Measurable A) (hg : Measurable g)
    (hq_int : Integrable (fun ω ↦ q (Z ω, A ω)) P)
    (hg_int : ∀ a, Integrable (fun ω ↦ g (W ω, a)) P)
    (hgq_int : Integrable (fun ω ↦ g (W ω, A ω) * q (Z ω, A ω)) P)
    (hqBridge : IsObservedActionBridge P W Z A q) :
    ∫ ω, (g (W ω, A ω) * q (Z ω, A ω) - ∑ a : 𝒜, g (W ω, a)) ∂P = 0 := by
  classical
  have hsum_int : Integrable (fun ω ↦ ∑ a : 𝒜, g (W ω, a)) P :=
    integrable_finsetSum Finset.univ fun a _ ↦ hg_int a
  rw [integral_sub hgq_int hsum_int, sub_eq_zero]
  have hcomm : (fun ω ↦ g (W ω, A ω) * q (Z ω, A ω)) =
      fun ω ↦ q (Z ω, A ω) * g (W ω, A ω) := by ext ω; ring
  rw [hcomm]
  exact integral_observedActionBridge_mul_outcome_eq_sum hW hA hg hq_int hg_int
    (hcomm ▸ hgq_int) hqBridge

/-- Complete characterization of observed action bridges via bounded measurable test functions. -/
theorem isObservedActionBridge_iff_forall_integral_eq_zero [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒜] [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [IsProbabilityMeasure P]
    {W : Ω → 𝒲} {Z : Ω → 𝒵} {A : Ω → 𝒜} {q : 𝒵 × 𝒜 → ℝ}
    (hW : Measurable W) (hA : Measurable A)
    (hq_int : Integrable (fun ω ↦ q (Z ω, A ω)) P) :
    IsObservedActionBridge P W Z A q ↔
      ∀ g : 𝒲 × 𝒜 → ℝ, Measurable g → (∃ C : ℝ, ∀ p, |g p| ≤ C) →
        ∫ ω, (g (W ω, A ω) * q (Z ω, A ω) - ∑ a : 𝒜, g (W ω, a)) ∂P = 0 := by
  constructor
  · intro hqBridge g hg ⟨C, hC⟩
    have hg_int : ∀ a, Integrable (fun ω ↦ g (W ω, a)) P := fun a ↦
      Integrable.of_bound
        ((hg.comp (hW.prodMk measurable_const)).aestronglyMeasurable) C
        (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC (W ω, a))
    have hgq_int : Integrable (fun ω ↦ g (W ω, A ω) * q (Z ω, A ω)) P :=
      Integrable.bdd_mul hq_int ((hg.comp (hW.prodMk hA)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC (W ω, A ω))
    exact integral_actionBridge_test_eq_zero hW hA hg hq_int hg_int hgq_int hqBridge
  · intro htest a
    classical
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hW.comap_le
      (hq_int.indicator (hA (measurableSet_singleton a)))
      (fun _ _ _ ↦ integrableOn_const) ?_ stronglyMeasurable_const.aestronglyMeasurable
    rintro s ⟨B, hB, rfl⟩ _
    let g : 𝒲 × 𝒜 → ℝ := fun p ↦ if p.1 ∈ B ∧ p.2 = a then 1 else 0
    have hg_meas : Measurable g :=
      Measurable.ite ((measurable_fst hB).inter (measurable_snd (measurableSet_singleton a)))
        measurable_const measurable_const
    have hg_bdd : ∃ C : ℝ, ∀ p, |g p| ≤ C := ⟨1, fun p ↦ by
      simp only [g]
      split_ifs <;> norm_num⟩
    have h0 := htest g hg_meas hg_bdd
    have hsum_eq : (fun ω ↦ ∑ a' : 𝒜, g (W ω, a')) = (W ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h1 : W ω ∈ B <;> simp [g, Set.indicator, h1]
    have hprod_eq : (fun ω ↦ g (W ω, A ω) * q (Z ω, A ω)) =
        (W ⁻¹' B).indicator ((A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω))) := by
      ext ω; by_cases h1 : W ω ∈ B <;> by_cases h2 : A ω = a <;> simp [g, Set.indicator, h1, h2]
    have hsum_int : Integrable (fun ω ↦ ∑ a' : 𝒜, g (W ω, a')) P :=
      hsum_eq ▸ (integrable_const (1 : ℝ)).indicator (hW hB)
    have hprod_int : Integrable (fun ω ↦ g (W ω, A ω) * q (Z ω, A ω)) P :=
      hprod_eq ▸ (hq_int.indicator (hA (measurableSet_singleton a))).indicator (hW hB)
    rw [integral_sub hprod_int hsum_int, sub_eq_zero, hprod_eq, hsum_eq,
      integral_indicator (hW hB), integral_indicator (hW hB)] at h0
    exact h0.symm

/-- Equivalence of `IsObservedOutcomeBridge` with conditional expectation given `(Z, A)`. -/
theorem isObservedOutcomeBridge_iff_condExp [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒜] [Finite 𝒜] [DecidableEq 𝒜] [MeasurableSingletonClass 𝒜]
    [IsProbabilityMeasure P]
    {Z : Ω → 𝒵} {W : Ω → 𝒲} {A E : Ω → 𝒜} {Y : 𝒜 → Ω → ℝ} {h : 𝒲 × 𝒜 → ℝ}
    (hZ : Measurable Z) (hA : Measurable A)
    (hh_int : Integrable (fun ω ↦ h (W ω, A ω)) P)
    (htY_int : Integrable (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω) P) :
    IsObservedOutcomeBridge P Z W A E Y h ↔
      P[fun ω ↦ h (W ω, A ω) | MeasurableSpace.comap (fun ω ↦ (Z ω, A ω)) inferInstance] =ᵐ[P]
        P[fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω |
          MeasurableSpace.comap (fun ω ↦ (Z ω, A ω)) inferInstance] := by
  let _ := Fintype.ofFinite 𝒜
  have hmZA : MeasurableSpace.comap (fun ω ↦ (Z ω, A ω)) inferInstance ≤ mΩ :=
    (hZ.prodMk hA).comap_le
  constructor
  · intro hObs
    refine ae_eq_condExp_of_forall_setIntegral_eq hmZA htY_int
      (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro u hu _
    rw [setIntegral_condExp hmZA hh_int hu]
    refine setIntegral_comap_pair_eq hZ hA hh_int htY_int (fun a s hs ↦ ?_) u hu
    rw [← setIntegral_condExp hZ.comap_le (hh_int.indicator (hA (measurableSet_singleton a))) hs,
      ← setIntegral_condExp hZ.comap_le (htY_int.indicator (hA (measurableSet_singleton a))) hs]
    exact setIntegral_congr_ae (hZ.comap_le s hs)
      ((hObs a).mono fun ω hω _ ↦ hω)
  · intro hce a
    refine ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le
      (htY_int.indicator (hA (measurableSet_singleton a)))
      (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    rintro s ⟨B, hB, rfl⟩ _
    have hs_mZ : MeasurableSet[MeasurableSpace.comap Z inferInstance] (Z ⁻¹' B) := ⟨B, hB, rfl⟩
    have hA_meas : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
    have hu_mZA : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (Z ω, A ω)) inferInstance]
        (Z ⁻¹' B ∩ A ⁻¹' {a}) :=
      ⟨B ×ˢ {a}, hB.prod (measurableSet_singleton a), by ext ω; simp⟩
    rw [setIntegral_condExp hZ.comap_le (hh_int.indicator hA_meas) hs_mZ,
      setIntegral_indicator hA_meas, setIntegral_indicator hA_meas,
      ← setIntegral_condExp hmZA hh_int hu_mZA, ← setIntegral_condExp hmZA htY_int hu_mZA]
    exact setIntegral_congr_ae (hmZA _ hu_mZA) (hce.mono fun ω hω _ ↦ hω)

/-- Residual characterization of observed outcome bridges:
`E[h(W, A) - 1_{A = E} Y(A) | Z, A] = 0` almost surely. -/
theorem condExp_outcomeBridge_sub_eq_zero [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒜] [Finite 𝒜] [DecidableEq 𝒜] [MeasurableSingletonClass 𝒜]
    [IsProbabilityMeasure P]
    {Z : Ω → 𝒵} {W : Ω → 𝒲} {A E : Ω → 𝒜} {Y : 𝒜 → Ω → ℝ} {h : 𝒲 × 𝒜 → ℝ}
    (hZ : Measurable Z) (hA : Measurable A)
    (hh_int : Integrable (fun ω ↦ h (W ω, A ω)) P)
    (htY_int : Integrable (fun ω ↦ targetIndicator A E ω * factualOutcome A Y ω) P) :
    IsObservedOutcomeBridge P Z W A E Y h ↔
      P[fun ω ↦ h (W ω, A ω) - targetIndicator A E ω * factualOutcome A Y ω |
        MeasurableSpace.comap (fun ω ↦ (Z ω, A ω)) inferInstance] =ᵐ[P] 0 := by
  rw [isObservedOutcomeBridge_iff_condExp hZ hA hh_int htY_int]
  have hsub := condExp_sub
    (m := MeasurableSpace.comap (fun ω ↦ (Z ω, A ω)) inferInstance) hh_int htY_int
  constructor
  · intro hce
    filter_upwards [hsub, hce] with ω h1 h2
    change P[(fun ω' ↦ h (W ω', A ω')) -
      (fun ω' ↦ targetIndicator A E ω' * factualOutcome A Y ω') |
      MeasurableSpace.comap (fun ω' ↦ (Z ω', A ω')) inferInstance] ω = (0 : ℝ)
    rw [h1, Pi.sub_apply, h2, sub_self]
  · intro h0
    filter_upwards [hsub, h0] with ω h1 h2
    have hdiff : P[(fun ω' ↦ h (W ω', A ω')) -
        (fun ω' ↦ targetIndicator A E ω' * factualOutcome A Y ω') |
        MeasurableSpace.comap (fun ω' ↦ (Z ω', A ω')) inferInstance] ω = 0 := h2
    rw [h1, Pi.sub_apply] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Equivalence of `IsObservedActionBridge` with positivity of conditional propensities and the
inverse-propensity conditional expectation `E[q(Z, A) | W, A] = P(A | W)⁻¹` almost surely. -/
theorem isObservedActionBridge_iff_condExp [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒜] [Finite 𝒜] [MeasurableSingletonClass 𝒜] [IsProbabilityMeasure P]
    {W : Ω → 𝒲} {Z : Ω → 𝒵} {A : Ω → 𝒜} {q : 𝒵 × 𝒜 → ℝ}
    (hW : Measurable W) (hA : Measurable A)
    (hq_int : Integrable (fun ω ↦ q (Z ω, A ω)) P) :
    IsObservedActionBridge P W Z A q ↔
      (∀ a : 𝒜, ∀ᵐ ω ∂P, 0 < condPropensity P W A a ω) ∧
        P[fun ω ↦ q (Z ω, A ω) | MeasurableSpace.comap (fun ω ↦ (W ω, A ω)) inferInstance] =ᵐ[P]
          fun ω ↦ (condPropensity P W A (A ω) ω)⁻¹ := by
  classical
  let _ := Fintype.ofFinite 𝒜
  have hmWA : MeasurableSpace.comap (fun ω ↦ (W ω, A ω)) inferInstance ≤ mΩ :=
    (hW.prodMk hA).comap_le
  set r : Ω → ℝ := fun ω ↦ (condPropensity P W A (A ω) ω)⁻¹
  have hr_decomp : r = fun ω ↦ ∑ a : 𝒜,
      (A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) ω * (condPropensity P W A a ω)⁻¹ := by
    ext ω
    simp [r, Set.indicator]
  have hr_int : Integrable r P := by
    rw [hr_decomp]
    exact integrable_finsetSum (ε' := ℝ) Finset.univ
      fun a _ ↦ (integrable_indicator_propensity_inv_and_setIntegral hW hA a).1
  have hr_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (W ω, A ω)) inferInstance] r := by
    rw [hr_decomp]
    refine Finset.stronglyMeasurable_fun_sum _ fun a _ ↦ ?_
    have hA_mWA : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (W ω, A ω)) inferInstance]
        (A ⁻¹' {a}) :=
      ⟨Set.univ ×ˢ {a}, MeasurableSet.univ.prod (measurableSet_singleton a), by ext ω; simp⟩
    have hmW_le : MeasurableSpace.comap W inferInstance ≤
        MeasurableSpace.comap (fun ω ↦ (W ω, A ω)) inferInstance := by
      rintro s ⟨B, hB, rfl⟩
      exact ⟨B ×ˢ Set.univ, hB.prod MeasurableSet.univ, by ext ω; simp⟩
    have h1 : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (W ω, A ω)) inferInstance]
        ((A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ))) :=
      stronglyMeasurable_const.indicator hA_mWA
    have h2 : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (W ω, A ω)) inferInstance]
        (fun ω ↦ (condPropensity P W A a ω)⁻¹) :=
      ((stronglyMeasurable_condExp.measurable.inv).mono hmW_le le_rfl).stronglyMeasurable
    exact h1.mul h2
  have hslice_r : ∀ (a : 𝒜) (s : Set Ω),
      MeasurableSet[MeasurableSpace.comap W inferInstance] s →
      ∫ ω in s, (A ⁻¹' {a}).indicator r ω ∂P =
        P.real (s ∩ {ω | 0 < condPropensity P W A a ω}) := by
    intro a s hs
    have heq : (A ⁻¹' {a}).indicator r =
        fun ω ↦ (A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) ω * (condPropensity P W A a ω)⁻¹ := by
      ext ω; by_cases h1 : A ω = a <;> simp [r, Set.indicator, h1]
    rw [heq]
    exact (integrable_indicator_propensity_inv_and_setIntegral hW hA a).2 s hs
  constructor
  · intro hObs
    have hpos : ∀ a : 𝒜, ∀ᵐ ω ∂P, 0 < condPropensity P W A a ω := by
      intro a
      set p := condPropensity P W A a
      set Z₀ := {ω | p ω ≤ 0}
      have hp_mW : Measurable[MeasurableSpace.comap W inferInstance] p :=
        stronglyMeasurable_condExp.measurable
      have hZ₀_mW : MeasurableSet[MeasurableSpace.comap W inferInstance] Z₀ :=
        hp_mW measurableSet_Iic
      have hZ₀ : MeasurableSet Z₀ := hW.comap_le Z₀ hZ₀_mW
      have hA_meas : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
      have hZ_ind_zero : ∀ᵐ ω ∂P.restrict Z₀,
          (A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) ω = 0 := by
        have hint_le : ∫ ω in Z₀, (A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤ 0 := by
          rw [← setIntegral_condExp hW.comap_le ((integrable_const (1 : ℝ)).indicator hA_meas)
            hZ₀_mW]
          exact setIntegral_nonpos hZ₀ fun ω hω ↦ hω
        have hint_nonneg : 0 ≤ ∫ ω in Z₀, (A ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
          setIntegral_nonneg hZ₀ fun ω _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
        exact (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
          ((integrable_const (1 : ℝ)).indicator hA_meas).integrableOn).mp
          (le_antisymm hint_le hint_nonneg)
      have hZ_q_zero : ∫ ω in Z₀, (A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) ω ∂P = 0 := by
        have hae : (A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) =ᵐ[P.restrict Z₀] 0 := by
          filter_upwards [hZ_ind_zero] with ω hω
          by_cases hAa : A ω = a
          · simp [Set.indicator, hAa] at hω
          · simp [Set.indicator, hAa]
        rw [integral_congr_ae hae]
        simp
      have hZ_one : ∫ ω in Z₀, (A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) ω ∂P = P.real Z₀ := by
        rw [← setIntegral_condExp hW.comap_le (hq_int.indicator hA_meas) hZ₀_mW,
          setIntegral_congr_ae hZ₀ ((hObs a).mono fun ω hω _ ↦ hω)]
        simp [Measure.real_def]
      have hPreal : P.real Z₀ = 0 := hZ_one.symm.trans hZ_q_zero
      have hPzero : P Z₀ = 0 := by
        rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hPreal
        exact hPreal.resolve_right (measure_ne_top P Z₀)
      rw [ae_iff]
      convert hPzero using 2
      ext ω
      simp [Z₀]
    refine ⟨hpos, ?_⟩
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmWA hq_int
      (fun _ _ _ ↦ hr_int.integrableOn) ?_ hr_sm.aestronglyMeasurable
    intro u hu _
    refine (setIntegral_comap_pair_eq hW hA hq_int hr_int (fun a s hs ↦ ?_) u hu).symm
    have hA_meas : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
    have h1 : ∫ ω in s, (A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) ω ∂P = P.real s := by
      rw [← setIntegral_condExp hW.comap_le (hq_int.indicator hA_meas) hs,
        setIntegral_congr_ae (hW.comap_le s hs) ((hObs a).mono fun ω hω _ ↦ hω)]
      simp [Measure.real_def]
    rw [h1, hslice_r a s hs]
    have hdiff : P (s \ (s ∩ {ω | 0 < condPropensity P W A a ω})) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hpos a))
      exact fun hlt ↦ hω.2 ⟨hω.1, hlt⟩
    have hmeas_eq : P (s ∩ {ω | 0 < condPropensity P W A a ω}) = P s := by
      have hsub : s ∩ {ω | 0 < condPropensity P W A a ω} ⊆ s := Set.inter_subset_left
      have hcompl : s \ (s ∩ {ω | 0 < condPropensity P W A a ω}) ∪
          (s ∩ {ω | 0 < condPropensity P W A a ω}) = s := Set.sdiff_union_of_subset hsub
      have := measure_union_le (μ := P) (s \ (s ∩ {ω | 0 < condPropensity P W A a ω}))
        (s ∩ {ω | 0 < condPropensity P W A a ω})
      rw [hcompl, hdiff, zero_add] at this
      exact le_antisymm (measure_mono hsub) this
    rw [Measure.real_def, Measure.real_def, hmeas_eq]
  · rintro ⟨hpos, hce⟩ a
    symm
    have hA_meas : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
    refine ae_eq_condExp_of_forall_setIntegral_eq hW.comap_le (hq_int.indicator hA_meas)
      (fun _ _ _ ↦ integrableOn_const) ?_ stronglyMeasurable_const.aestronglyMeasurable
    rintro s ⟨B, hB, rfl⟩ _
    have hs_mW : MeasurableSet[MeasurableSpace.comap W inferInstance] (W ⁻¹' B) := ⟨B, hB, rfl⟩
    have hu_mWA : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (W ω, A ω)) inferInstance]
        (W ⁻¹' B ∩ A ⁻¹' {a}) :=
      ⟨B ×ˢ {a}, hB.prod (measurableSet_singleton a), by ext ω; simp⟩
    have h1 : ∫ ω in W ⁻¹' B, (A ⁻¹' {a}).indicator (fun ω ↦ q (Z ω, A ω)) ω ∂P =
        ∫ ω in W ⁻¹' B, (A ⁻¹' {a}).indicator r ω ∂P := by
      rw [setIntegral_indicator hA_meas, setIntegral_indicator hA_meas,
        ← setIntegral_condExp hmWA hq_int hu_mWA]
      exact setIntegral_congr_ae (hmWA _ hu_mWA) (hce.mono fun ω hω _ ↦ hω)
    rw [h1, hslice_r a _ hs_mW]
    have hdiff : P ((W ⁻¹' B) \ ((W ⁻¹' B) ∩ {ω | 0 < condPropensity P W A a ω})) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hpos a))
      exact fun hlt ↦ hω.2 ⟨hω.1, hlt⟩
    have hmeas_eq : P ((W ⁻¹' B) ∩ {ω | 0 < condPropensity P W A a ω}) = P (W ⁻¹' B) := by
      have hsub : (W ⁻¹' B) ∩ {ω | 0 < condPropensity P W A a ω} ⊆ W ⁻¹' B :=
        Set.inter_subset_left
      have hcompl : (W ⁻¹' B) \ ((W ⁻¹' B) ∩ {ω | 0 < condPropensity P W A a ω}) ∪
          ((W ⁻¹' B) ∩ {ω | 0 < condPropensity P W A a ω}) = W ⁻¹' B :=
        Set.sdiff_union_of_subset hsub
      have := measure_union_le (μ := P)
        ((W ⁻¹' B) \ ((W ⁻¹' B) ∩ {ω | 0 < condPropensity P W A a ω}))
        ((W ⁻¹' B) ∩ {ω | 0 < condPropensity P W A a ω})
      rw [hcompl, hdiff, zero_add] at this
      exact le_antisymm (measure_mono hsub) this
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hmeas_eq]

/-- Inverse-propensity equivalence under positive conditional propensities. -/
theorem isObservedActionBridge_iff_condExp_of_pos [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒜] [Finite 𝒜] [MeasurableSingletonClass 𝒜] [IsProbabilityMeasure P]
    {W : Ω → 𝒲} {Z : Ω → 𝒵} {A : Ω → 𝒜} {q : 𝒵 × 𝒜 → ℝ}
    (hW : Measurable W) (hA : Measurable A)
    (hq_int : Integrable (fun ω ↦ q (Z ω, A ω)) P)
    (hpos : ∀ a : 𝒜, ∀ᵐ ω ∂P, 0 < condPropensity P W A a ω) :
    IsObservedActionBridge P W Z A q ↔
      P[fun ω ↦ q (Z ω, A ω) | MeasurableSpace.comap (fun ω ↦ (W ω, A ω)) inferInstance] =ᵐ[P]
        fun ω ↦ (condPropensity P W A (A ω) ω)⁻¹ := by
  rw [isObservedActionBridge_iff_condExp hW hA hq_int]
  exact and_iff_right hpos

end Characterizations

end

end ProbabilityTheory
