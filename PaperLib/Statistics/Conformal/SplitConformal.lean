module

public import PaperLib.Statistics.Conformal.Split
public import PaperLib.Statistics.Conformal.ConditionalExchangeability
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Probability.Independence.Basic
import PaperLib.Data.Fintype.OrderStatistic

/-!
# Split Conformal Prediction: Marginal and Conditional Coverage

Finite-sample distribution-free coverage theorems for split conformal prediction under
`TauCeti.Probability.ExchangeableFamily` and
`PaperLib.ProbabilityTheory.ConditionallyExchangeableFamily`, built on
`ProbabilityTheory.conformalQuantile` and `ProbabilityTheory.splitConformalSet` from
`PaperLib.Statistics.Conformal.Split`:

1. **Marginal split conformal coverage
   (`PaperLib.ProbabilityTheory.split_conformal_marginal_coverage`)**: under exchangeability of
   `((X_i, Y_i))_{i=0}^n` and joint measurability of the nonconformity score `S : X → Y → ℝ`,
   `splitConformalSet S (fun i ↦ Z i.castSucc) X_n α` covers `Y_n` with probability at least
   `1 - α` for every `α ≥ 0`.
2. **Conditional and integrated split conformal coverage
   (`PaperLib.ProbabilityTheory.split_conformal_conditional_coverage_measure`,
   `PaperLib.ProbabilityTheory.split_conformal_conditional_coverage_ae`,
   `PaperLib.ProbabilityTheory.split_conformal_integrated_coverage`)**: conditional on an arbitrary
   random element `Θ` under `ConditionallyExchangeableFamily μ Z Θ` (in particular, conditional on
   a proper training fold disjoint from the calibration fold even when samples are merely
   exchangeable rather than independent), both the `σ(Θ)`-conditional coverage and the marginalized
   coverage exceed `1 - α`.
3. **Sharpness counterexample
   (`PaperLib.ProbabilityTheory.splitConformal_unexchangeable_counterexample`)**:
   failure of marginal coverage when exchangeability fails.

## Main declarations

- `PaperLib.ProbabilityTheory.measurableSet_mem_splitConformalSet`
- `PaperLib.ProbabilityTheory.split_conformal_marginal_coverage`
- `PaperLib.ProbabilityTheory.split_conformal_marginal_coverage_real`
- `PaperLib.ProbabilityTheory.split_conformal_marginal_coverage_of_exchangeableAt`
- `PaperLib.ProbabilityTheory.split_conformal_conditional_coverage_measure`
- `PaperLib.ProbabilityTheory.split_conformal_conditional_coverage_ae`
- `PaperLib.ProbabilityTheory.split_conformal_integrated_coverage`
- `PaperLib.ProbabilityTheory.splitConformal_unexchangeable_counterexample`
-/

public section

open MeasureTheory Set ProbabilityTheory

namespace PaperLib.ProbabilityTheory

private lemma le_orderStatistic_castSucc_iff_le_orderStatistic {α : Type*} [LinearOrder α]
    {n : ℕ} (v : Fin (n + 1) → α) (k₀ : Fin n) :
    v (Fin.last n) ≤ TauCeti.orderStatistic k₀ (fun i ↦ v i.castSucc) ↔
      v (Fin.last n) ≤ TauCeti.orderStatistic ⟨k₀.1, Nat.lt_succ_of_lt k₀.2⟩ v := by
  have hcard :
      Finset.card (Finset.univ.filter fun j : Fin (n + 1) ↦ v j < v (Fin.last n)) =
        Finset.card (Finset.univ.filter fun i : Fin n ↦ v i.castSucc < v (Fin.last n)) := by
    refine (Finset.card_bij (fun i _ ↦ i.castSucc) ?_ ?_ ?_).symm
    · intro i hi
      simpa using hi
    · intro _ _ _ _ h
      exact Fin.castSucc_injective _ h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjne : j.1 ≠ n := by
        intro hjn
        have hlast : j = Fin.last n := Fin.ext hjn
        rw [hlast] at hj
        exact lt_irrefl _ hj
      refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      simpa using hj
  rw [← not_lt, ← not_lt, TauCeti.orderStatistic_lt_iff, TauCeti.orderStatistic_lt_iff, hcard]

/-! ### Finite-sample marginal split conformal coverage -/

section MarginalCoverage

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- Measurability of the split conformal coverage event
`{ω | Y_n ω ∈ splitConformalSet S (fun i ↦ Z i.castSucc ω) (X_n ω) α}`. -/
theorem measurableSet_mem_splitConformalSet {n : ℕ} (α : ℝ)
    {S : X → Y → ℝ} (hS : Measurable (Function.uncurry S))
    {Z : Fin (n + 1) → Ω → X × Y} (hZ : ∀ i, Measurable (Z i)) :
    MeasurableSet {ω | (Z (Fin.last n) ω).2 ∈
      splitConformalSet S (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} := by
  have hV : ∀ i : Fin (n + 1), Measurable (fun ω ↦ S (Z i ω).1 (Z i ω).2) := fun i ↦
    hS.comp ((measurable_fst.comp (hZ i)).prodMk (measurable_snd.comp (hZ i)))
  have hq : Measurable (fun ω ↦
      conformalQuantile α (fun i : Fin n ↦ S (Z i.castSucc ω).1 (Z i.castSucc ω).2)) :=
    (measurable_conformalQuantile α).comp (Measurable.of_eval fun i : Fin n ↦ hV i.castSucc)
  have hlast : Measurable
      (fun ω ↦ ((S (Z (Fin.last n) ω).1 (Z (Fin.last n) ω).2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.measurable.comp (hV (Fin.last n))
  simpa only [mem_splitConformalSet_iff] using measurableSet_le hlast hq

/-- **Finite-sample split conformal marginal coverage**: for any probability measure `μ`, any
`α ≥ 0`, any jointly measurable nonconformity score `S : X → Y → ℝ`, and any exchangeable family
`Z : Fin (n + 1) → Ω → X × Y`, the test observation falls in the split conformal prediction set
with probability at least `1 - α`. -/
theorem split_conformal_marginal_coverage {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) {S : X → Y → ℝ} (hS : Measurable (Function.uncurry S))
    {Z : Fin (n + 1) → Ω → X × Y} (hZ : ∀ i, Measurable (Z i))
    (hZ_exch : TauCeti.Probability.ExchangeableFamily μ Z) :
    ENNReal.ofReal (1 - α) ≤ μ {ω | (Z (Fin.last n) ω).2 ∈
      splitConformalSet S (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} := by
  let Z' : Ω → Fin (n + 1) → X × Y := fun ω i ↦ Z i ω
  have hZ'_meas : Measurable Z' := Measurable.of_eval hZ
  have hZ'_exch : IsExchangeable Z' μ :=
    (isExchangeable_iff_exchangeableFamily hZ'_meas.aemeasurable).mpr hZ_exch
  have hreal := measureReal_mem_splitConformalSet_ge hZ'_exch hZ'_meas.aemeasurable hS hα
  rw [measureReal_def] at hreal
  exact ENNReal.ofReal_le_of_le_toReal hreal

/-- Real-valued probability form `1 - α ≤ μ.real ...` of `split_conformal_marginal_coverage`. -/
theorem split_conformal_marginal_coverage_real {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) {S : X → Y → ℝ} (hS : Measurable (Function.uncurry S))
    {Z : Fin (n + 1) → Ω → X × Y} (hZ : ∀ i, Measurable (Z i))
    (hZ_exch : TauCeti.Probability.ExchangeableFamily μ Z) :
    1 - α ≤ μ.real {ω | (Z (Fin.last n) ω).2 ∈
      splitConformalSet S (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} := by
  have h := split_conformal_marginal_coverage hα hS hZ hZ_exch
  have hfin : μ {ω | (Z (Fin.last n) ω).2 ∈
      splitConformalSet S (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} ≠ ⊤ :=
    measure_ne_top μ _
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h

/-- Specialization of `split_conformal_marginal_coverage` to a `ℕ`-indexed process satisfying
`TauCeti.Probability.ExchangeableAt μ Z (n + 1)`. -/
theorem split_conformal_marginal_coverage_of_exchangeableAt {n : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    {S : X → Y → ℝ} (hS : Measurable (Function.uncurry S))
    {Z : ℕ → Ω → X × Y} (hZ : ∀ i, Measurable (Z i))
    (hZ_exch : TauCeti.Probability.ExchangeableAt μ Z (n + 1)) :
    ENNReal.ofReal (1 - α) ≤ μ {ω | (Z n ω).2 ∈
      splitConformalSet S (fun i : Fin n ↦ Z i.1 ω) (Z n ω).1 α} := by
  simpa using split_conformal_marginal_coverage hα hS (fun i : Fin (n + 1) ↦ hZ i.1)
    (ExchangeableAt.exchangeableFamily_fin hZ_exch fun i ↦ (hZ i.1).aemeasurable)

end MarginalCoverage

/-! ### Conditional and integrated split conformal coverage -/

section ConditionalCoverage

variable {Ω T X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- **Conditional split conformal coverage (measure form)**: when `Z : Fin (n + 1) → Ω → X × Y` is
conditionally exchangeable given `Θ : Ω → T` and `S : T → X → Y → ℝ` is jointly measurable, every
event `G` measurable with respect to `σ(Θ)` satisfies `ENNReal.ofReal (1 - α) * μ G ≤ μ (G ∩ E)`. -/
theorem split_conformal_conditional_coverage_measure {n : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    {Θ : Ω → T} (hΘ : Measurable Θ)
    {S : T → X → Y → ℝ} (hS : Measurable (fun p : (T × X) × Y ↦ S p.1.1 p.1.2 p.2))
    {Z : Fin (n + 1) → Ω → X × Y} (hZ : ∀ i, Measurable (Z i))
    (hZ_cond : ConditionallyExchangeableFamily μ Z Θ)
    {G : Set Ω} (hG : MeasurableSet[MeasurableSpace.comap Θ ‹MeasurableSpace T›] G) :
    ENNReal.ofReal (1 - α) * μ G ≤ μ (G ∩ {ω | (Z (Fin.last n) ω).2 ∈
      splitConformalSet (S (Θ ω)) (fun i : Fin n ↦ Z i.castSucc ω)
        (Z (Fin.last n) ω).1 α}) := by
  obtain ⟨C, hC, rfl⟩ := hG
  let V : Fin (n + 1) → Ω → ℝ := fun i ω ↦ S (Θ ω) (Z i ω).1 (Z i ω).2
  have hV_meas : ∀ i, Measurable (V i) := fun i ↦
    hS.comp ((hΘ.prodMk (measurable_fst.comp (hZ i))).prodMk (measurable_snd.comp (hZ i)))
  have hV_cond : ConditionallyExchangeableFamily μ V Θ := by
    let φ : T → X × Y → ℝ := fun t z ↦ S t z.1 z.2
    have hφ : Measurable (Function.uncurry φ) :=
      hS.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    exact hZ_cond.comp_measurable (fun i ↦ (hZ i).aemeasurable) hΘ.aemeasurable hφ
  have hE_eq : {ω | (Z (Fin.last n) ω).2 ∈
      splitConformalSet (S (Θ ω)) (fun i : Fin n ↦ Z i.castSucc ω)
        (Z (Fin.last n) ω).1 α} =
      {ω | (V (Fin.last n) ω : EReal) ≤
        conformalQuantile α (fun i : Fin n ↦ V i.castSucc ω)} := by
    ext ω
    simp [V, mem_splitConformalSet_iff]
  rw [hE_eq]
  by_cases h1 : 1 ≤ α
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h1), zero_mul]
    exact bot_le
  · push Not at h1
    by_cases hlt : α < 1 / ((n : ℝ) + 1)
    · have huniv : {ω | (V (Fin.last n) ω : EReal) ≤
          conformalQuantile α (fun i : Fin n ↦ V i.castSucc ω)} = univ := by
        ext ω
        simp [conformalQuantile_of_lt_inv_succ hlt]
      rw [huniv, inter_univ]
      exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by linarith))
    · have hlo : 1 / ((n : ℝ) + 1) ≤ α := le_of_not_gt hlt
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hr_pos : 0 < (1 - α) * ((n : ℝ) + 1) := mul_pos (sub_pos.mpr h1) hn1_pos
      have hr_le : (1 - α) * ((n : ℝ) + 1) ≤ n := by
        have hmul : 1 ≤ α * ((n : ℝ) + 1) := (div_le_iff₀ hn1_pos).mp hlo
        linarith
      let r : ℕ := Nat.ceil ((1 - α) * ((n : ℝ) + 1))
      have hr1 : 1 ≤ r := Nat.one_le_ceil_iff.mpr hr_pos
      have hrn : r ≤ n := Nat.ceil_le.mpr hr_le
      let k₀ : Fin n := ⟨r - 1, by omega⟩
      let k : Fin (n + 1) := ⟨r - 1, by omega⟩
      have hset : {ω | (V (Fin.last n) ω : EReal) ≤
          conformalQuantile α (fun i : Fin n ↦ V i.castSucc ω)} =
          {ω | V (Fin.last n) ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)} := by
        ext ω
        simp only [mem_ofPred_eq, conformalQuantile_eq_coe_of_mem_Ico _ hlo h1,
          EReal.coe_le_coe_iff]
        exact le_orderStatistic_castSucc_iff_le_orderStatistic (fun i ↦ V i ω) k₀
      rw [hset]
      have hmeas_j : ∀ j : Fin (n + 1),
          MeasurableSet (Θ ⁻¹' C ∩ {ω | V j ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)}) :=
        fun j ↦ (hΘ hC).inter (measurableSet_le (hV_meas j)
          ((TauCeti.measurable_orderStatistic k).comp (Measurable.of_eval hV_meas)))
      have hperm_eq : ∀ j : Fin (n + 1),
          μ (Θ ⁻¹' C ∩ {ω | V j ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)}) =
            μ (Θ ⁻¹' C ∩ {ω | V (Fin.last n) ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)}) := by
        intro j
        let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j (Fin.last n)
        let B : Set ((Fin (n + 1) → ℝ) × T) :=
          {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ TauCeti.orderStatistic k v} ×ˢ C
        have hB : MeasurableSet B :=
          (measurableSet_le (measurable_pi_apply (Fin.last n))
            (TauCeti.measurable_orderStatistic k)).prod hC
        have hVT : Measurable (fun ω ↦ (fun i ↦ V i ω, Θ ω)) :=
          (Measurable.of_eval hV_meas).prodMk hΘ
        have hVτT : Measurable (fun ω ↦ (fun i ↦ V (τ i) ω, Θ ω)) :=
          (Measurable.of_eval fun i ↦ hV_meas (τ i)).prodMk hΘ
        have hpre1 : Θ ⁻¹' C ∩ {ω | V j ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)} =
            (fun ω ↦ (fun i ↦ V (τ i) ω, Θ ω)) ⁻¹' B := by
          ext ω
          simp only [B, τ, mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq,
            Equiv.swap_apply_right, and_comm]
          have hord : TauCeti.orderStatistic k (fun i ↦ V (Equiv.swap j (Fin.last n) i) ω) =
              TauCeti.orderStatistic k (fun i ↦ V i ω) :=
            TauCeti.orderStatistic_comp_perm k (fun i ↦ V i ω) (Equiv.swap j (Fin.last n))
          rw [hord]
        have hpre2 : Θ ⁻¹' C ∩ {ω | V (Fin.last n) ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)} =
            (fun ω ↦ (fun i ↦ V i ω, Θ ω)) ⁻¹' B := by
          ext ω
          simp [B, and_comm]
        rw [hpre1, hpre2, ← Measure.map_apply hVτT hB, ← Measure.map_apply hVT hB,
          (conditionallyExchangeableFamily_iff _ _ _).mp hV_cond τ]
      have hsum_meas :
          ∑ j : Fin (n + 1),
              μ (Θ ⁻¹' C ∩ {ω | V j ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)}) =
            ∫⁻ ω, ∑ j : Fin (n + 1),
              ((Θ ⁻¹' C ∩ {ω' | V j ω' ≤ TauCeti.orderStatistic k (fun i ↦ V i ω')}).indicator
                (fun _ : Ω ↦ (1 : ENNReal)) ω) ∂μ := by
        refine Finset.induction_on (Finset.univ : Finset (Fin (n + 1))) ?_ ?_
        · simp
        · intro j s hjs ih
          have h1 :
              μ (Θ ⁻¹' C ∩ {ω | V j ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)}) =
              ∫⁻ ω, ((Θ ⁻¹' C ∩ {ω' | V j ω' ≤ TauCeti.orderStatistic k (fun i ↦ V i ω')}).indicator
                (fun _ : Ω ↦ (1 : ENNReal)) ω) ∂μ := (lintegral_indicator_one (hmeas_j j)).symm
          rw [Finset.sum_insert hjs, ih, h1,
            ← lintegral_add_left (measurable_const.indicator (hmeas_j j))]
          congr 1 with ω
          rw [Finset.sum_insert hjs]
      have hpointwise : ∀ ω,
          (Θ ⁻¹' C).indicator (fun _ ↦ ((r : ℕ) : ENNReal)) ω ≤
            ∑ j : Fin (n + 1),
              ((Θ ⁻¹' C ∩ {ω' | V j ω' ≤ TauCeti.orderStatistic k (fun i ↦ V i ω')}).indicator
                (fun _ : Ω ↦ (1 : ENNReal)) ω) := by
        intro ω
        by_cases hω : ω ∈ Θ ⁻¹' C
        · simp only [indicator_of_mem hω]
          have hcard : r ≤
              Finset.card (Finset.univ.filter fun j : Fin (n + 1) ↦
                V j ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)) := by
            have hc : (k : ℕ) < (Finset.univ.filter fun j : Fin (n + 1) ↦
                V j ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)).card :=
              (TauCeti.orderStatistic_le_iff k _ _).mp le_rfl
            have hk_val : (k : ℕ) = r - 1 := rfl
            omega
          have hsum_eq :
              ∑ j : Fin (n + 1),
                ((Θ ⁻¹' C ∩ {ω' | V j ω' ≤ TauCeti.orderStatistic k (fun i ↦ V i ω')}).indicator
                  (fun _ : Ω ↦ (1 : ENNReal)) ω) =
                ((Finset.univ.filter fun j : Fin (n + 1) ↦
                  V j ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)).card : ENNReal) := by
            rw [← Finset.sum_boole]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : V j ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω) <;> simp [hω, hj]
          rw [hsum_eq]
          exact Nat.cast_le.mpr hcard
        · simp [indicator_of_notMem hω]
      have hbound : ((r : ℕ) : ENNReal) * μ (Θ ⁻¹' C) ≤
          ((n + 1 : ℕ) : ENNReal) *
            μ (Θ ⁻¹' C ∩ {ω | V (Fin.last n) ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)}) := by
        calc
          ((r : ℕ) : ENNReal) * μ (Θ ⁻¹' C) =
              ∫⁻ ω, (Θ ⁻¹' C).indicator (fun _ ↦ ((r : ℕ) : ENNReal)) ω ∂μ := by
            rw [lintegral_indicator (hΘ hC), setLIntegral_const]
          _ ≤ ∫⁻ ω, ∑ j : Fin (n + 1),
                ((Θ ⁻¹' C ∩ {ω' | V j ω' ≤ TauCeti.orderStatistic k (fun i ↦ V i ω')}).indicator
                  (fun _ : Ω ↦ (1 : ENNReal)) ω) ∂μ := lintegral_mono hpointwise
          _ = ∑ j : Fin (n + 1),
                μ (Θ ⁻¹' C ∩ {ω | V j ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)}) :=
              hsum_meas.symm
          _ = ((n + 1 : ℕ) : ENNReal) *
                μ (Θ ⁻¹' C ∩
                  {ω | V (Fin.last n) ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)}) := by
              simp [hperm_eq]
      have hdiv : 1 - α ≤ (r : ℝ) / ((n : ℝ) + 1) := by
        rw [le_div_iff₀ hn1_pos]
        exact Nat.le_ceil _
      calc
        ENNReal.ofReal (1 - α) * μ (Θ ⁻¹' C) ≤
            (((r : ℕ) : ENNReal) / ((n + 1 : ℕ) : ENNReal)) * μ (Θ ⁻¹' C) := by
          gcongr
          refine (ENNReal.ofReal_le_ofReal hdiv).trans ?_
          rw [ENNReal.ofReal_div_of_pos hn1_pos, ENNReal.ofReal_natCast]
          norm_cast
        _ = (((r : ℕ) : ENNReal) * μ (Θ ⁻¹' C)) / ((n + 1 : ℕ) : ENNReal) := by
          simp only [div_eq_mul_inv, mul_right_comm]
        _ ≤ (((n + 1 : ℕ) : ENNReal) *
              μ (Θ ⁻¹' C ∩ {ω | V (Fin.last n) ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)})) /
              ((n + 1 : ℕ) : ENNReal) := by
          gcongr
        _ = μ (Θ ⁻¹' C ∩ {ω | V (Fin.last n) ω ≤ TauCeti.orderStatistic k (fun i ↦ V i ω)}) := by
          rw [mul_comm, ENNReal.mul_div_cancel_right (by positivity) (ENNReal.natCast_ne_top _)]

/-- **Conditional split conformal coverage (`condExp` a.e. form)**: almost everywhere under `μ`,
`1 - α ≤ μ[E.indicator 1 | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω`. -/
theorem split_conformal_conditional_coverage_ae {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) {Θ : Ω → T} (hΘ : Measurable Θ)
    {S : T → X → Y → ℝ} (hS : Measurable (fun p : (T × X) × Y ↦ S p.1.1 p.1.2 p.2))
    {Z : Fin (n + 1) → Ω → X × Y} (hZ : ∀ i, Measurable (Z i))
    (hZ_cond : ConditionallyExchangeableFamily μ Z Θ) :
    ∀ᵐ ω ∂μ, 1 - α ≤
      μ[{ω' | (Z (Fin.last n) ω').2 ∈
          splitConformalSet (S (Θ ω')) (fun i : Fin n ↦ Z i.castSucc ω')
            (Z (Fin.last n) ω').1 α}.indicator (1 : Ω → ℝ) |
        MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω := by
  let E : Set Ω := {ω' | (Z (Fin.last n) ω').2 ∈
    splitConformalSet (S (Θ ω')) (fun i : Fin n ↦ Z i.castSucc ω')
      (Z (Fin.last n) ω').1 α}
  have hm : MeasurableSpace.comap Θ ‹MeasurableSpace T› ≤ ‹MeasurableSpace Ω› := hΘ.comap_le
  have hE : MeasurableSet E := by
    let V : Fin (n + 1) → Ω → ℝ := fun i ω ↦ S (Θ ω) (Z i ω).1 (Z i ω).2
    have hV : ∀ i : Fin (n + 1), Measurable (V i) := fun i ↦
      hS.comp ((hΘ.prodMk (measurable_fst.comp (hZ i))).prodMk (measurable_snd.comp (hZ i)))
    have hq : Measurable (fun ω ↦ conformalQuantile α (fun i : Fin n ↦ V i.castSucc ω)) :=
      (measurable_conformalQuantile α).comp (Measurable.of_eval fun i : Fin n ↦ hV i.castSucc)
    have hlast : Measurable (fun ω ↦ ((V (Fin.last n) ω : ℝ) : EReal)) :=
      continuous_coe_real_ereal.measurable.comp (hV (Fin.last n))
    simpa only [E, mem_splitConformalSet_iff] using measurableSet_le hlast hq
  let bad : Set Ω :=
    {ω | μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω < 1 - α}
  have hbad_m : MeasurableSet[MeasurableSpace.comap Θ ‹MeasurableSpace T›] bad :=
    @measurableSet_lt _ _ _ _ _ (MeasurableSpace.comap Θ ‹MeasurableSpace T›) _ _ _ _ _
      stronglyMeasurable_condExp.measurable measurable_const
  by_contra hnot
  have hbad_ne_zero : μ bad ≠ 0 := by
    intro h0
    apply hnot
    rw [ae_iff]
    have hset_eq :
        {ω | ¬ 1 - α ≤
          μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω} = bad := by
      ext ω
      simp only [mem_ofPred_eq, bad]
      constructor <;> intro h <;> linarith
    rw [hset_eq]
    exact h0
  have hbad_pos : 0 < μ bad := pos_iff_ne_zero.mpr hbad_ne_zero
  have hbad_ne_top : μ bad ≠ ⊤ := measure_ne_top μ bad
  have hmeas_bound : ENNReal.ofReal (1 - α) * μ bad ≤ μ (bad ∩ E) :=
    split_conformal_conditional_coverage_measure hα hΘ hS hZ hZ_cond hbad_m
  have hreal_bound : (1 - α) * μ.real bad ≤ μ.real (bad ∩ E) := by
    by_cases h1 : 1 ≤ α
    · have hce_nonneg : ∀ᵐ ω ∂μ,
          0 ≤ μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω :=
        condExp_nonneg (.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have hbad_zero : μ bad = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) hce_nonneg
        have hlt :
            μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω < 1 - α :=
          hω
        simp only [mem_compl_iff, mem_ofPred_eq, not_le]
        linarith
      exact absurd hbad_zero hbad_pos.ne'
    · push Not at h1
      have hnonneg : 0 ≤ 1 - α := sub_nonneg.mpr h1.le
      dsimp only [Measure.real]
      have hmul :
          ENNReal.ofReal ((1 - α) * (μ bad).toReal) ≤ ENNReal.ofReal (μ (bad ∩ E)).toReal := by
        rw [ENNReal.ofReal_mul hnonneg, ENNReal.ofReal_toReal hbad_ne_top,
          ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact hmeas_bound
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hmul
  have hint1 : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hE
  have hint_eq : ∫ ω in bad,
      μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω ∂μ =
      μ.real (bad ∩ E) := by
    rw [setIntegral_condExp hm hint1 hbad_m]
    change ∫ ω in bad, E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂μ = μ.real (bad ∩ E)
    rw [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply hE, Set.inter_comm]
    rfl
  have hf_nonneg : ∀ ω ∈ bad,
      0 ≤ (1 - α) - μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω := by
    intro ω hω
    have hlt :
        μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω < 1 - α := hω
    exact sub_nonneg.mpr hlt.le
  have hconst_int : IntegrableOn (fun _ : Ω ↦ (1 - α)) bad μ :=
    integrableOn_const
  have hdiff_pos : 0 < ∫ ω in bad,
      ((1 - α) -
        μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' (hm _ hbad_m)).mpr (.of_forall hf_nonneg))
      (hconst_int.sub integrable_condExp.integrableOn)]
    have hsupp : bad ⊆
        Function.support (fun ω ↦
          (1 - α) - μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω) ∩
          bad := by
      intro ω hω
      refine ⟨?_, hω⟩
      have hlt :
          μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω < 1 - α := hω
      have hpos_sub :
          0 < (1 - α) -
            μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω := by
        linarith
      simp only [Function.mem_support, ne_eq]
      exact ne_of_gt hpos_sub
    exact lt_of_lt_of_le hbad_pos (measure_mono hsupp)
  rw [integral_sub hconst_int integrable_condExp.integrableOn,
    setIntegral_const, smul_eq_mul, mul_comm, hint_eq] at hdiff_pos
  linarith

/-- **Integrated (marginalized) split conformal coverage**: integrating conditional coverage over
`Θ` yields `ENNReal.ofReal (1 - α) ≤ μ E`. -/
theorem split_conformal_integrated_coverage {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) {Θ : Ω → T} (hΘ : Measurable Θ)
    {S : T → X → Y → ℝ} (hS : Measurable (fun p : (T × X) × Y ↦ S p.1.1 p.1.2 p.2))
    {Z : Fin (n + 1) → Ω → X × Y} (hZ : ∀ i, Measurable (Z i))
    (hZ_cond : ConditionallyExchangeableFamily μ Z Θ) :
    ENNReal.ofReal (1 - α) ≤ μ {ω | (Z (Fin.last n) ω).2 ∈
      splitConformalSet (S (Θ ω)) (fun i : Fin n ↦ Z i.castSucc ω)
        (Z (Fin.last n) ω).1 α} := by
  have h := split_conformal_conditional_coverage_measure hα hΘ hS hZ hZ_cond
    (MeasurableSet.univ : MeasurableSet[MeasurableSpace.comap Θ ‹MeasurableSpace T›] univ)
  simpa using h

end ConditionalCoverage

/-! ### Sharpness counterexample -/

section SharpnessWitness

/-- **Sharpness counterexample (failure of coverage without exchangeability)**: on `Ω = Unit`
with Dirac measure `Measure.dirac ()`, `n = 1`, `α = 1/2`, `S(x, y) = y`, `Z 0 = (0, 0)`, and
`Z 1 = (0, 1)`, all hypotheses of `split_conformal_marginal_coverage` hold except exchangeability,
yet `conformalQuantile (1 / 2) ![0] = 0` and the coverage probability vanishes (`0 < 1/2`). -/
theorem splitConformal_unexchangeable_counterexample :
    let μ : Measure Unit := Measure.dirac ()
    let Z : Fin 2 → Unit → Unit × ℝ := ![fun _ ↦ ((), 0), fun _ ↦ ((), 1)]
    let S : Unit → ℝ → ℝ := fun _ y ↦ y
    μ {ω | (Z (Fin.last 1) ω).2 ∈
      splitConformalSet S (fun i : Fin 1 ↦ Z i.castSucc ω) (Z (Fin.last 1) ω).1 (1 / 2)} = 0 ∧
      (0 : ENNReal) < ENNReal.ofReal (1 - (1 / 2 : ℝ)) := by
  intro μ Z S
  have hq : conformalQuantile (1 / 2 : ℝ) (fun _ : Fin 1 ↦ (0 : ℝ)) = (0 : ℝ) := by
    rw [conformalQuantile_eq_coe_of_mem_Ico _ (by norm_num) (by norm_num)]
    congr 1
    rw [← Fintype.orderStatistic_fin, Fintype.orderStatistic_const]
  have hempty : {ω | (Z (Fin.last 1) ω).2 ∈
      splitConformalSet S (fun i : Fin 1 ↦ Z i.castSucc ω)
        (Z (Fin.last 1) ω).1 (1 / 2)} = ∅ := by
    ext ω
    have hvec : (fun i : Fin 1 ↦ S (Z i.castSucc ω).1 (Z i.castSucc ω).2) =
        fun _ : Fin 1 ↦ (0 : ℝ) := by
      ext i
      fin_cases i
      rfl
    rw [mem_ofPred_eq, mem_splitConformalSet_iff, hvec, hq]
    simp [Z, S]
  rw [hempty, measure_empty]
  refine ⟨rfl, ?_⟩
  rw [ENNReal.ofReal_pos]
  norm_num

end SharpnessWitness

end PaperLib.ProbabilityTheory
