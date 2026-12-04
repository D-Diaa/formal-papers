module

public import PaperLib.Probability.ExtremeValue.HesitantRecord.BetaRecords
public import PaperLib.Probability.ExtremeValue.HesitantRecord.MarkovChain

import TauCeti.Probability.Distributions.Beta.Quantile

/-!
# HASPLID Record Counts, Stirling-First PMF, and Digamma Mean

This module bridges the genuine $\mathrm{HASPLID}(\alpha, \lambda; \rho)$ Ionescu–Tulcea Markov
chain measure `hesitantChainMeasure ρ α lam` (`MarkovChain.lean`) to the Beta–Bernoulli
transition framework `HasBetaHesitantTransitions` (`BetaRecords.lean`), proving
Zabinsky–Bulger–Khompatraporn (2010) Propositions 5 and 6 directly on
`hesitantChainMeasure ρ α lam`:

1. **Transformed level and stepwise record indicators**:
   `PaperLib.ProbabilityTheory.hesitantBetaLevel ρ α n ω := (cdf ρ (ω n)) ^ α` and
   `PaperLib.ProbabilityTheory.hesitantRecordBool n ω`, defined as `true` at `n = 0` and
   `decide (ω n < ω (n - 1))` for `n ≥ 1`, together with measurability, bounds, and
   deterministic/almost-sure equivalence with `IsStrictLowerRecord` and `lowerRecordCount` on
   antitone trajectories.
2. **Beta–Bernoulli transition bridge**:
   under `[IsProbabilityMeasure ρ]`, `0 < α`, `0 < lam`, and `Continuous (cdf ρ)`,
   `PaperLib.ProbabilityTheory.hasBetaHesitantTransitions_hesitantChainMeasure` establishes
   `HasBetaHesitantTransitions (hesitantChainMeasure ρ α lam) (hesitantBetaLevel ρ α)`
   `hesitantRecordBool (lam / α)` by pushing `powerLawMeasure ρ lam` and
   `condPowerLawMeasure ρ lam (ω n)` through `z ↦ (cdf ρ z) ^ α` via
   `TauCeti.Probability.betaMeasure_map_rpow_one_right` and applying one-step hesitate/jump
   disintegration (`lintegral_hesitantChainMeasure_hesitate_step`,
   `lintegral_hesitantChainMeasure_jump_step`).
3. **Record independence, Stirling-first PMF (Proposition 5), and digamma mean (Proposition 6)**:
   `PaperLib.ProbabilityTheory.iIndepFun_isStrictLowerRecord_hesitantChainMeasure`,
   `PaperLib.ProbabilityTheory.iIndepSet_isStrictLowerRecord_hesitantChainMeasure`,
   `PaperLib.ProbabilityTheory.probReal_isStrictLowerRecord_hesitantChainMeasure`,
   `PaperLib.ProbabilityTheory.pgf_lowerRecordCount_hesitantChainMeasure`,
   `PaperLib.ProbabilityTheory.probReal_lowerRecordCount_hesitantChainMeasure`, and
   `PaperLib.ProbabilityTheory.integral_lowerRecordCount_hesitantChainMeasure`.
4. **Concrete uniform-domain witnesses**:
   exact evaluations on `TauCeti.Probability.uniformMeasure 0 1` at `α = 1, lam = 2, j = 2, k = 1`
   (`1 / 3` and expected count `5 / 3`) and at the genuinely hesitant parameters `α = 2, lam = 4`.

## Main declarations

* `PaperLib.ProbabilityTheory.hesitantBetaLevel`,
  `PaperLib.ProbabilityTheory.hesitantBetaLevel_def`,
  `PaperLib.ProbabilityTheory.hesitantBetaLevel_apply`,
  `PaperLib.ProbabilityTheory.measurable_hesitantBetaLevel`.
* `PaperLib.ProbabilityTheory.hesitantRecordBool`,
  `PaperLib.ProbabilityTheory.hesitantRecordBool_def`,
  `PaperLib.ProbabilityTheory.hesitantRecordBool_zero`,
  `PaperLib.ProbabilityTheory.hesitantRecordBool_succ_eq_true`,
  `PaperLib.ProbabilityTheory.hesitantRecordBool_succ_eq_false`,
  `PaperLib.ProbabilityTheory.measurable_hesitantRecordBool`.
* `PaperLib.ProbabilityTheory.isStrictLowerRecord_iff_hesitantRecordBool_of_antitone`,
  `PaperLib.ProbabilityTheory.lowerRecordCount_eq_betaRecordCount_of_antitone`,
  `PaperLib.ProbabilityTheory.ae_isStrictLowerRecord_iff_hesitantRecordBool`,
  `PaperLib.ProbabilityTheory.ae_lowerRecordCount_eq_betaRecordCount`.
* `PaperLib.ProbabilityTheory.hasBetaHesitantTransitions_hesitantChainMeasure`.
* `PaperLib.ProbabilityTheory.iIndepFun_isStrictLowerRecord_hesitantChainMeasure`,
  `PaperLib.ProbabilityTheory.iIndepSet_isStrictLowerRecord_hesitantChainMeasure`,
  `PaperLib.ProbabilityTheory.probReal_isStrictLowerRecord_hesitantChainMeasure`,
  `PaperLib.ProbabilityTheory.pgf_lowerRecordCount_hesitantChainMeasure`,
  `PaperLib.ProbabilityTheory.probReal_lowerRecordCount_hesitantChainMeasure`,
  `PaperLib.ProbabilityTheory.integral_lowerRecordCount_hesitantChainMeasure`.
* `PaperLib.ProbabilityTheory.probReal_lowerRecordCount_uniform_one_two`,
  `PaperLib.ProbabilityTheory.integral_lowerRecordCount_uniform_one_two`,
  `PaperLib.ProbabilityTheory.probReal_lowerRecordCount_uniform_two_four`.

## References

* Z. B. Zabinsky, D. W. Bulger, and C. Khompatraporn, *Stopping and restarting strategy for
  stochastic sequential search in global optimization*, Journal of Global Optimization 46 (2010),
  273–286.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Transformed Level, Stepwise Record Indicators, and Antitone Bridge -/

section LevelAndIndicators

/-- The transformed Beta level `(cdf ρ (ω n)) ^ α` along a HASPLID trajectory `ω : ℕ → ℝ`. -/
def hesitantBetaLevel (ρ : Measure ℝ) (α : ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (cdf ρ (ω n)) ^ α

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hesitantBetaLevel`. -/
theorem hesitantBetaLevel_def (ρ : Measure ℝ) (α : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    hesitantBetaLevel ρ α n ω = (cdf ρ (ω n)) ^ α := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.hesitantBetaLevel`. -/
@[simp, grind =]
theorem hesitantBetaLevel_apply (ρ : Measure ℝ) (α : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    hesitantBetaLevel ρ α n ω = (cdf ρ (ω n)) ^ α := (rfl)

/-- `PaperLib.ProbabilityTheory.hesitantBetaLevel` is unconditionally nonnegative. -/
theorem hesitantBetaLevel_nonneg (ρ : Measure ℝ) (α : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    0 ≤ hesitantBetaLevel ρ α n ω :=
  Real.rpow_nonneg (cdf_nonneg ρ (ω n)) α

/-- `PaperLib.ProbabilityTheory.hesitantBetaLevel` is at most `1` whenever `0 ≤ α`. -/
theorem hesitantBetaLevel_le_one (ρ : Measure ℝ) {α : ℝ} (hα : 0 ≤ α) (n : ℕ) (ω : ℕ → ℝ) :
    hesitantBetaLevel ρ α n ω ≤ 1 :=
  Real.rpow_le_one (cdf_nonneg ρ (ω n)) (cdf_le_one ρ (ω n)) hα

/-- `PaperLib.ProbabilityTheory.hesitantBetaLevel · α n` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_hesitantBetaLevel (ρ : Measure ℝ) (α : ℝ) (n : ℕ) :
    Measurable (hesitantBetaLevel ρ α n) := by
  rw [show hesitantBetaLevel ρ α n = fun ω ↦ (cdf ρ (ω n)) ^ α from
    funext (hesitantBetaLevel_apply ρ α n)]
  exact ((monotone_cdf ρ).measurable.comp (measurable_pi_apply n)).pow_const α

/-- When `0 ≤ α` and `0 < cdf ρ (ω n)`, `hesitantBetaLevel ρ α n ω` equals
`betteringProb ρ α (ω n)`. -/
theorem hesitantBetaLevel_eq_betteringProb (ρ : Measure ℝ) {α : ℝ} (hα : 0 ≤ α) (n : ℕ)
    {ω : ℕ → ℝ} (hy : 0 < cdf ρ (ω n)) :
    hesitantBetaLevel ρ α n ω = betteringProb ρ α (ω n) := by
  rw [hesitantBetaLevel_apply, betteringProb_of_nonneg_of_pos hα hy]

/-- Stepwise Boolean lower-record indicator along `ω : ℕ → ℝ`: `true` at `n = 0`, and
`decide (ω n < ω (n - 1))` for `n ≥ 1`. -/
def hesitantRecordBool (n : ℕ) (ω : ℕ → ℝ) : Bool :=
  if n = 0 then true else decide (ω n < ω (n - 1))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hesitantRecordBool`. -/
theorem hesitantRecordBool_def (n : ℕ) (ω : ℕ → ℝ) :
    hesitantRecordBool n ω = if n = 0 then true else decide (ω n < ω (n - 1)) := (rfl)

/-- At `n = 0`, `PaperLib.ProbabilityTheory.hesitantRecordBool 0 ω = true`. -/
@[simp, grind =]
theorem hesitantRecordBool_zero (ω : ℕ → ℝ) :
    hesitantRecordBool 0 ω = true := (rfl)

/-- Evaluation of `PaperLib.ProbabilityTheory.hesitantRecordBool` at successor index `n + 1`. -/
theorem hesitantRecordBool_succ (n : ℕ) (ω : ℕ → ℝ) :
    hesitantRecordBool (n + 1) ω = decide (ω (n + 1) < ω n) := (rfl)

/-- Truth characterization of `PaperLib.ProbabilityTheory.hesitantRecordBool` at `n + 1`. -/
@[simp, grind =]
theorem hesitantRecordBool_succ_eq_true (n : ℕ) (ω : ℕ → ℝ) :
    hesitantRecordBool (n + 1) ω = true ↔ ω (n + 1) < ω n := by
  rw [hesitantRecordBool_succ, decide_eq_true_eq]

/-- Falsity characterization of `PaperLib.ProbabilityTheory.hesitantRecordBool` at `n + 1`. -/
@[simp, grind =]
theorem hesitantRecordBool_succ_eq_false (n : ℕ) (ω : ℕ → ℝ) :
    hesitantRecordBool (n + 1) ω = false ↔ ¬ (ω (n + 1) < ω n) := by
  rw [hesitantRecordBool_succ, decide_eq_false_iff_not]

/-- `PaperLib.ProbabilityTheory.hesitantRecordBool n` is Borel measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_hesitantRecordBool (n : ℕ) : Measurable (hesitantRecordBool n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · rw [show hesitantRecordBool (n + 1) ⁻¹' {false} = {ω : ℕ → ℝ | ¬ (ω (n + 1) < ω n)} by
        ext ω; simp]
      exact (measurableSet_lt (measurable_pi_apply (n + 1)) (measurable_pi_apply n)).compl
    · rw [show hesitantRecordBool (n + 1) ⁻¹' {true} = {ω : ℕ → ℝ | ω (n + 1) < ω n} by
        ext ω; simp]
      exact measurableSet_lt (measurable_pi_apply (n + 1)) (measurable_pi_apply n)

/-- On any non-increasing sequence `ω : ℕ → ℝ`, `IsStrictLowerRecord ω n` is equivalent to
`hesitantRecordBool n ω = true`. -/
theorem isStrictLowerRecord_iff_hesitantRecordBool_of_antitone {ω : ℕ → ℝ}
    (hanti : Antitone ω) (n : ℕ) :
    IsStrictLowerRecord ω n ↔ hesitantRecordBool n ω = true := by
  cases n with
  | zero => simp [isStrictLowerRecord_zero]
  | succ n =>
    rw [hesitantRecordBool_succ_eq_true, isStrictLowerRecord_iff]
    exact ⟨fun h ↦ h n (Nat.lt_succ_self n),
      fun hlt m hm ↦ hlt.trans_le (hanti (Nat.lt_succ_iff.mp hm))⟩

/-- On any non-increasing sequence `ω : ℕ → ℝ`, `lowerRecordCount ω j` equals
`betaRecordCount (fun m ↦ hesitantRecordBool m ω) j`. -/
theorem lowerRecordCount_eq_betaRecordCount_of_antitone {ω : ℕ → ℝ}
    (hanti : Antitone ω) (j : ℕ) :
    lowerRecordCount ω j = betaRecordCount (fun m ↦ hesitantRecordBool m ω) j := by
  classical
  cases j with
  | zero => simp
  | succ n =>
    rw [lowerRecordCount_eq_sum, Finset.sum_range_succ', betaRecordCount_succ, add_comm]
    simp only [isStrictLowerRecord_zero, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [isStrictLowerRecord_iff_hesitantRecordBool_of_antitone hanti (i + 1)]
    cases hesitantRecordBool (i + 1) ω <;> simp

/-- Almost surely under `PaperLib.ProbabilityTheory.hesitantChainMeasure`, strict lower records
coincide
with `hesitantRecordBool n ω = true` for all `n : ℕ`. -/
theorem ae_isStrictLowerRecord_iff_hesitantRecordBool (ρ : Measure ℝ) (α lam : ℝ) :
    ∀ᵐ ω ∂hesitantChainMeasure ρ α lam,
      ∀ n : ℕ, IsStrictLowerRecord ω n ↔ hesitantRecordBool n ω = true :=
  (ae_antitone_hesitantChainMeasure ρ α lam).mono fun _ hanti n ↦
    isStrictLowerRecord_iff_hesitantRecordBool_of_antitone hanti n

/-- Almost surely under `PaperLib.ProbabilityTheory.hesitantChainMeasure`, `lowerRecordCount · j`
equals
`betaRecordCount (fun m ↦ hesitantRecordBool m ·) j`. -/
theorem ae_lowerRecordCount_eq_betaRecordCount (ρ : Measure ℝ) (α lam : ℝ) (j : ℕ) :
    (fun ω ↦ lowerRecordCount ω j) =ᵐ[hesitantChainMeasure ρ α lam]
      fun ω ↦ betaRecordCount (fun m ↦ hesitantRecordBool m ω) j :=
  (ae_antitone_hesitantChainMeasure ρ α lam).mono fun _ hanti ↦
    lowerRecordCount_eq_betaRecordCount_of_antitone hanti j

end LevelAndIndicators

/-! ### 2. Bridge to `HasBetaHesitantTransitions` -/

section BetaTransitionBridge

private lemma measurable_piLE_eval {n k : ℕ} (hk : k ≤ n) :
    Measurable[Filtration.piLE n] (fun ω : ℕ → ℝ ↦ ω k) := by
  have hpi : Measurable (fun x : Finset.Iic n → ℝ ↦ x ⟨k, Finset.mem_Iic.2 hk⟩) :=
    measurable_pi_apply _
  have hfr : Measurable[Filtration.piLE n] (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n) := by
    rw [Filtration.piLE_eq_comap_frestrictLe n]
    exact @comap_measurable (ℕ → ℝ) (Finset.Iic n → ℝ) MeasurableSpace.pi
      (Preorder.frestrictLe n)
  exact hpi.comp hfr

private lemma measurable_piLE_hesitantRecordBool {k n : ℕ} (hk : k ≤ n) :
    Measurable[Filtration.piLE n] (hesitantRecordBool k) := by
  cases k with
  | zero => exact measurable_const
  | succ m =>
    refine @measurable_to_countable' Bool (ℕ → ℝ) _ _ (Filtration.piLE n) _ fun b ↦ ?_
    have hlt : MeasurableSet[Filtration.piLE n] {ω : ℕ → ℝ | ω (m + 1) < ω m} :=
      @measurableSet_lt _ _ _ _ _ (Filtration.piLE n) _ _ _ _ _
        (measurable_piLE_eval hk) (measurable_piLE_eval (Nat.le_of_succ_le hk))
    cases b
    · rw [show hesitantRecordBool (m + 1) ⁻¹' {false} = {ω : ℕ → ℝ | ω (m + 1) < ω m}ᶜ by
        ext ω; simp]
      exact hlt.compl
    · rw [show hesitantRecordBool (m + 1) ⁻¹' {true} = {ω : ℕ → ℝ | ω (m + 1) < ω m} by
        ext ω; simp]
      exact hlt

private lemma measurable_piLE_prefixHesitantRecordBool (n : ℕ) :
    Measurable[Filtration.piLE n] (fun ω (i : Fin n) ↦ hesitantRecordBool (i.1 + 1) ω) :=
  @Measurable.of_eval (ℕ → ℝ) (Fin n) (fun _ ↦ Bool) (Filtration.piLE n) _ _
    fun i ↦ measurable_piLE_hesitantRecordBool i.2

private lemma map_rpow_condPowerLawMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam y : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hy : 0 < cdf ρ y)
    (hρ : Continuous (cdf ρ)) :
    (condPowerLawMeasure ρ lam y).map (fun z ↦ (cdf ρ z) ^ α) =
      (betaMeasure (lam / α) 1).map (fun w ↦ (cdf ρ y) ^ α * w) := by
  have hmeas_cdf : Measurable (cdf ρ) := (monotone_cdf ρ).measurable
  have hmeas_rpow : Measurable (fun u : ℝ ↦ u ^ α) :=
    (Real.continuous_rpow_const hα.le).measurable
  have hmeas_mul : Measurable (fun u : ℝ ↦ cdf ρ y * u) := measurable_const.mul measurable_id
  have hmeas_mul' : Measurable (fun w : ℝ ↦ (cdf ρ y) ^ α * w) :=
    measurable_const.mul measurable_id
  have hae : (fun u : ℝ ↦ (cdf ρ y * u) ^ α) =ᵐ[betaMeasure lam 1]
      fun u ↦ (cdf ρ y) ^ α * u ^ α := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure lam 1] with u hu
    exact Real.mul_rpow (cdf_nonneg ρ y) hu.1
  rw [show (fun z ↦ (cdf ρ z) ^ α) = (fun u : ℝ ↦ u ^ α) ∘ cdf ρ from rfl,
    ← Measure.map_map hmeas_rpow hmeas_cdf, map_cdf_condPowerLawMeasure ρ hlam hy hρ,
    Measure.map_map hmeas_rpow hmeas_mul]
  simp only [Function.comp_def]
  rw [Measure.map_congr hae,
    show (fun u : ℝ ↦ (cdf ρ y) ^ α * u ^ α) =
      (fun w ↦ (cdf ρ y) ^ α * w) ∘ (fun u ↦ u ^ α) from rfl,
    ← Measure.map_map hmeas_mul' hmeas_rpow,
    TauCeti.Probability.betaMeasure_map_rpow_one_right hlam hα]

/-- **HASPLID to Beta–Bernoulli transition bridge**: when `ρ` is a Borel probability measure on `ℝ`
with continuous CDF and `0 < α`, `0 < lam`, the transformed level `hesitantBetaLevel ρ α` and
stepwise record indicator `hesitantRecordBool` satisfy `HasBetaHesitantTransitions` under
`hesitantChainMeasure ρ α lam` with parameter `lam / α`. -/
theorem hasBetaHesitantTransitions_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) :
    HasBetaHesitantTransitions (hesitantChainMeasure ρ α lam)
      (hesitantBetaLevel ρ α) hesitantRecordBool (lam / α) := by
  rw [hasBetaHesitantTransitions_iff]
  refine ⟨measurable_hesitantBetaLevel ρ α, measurable_hesitantRecordBool, ?_, ?_⟩
  · refine ⟨(measurable_hesitantBetaLevel ρ α 0).aemeasurable, ?_⟩
    have hcomp : hesitantBetaLevel ρ α 0 =
        ((fun u : ℝ ↦ u ^ α) ∘ cdf ρ) ∘ (fun ω : ℕ → ℝ ↦ ω 0) := rfl
    have hmeas_rpow : Measurable (fun u : ℝ ↦ u ^ α) :=
      (Real.continuous_rpow_const hα.le).measurable
    rw [hcomp, ← Measure.map_map (hmeas_rpow.comp (monotone_cdf ρ).measurable)
        (measurable_pi_apply 0),
      map_eval_zero_hesitantChainMeasure, ← Measure.map_map hmeas_rpow (monotone_cdf ρ).measurable,
      map_cdf_powerLawMeasure ρ hlam hρ,
      TauCeti.Probability.betaMeasure_map_rpow_one_right hlam hα]
  · intro n φ g hφ hg
    let φ' : (ℕ → ℝ) → ℝ≥0∞ := fun ω ↦ φ (fun i ↦ hesitantRecordBool (i.1 + 1) ω)
    have hφ' : Measurable[Filtration.piLE n] φ' :=
      hφ.comp (measurable_piLE_prefixHesitantRecordBool n)
    let g' : ℝ → ℝ≥0∞ := fun z ↦ g ((cdf ρ z) ^ α)
    have hg' : Measurable g' :=
      hg.comp ((Real.continuous_rpow_const hα.le).measurable.comp (monotone_cdf ρ).measurable)
    constructor
    · have hlhs :
          (fun ω ↦ φ (fun i ↦ hesitantRecordBool (i.1 + 1) ω) *
              (if hesitantRecordBool (n + 1) ω = false then g (hesitantBetaLevel ρ α (n + 1) ω)
                else 0)) =
            fun ω ↦ φ' ω * (if ω (n + 1) < ω n then 0 else g' (ω (n + 1))) := by
        funext ω
        by_cases h : ω (n + 1) < ω n <;> simp [φ', g', hesitantBetaLevel_apply, h]
      rw [hlhs, lintegral_hesitantChainMeasure_hesitate_step ρ α hlam hρ n hφ' hg']
      refine lintegral_congr_ae ((ae_cdf_pos_hesitantChainMeasure ρ α lam).mono fun ω hω ↦ ?_)
      dsimp only
      rw [betteringProb_of_nonneg_of_pos hα.le (hω n)]
      rfl
    · have hlhs :
          (fun ω ↦ φ (fun i ↦ hesitantRecordBool (i.1 + 1) ω) *
              (if hesitantRecordBool (n + 1) ω = true then g (hesitantBetaLevel ρ α (n + 1) ω)
                else 0)) =
            fun ω ↦ φ' ω * (if ω (n + 1) < ω n then g' (ω (n + 1)) else 0) := by
        funext ω
        by_cases h : ω (n + 1) < ω n <;> simp [φ', g', hesitantBetaLevel_apply, h]
      rw [hlhs, lintegral_hesitantChainMeasure_jump_step ρ α hlam hρ n hφ' hg']
      refine lintegral_congr_ae ((ae_cdf_pos_hesitantChainMeasure ρ α lam).mono fun ω hω ↦ ?_)
      have hint :
          ∫⁻ z, g' z ∂condPowerLawMeasure ρ lam (ω n) =
            ∫⁻ w, g (hesitantBetaLevel ρ α n ω * w) ∂betaMeasure (lam / α) 1 := by
        have hm1 : Measurable (fun z ↦ (cdf ρ z) ^ α) :=
          (Real.continuous_rpow_const hα.le).measurable.comp (monotone_cdf ρ).measurable
        have hm2 : Measurable (fun w ↦ (cdf ρ (ω n)) ^ α * w) := measurable_const.mul measurable_id
        rw [← lintegral_map hg hm1, map_rpow_condPowerLawMeasure ρ hα hlam (hω n) hρ,
          lintegral_map hg hm2]
        rfl
      dsimp only
      rw [betteringProb_of_nonneg_of_pos hα.le (hω n), hint]
      rfl

end BetaTransitionBridge

/-! ### 3. Record Independence, Marginals, and Propositions 5 & 6 on HASPLID -/

section RecordCountTheorems

private lemma measurableSet_isStrictLowerRecord (j : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | IsStrictLowerRecord ω j} := by
  rw [show {ω : ℕ → ℝ | IsStrictLowerRecord ω j} = ⋂ m : Fin j, {ω : ℕ → ℝ | ω j < ω m.1} from
    by ext ω; simp [isStrictLowerRecord_iff, Fin.forall_iff]]
  exact MeasurableSet.iInter fun m ↦
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply m.1)

/-- Under `hesitantChainMeasure ρ α lam` with `[IsProbabilityMeasure ρ]`, `0 < α`, `0 < lam`,
and continuous `cdf ρ`, the stepwise Boolean record indicators `j ↦ hesitantRecordBool (j + 1)`
are mutually independent. -/
theorem iIndepFun_hesitantRecordBool_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) :
    iIndepFun (fun j ω ↦ hesitantRecordBool (j + 1) ω) (hesitantChainMeasure ρ α lam) :=
  iIndepFun_betaHesitantBool (div_pos hlam hα)
    (hasBetaHesitantTransitions_hesitantChainMeasure ρ hα hlam hρ)

/-- Under `hesitantChainMeasure ρ α lam` with `[IsProbabilityMeasure ρ]`, `0 < α`, `0 < lam`,
and continuous `cdf ρ`, the strict lower-record indicator sequence
`j ↦ (fun ω ↦ by classical exact decide (IsStrictLowerRecord ω (j + 1)))` is mutually independent.
-/
theorem iIndepFun_isStrictLowerRecord_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) :
    iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦
        (by classical exact decide (IsStrictLowerRecord ω (j + 1)) : Bool))
      (hesitantChainMeasure ρ α lam) := by
  refine (iIndepFun_hesitantRecordBool_hesitantChainMeasure ρ hα hlam hρ).congr fun j ↦ ?_
  filter_upwards [ae_isStrictLowerRecord_iff_hesitantRecordBool ρ α lam] with ω hω
  classical
  exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using (hω (j + 1)).symm)

/-- Event-family independence of strict lower-record times `{ω | IsStrictLowerRecord ω (j + 1)}`
under `hesitantChainMeasure ρ α lam`. -/
theorem iIndepSet_isStrictLowerRecord_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) :
    iIndepSet (fun j ↦ {ω | IsStrictLowerRecord ω (j + 1)}) (hesitantChainMeasure ρ α lam) := by
  let P := hesitantChainMeasure ρ α lam
  have hind := iIndepFun_hesitantRecordBool_hesitantChainMeasure ρ hα hlam hρ
  rw [iIndepSet_iff_meas_biInter (f := fun j ↦ {ω : ℕ → ℝ | IsStrictLowerRecord ω (j + 1)})
    (fun j ↦ measurableSet_isStrictLowerRecord (j + 1))]
  intro s
  have hae : (⋂ j ∈ s, {ω : ℕ → ℝ | IsStrictLowerRecord ω (j + 1)}) =ᵐ[P]
      ⋂ j ∈ s, (fun ω ↦ hesitantRecordBool (j + 1) ω) ⁻¹' {true} := by
    filter_upwards [ae_isStrictLowerRecord_iff_hesitantRecordBool ρ α lam] with ω hω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact forall₂_congr fun j _ ↦ hω (j + 1)
  have hsing (j : ℕ) : {ω : ℕ → ℝ | IsStrictLowerRecord ω (j + 1)} =ᵐ[P]
      (fun ω ↦ hesitantRecordBool (j + 1) ω) ⁻¹' {true} := by
    filter_upwards [ae_isStrictLowerRecord_iff_hesitantRecordBool ρ α lam] with ω hω
    exact hω (j + 1)
  rw [measure_congr hae, hind.meas_biInter (S := s) fun j _ ↦
    ⟨{true}, measurableSet_singleton true, rfl⟩]
  exact Finset.prod_congr rfl fun j _ ↦ (measure_congr (hsing j)).symm

/-- Marginal probability that step `i` is a strict lower record under
`hesitantChainMeasure ρ α lam`: `1` at `i = 0`, and `(lam / α) / (lam / α + i)` for `i ≥ 1`. -/
theorem probReal_isStrictLowerRecord_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) (i : ℕ) :
    (hesitantChainMeasure ρ α lam).real {ω | IsStrictLowerRecord ω i} =
      if i = 0 then 1 else (lam / α) / (lam / α + i) := by
  have _ : IsProbabilityMeasure (hesitantChainMeasure ρ α lam) :=
    isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  cases i with
  | zero =>
    rw [ite_eq_left rfl, show {ω : ℕ → ℝ | IsStrictLowerRecord ω 0} = Set.univ from
      Set.eq_univ_iff_forall.mpr isStrictLowerRecord_zero, probReal_univ]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    have hae : {ω : ℕ → ℝ | IsStrictLowerRecord ω (j + 1)} =ᵐ[hesitantChainMeasure ρ α lam]
        {ω : ℕ → ℝ | hesitantRecordBool (j + 1) ω = true} :=
      (ae_isStrictLowerRecord_iff_hesitantRecordBool ρ α lam).mono fun _ hω ↦ hω (j + 1)
    rw [measureReal_congr hae,
      probReal_betaHesitantBool_true (div_pos hlam hα)
        (hasBetaHesitantTransitions_hesitantChainMeasure ρ hα hlam hρ) j,
      Nat.cast_succ, add_assoc]

/-- **Probability generating function of `lowerRecordCount` under `hesitantChainMeasure`**:
for `[IsProbabilityMeasure ρ]`, `0 < α`, `0 < lam`, continuous `cdf ρ`, `1 ≤ j`, and `x : ℝ`,
`∫ ω, x ^ lowerRecordCount ω j ∂hesitantChainMeasure ρ α lam =
  x * ∏ i ∈ range (j - 1), (((i + 1 : ℝ) + (lam / α) * x) / ((i + 1 : ℝ) + lam / α))`. -/
theorem pgf_lowerRecordCount_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ∫ ω, x ^ lowerRecordCount ω j ∂hesitantChainMeasure ρ α lam =
      x * ∏ i ∈ Finset.range (j - 1),
        (((i + 1 : ℝ) + (lam / α) * x) / ((i + 1 : ℝ) + lam / α)) := by
  have hae : (fun ω ↦ x ^ lowerRecordCount ω j) =ᵐ[hesitantChainMeasure ρ α lam]
      fun ω ↦ x ^ betaRecordCount (fun m ↦ hesitantRecordBool m ω) j :=
    (ae_lowerRecordCount_eq_betaRecordCount ρ α lam j).mono fun _ hω ↦ by
      dsimp only at hω ⊢
      rw [hω]
  rw [integral_congr_ae hae]
  exact pgf_betaRecordCount (div_pos hlam hα)
    (hasBetaHesitantTransitions_hesitantChainMeasure ρ hα hlam hρ) hj x

/-- **Stirling-first record-count probability mass function on HASPLID**
(Zabinsky–Bulger–Khompatraporn 2010, Proposition 5): for `[IsProbabilityMeasure ρ]`, `0 < α`,
`0 < lam`, continuous `cdf ρ`, `1 ≤ j`, and `k : ℕ`,
`(hesitantChainMeasure ρ α lam).real {ω | lowerRecordCount ω j = k} =
  if k = 0 then 0
  else (lam / α) ^ (k - 1) * Nat.stirlingFirst j k * Γ(1 + lam / α) / Γ(j + lam / α)`. -/
theorem probReal_lowerRecordCount_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (hesitantChainMeasure ρ α lam).real {ω | lowerRecordCount ω j = k} =
      if k = 0 then 0
      else (lam / α) ^ (k - 1) * (Nat.stirlingFirst j k : ℝ) *
        Real.Gamma (1 + lam / α) / Real.Gamma (j + lam / α) := by
  have hae : {ω : ℕ → ℝ | lowerRecordCount ω j = k} =ᵐ[hesitantChainMeasure ρ α lam]
      {ω : ℕ → ℝ | betaRecordCount (fun m ↦ hesitantRecordBool m ω) j = k} :=
    (ae_lowerRecordCount_eq_betaRecordCount ρ α lam j).mono fun _ hω ↦ by simp [hω]
  rw [measureReal_congr hae]
  exact probReal_betaRecordCount_eq (div_pos hlam hα)
    (hasBetaHesitantTransitions_hesitantChainMeasure ρ hα hlam hρ) hj k

/-- **Digamma expected record count on HASPLID** (Zabinsky–Bulger–Khompatraporn 2010,
Proposition 6): for `[IsProbabilityMeasure ρ]`, `0 < α`, `0 < lam`, continuous `cdf ρ`, and
`1 ≤ j`,
`∫ ω, (lowerRecordCount ω j : ℝ) ∂hesitantChainMeasure ρ α lam =
  (lam / α) * (Real.digamma (j + lam / α) - Real.digamma (lam / α))`. -/
theorem integral_lowerRecordCount_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) {j : ℕ} (hj : 1 ≤ j) :
    ∫ ω, (lowerRecordCount ω j : ℝ) ∂hesitantChainMeasure ρ α lam =
      (lam / α) * (Real.digamma (j + lam / α) - Real.digamma (lam / α)) := by
  have hae : (fun ω ↦ (lowerRecordCount ω j : ℝ)) =ᵐ[hesitantChainMeasure ρ α lam]
      fun ω ↦ (betaRecordCount (fun m ↦ hesitantRecordBool m ω) j : ℝ) :=
    (ae_lowerRecordCount_eq_betaRecordCount ρ α lam j).mono fun _ hω ↦ by
      dsimp only at hω ⊢
      rw [hω]
  rw [integral_congr_ae hae]
  exact integral_betaRecordCount (div_pos hlam hα)
    (hasBetaHesitantTransitions_hesitantChainMeasure ρ hα hlam hρ) hj

end RecordCountTheorems

/-! ### 4. Active Uniform-Domain Witnesses -/

section Witnesses

private lemma continuous_cdf_uniformMeasure_zero_one :
    Continuous (cdf (TauCeti.Probability.uniformMeasure 0 1)) := by
  have _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have h0 : volume ({x} ∩ Set.Ioc (0 : ℝ) 1) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton x)
    rw [h0, mul_zero]⟩
  exact Measure.continuous_cdf_of_noAtoms _

private lemma stirlingFirst_two_one : Nat.stirlingFirst 2 1 = 1 := by
  simp [Nat.stirlingFirst]

private lemma gamma_three_eq_two : Real.Gamma (1 + (2 : ℝ)) = 2 := by
  rw [show (1 : ℝ) + 2 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num

private lemma gamma_four_eq_six : Real.Gamma ((2 : ℕ) + (2 : ℝ)) = 6 := by
  rw [show ((2 : ℕ) : ℝ) + 2 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num

/-- Active witness on `TauCeti.Probability.uniformMeasure 0 1` at `α = 1`, `lam = 2`, `j = 2`,
and `k = 1`: `(hesitantChainMeasure (uniformMeasure 0 1) 1 2).real {ω | lowerRecordCount ω 2 = 1} =
1 / 3`. -/
theorem probReal_lowerRecordCount_uniform_one_two :
    (hesitantChainMeasure (TauCeti.Probability.uniformMeasure 0 1) 1 2).real
        {ω | lowerRecordCount ω 2 = 1} =
      1 / 3 := by
  rw [probReal_lowerRecordCount_hesitantChainMeasure _ one_pos two_pos
      continuous_cdf_uniformMeasure_zero_one (by omega : 1 ≤ 2) 1,
    ite_eq_right one_ne_zero]
  norm_num [stirlingFirst_two_one, gamma_three_eq_two, gamma_four_eq_six]

/-- Active expected-record-count witness on `TauCeti.Probability.uniformMeasure 0 1` at `α = 1`,
`lam = 2`, and `j = 2`: `∫ ω, (lowerRecordCount ω 2 : ℝ) ∂hesitantChainMeasure (uniformMeasure 0 1)
1 2 = 5 / 3`. -/
theorem integral_lowerRecordCount_uniform_one_two :
    ∫ ω, (lowerRecordCount ω 2 : ℝ)
        ∂hesitantChainMeasure (TauCeti.Probability.uniformMeasure 0 1) 1 2 =
      5 / 3 := by
  rw [integral_lowerRecordCount_hesitantChainMeasure _ one_pos two_pos
      continuous_cdf_uniformMeasure_zero_one (by omega : 1 ≤ 2),
    show (2 : ℝ) / 1 = 2 by norm_num,
    mul_digamma_add_nat_sub_eq_sum (by norm_num : (0 : ℝ) < 2) 2,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Active genuinely hesitant witness (`α = 2 ≠ 1`, `lam = 4`, so `lam / α = 2`) on
`TauCeti.Probability.uniformMeasure 0 1` at `j = 2`, `k = 1`:
`(hesitantChainMeasure (uniformMeasure 0 1) 2 4).real {ω | lowerRecordCount ω 2 = 1} = 1 / 3`. -/
theorem probReal_lowerRecordCount_uniform_two_four :
    (hesitantChainMeasure (TauCeti.Probability.uniformMeasure 0 1) 2 4).real
        {ω | lowerRecordCount ω 2 = 1} =
      1 / 3 := by
  rw [probReal_lowerRecordCount_hesitantChainMeasure _ two_pos (by norm_num : (0 : ℝ) < 4)
      continuous_cdf_uniformMeasure_zero_one (by omega : 1 ≤ 2) 1,
    ite_eq_right one_ne_zero]
  have hdiv : (4 : ℝ) / 2 = 2 := by norm_num
  rw [hdiv, stirlingFirst_two_one, gamma_three_eq_two, gamma_four_eq_six]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory

end
