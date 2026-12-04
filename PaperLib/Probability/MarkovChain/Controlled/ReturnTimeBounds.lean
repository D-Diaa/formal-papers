module

public import PaperLib.Probability.MarkovChain.Controlled.HittingTimes

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Controlled Markov Chains: Geometric-Tail Return Bounds and Visit-Count Lower Bounds

Geometric-tail conditional return-time bounds, sublinear conditional return-time growth, and
expected visit-count lower bounds for discrete-time controlled Markov chains:

1. **Geometric-tail conditional return-time bounds**:
   `ProbabilityTheory.condExp_cmcReturnTimeReal_le_of_set_tail_bound` and
   `ProbabilityTheory.condExp_cmcReturnTimeReal_le_of_tail_bound` deriving almost-sure
   finiteness, integrability, and conditional expectation upper bounds from geometric tail decay.
2. **Sublinear return-time growth and expected visit-count lower bounds**:
   `ProbabilityTheory.HasSublinearReturnTimes`, optional-stopping + Hölder lower bound
   `ProbabilityTheory.cmc_expected_visitCount_lower_bound`, and asymptotic power-law lower bound
   `ProbabilityTheory.exists_pos_mul_rpow_le_integral_cmcVisitCount`.
3. **Non-vacuity and sharpness witnesses on `Fin 2 × Fin 2`**:
   `ProbabilityTheory.exists_nontrivial_hasSublinearReturnTimes` and
   `ProbabilityTheory.exists_not_hasSublinearReturnTimes`.

## Main declarations

* `ProbabilityTheory.condExp_cmcReturnTimeReal_le_of_set_tail_bound`,
  `ProbabilityTheory.condExp_cmcReturnTimeReal_le_of_tail_bound`
* `ProbabilityTheory.HasSublinearReturnTimes`, `ProbabilityTheory.hasSublinearReturnTimes_def`,
  `ProbabilityTheory.hasSublinearReturnTimes_iff`,
  `ProbabilityTheory.cmc_expected_visitCount_lower_bound`,
  `ProbabilityTheory.exists_pos_mul_rpow_le_integral_cmcVisitCount`
* `ProbabilityTheory.exists_nontrivial_hasSublinearReturnTimes`,
  `ProbabilityTheory.exists_not_hasSublinearReturnTimes`
-/

@[expose] public section

open Filter Finset Function MeasureTheory MeasurableSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section GeometricTailBound

private lemma ae_le_const_of_forall_setIntegral_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {f : Ω → ℝ}
    (hf_meas : StronglyMeasurable[m] f) (hf_int : Integrable f P) (c : ℝ)
    (hset : ∀ E : Set Ω, MeasurableSet[m] E → ∫ ω in E, f ω ∂P ≤ c * P.real E) :
    ∀ᵐ ω ∂P, f ω ≤ c := by
  let E : Set Ω := {ω | c < f ω}
  have hEm : MeasurableSet[m] E := measurableSet_lt measurable_const hf_meas.measurable
  have hE : MeasurableSet E := hm E hEm
  have hPE_zero : P E = 0 := by
    by_contra hne
    have hpos : 0 < P.restrict E (Function.support fun ω ↦ f ω - c) := by
      have hsub : E ⊆ Function.support fun ω ↦ f ω - c := fun ω hω ↦
        sub_ne_zero.mpr (ne_of_gt hω)
      calc (0 : ℝ≥0∞) < P E := pos_iff_ne_zero.mpr hne
        _ = (P.restrict E) E := by rw [Measure.restrict_apply hE, Set.inter_self]
        _ ≤ (P.restrict E) (Function.support fun ω ↦ f ω - c) := measure_mono hsub
    have hnn : 0 ≤ᵐ[P.restrict E] fun ω ↦ f ω - c :=
      ae_restrict_of_forall_mem hE fun ω hω ↦ sub_nonneg.mpr (le_of_lt hω)
    have hint_sub : Integrable (fun ω ↦ f ω - c) (P.restrict E) :=
      (hf_int.sub (integrable_const c)).integrableOn
    have hint_pos : 0 < ∫ ω in E, (f ω - c) ∂P :=
      (integral_pos_iff_support_of_nonneg_ae hnn hint_sub).mpr hpos
    rw [integral_sub hf_int.integrableOn (integrable_const c).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm] at hint_pos
    linarith [hset E hEm]
  have hae : ∀ᵐ ω ∂P, ω ∉ E := ae_iff.mpr (by simpa [E] using hPE_zero)
  exact hae.mono fun ω hω ↦ not_lt.mp hω

private lemma enat_toENNReal_eq_tsum_ite (t : ℕ∞) :
    ENat.toENNReal t = ∑' k : ℕ, if (k : ℕ∞) < t then (1 : ℝ≥0∞) else 0 := by
  cases t with
  | top =>
    rw [ENat.toENNReal_top]
    simp only [ENat.natCast_lt_top, ↓reduceIte]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe n =>
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range n) (fun k hk ↦ by
      simp [Finset.mem_range.not.mp hk])]
    have hcongr : (∑ k ∈ Finset.range n, if (k : ℕ∞) < (n : ℕ∞) then (1 : ℝ≥0∞) else 0) =
        ∑ _k ∈ Finset.range n, (1 : ℝ≥0∞) :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Reusable geometric-tail conditional expectation bound (set-measure hypothesis form):
if for a given `(s, l)` and `i : ℕ`, the conditional tail probability of
`cmcReturnTime X a s l i > k` given `ℱ_{T_{i-1}}` is at most `C₀ * ρ ^ k` (`0 ≤ C₀`, `0 ≤ ρ < 1`),
then `cmcReturnTime X a s l i` is almost surely finite, `cmcReturnTimeReal X a s l i` is
`P`-integrable, and its conditional expectation given `ℱ_{T_{i-1}}` is almost surely at most
`C₀ / (1 - ρ)`. -/
theorem condExp_cmcReturnTimeReal_le_of_set_tail_bound
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (ℱ : Filtration ℕ mΩ)
    (hX : Adapted ℱ X) (ha : Adapted ℱ a)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (s : S) (l : A) (i : ℕ)
    {C₀ ρ : ℝ} (hC₀ : 0 ≤ C₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ (k : ℕ) (E : Set Ω),
      MeasurableSet[ℱ.stopped (cmcVisitTime X a s l ·) (i - 1)] E →
        P.real (E ∩ {ω | (k : ℕ∞) < cmcReturnTime X a s l i ω}) ≤ C₀ * ρ ^ k * P.real E) :
    (∀ᵐ ω ∂P, cmcReturnTime X a s l i ω ≠ ⊤) ∧
    Integrable (cmcReturnTimeReal X a s l i) P ∧
    ∀ᵐ ω ∂P,
      P[cmcReturnTimeReal X a s l i | ℱ.stopped (cmcVisitTime X a s l ·) (i - 1)] ω ≤
        C₀ / (1 - ρ) := by
  let 𝒢 := ℱ.stopped (cmcVisitTime X a s l ·)
  let τ := cmcReturnTime X a s l i
  let τR := cmcReturnTimeReal X a s l i
  have hτ_meas : Measurable τ :=
    measurable_cmcReturnTime X a (fun n ↦ (hX.measurable : Measurable (X n)))
      (fun n ↦ (ha.measurable : Measurable (a n))) s l i
  have hτR_meas : Measurable τR :=
    measurable_cmcReturnTimeReal X a (fun n ↦ (hX.measurable : Measurable (X n)))
      (fun n ↦ (ha.measurable : Measurable (a n))) s l i
  have hE_bound : ∀ E : Set Ω, MeasurableSet[𝒢 (i - 1)] E →
      ∫⁻ ω in E, ENat.toENNReal (τ ω) ∂P ≤ ENNReal.ofReal (C₀ / (1 - ρ)) * P E := by
    intro E hEm
    have hpt : (fun ω ↦ ENat.toENNReal (τ ω)) =
        fun ω ↦ ∑' k : ℕ, {ω' | (k : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      ext ω
      rw [enat_toENNReal_eq_tsum_ite]
      congr 1 with k
      simp [Set.indicator_apply]
    have hterm_meas : ∀ k : ℕ, Measurable
        (fun ω ↦ {ω' | (k : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := fun k ↦
      measurable_const.indicator (hτ_meas (Set.to_countable (Set.Ioi (k : ℕ∞))).measurableSet)
    rw [hpt, lintegral_tsum (fun k ↦ (hterm_meas k).aemeasurable)]
    have hterm_le : ∀ k : ℕ,
        (∫⁻ ω in E, {ω' | (k : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P) ≤
          ENNReal.ofReal (C₀ * ρ ^ k) * P E := fun k ↦ by
      have hk_meas : MeasurableSet {ω' | (k : ℕ∞) < τ ω'} :=
        hτ_meas (Set.to_countable (Set.Ioi (k : ℕ∞))).measurableSet
      rw [lintegral_indicator hk_meas, Measure.restrict_restrict hk_meas, lintegral_one,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.inter_comm]
      have hreal := htail k E hEm
      calc P (E ∩ {ω' | (k : ℕ∞) < τ ω'})
          = ENNReal.ofReal (P.real (E ∩ {ω' | (k : ℕ∞) < τ ω'})) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
        _ ≤ ENNReal.ofReal (C₀ * ρ ^ k * P.real E) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (C₀ * ρ ^ k) * ENNReal.ofReal (P.real E) :=
            ENNReal.ofReal_mul (mul_nonneg hC₀ (pow_nonneg hρ0 k))
        _ = ENNReal.ofReal (C₀ * ρ ^ k) * P E := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P E)]
    calc (∑' k : ℕ, ∫⁻ ω in E,
            {ω' | (k : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P)
        ≤ ∑' k : ℕ, ENNReal.ofReal (C₀ * ρ ^ k) * P E := tsum_le_tsum hterm_le
      _ = (∑' k : ℕ, ENNReal.ofReal (C₀ * ρ ^ k)) * P E := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (C₀ / (1 - ρ)) * P E := by
          congr 1
          have hsum : HasSum (fun k : ℕ ↦ C₀ * ρ ^ k) (C₀ / (1 - ρ)) := by
            rw [div_eq_mul_inv]
            exact (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left C₀
          exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hC₀ (pow_nonneg hρ0 k))
            hsum.summable).symm.trans (congrArg ENNReal.ofReal hsum.tsum_eq)
  have huniv_lt : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P < ⊤ := by
    rw [← setLIntegral_univ]
    calc (∫⁻ ω in Set.univ, ENat.toENNReal (τ ω) ∂P)
        ≤ ENNReal.ofReal (C₀ / (1 - ρ)) * P Set.univ := hE_bound Set.univ MeasurableSet.univ
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P Set.univ)
  have hae_lt : ∀ᵐ ω ∂P, ENat.toENNReal (τ ω) < ⊤ :=
    ae_lt_top ((measurable_of_countable (f := ENat.toENNReal)).comp hτ_meas) huniv_lt.ne
  have hae_ne_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤ :=
    hae_lt.mono fun ω hω ↦ (ENat.toENNReal_lt_top.mp hω).ne
  have hτR_int : Integrable τR P := by
    refine ⟨hτR_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle : ∫⁻ ω, (‖τR ω‖ₑ : ℝ≥0∞) ∂P ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (cmcReturnTimeReal_nonneg X a s l i ω),
        cmcReturnTimeReal_def]
      exact ENNReal.ofReal_toReal_le
    exact hle.trans_lt huniv_lt
  refine ⟨hae_ne_top, hτR_int, ?_⟩
  refine ae_le_const_of_forall_setIntegral_le (𝒢.le (i - 1)) stronglyMeasurable_condExp
    integrable_condExp (C₀ / (1 - ρ)) fun E hEm ↦ ?_
  rw [setIntegral_condExp (𝒢.le (i - 1)) hτR_int hEm]
  have hae_restrict : ∀ᵐ ω ∂P.restrict E, ENat.toENNReal (τ ω) < ⊤ :=
    ae_restrict_of_ae hae_lt
  have h_toReal : ∫ ω in E, τR ω ∂P = (∫⁻ ω in E, ENat.toENNReal (τ ω) ∂P).toReal :=
    integral_toReal ((measurable_of_countable (f := ENat.toENNReal)).comp hτ_meas).aemeasurable
      hae_restrict
  rw [h_toReal]
  have h_bound_toReal : (∫⁻ ω in E, ENat.toENNReal (τ ω) ∂P).toReal ≤
      (ENNReal.ofReal (C₀ / (1 - ρ)) * P E).toReal :=
    ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P E))
      (hE_bound E hEm)
  have hC_nonneg : 0 ≤ C₀ / (1 - ρ) := div_nonneg hC₀ (sub_nonneg.mpr hρ1.le)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nonneg, ← measureReal_def] at h_bound_toReal

/-- Reusable geometric-tail conditional expectation bound (conditional-expectation form):
if for a given `(s, l)` and `i : ℕ`, `P[{ω' | k < cmcReturnTime X a s l i ω'}.indicator 1 |
ℱ.stopped (cmcVisitTime X a s l ·) (i - 1)] ≤ C₀ * ρ ^ k` almost surely (`0 ≤ C₀`, `0 ≤ ρ < 1`),
then `cmcReturnTime X a s l i` is almost surely finite, `cmcReturnTimeReal X a s l i` is
`P`-integrable, and `P[cmcReturnTimeReal X a s l i | ℱ.stopped (cmcVisitTime X a s l ·) (i - 1)] ≤
C₀ / (1 - ρ)` almost surely. -/
theorem condExp_cmcReturnTimeReal_le_of_tail_bound
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (ℱ : Filtration ℕ mΩ)
    (hX : Adapted ℱ X) (ha : Adapted ℱ a)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (s : S) (l : A) (i : ℕ)
    {C₀ ρ : ℝ} (hC₀ : 0 ≤ C₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ k : ℕ, ∀ᵐ ω ∂P,
      P[{ω' | (k : ℕ∞) < cmcReturnTime X a s l i ω'}.indicator (fun _ ↦ (1 : ℝ)) |
        ℱ.stopped (cmcVisitTime X a s l ·) (i - 1)] ω ≤ C₀ * ρ ^ k) :
    (∀ᵐ ω ∂P, cmcReturnTime X a s l i ω ≠ ⊤) ∧
    Integrable (cmcReturnTimeReal X a s l i) P ∧
    ∀ᵐ ω ∂P,
      P[cmcReturnTimeReal X a s l i | ℱ.stopped (cmcVisitTime X a s l ·) (i - 1)] ω ≤
        C₀ / (1 - ρ) := by
  let 𝒢 := ℱ.stopped (cmcVisitTime X a s l ·)
  have hτ_meas : Measurable (cmcReturnTime X a s l i) :=
    measurable_cmcReturnTime X a (fun n ↦ (hX.measurable : Measurable (X n)))
      (fun n ↦ (ha.measurable : Measurable (a n))) s l i
  refine condExp_cmcReturnTimeReal_le_of_set_tail_bound X a ℱ hX ha P s l i hC₀ hρ0 hρ1
    fun k E hEm ↦ ?_
  have hk_meas : MeasurableSet {ω' | (k : ℕ∞) < cmcReturnTime X a s l i ω'} :=
    hτ_meas (Set.to_countable (Set.Ioi (k : ℕ∞))).measurableSet
  let ind : Ω → ℝ := {ω' | (k : ℕ∞) < cmcReturnTime X a s l i ω'}.indicator (fun _ ↦ 1)
  have hind_int : Integrable ind P := (integrable_const (1 : ℝ)).indicator hk_meas
  have h1 : P.real (E ∩ {ω' | (k : ℕ∞) < cmcReturnTime X a s l i ω'}) =
      ∫ ω in E, ind ω ∂P := by
    rw [integral_indicator hk_meas, Measure.restrict_restrict hk_meas, setIntegral_const,
      smul_eq_mul, mul_one, Set.inter_comm]
  rw [h1, ← setIntegral_condExp (𝒢.le (i - 1)) hind_int hEm]
  calc (∫ ω in E, P[ind | 𝒢 (i - 1)] ω ∂P)
      ≤ ∫ ω in E, (C₀ * ρ ^ k) ∂P :=
        setIntegral_mono_ae integrable_condExp.integrableOn (integrable_const _).integrableOn
          (htail k)
    _ = C₀ * ρ ^ k * P.real E := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

end GeometricTailBound

section SublinearReturnTimes

/-- Sublinear conditional return-time growth: there exist `α ∈ (0, 1)` and `C > 0` such that for
every state-action pair `(s, l)` and every `i ≥ 1`, the `i`-th return time
`cmcReturnTime X a s l i` is almost surely finite, `cmcReturnTimeReal X a s l i` is
`P`-integrable, and `P[cmcReturnTimeReal X a s l i | ℱ.stopped (cmcVisitTime X a s l ·) (i - 1)]
≤ C * i ^ α` almost surely. -/
def HasSublinearReturnTimes {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop :=
  ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ (s : S) (l : A) (i : ℕ), 1 ≤ i →
    (∀ᵐ ω ∂P, cmcReturnTime X a s l i ω ≠ ⊤) ∧
    Integrable (cmcReturnTimeReal X a s l i) P ∧
    ∀ᵐ ω ∂P,
      P[cmcReturnTimeReal X a s l i | ℱ.stopped (cmcVisitTime X a s l ·) (i - 1)] ω ≤
        C * (i : ℝ) ^ α

/-- Definitional formula for `HasSublinearReturnTimes`. -/
lemma hasSublinearReturnTimes_def {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    HasSublinearReturnTimes X a ℱ P =
      (∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ (s : S) (l : A) (i : ℕ), 1 ≤ i →
        (∀ᵐ ω ∂P, cmcReturnTime X a s l i ω ≠ ⊤) ∧
        Integrable (cmcReturnTimeReal X a s l i) P ∧
        ∀ᵐ ω ∂P,
          P[cmcReturnTimeReal X a s l i | ℱ.stopped (cmcVisitTime X a s l ·) (i - 1)] ω ≤
            C * (i : ℝ) ^ α) :=
  rfl

/-- Logical characterization of `HasSublinearReturnTimes`. -/
@[simp, grind =]
lemma hasSublinearReturnTimes_iff {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    HasSublinearReturnTimes X a ℱ P ↔
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ (s : S) (l : A) (i : ℕ), 1 ≤ i →
        (∀ᵐ ω ∂P, cmcReturnTime X a s l i ω ≠ ⊤) ∧
        Integrable (cmcReturnTimeReal X a s l i) P ∧
        ∀ᵐ ω ∂P,
          P[cmcReturnTimeReal X a s l i | ℱ.stopped (cmcVisitTime X a s l ·) (i - 1)] ω ≤
            C * (i : ℝ) ^ α :=
  Iff.rfl

private lemma cmcVisitTime_eq_sum_cmcReturnTime {Ω S A : Type*}
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s : S) (l : A) (ω : Ω) (m : ℕ) :
    cmcVisitTime X a s l m ω = ∑ k ∈ Finset.Icc 1 m, cmcReturnTime X a s l k ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ← ih, add_comm (cmcReturnTime X a s l (m + 1) ω)]
    exact (cmcVisitTime_add_cmcReturnTime X a s l (Nat.succ_pos m) ω).symm

/-- **Expected visit-count lower bound**: under conditional return-time bound
`P[τ_i | ℱ_{T_{i-1}}] ≤ C * i ^ α` (`α ∈ (0, 1)`, `C > 0`), for every `n ≥ 1`,
`(n : ℝ) / C ≤ (∫ ω, ((cmcVisitCount X a s l n ω + 1 : ℕ) : ℝ) ∂P) ^ (1 + α)`. -/
theorem cmc_expected_visitCount_lower_bound
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (ℱ : Filtration ℕ mΩ)
    (hX : Adapted ℱ X) (ha : Adapted ℱ a)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (s : S) (l : A) {α C : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hret : ∀ i : ℕ, 1 ≤ i →
      (∀ᵐ ω ∂P, cmcReturnTime X a s l i ω ≠ ⊤) ∧
      Integrable (cmcReturnTimeReal X a s l i) P ∧
      ∀ᵐ ω ∂P,
        P[cmcReturnTimeReal X a s l i | ℱ.stopped (cmcVisitTime X a s l ·) (i - 1)] ω ≤
          C * (i : ℝ) ^ α)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / C ≤ (∫ ω, ((cmcVisitCount X a s l n ω + 1 : ℕ) : ℝ) ∂P) ^ (1 + α) := by
  let 𝒢 := ℱ.stopped (cmcVisitTime X a s l ·)
  let Nnat : Ω → ℕ := fun ω ↦ cmcVisitCount X a s l n ω + 1
  let N : Ω → ℕ∞ := fun ω ↦ (Nnat ω : ℕ∞)
  let Nreal : Ω → ℝ := fun ω ↦ (Nnat ω : ℝ)
  have hN_stop : IsStoppingTime 𝒢 N := isStoppingTime_cmcVisitCount_succ X a ℱ hX ha s l n
  have hN_meas : Measurable Nreal :=
    (measurable_of_countable (f := ((↑) : ℕ → ℝ))).comp
      (((Adapted.measurable_cmcVisitCount hX ha s l n).mono (ℱ.le n) le_rfl).add_const 1)
  have hN_ge_one : ∀ ω : Ω, (1 : ℝ) ≤ Nreal ω := fun ω ↦ by
    simp only [Nreal, Nnat, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (cmcVisitCount X a s l n ω)]
  have hN_le_succ : ∀ ω : Ω, Nnat ω ≤ n + 1 := fun ω ↦
    Nat.succ_le_succ (cmcVisitCount_le X a s l n ω)
  let E : ℕ → Set Ω := fun k ↦ {ω | k ≤ Nnat ω}
  have hEk_m : ∀ k : ℕ, 1 ≤ k → MeasurableSet[𝒢 (k - 1)] (E k) := fun k hk ↦ by
    have hcomp : E k = {ω | (N ω : WithTop ℕ) ≤ ((k - 1 : ℕ) : WithTop ℕ)}ᶜ := by
      ext ω
      change k ≤ Nnat ω ↔ ¬ ((Nnat ω : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞))
      rw [Nat.cast_le]
      omega
    rw [hcomp]
    exact (hN_stop (k - 1)).compl
  have hEk : ∀ k : ℕ, 1 ≤ k → MeasurableSet (E k) := fun k hk ↦
    𝒢.le (k - 1) (E k) (hEk_m k hk)
  let term : ℕ → Ω → ℝ := fun k ω ↦
    cmcReturnTimeReal X a s l k ω / (C * (k : ℝ) ^ α)
  have hterm_int : ∀ k : ℕ, 1 ≤ k → Integrable (term k) P := fun k hk ↦
    (hret k hk).2.1.div_const (C * (k : ℝ) ^ α)
  have hstep_int_le : ∀ k ∈ Finset.Icc 1 (n + 1),
      ∫ ω in E k, (term k ω - 1) ∂P ≤ 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hck_pos : 0 < C * (k : ℝ) ^ α := mul_pos hC (Real.rpow_pos_of_pos hk_pos α)
    have hint_k := (hret k hk1).2.1
    have hcond_k := (hret k hk1).2.2
    have hset_eq : ∫ ω in E k, cmcReturnTimeReal X a s l k ω ∂P =
        ∫ ω in E k, P[cmcReturnTimeReal X a s l k | 𝒢 (k - 1)] ω ∂P :=
      (setIntegral_condExp (𝒢.le (k - 1)) hint_k (hEk_m k hk1)).symm
    have hset_le : ∫ ω in E k, cmcReturnTimeReal X a s l k ω ∂P ≤
        (C * (k : ℝ) ^ α) * P.real (E k) := by
      rw [hset_eq]
      calc (∫ ω in E k, P[cmcReturnTimeReal X a s l k | 𝒢 (k - 1)] ω ∂P)
          ≤ ∫ ω in E k, (C * (k : ℝ) ^ α) ∂P :=
            setIntegral_mono_ae integrable_condExp.integrableOn
              (integrable_const _).integrableOn hcond_k
        _ = (C * (k : ℝ) ^ α) * P.real (E k) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [integral_sub (hterm_int k hk1).integrableOn (integrable_const (1 : ℝ)).integrableOn,
      integral_div, setIntegral_const, smul_eq_mul, mul_one, sub_nonpos]
    calc (∫ ω in E k, cmcReturnTimeReal X a s l k ω ∂P) / (C * (k : ℝ) ^ α)
        ≤ ((C * (k : ℝ) ^ α) * P.real (E k)) / (C * (k : ℝ) ^ α) :=
          div_le_div_of_nonneg_right hset_le hck_pos.le
      _ = P.real (E k) := mul_div_cancel_left₀ _ hck_pos.ne'
  have hsum_le : ∑ k ∈ Finset.Icc 1 (n + 1), ∫ ω in E k, (term k ω - 1) ∂P ≤ 0 :=
    Finset.sum_nonpos hstep_int_le
  have h_ind_eq : ∀ k ∈ Finset.Icc 1 (n + 1),
      ∫ ω in E k, (term k ω - 1) ∂P =
        ∫ ω, (E k).indicator (fun ω ↦ term k ω - 1) ω ∂P := fun k hk ↦
    (integral_indicator (hEk k (Finset.mem_Icc.mp hk).1)).symm
  rw [Finset.sum_congr rfl h_ind_eq] at hsum_le
  have h_int_sum :
      (∑ k ∈ Finset.Icc 1 (n + 1), ∫ ω, (E k).indicator (fun ω ↦ term k ω - 1) ω ∂P) =
        ∫ ω, ∑ k ∈ Finset.Icc 1 (n + 1), (E k).indicator (fun ω ↦ term k ω - 1) ω ∂P :=
    (integral_finsetSum _ fun k hk ↦
      ((hterm_int k (Finset.mem_Icc.mp hk).1).sub (integrable_const 1)).indicator
        (hEk k (Finset.mem_Icc.mp hk).1)).symm
  rw [h_int_sum] at hsum_le
  let S_sum : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 1 (Nnat ω), term k ω
  have h_pt_eq : ∀ ω : Ω,
      (∑ k ∈ Finset.Icc 1 (n + 1), (E k).indicator (fun ω ↦ term k ω - 1) ω) =
        S_sum ω - Nreal ω := by
    intro ω
    have hsub : Finset.Icc 1 (Nnat ω) ⊆ Finset.Icc 1 (n + 1) :=
      Finset.Icc_subset_Icc_right (hN_le_succ ω)
    have hmem_iff : ∀ k ∈ Finset.Icc 1 (n + 1),
        ω ∈ E k ↔ k ∈ Finset.Icc 1 (Nnat ω) := fun k hk ↦ by
      simp only [E, Set.mem_ofPred_eq, Finset.mem_Icc] at hk ⊢
      exact ⟨fun h ↦ ⟨hk.1, h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_indicator_eq_sum_filter]
    have hfilt : (Finset.Icc 1 (n + 1)).filter (fun k ↦ ω ∈ E k) = Finset.Icc 1 (Nnat ω) := by
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hk, hE⟩ ↦ (hmem_iff k hk).1 hE, fun hk ↦ ⟨hsub hk, (hmem_iff k (hsub hk)).2 hk⟩⟩
    rw [hfilt, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  simp_rw [h_pt_eq] at hsum_le
  have hS_eq_ind : S_sum = fun ω ↦ ∑ k ∈ Finset.Icc 1 (n + 1), (E k).indicator (term k) ω := by
    ext ω
    have hsub : Finset.Icc 1 (Nnat ω) ⊆ Finset.Icc 1 (n + 1) :=
      Finset.Icc_subset_Icc_right (hN_le_succ ω)
    have hmem_iff : ∀ k ∈ Finset.Icc 1 (n + 1),
        ω ∈ E k ↔ k ∈ Finset.Icc 1 (Nnat ω) := fun k hk ↦ by
      simp only [E, Set.mem_ofPred_eq, Finset.mem_Icc] at hk ⊢
      exact ⟨fun h ↦ ⟨hk.1, h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_indicator_eq_sum_filter]
    have hfilt : (Finset.Icc 1 (n + 1)).filter (fun k ↦ ω ∈ E k) = Finset.Icc 1 (Nnat ω) := by
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hk, hE⟩ ↦ (hmem_iff k hk).1 hE, fun hk ↦ ⟨hsub hk, (hmem_iff k (hsub hk)).2 hk⟩⟩
    rw [hfilt]
  have hS_int : Integrable S_sum P := by
    rw [hS_eq_ind]
    exact integrable_finsetSum _ fun k hk ↦
      (hterm_int k (Finset.mem_Icc.mp hk).1).indicator (hEk k (Finset.mem_Icc.mp hk).1)
  have hN_int : Integrable Nreal P := by
    refine Integrable.of_bound hN_meas.aestronglyMeasurable ((n + 1 : ℕ) : ℝ) ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (zero_le_one.trans (hN_ge_one ω))]
    exact Nat.cast_le.mpr (hN_le_succ ω)
  rw [integral_sub hS_int hN_int, sub_nonpos] at hsum_le
  have hae_fin : ∀ᵐ ω ∂P, ∀ k ∈ Finset.Icc 1 (n + 1), cmcReturnTime X a s l k ω ≠ ⊤ :=
    (ae_ball_iff (Finset.Icc 1 (n + 1)).countable_toSet).mpr fun k hk ↦
      (hret k (Finset.mem_Icc.mp hk).1).1
  have hae_lower : ∀ᵐ ω ∂P,
      ((n : ℝ) / C) * (Nreal ω) ^ (-α) ≤ S_sum ω := by
    refine hae_fin.mono fun ω hω ↦ ?_
    have h_sum_τ : (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (Nnat ω), cmcReturnTimeReal X a s l k ω := by
      have hvis_le : ((n : ℕ) : ℕ∞) ≤ cmcVisitTime X a s l (Nnat ω) ω :=
        le_cmcVisitTime_cmcVisitCount_succ X a s l hn ω
      rw [cmcVisitTime_eq_sum_cmcReturnTime] at hvis_le
      have h_coe_eq : ∀ k ∈ Finset.Icc 1 (Nnat ω),
          cmcReturnTime X a s l k ω = ((ENat.toNat (cmcReturnTime X a s l k ω) : ℕ) : ℕ∞) :=
        fun k hk ↦ (ENat.natCast_toNat (hω k (Finset.Icc_subset_Icc_right (hN_le_succ ω) hk))).symm
      have h_sum_eq : (∑ k ∈ Finset.Icc 1 (Nnat ω), cmcReturnTime X a s l k ω) =
          ((∑ k ∈ Finset.Icc 1 (Nnat ω), ENat.toNat (cmcReturnTime X a s l k ω) : ℕ) : ℕ∞) := by
        rw [Finset.sum_congr rfl h_coe_eq, Nat.cast_sum]
      rw [h_sum_eq, Nat.cast_le] at hvis_le
      have h_real_eq : ∀ k ∈ Finset.Icc 1 (Nnat ω),
          ((ENat.toNat (cmcReturnTime X a s l k ω) : ℕ) : ℝ) =
            cmcReturnTimeReal X a s l k ω := fun k hk ↦ by
        have hne := hω k (Finset.Icc_subset_Icc_right (hN_le_succ ω) hk)
        rw [cmcReturnTimeReal_def]
        conv_rhs => rw [← ENat.natCast_toNat hne, ENat.toENNReal_coe, ENNReal.toReal_natCast]
      have h_cast : (n : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 (Nnat ω), ((ENat.toNat (cmcReturnTime X a s l k ω) : ℕ) : ℝ) := by
        exact_mod_cast hvis_le
      rwa [Finset.sum_congr rfl h_real_eq] at h_cast
    have hN_pos : 0 < Nreal ω := lt_of_lt_of_le zero_lt_one (hN_ge_one ω)
    have hCN_pos : 0 < C * (Nreal ω) ^ α :=
      mul_pos hC (Real.rpow_pos_of_pos hN_pos α)
    have hterm_ge : ∀ k ∈ Finset.Icc 1 (Nnat ω),
        cmcReturnTimeReal X a s l k ω / (C * (Nreal ω) ^ α) ≤ term k ω := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.1
      have hck_pos : 0 < C * (k : ℝ) ^ α := mul_pos hC (Real.rpow_pos_of_pos hk_pos α)
      have hpow_le : (k : ℝ) ^ α ≤ (Nreal ω) ^ α :=
        Real.rpow_le_rpow hk_pos.le (Nat.cast_le.mpr hk.2) hα.1.le
      have hck_le : C * (k : ℝ) ^ α ≤ C * (Nreal ω) ^ α :=
        mul_le_mul_of_nonneg_left hpow_le hC.le
      exact div_le_div_of_nonneg_left (cmcReturnTimeReal_nonneg X a s l k ω) hck_pos hck_le
    calc ((n : ℝ) / C) * (Nreal ω) ^ (-α)
        = (n : ℝ) / (C * (Nreal ω) ^ α) := by
          rw [Real.rpow_neg hN_pos.le, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
      _ ≤ (∑ k ∈ Finset.Icc 1 (Nnat ω), cmcReturnTimeReal X a s l k ω) /
            (C * (Nreal ω) ^ α) :=
          div_le_div_of_nonneg_right h_sum_τ hCN_pos.le
      _ = ∑ k ∈ Finset.Icc 1 (Nnat ω),
            cmcReturnTimeReal X a s l k ω / (C * (Nreal ω) ^ α) :=
          Finset.sum_div _ _ _
      _ ≤ S_sum ω := Finset.sum_le_sum hterm_ge
  let f_pow : Ω → ℝ := fun ω ↦ ((n : ℝ) / C) * (Nreal ω) ^ (-α)
  have hf_pow_int : Integrable f_pow P := by
    refine Integrable.of_bound
      ((hN_meas.pow_const (-α)).const_mul ((n : ℝ) / C)).aestronglyMeasurable
      ((n : ℝ) / C) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hN1 : (1 : ℝ) ≤ Nreal ω := hN_ge_one ω
    have hN_pos : 0 < Nreal ω := lt_of_lt_of_le zero_lt_one hN1
    have hpow_le : (Nreal ω) ^ (-α) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (Nreal ω) ^ α := Real.one_le_rpow hN1 hα.1.le
      rw [Real.rpow_neg hN_pos.le]
      exact inv_le_one_of_one_le₀ h1
    have hnn : 0 ≤ f_pow ω :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg n) hC.le) (Real.rpow_nonneg hN_pos.le _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg n) hC.le) hpow_le
  have hint_lower : ((n : ℝ) / C) * ∫ ω, (Nreal ω) ^ (-α) ∂P ≤ ∫ ω, Nreal ω ∂P := by
    rw [← integral_const_mul]
    exact (integral_mono_ae hf_pow_int hS_int hae_lower).trans hsum_le
  let p : ℝ := 1 + α
  let q : ℝ := (1 + α) / α
  have hp1 : 1 < p := by linarith [hα.1]
  have hpq_sum : 1 / p + 1 / q = 1 := by
    dsimp only [p, q]
    have hα_ne : α ≠ 0 := hα.1.ne'
    have hp_ne : 1 + α ≠ 0 := by linarith [hα.1]
    field_simp
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp1, by simpa [one_div] using hpq_sum⟩
  let f : Ω → ℝ := fun ω ↦ (Nreal ω) ^ (-(α / (1 + α)))
  let g : Ω → ℝ := fun ω ↦ (Nreal ω) ^ (α / (1 + α))
  have hf_nn : 0 ≤ᵐ[P] f := Filter.Eventually.of_forall fun ω ↦
    Real.rpow_nonneg (zero_le_one.trans (hN_ge_one ω)) _
  have hg_nn : 0 ≤ᵐ[P] g := Filter.Eventually.of_forall fun ω ↦
    Real.rpow_nonneg (zero_le_one.trans (hN_ge_one ω)) _
  have hf_mem : MemLp f (ENNReal.ofReal p) P := by
    refine MemLp.of_bound (hN_meas.pow_const _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hN1 : (1 : ℝ) ≤ Nreal ω := hN_ge_one ω
    have hN_pos : 0 < Nreal ω := lt_of_lt_of_le zero_lt_one hN1
    have hexp_nn : 0 ≤ α / (1 + α) := div_nonneg hα.1.le (by linarith [hα.1])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _), Real.rpow_neg hN_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hN1 hexp_nn)
  have hg_mem : MemLp g (ENNReal.ofReal q) P := by
    refine MemLp.of_bound (hN_meas.pow_const _).aestronglyMeasurable ((n + 1 : ℕ) : ℝ)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hN1 : (1 : ℝ) ≤ Nreal ω := hN_ge_one ω
    have hN_pos : 0 < Nreal ω := lt_of_lt_of_le zero_lt_one hN1
    have hexp_le : α / (1 + α) ≤ 1 := by
      rw [div_le_one (by linarith [hα.1])]
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
    calc (Nreal ω) ^ (α / (1 + α))
        ≤ (Nreal ω) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hexp_le
      _ = Nreal ω := Real.rpow_one _
      _ ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hN_le_succ ω)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf_nn hg_nn hf_mem hg_mem
  have hfg_one : (fun ω ↦ f ω * g ω) = fun _ ↦ (1 : ℝ) := by
    ext ω
    have hN_pos : 0 < Nreal ω := lt_of_lt_of_le zero_lt_one (hN_ge_one ω)
    rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]
  have hfp_eq : (fun ω ↦ f ω ^ p) = fun ω ↦ (Nreal ω) ^ (-α) := by
    ext ω
    have hN_pos : 0 < Nreal ω := lt_of_lt_of_le zero_lt_one (hN_ge_one ω)
    have hp_ne : 1 + α ≠ 0 := by linarith [hα.1]
    rw [← Real.rpow_mul hN_pos.le]
    congr 1
    dsimp only [p]
    field_simp
  have hgq_eq : (fun ω ↦ g ω ^ q) = Nreal := by
    ext ω
    have hN_pos : 0 < Nreal ω := lt_of_lt_of_le zero_lt_one (hN_ge_one ω)
    have hα_ne : α ≠ 0 := hα.1.ne'
    have hp_ne : 1 + α ≠ 0 := by linarith [hα.1]
    rw [← Real.rpow_mul hN_pos.le]
    have hexp1 : (α / (1 + α)) * ((1 + α) / α) = 1 := by field_simp
    dsimp only [q]
    rw [hexp1, Real.rpow_one]
  rw [hfg_one, hfp_eq, hgq_eq, integral_const, probReal_univ, one_smul] at hholder
  have hI1_nn : 0 ≤ ∫ ω, (Nreal ω) ^ (-α) ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (zero_le_one.trans (hN_ge_one ω)) _
  have hI2_ge : 1 ≤ ∫ ω, Nreal ω ∂P := by
    calc (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω, Nreal ω ∂P := integral_mono (integrable_const 1) hN_int hN_ge_one
  have hI2_pos : 0 < ∫ ω, Nreal ω ∂P := lt_of_lt_of_le zero_lt_one hI2_ge
  have hp_pos : 0 < p := by linarith [hα.1]
  have hrpow_p := Real.rpow_le_rpow zero_le_one hholder hp_pos.le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hI1_nn _) (Real.rpow_nonneg hI2_pos.le _),
    ← Real.rpow_mul hI1_nn, ← Real.rpow_mul hI2_pos.le, one_div_mul_cancel hp_pos.ne',
    Real.rpow_one] at hrpow_p
  have hexp_q : (1 / q) * p = α := by
    dsimp only [p, q]
    have hα_ne : α ≠ 0 := hα.1.ne'
    have hp_ne : 1 + α ≠ 0 := by linarith [hα.1]
    field_simp
  rw [hexp_q] at hrpow_p
  calc (n : ℝ) / C
      ≤ ((n : ℝ) / C) * ((∫ ω, (Nreal ω) ^ (-α) ∂P) * (∫ ω, Nreal ω ∂P) ^ α) :=
        le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg n) hC.le) hrpow_p
    _ = (((n : ℝ) / C) * ∫ ω, (Nreal ω) ^ (-α) ∂P) * (∫ ω, Nreal ω ∂P) ^ α := by ring
    _ ≤ (∫ ω, Nreal ω ∂P) * (∫ ω, Nreal ω ∂P) ^ α :=
        mul_le_mul_of_nonneg_right hint_lower (Real.rpow_nonneg hI2_pos.le α)
    _ = (∫ ω, Nreal ω ∂P) ^ (1 + α) := by
        rw [Real.rpow_add hI2_pos, Real.rpow_one]

/-- **Asymptotic power-law expected visit-count lower bound**: under `HasSublinearReturnTimes`,
for every state-action pair `(s, l)`, there exist `α ∈ (0, 1)`, `c > 0`, and `n₀ : ℕ` such that
`c * n ^ (1 / (1 + α)) ≤ ∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P` for all `n ≥ n₀`. -/
theorem exists_pos_mul_rpow_le_integral_cmcVisitCount
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (ℱ : Filtration ℕ mΩ)
    (hX : Adapted ℱ X) (ha : Adapted ℱ a)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hsub : HasSublinearReturnTimes X a ℱ P) (s : S) (l : A) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * (n : ℝ) ^ (1 / (1 + α)) ≤ ∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P := by
  obtain ⟨α, hα, C, hC, hret⟩ := hsub
  have hp_pos : 0 < 1 + α := by linarith [hα.1]
  let c₀ : ℝ := C ^ (-(1 / (1 + α)))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hC _
  let n₀ : ℕ := Nat.ceil ((2 / c₀) ^ (1 + α)) + 1
  refine ⟨α, hα, c₀ / 2, half_pos hc₀_pos, n₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
  have hlb := cmc_expected_visitCount_lower_bound X a ℱ hX ha P s l hα hC (hret s l) hn1
  have hN_int : Integrable (fun ω ↦ (cmcVisitCount X a s l n ω : ℝ)) P := by
    have hN_m : Measurable (fun ω ↦ (cmcVisitCount X a s l n ω : ℝ)) :=
      (measurable_of_countable (f := ((↑) : ℕ → ℝ))).comp
        ((Adapted.measurable_cmcVisitCount hX ha s l n).mono (ℱ.le n) le_rfl)
    refine Integrable.of_bound hN_m.aestronglyMeasurable
      (n : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (cmcVisitCount_le X a s l n ω)
  have hE_nn : 0 ≤ ∫ ω, ((cmcVisitCount X a s l n ω + 1 : ℕ) : ℝ) ∂P :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hrpow_lb := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg n) hC.le) hlb
    (one_div_nonneg.mpr hp_pos.le)
  rw [← Real.rpow_mul hE_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow_lb
  have hdiv_rpow : ((n : ℝ) / C) ^ (1 / (1 + α)) = c₀ * (n : ℝ) ^ (1 / (1 + α)) := by
    rw [Real.div_rpow (Nat.cast_nonneg n) hC.le, div_eq_mul_inv,
      ← Real.rpow_neg hC.le (1 / (1 + α)), mul_comm]
  have hE_split : ∫ ω, ((cmcVisitCount X a s l n ω + 1 : ℕ) : ℝ) ∂P =
      (∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P) + 1 := by
    simp_rw [Nat.cast_add, Nat.cast_one]
    rw [integral_add hN_int (integrable_const 1), integral_const, probReal_univ, one_smul]
  have hn₀_le : (2 / c₀) ^ (1 + α) ≤ (n : ℝ) := by
    have h1 : (2 / c₀) ^ (1 + α) ≤ (n₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact h1.trans (Nat.cast_le.mpr hn)
  have h2_pos : 0 < 2 / c₀ := div_pos zero_lt_two hc₀_pos
  have hrpow_n := Real.rpow_le_rpow (Real.rpow_nonneg h2_pos.le _) hn₀_le
    (one_div_nonneg.mpr hp_pos.le)
  rw [← Real.rpow_mul h2_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow_n
  have h_one_le : 1 ≤ (c₀ / 2) * (n : ℝ) ^ (1 / (1 + α)) := by
    calc (1 : ℝ) = (c₀ / 2) * (2 / c₀) := by field_simp [hc₀_pos.ne']
      _ ≤ (c₀ / 2) * (n : ℝ) ^ (1 / (1 + α)) :=
        mul_le_mul_of_nonneg_left hrpow_n (half_pos hc₀_pos).le
  linarith

end SublinearReturnTimes

section Witnesses

private noncomputable def witnessFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 × Fin 2)) :=
  cmcNaturalFiltration
    (fun n (ω : ℕ → Fin 2 × Fin 2) ↦ (ω n).1)
    (fun n (ω : ℕ → Fin 2 × Fin 2) ↦ (ω n).2)
    (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
    (fun n ↦ measurable_snd.comp (measurable_pi_apply n))

private lemma witness_avoid_step
    (μ₀ : PMF (Fin 2 × Fin 2))
    (π : (n : ℕ) → (Fin (n + 1) → Fin 2 × Fin 2) → Fin 2 → PMF (Fin 2))
    (M : Fin 2 → Fin 2 → Fin 2 → ℝ) (hM : ∀ l, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t))
    (hπ_unif : ∀ n w s l, (π n w s l).toReal = 1 / 2)
    (hM_lb : ∀ l s t, 1 / 3 ≤ M l s t)
    (t : ℕ) (A : Set (ℕ → Fin 2 × Fin 2)) (hA : MeasurableSet[witnessFiltration t] A)
    (s l : Fin 2) :
    (cmcPolicyTrajMeasure μ₀ π M hM).real
        (A ∩ {ω | ¬ ((ω (t + 1)).1 = s ∧ (ω (t + 1)).2 = l)}) ≤
      (5 / 6) * (cmcPolicyTrajMeasure μ₀ π M hM).real A := by
  classical
  let X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun n ω ↦ (ω n).1
  let a : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun n ω ↦ (ω n).2
  have hX : ∀ n, Measurable (X n) := fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have ha : ∀ n, Measurable (a n) := fun n ↦ measurable_snd.comp (measurable_pi_apply n)
  let P := cmcPolicyTrajMeasure μ₀ π M hM
  let E_sl : Set (ℕ → Fin 2 × Fin 2) := {ω | X (t + 1) ω = s ∧ a (t + 1) ω = l}
  have hE_sl : MeasurableSet E_sl :=
    ((hX (t + 1)) (measurableSet_singleton s)).inter ((ha (t + 1)) (measurableSet_singleton l))
  let Φ : (ℕ → Fin 2 × Fin 2) → (Fin (t + 1) → Fin 2 × Fin 2) :=
    fun ω i ↦ (X i.1 ω, a i.1 ω)
  have hcomap : witnessFiltration t = MeasurableSpace.comap Φ MeasurableSpace.pi :=
    cmcNaturalFiltration_eq_comap_prefix X a hX ha t
  rw [hcomap] at hA
  obtain ⟨B, _, rfl⟩ := hA
  let S_A : Finset (Fin (t + 1) → Fin 2 × Fin 2) := B.toFinset
  have hpre_eq : Φ ⁻¹' B = ⋃ w ∈ S_A, cmcHistoryEvent X a t w := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_toFinset, S_A]
    exact ⟨fun h ↦ ⟨Φ ω, h, (mem_cmcHistoryEvent_iff X a t (Φ ω) ω).2 fun _ ↦ rfl⟩,
      fun ⟨w, hw, hω⟩ ↦ (by
        have hw_eq : Φ ω = w := funext fun i ↦
          Prod.ext (congrArg Prod.fst ((mem_cmcHistoryEvent_iff X a t w ω).1 hω i))
            (congrArg Prod.snd ((mem_cmcHistoryEvent_iff X a t w ω).1 hω i))
        rwa [hw_eq])⟩
  have hdisj : Pairwise (Disjoint on fun w : Fin (t + 1) → Fin 2 × Fin 2 ↦
      cmcHistoryEvent X a t w) := by
    intro w₁ w₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext i
    exact ((mem_cmcHistoryEvent_iff X a t w₁ ω).1 h1 i).symm.trans
      ((mem_cmcHistoryEvent_iff X a t w₂ ω).1 h2 i)
  have hmc : ∀ w : Fin (t + 1) → Fin 2 × Fin 2, MeasurableSet (cmcHistoryEvent X a t w) :=
    fun w ↦ measurableSet_cmcHistoryEvent X a hX ha t w
  have hcyl_le : ∀ w : Fin (t + 1) → Fin 2 × Fin 2,
      P.real (cmcHistoryEvent X a t w ∩ E_slᶜ) ≤
        (5 / 6) * P.real (cmcHistoryEvent X a t w) := fun w ↦ by
    let w' : Fin (t + 2) → Fin 2 × Fin 2 := Fin.snoc w (s, l)
    have hsnoc : cmcHistoryEvent X a t w ∩ E_sl = cmcHistoryEvent X a (t + 1) w' :=
      (cmcHistoryEvent_snoc X a t w s l).symm
    have hsucc := cmcPolicyTrajMeasure_measureReal_historyEvent_succ μ₀ π M hM t w'
    have h_init : Fin.init w' = w := by
      funext i
      simp only [w', Fin.init_def, Fin.snoc, Fin.val_castSucc, i.isLt, dite_true, cast_eq,
        Fin.castLT_castSucc]
    have h_last : w' ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ = (s, l) := by
      simp [w', Fin.snoc]
    have h_prev : w' ⟨t, Nat.lt_succ_of_lt (Nat.lt_succ_self t)⟩ =
        w ⟨t, Nat.lt_succ_self t⟩ := by simp [w', Fin.snoc]
    rw [h_init, h_last, h_prev, ← hsnoc, hπ_unif] at hsucc
    have h_ge : (1 / 6) * P.real (cmcHistoryEvent X a t w) ≤
        P.real (cmcHistoryEvent X a t w ∩ E_sl) := by
      rw [hsucc]
      dsimp only
      have hM13 := hM_lb (w ⟨t, Nat.lt_succ_self t⟩).2 (w ⟨t, Nat.lt_succ_self t⟩).1 s
      have hmul : (1 / 6 : ℝ) ≤ (1 / 2) * M (w ⟨t, Nat.lt_succ_self t⟩).2
          (w ⟨t, Nat.lt_succ_self t⟩).1 s := by linarith
      exact mul_le_mul_of_nonneg_right hmul measureReal_nonneg
    have hsplit : P.real (cmcHistoryEvent X a t w) =
        P.real (cmcHistoryEvent X a t w ∩ E_sl) +
          P.real (cmcHistoryEvent X a t w ∩ E_slᶜ) := by
      have hunion : cmcHistoryEvent X a t w =
          (cmcHistoryEvent X a t w ∩ E_sl) ∪ (cmcHistoryEvent X a t w ∩ E_slᶜ) := by
        ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      have hdisj2 : Disjoint (cmcHistoryEvent X a t w ∩ E_sl)
          (cmcHistoryEvent X a t w ∩ E_slᶜ) :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ h2.2 h1.2
      conv_lhs => rw [hunion]
      exact measureReal_union hdisj2 ((hmc w).inter hE_sl.compl)
    linarith
  have h_inter_eq : (Φ ⁻¹' B) ∩ E_slᶜ =
      ⋃ w ∈ S_A, (cmcHistoryEvent X a t w ∩ E_slᶜ) := by
    rw [hpre_eq, Set.iUnion₂_inter]
  have hdisj_inter : Pairwise (Disjoint on fun w : Fin (t + 1) → Fin 2 × Fin 2 ↦
      cmcHistoryEvent X a t w ∩ E_slᶜ) :=
    fun w₁ w₂ hne ↦ (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hsum1 : P.real ((Φ ⁻¹' B) ∩ E_slᶜ) =
      ∑ w ∈ S_A, P.real (cmcHistoryEvent X a t w ∩ E_slᶜ) := by
    rw [h_inter_eq]
    simp_rw [← setIntegral_one_eq_measureReal]
    exact integral_biUnion_finset S_A (fun w _ ↦ (hmc w).inter hE_sl.compl)
      (fun w₁ _ w₂ _ hne ↦ hdisj_inter hne)
      (fun _ _ ↦ (integrable_const (1 : ℝ)).integrableOn)
  have hsum2 : P.real (Φ ⁻¹' B) = ∑ w ∈ S_A, P.real (cmcHistoryEvent X a t w) := by
    rw [hpre_eq]
    simp_rw [← setIntegral_one_eq_measureReal]
    exact integral_biUnion_finset S_A (fun w _ ↦ hmc w)
      (fun w₁ _ w₂ _ hne ↦ hdisj hne)
      (fun _ _ ↦ (integrable_const (1 : ℝ)).integrableOn)
  have hE_sl_eq : {ω : ℕ → Fin 2 × Fin 2 | ¬ ((ω (t + 1)).1 = s ∧ (ω (t + 1)).2 = l)} =
      E_slᶜ := rfl
  rw [hE_sl_eq, hsum1, hsum2, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ ↦ hcyl_le w

private lemma witness_avoid_block
    (μ₀ : PMF (Fin 2 × Fin 2))
    (π : (n : ℕ) → (Fin (n + 1) → Fin 2 × Fin 2) → Fin 2 → PMF (Fin 2))
    (M : Fin 2 → Fin 2 → Fin 2 → ℝ) (hM : ∀ l, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t))
    (hπ_unif : ∀ n w s l, (π n w s l).toReal = 1 / 2)
    (hM_lb : ∀ l s t, 1 / 3 ≤ M l s t)
    (t₀ : ℕ) (A : Set (ℕ → Fin 2 × Fin 2)) (hA : MeasurableSet[witnessFiltration t₀] A)
    (s l : Fin 2) (k : ℕ) :
    (cmcPolicyTrajMeasure μ₀ π M hM).real
        (A ∩ ⋂ m ∈ Finset.Icc 1 k, {ω | ¬ ((ω (t₀ + m)).1 = s ∧ (ω (t₀ + m)).2 = l)}) ≤
      (5 / 6 : ℝ) ^ k * (cmcPolicyTrajMeasure μ₀ π M hM).real A := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let B_k : Set (ℕ → Fin 2 × Fin 2) :=
      A ∩ ⋂ m ∈ Finset.Icc 1 k, {ω | ¬ ((ω (t₀ + m)).1 = s ∧ (ω (t₀ + m)).2 = l)}
    have hBk_meas : MeasurableSet[witnessFiltration (t₀ + k)] B_k := by
      refine MeasurableSet.inter (witnessFiltration.mono (Nat.le_add_right t₀ k) A hA) ?_
      refine Finset.measurableSet_biInter (Finset.Icc 1 k) fun m hm ↦ ?_
      have hmk : t₀ + m ≤ t₀ + k := Nat.add_le_add_left (Finset.mem_Icc.mp hm).2 t₀
      have hX_m : Measurable[witnessFiltration (t₀ + m)]
          (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω (t₀ + m)).1) :=
        adapted_state_cmcNaturalFiltration _ _
          (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
          (fun n ↦ measurable_snd.comp (measurable_pi_apply n)) (t₀ + m)
      have ha_m : Measurable[witnessFiltration (t₀ + m)]
          (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω (t₀ + m)).2) :=
        adapted_action_cmcNaturalFiltration _ _
          (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
          (fun n ↦ measurable_snd.comp (measurable_pi_apply n)) (t₀ + m)
      exact witnessFiltration.mono hmk _
        (((hX_m (measurableSet_singleton s)).inter (ha_m (measurableSet_singleton l))).compl)
    have hinter_eq :
        A ∩ (⋂ m ∈ Finset.Icc 1 (k + 1),
          {ω : ℕ → Fin 2 × Fin 2 | ¬ ((ω (t₀ + m)).1 = s ∧ (ω (t₀ + m)).2 = l)}) =
        B_k ∩ {ω | ¬ ((ω ((t₀ + k) + 1)).1 = s ∧ (ω ((t₀ + k) + 1)).2 = l)} := by
      ext ω
      simp only [B_k, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_Icc,
        Nat.add_assoc]
      constructor
      · rintro ⟨hAω, hall⟩
        exact ⟨⟨hAω, fun m hm ↦ hall m ⟨hm.1, Nat.le_succ_of_le hm.2⟩⟩,
          hall (k + 1) ⟨Nat.succ_pos k, le_rfl⟩⟩
      · rintro ⟨⟨hAω, hall⟩, hlast⟩
        refine ⟨hAω, fun m hm ↦ ?_⟩
        rcases eq_or_lt_of_le hm.2 with rfl | hlt
        · exact hlast
        · exact hall m ⟨hm.1, Nat.lt_succ_iff.mp hlt⟩
    rw [hinter_eq]
    calc (cmcPolicyTrajMeasure μ₀ π M hM).real
          (B_k ∩ {ω | ¬ ((ω ((t₀ + k) + 1)).1 = s ∧ (ω ((t₀ + k) + 1)).2 = l)})
        ≤ (5 / 6) * (cmcPolicyTrajMeasure μ₀ π M hM).real B_k :=
          witness_avoid_step μ₀ π M hM hπ_unif hM_lb (t₀ + k) B_k hBk_meas s l
      _ ≤ (5 / 6) * ((5 / 6 : ℝ) ^ k * (cmcPolicyTrajMeasure μ₀ π M hM).real A) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (5 / 6 : ℝ) ^ (k + 1) * (cmcPolicyTrajMeasure μ₀ π M hM).real A := by ring

/-- Concrete `[Nontrivial]` non-vacuity witness for `HasSublinearReturnTimes` on `Fin 2 × Fin 2`
with strictly action-dependent stochastic transition matrices. -/
theorem exists_nontrivial_hasSublinearReturnTimes :
    Nontrivial (Fin 2) ∧
      ∃ (X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2) (a : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2)
        (ℱ : Filtration ℕ inferInstance) (M : Fin 2 → Fin 2 → Fin 2 → ℝ)
        (P : Measure (ℕ → Fin 2 × Fin 2)),
        IsProbabilityMeasure P ∧ IsControlledMarkovChain X a ℱ M P ∧
          M 0 0 1 ≠ M 1 0 1 ∧ HasSublinearReturnTimes X a ℱ P := by
  let M : Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun l _ t ↦ if l = 0 then (if t = 1 then 2 / 3 else 1 / 3) else (if t = 0 then 2 / 3 else 1 / 3)
  have hM : ∀ l : Fin 2, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t) := fun l ↦
    (isStochasticMatrix_iff _).2
      ⟨fun s t ↦ by fin_cases l <;> fin_cases s <;> fin_cases t <;> norm_num [M],
       fun s ↦ by fin_cases l <;> fin_cases s <;> norm_num [M, Fin.sum_univ_two]⟩
  have hM_lb : ∀ l s t : Fin 2, 1 / 3 ≤ M l s t := fun l s t ↦ by
    fin_cases l <;> fin_cases s <;> fin_cases t <;> norm_num [M]
  let μ₀ : PMF (Fin 2 × Fin 2) := PMF.ofFintype (fun _ ↦ ((4 : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, ← two_mul, ← two_mul,
      ← mul_assoc]
    norm_num; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let π₀ : PMF (Fin 2) := PMF.ofFintype (fun _ ↦ ((2 : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Fin.sum_univ_two, ← two_mul]
    norm_num; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let π : (n : ℕ) → (Fin (n + 1) → Fin 2 × Fin 2) → Fin 2 → PMF (Fin 2) := fun _ _ _ ↦ π₀
  have hπ_unif : ∀ n w s l, (π n w s l).toReal = 1 / 2 := fun n w s l ↦ by
    dsimp only [π, π₀]
    rw [PMF.ofFintype_apply]
    norm_num
  let P := cmcPolicyTrajMeasure μ₀ π M hM
  let X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun n ω ↦ (ω n).1
  let a : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun n ω ↦ (ω n).2
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have ha_meas : ∀ n, Measurable (a n) := fun n ↦ measurable_snd.comp (measurable_pi_apply n)
  have hX_adapt : Adapted witnessFiltration X :=
    adapted_state_cmcNaturalFiltration X a hX_meas ha_meas
  have ha_adapt : Adapted witnessFiltration a :=
    adapted_action_cmcNaturalFiltration X a hX_meas ha_meas
  refine ⟨inferInstance, X, a, witnessFiltration, M, P, inferInstance,
    isControlledMarkovChain_cmcPolicyTrajMeasure μ₀ π M hM, by norm_num [M], ?_⟩
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 6, by norm_num, fun s l i hi ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
  have hT_stop : ∀ m, IsStoppingTime witnessFiltration (cmcVisitTime X a s l m) :=
    isStoppingTime_cmcVisitTime hX_adapt ha_adapt s l
  have hT_fin : ∀ m : ℕ, ∀ᵐ ω ∂P, cmcVisitTime X a s l m ω ≠ ⊤ := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hsub : {ω : ℕ → Fin 2 × Fin 2 | cmcVisitTime X a s l (m + 1) ω = ⊤} ⊆
          {ω | cmcVisitTime X a s l m ω = ⊤} ∪
            ⋃ t₀ : ℕ, ({ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} ∩
              {ω | cmcVisitTime X a s l (m + 1) ω = ⊤}) := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
        by_cases hm : cmcVisitTime X a s l m ω = ⊤
        · exact Or.inl hm
        · obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hm
          exact Or.inr ⟨t₀, ht₀.symm, hω⟩
      have hslice_null : ∀ t₀ : ℕ,
          P ({ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} ∩
            {ω | cmcVisitTime X a s l (m + 1) ω = ⊤}) = 0 := fun t₀ ↦ by
        have hle_pow : ∀ k : ℕ,
            P.real ({ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} ∩
              {ω | cmcVisitTime X a s l (m + 1) ω = ⊤}) ≤ (5 / 6 : ℝ) ^ k := fun k ↦ by
          have hsub_k :
              {ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} ∩
                {ω | cmcVisitTime X a s l (m + 1) ω = ⊤} ⊆
              {ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} ∩
                ⋂ r ∈ Finset.Icc 1 k, {ω | ¬ (X (t₀ + r) ω = s ∧ a (t₀ + r) ω = l)} := by
            rintro ω ⟨ht₀, htop⟩
            refine ⟨ht₀, Set.mem_iInter₂.mpr fun r hr ⟨hXr, har⟩ ↦ ?_⟩
            have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
            have hlt : cmcVisitTime X a s l m ω < ((t₀ + r : ℕ) : ℕ∞) := by
              rw [ht₀]
              exact Nat.cast_lt.mpr (Nat.lt_add_of_pos_right hr_pos)
            have hle_tr : cmcVisitTime X a s l (m + 1) ω ≤ ((t₀ + r : ℕ) : ℕ∞) := by
              rw [cmcVisitTime_succ]
              exact sInf_le ⟨t₀ + r, rfl, hlt, hXr, har⟩
            rw [htop, top_le_iff] at hle_tr
            exact WithTop.coe_ne_top hle_tr
          have hAt₀ : MeasurableSet[witnessFiltration t₀]
              {ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} := by
            convert (hT_stop m).measurableSet_eq t₀ using 1
            ext ω
            exact Iff.of_eq (congrArg (cmcVisitTime X a s l m ω = ·)
              (congrFun ENat.some_eq_natCast t₀).symm)
          have hprob_le : P.real {ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} ≤ 1 := by
            rw [← probReal_univ (μ := P)]
            exact measureReal_mono (Set.subset_univ _)
          calc P.real ({ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} ∩
                  {ω | cmcVisitTime X a s l (m + 1) ω = ⊤})
              ≤ P.real ({ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} ∩
                  ⋂ r ∈ Finset.Icc 1 k,
                    {ω | ¬ (X (t₀ + r) ω = s ∧ a (t₀ + r) ω = l)}) :=
                measureReal_mono hsub_k
            _ ≤ (5 / 6 : ℝ) ^ k * P.real {ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} :=
                witness_avoid_block μ₀ π M hM hπ_unif hM_lb t₀ _ hAt₀ s l k
            _ ≤ (5 / 6 : ℝ) ^ k * 1 :=
                mul_le_mul_of_nonneg_left hprob_le (by positivity)
            _ = (5 / 6 : ℝ) ^ k := mul_one _
        have hzero_real :
            P.real ({ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} ∩
              {ω | cmcVisitTime X a s l (m + 1) ω = ⊤}) ≤ 0 :=
          le_of_tendsto_of_tendsto' tendsto_const_nhds
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hle_pow
        exact (measureReal_eq_zero_iff (measure_ne_top P _)).1
          (le_antisymm hzero_real measureReal_nonneg)
      have hm_null : P {ω | cmcVisitTime X a s l m ω = ⊤} = 0 := by
        simpa [not_ne_iff] using ae_iff.mp ihm
      have hunion_null :
          P ({ω | cmcVisitTime X a s l m ω = ⊤} ∪
            ⋃ t₀ : ℕ, ({ω | cmcVisitTime X a s l m ω = (t₀ : ℕ∞)} ∩
              {ω | cmcVisitTime X a s l (m + 1) ω = ⊤})) = 0 :=
        measure_union_null hm_null (measure_iUnion_null hslice_null)
      exact ae_iff.mpr (by simpa [not_ne_iff] using measure_mono_null hsub hunion_null)
  have h_set_tail : ∀ (k : ℕ) (E : Set (ℕ → Fin 2 × Fin 2)),
      MeasurableSet[witnessFiltration.stopped (cmcVisitTime X a s l ·) (j + 1 - 1)] E →
        P.real (E ∩ {ω | (k : ℕ∞) < cmcReturnTime X a s l (j + 1) ω}) ≤
          (1 : ℝ) * (5 / 6 : ℝ) ^ k * P.real E := by
    intro k E hEm
    rw [Nat.add_sub_cancel] at hEm
    have hmono : ∀ u v : ℕ, u ≤ v →
        (cmcVisitTime X a s l u : (ℕ → Fin 2 × Fin 2) → WithTop ℕ) ≤
          cmcVisitTime X a s l v :=
      fun _ _ huv _ ↦ cmcVisitTime_mono X a s l _ huv
    rw [Filtration.stopped_apply_eq_measurableSpace witnessFiltration _ hT_stop hmono j] at hEm
    have hτ_meas : Measurable (cmcReturnTime X a s l (j + 1)) :=
      measurable_cmcReturnTime X a hX_meas ha_meas s l (j + 1)
    have hgt_meas : MeasurableSet {ω | (k : ℕ∞) < cmcReturnTime X a s l (j + 1) ω} :=
      hτ_meas (Set.to_countable (Set.Ioi (k : ℕ∞))).measurableSet
    let A : ℕ → Set (ℕ → Fin 2 × Fin 2) :=
      fun t₀ ↦ E ∩ {ω | cmcVisitTime X a s l j ω = (t₀ : ℕ∞)}
    let B : ℕ → Set (ℕ → Fin 2 × Fin 2) :=
      fun t₀ ↦ A t₀ ∩ {ω | (k : ℕ∞) < cmcReturnTime X a s l (j + 1) ω}
    have hA_filt : ∀ t₀ : ℕ, MeasurableSet[witnessFiltration t₀] (A t₀) := fun t₀ ↦ by
      have hEq : A t₀ = (E ∩ {ω | cmcVisitTime X a s l j ω ≤ (t₀ : WithTop ℕ)}) ∩
          {ω | cmcVisitTime X a s l j ω = (t₀ : ℕ∞)} := by
        ext ω
        simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      have hEq_t₀ : MeasurableSet[witnessFiltration t₀]
          {ω | cmcVisitTime X a s l j ω = (t₀ : ℕ∞)} := by
        convert (hT_stop j).measurableSet_eq t₀ using 1
        ext ω
        exact Iff.of_eq (congrArg (cmcVisitTime X a s l j ω = ·)
          (congrFun ENat.some_eq_natCast t₀).symm)
      rw [hEq]
      exact ((((hT_stop j).measurableSet E).mp hEm).2 t₀).inter hEq_t₀
    have hA_meas : ∀ t₀ : ℕ, MeasurableSet (A t₀) := fun t₀ ↦
      witnessFiltration.le t₀ _ (hA_filt t₀)
    have hB_meas : ∀ t₀ : ℕ, MeasurableSet (B t₀) := fun t₀ ↦
      (hA_meas t₀).inter hgt_meas
    have hA_disj : Pairwise (Disjoint on A) := fun t₁ t₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Nat.cast_inj.mp (h1.2.symm.trans h2.2))
    have hB_disj : Pairwise (Disjoint on B) := fun t₁ t₂ hne ↦
      (hA_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hsub_B : E ∩ {ω | (k : ℕ∞) < cmcReturnTime X a s l (j + 1) ω} ⊆
        (⋃ t₀ : ℕ, B t₀) ∪ {ω | cmcVisitTime X a s l j ω = ⊤} := by
      rintro ω ⟨hEω, hτω⟩
      by_cases htop : cmcVisitTime X a s l j ω = ⊤
      · exact Or.inr htop
      · obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp htop
        exact Or.inl (Set.mem_iUnion.mpr ⟨t₀, ⟨hEω, ht₀.symm⟩, hτω⟩)
    have hB_slice_le : ∀ t₀ : ℕ,
        P (B t₀) ≤ ENNReal.ofReal ((5 / 6 : ℝ) ^ k) * P (A t₀) := fun t₀ ↦ by
      have hsub_k : B t₀ ⊆ A t₀ ∩ ⋂ r ∈ Finset.Icc 1 k,
          {ω | ¬ (X (t₀ + r) ω = s ∧ a (t₀ + r) ω = l)} := by
        rintro ω ⟨hAω, hτω⟩
        refine ⟨hAω, Set.mem_iInter₂.mpr fun r hr ⟨hXr, har⟩ ↦ ?_⟩
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
        have hle_r : cmcReturnTime X a s l (j + 1) ω ≤ (r : ℕ∞) := by
          rw [cmcReturnTime_succ]
          exact sInf_le ⟨r, rfl, hr1, t₀, hAω.2, hXr, har⟩
        exact not_lt_of_ge (hle_r.trans (Nat.cast_le.mpr hrk)) hτω
      have hreal_le : P.real (B t₀) ≤ (5 / 6 : ℝ) ^ k * P.real (A t₀) :=
        (measureReal_mono hsub_k).trans
          (witness_avoid_block μ₀ π M hM hπ_unif hM_lb t₀ (A t₀) (hA_filt t₀) s l k)
      calc P (B t₀)
          = ENNReal.ofReal (P.real (B t₀)) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
        _ ≤ ENNReal.ofReal ((5 / 6 : ℝ) ^ k * P.real (A t₀)) :=
            ENNReal.ofReal_le_ofReal hreal_le
        _ = ENNReal.ofReal ((5 / 6 : ℝ) ^ k) * ENNReal.ofReal (P.real (A t₀)) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal ((5 / 6 : ℝ) ^ k) * P (A t₀) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    have hj_null : P {ω | cmcVisitTime X a s l j ω = ⊤} = 0 := by
      simpa [not_ne_iff] using ae_iff.mp (hT_fin j)
    have hP_le : P (E ∩ {ω | (k : ℕ∞) < cmcReturnTime X a s l (j + 1) ω}) ≤
        ENNReal.ofReal ((5 / 6 : ℝ) ^ k) * P E := by
      calc P (E ∩ {ω | (k : ℕ∞) < cmcReturnTime X a s l (j + 1) ω})
          ≤ P ((⋃ t₀ : ℕ, B t₀) ∪ {ω | cmcVisitTime X a s l j ω = ⊤}) := measure_mono hsub_B
        _ ≤ P (⋃ t₀ : ℕ, B t₀) + P {ω | cmcVisitTime X a s l j ω = ⊤} := measure_union_le _ _
        _ = ∑' t₀ : ℕ, P (B t₀) := by rw [hj_null, add_zero, measure_iUnion hB_disj hB_meas]
        _ ≤ ∑' t₀ : ℕ, ENNReal.ofReal ((5 / 6 : ℝ) ^ k) * P (A t₀) :=
            tsum_le_tsum hB_slice_le
        _ = ENNReal.ofReal ((5 / 6 : ℝ) ^ k) * ∑' t₀ : ℕ, P (A t₀) := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal ((5 / 6 : ℝ) ^ k) * P (⋃ t₀ : ℕ, A t₀) := by
            rw [measure_iUnion hA_disj hA_meas]
        _ ≤ ENNReal.ofReal ((5 / 6 : ℝ) ^ k) * P E :=
            mul_le_mul_of_nonneg_left
              (measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)) zero_le
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P E)) hP_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    simpa [measureReal_def] using hreal
  obtain ⟨hfin, hint, hcond⟩ := condExp_cmcReturnTimeReal_le_of_set_tail_bound
    X a witnessFiltration hX_adapt ha_adapt P s l (j + 1)
    (C₀ := 1) (ρ := 5 / 6) (by norm_num) (by norm_num) (by norm_num) h_set_tail
  refine ⟨hfin, hint, hcond.mono fun ω hω ↦ hω.trans ?_⟩
  have h6 : (1 : ℝ) / (1 - 5 / 6) = 6 := by norm_num
  have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  have hrpow : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hj1 (by norm_num)
  linarith

/-- Sharpness witness: an absorbing controlled Markov chain on `Fin 2 × Fin 2` remaining at `(0, 0)`
almost surely never visits `(1, 0)`, so `cmcReturnTime X a 1 0 1 = ⊤` almost surely and
`HasSublinearReturnTimes` fails. -/
theorem exists_not_hasSublinearReturnTimes :
    Nontrivial (Fin 2) ∧
      ∃ (X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2) (a : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2)
        (ℱ : Filtration ℕ inferInstance) (M : Fin 2 → Fin 2 → Fin 2 → ℝ)
        (P : Measure (ℕ → Fin 2 × Fin 2)),
        IsProbabilityMeasure P ∧ IsControlledMarkovChain X a ℱ M P ∧
          ¬ HasSublinearReturnTimes X a ℱ P := by
  let M : Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun l s t ↦
      if s = 0 then (if t = 0 then 1 else 0)
      else (if l = 0 then (if t = 1 then 1 else 0) else (if t = 0 then 1 else 0))
  let X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun n ω ↦ (ω n).1
  let a : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun n ω ↦ (ω n).2
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have ha_meas : ∀ n, Measurable (a n) := fun n ↦ measurable_snd.comp (measurable_pi_apply n)
  let ω₀ : ℕ → Fin 2 × Fin 2 := fun _ ↦ ((0 : Fin 2), (0 : Fin 2))
  let P : Measure (ℕ → Fin 2 × Fin 2) := Measure.dirac ω₀
  have hcmc : IsControlledMarkovChain X a witnessFiltration M P := by
    refine
      { adapted_state := adapted_state_cmcNaturalFiltration X a hX_meas ha_meas
        adapted_action := adapted_action_cmcNaturalFiltration X a hX_meas ha_meas
        stochastic := fun l ↦ (isStochasticMatrix_iff _).2
          ⟨fun s t ↦ by fin_cases l <;> fin_cases s <;> fin_cases t <;> norm_num [M],
           fun s ↦ by fin_cases l <;> fin_cases s <;> norm_num [M, Fin.sum_univ_two]⟩
        condExp_next := fun i t ↦ ?_ }
    let c : ℝ := if t = 0 then 1 else 0
    have h_lhs :
        ({ω | X (i + 1) ω = t}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[P] fun _ ↦ c := by
      have h_eq : {ω | X (i + 1) ω = t}.indicator (fun _ ↦ (1 : ℝ)) ω₀ = c := by
        fin_cases t <;> simp [X, ω₀, c]
      exact (ae_dirac_iff (by
        exact measurableSet_eq_fun
          ((measurable_const.indicator
            ((hX_meas (i + 1)) (measurableSet_singleton t))))
          measurable_const)).2 h_eq
    have h_rhs : (fun _ ↦ c) =ᵐ[P] fun ω ↦ M (a i ω) (X i ω) t := by
      have h_eq : c = M (a i ω₀) (X i ω₀) t := by
        fin_cases t <;> simp [X, a, ω₀, M, c]
      have hM_meas : Measurable (fun ω ↦ M (a i ω) (X i ω) t) :=
        (measurable_of_countable (f := fun p : Fin 2 × Fin 2 ↦ M p.2 p.1 t)).comp
          ((hX_meas i).prodMk (ha_meas i))
      exact (ae_dirac_iff (measurableSet_eq_fun measurable_const hM_meas)).2 h_eq
    exact (condExp_congr_ae h_lhs).trans
      ((Filter.EventuallyEq.of_eq (condExp_const (witnessFiltration.le i) c)).trans h_rhs)
  refine ⟨inferInstance, X, a, witnessFiltration, M, P, inferInstance, hcmc, ?_⟩
  rintro ⟨_, _, _, _, hret⟩
  have hfin := (hret 1 0 1 le_rfl).1
  have hne : cmcReturnTime X a 1 0 1 ω₀ ≠ ⊤ :=
    (ae_dirac_iff ((measurable_cmcReturnTime X a hX_meas ha_meas 1 0 1)
      (measurableSet_singleton ⊤)).compl).1 hfin
  have htop : cmcReturnTime X a 1 0 1 ω₀ = ⊤ := by
    rw [cmcReturnTime_succ]
    have hempty : {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ 0 < m ∧
        ∃ t₀ : ℕ, cmcVisitTime X a 1 0 0 ω₀ = (t₀ : ℕ∞) ∧
          X (t₀ + m) ω₀ = 1 ∧ a (t₀ + m) ω₀ = 0} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, _, _, hX1, _⟩ ↦ ?_
      simp [X, ω₀] at hX1
    rw [hempty, sInf_empty]
  exact hne htop

end Witnesses

end ProbabilityTheory
