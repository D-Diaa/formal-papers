module

public import PaperLib.Probability.Renewal.Reward.Basic
public import TauCeti.Probability.Renewal.Exponential.Basic

import TauCeti.Probability.Independence.InfinitePi

/-!
# Exponential, Deterministic, and Infinite-Mean Renewal-Reward Benchmarks

This module establishes the positive and sharpness benchmarks for `completedRenewalReward` and
`inclusiveRenewalReward`, realizing all parts of `\label{prop:renewal-reward-witnesses}`:

1. **Compound exponential and within-cycle dependent exponential witnesses**: On the canonical
   countable product space `expRenewalRewardMeasure r s` (`0 < r`, `0 < s`), the inclusive
   renewal-reward process has exact finite-horizon expectation `(1 + r * t) / s` at every horizon
   `t : ℝ≥0`, and both `completedRenewalReward` and `inclusiveRenewalReward` divided by `t`
   converge almost surely and in expectation to `r / s`. On
   `Measure.infinitePi (fun _ ↦ nnrealExpMeasure r)` with functionally dependent quadratic rewards
   `R k ω = (ω k : ℝ) ^ 2`, the inclusive expectation equals `(2 / r ^ 2) * (1 + r * t)` and both
   completed and inclusive rates converge almost surely and in expectation to `2 / r`.
2. **Deterministic lattice step witness**: For constant waiting time `0 < a` and constant cycle
   reward `c : ℝ`, `completedRenewalReward` equals `⌊t / a⌋₊ * c` and `inclusiveRenewalReward`
   equals `(⌊t / a⌋₊ + 1) * c` (exhibiting the strict finite-horizon gap `0 < c` at `t = 0` when
   `0 < c`), while both time-averaged processes converge deterministically to `c / a`.
3. **Infinite-mean interarrival sharpness and scale-`1` Pareto witness**: Whenever `T 0` has
   infinite extended mean `∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P = ⊤` with `P {ω | T 0 ω = 0} < 1` and
   integrable rewards `R 0`, both `completedRenewalReward T R t ω / t` and
   `inclusiveRenewalReward T R t ω / t` converge to `0` almost surely (and in expectation for
   mutually independent cycles with nonnegative rewards), realized concretely on
   `Measure.infinitePi (fun _ ↦ scaleOneParetoNNRealMeasure)` with unit rewards `R k ω = 1`.

## Main declarations

- `TauCeti.Probability.expRenewalRewardMeasure`,
  `TauCeti.Probability.integral_inclusiveRenewalReward_expRenewalRewardMeasure`,
  `TauCeti.Probability.ae_tendsto_completedRenewalReward_div_expRenewalRewardMeasure`,
  `TauCeti.Probability.ae_tendsto_inclusiveRenewalReward_div_expRenewalRewardMeasure`,
  `TauCeti.Probability.tendsto_integral_completedRenewalReward_div_expRenewalRewardMeasure`,
  `TauCeti.Probability.tendsto_integral_inclusiveRenewalReward_div_expRenewalRewardMeasure`:
  compound exponential product-space witness.
- `TauCeti.Probability.integral_inclusiveRenewalReward_sq_nnrealExpMeasure`,
  `TauCeti.Probability.ae_tendsto_completedRenewalReward_div_sq_nnrealExpMeasure`,
  `TauCeti.Probability.ae_tendsto_inclusiveRenewalReward_div_sq_nnrealExpMeasure`,
  `TauCeti.Probability.tendsto_integral_completedRenewalReward_div_sq_nnrealExpMeasure`,
  `TauCeti.Probability.tendsto_integral_inclusiveRenewalReward_div_sq_nnrealExpMeasure`:
  functionally dependent quadratic exponential witness.
- `TauCeti.Probability.completedRenewalReward_const_step`,
  `TauCeti.Probability.inclusiveRenewalReward_const_step`,
  `TauCeti.Probability.completedRenewalReward_zero_lt_inclusiveRenewalReward_zero_const_step`,
  `TauCeti.Probability.tendsto_completedRenewalReward_const_step_div`,
  `TauCeti.Probability.tendsto_inclusiveRenewalReward_const_step_div`: deterministic lattice step
  witness and strict finite-horizon gap at `t = 0`.
- `TauCeti.Probability.ae_tendsto_completedRenewalReward_div_of_lintegral_eq_top`,
  `TauCeti.Probability.ae_tendsto_inclusiveRenewalReward_div_of_lintegral_eq_top`,
  `TauCeti.Probability.tendsto_integral_completedRenewalReward_div_of_lintegral_eq_top`,
  `TauCeti.Probability.tendsto_integral_inclusiveRenewalReward_div_of_lintegral_eq_top`,
  `TauCeti.Probability.scaleOneParetoNNRealMeasure`,
  `TauCeti.Probability.infiniteMeanRenewalReward_sharpness`: infinite-mean vanishing rates and
  scale-`1` Pareto sharpness witness.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-! ### Positive and sharpness benchmarks -/

section Benchmarks

private lemma iIndepFun_fst_of_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P) :
    iIndepFun T P :=
  hindep.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst

private lemma iIndepFun_snd_of_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P) :
    iIndepFun R P :=
  hindep.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd

private lemma map_coe_nnrealExpMeasure (r : ℝ) :
    (nnrealExpMeasure r).map ((↑) : ℝ≥0 → ℝ) = expMeasure r := by
  rw [nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[expMeasure r] id := by
    filter_upwards [ae_pos_expMeasure r] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

private lemma integrable_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) P) :
    Integrable X P := by
  have hint : Integrable (fun x : ℝ ↦ x) (expMeasure r) := by
    simpa only [pow_one] using integrable_pow_expMeasure hr 1
  exact hX.integrable_comp hint

/-- Canonical countable product measure `((nnrealExpMeasure r).prod (nnrealExpMeasure s))^{⊗ℕ}` on
`ℕ → ℝ≥0 × ℝ≥0` realizing compound exponential renewal-reward cycles of arrival rate `r` and
exponential reward rate `s`. -/
def expRenewalRewardMeasure (r : ℝ≥0) (s : ℝ) : Measure (ℕ → ℝ≥0 × ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure (r : ℝ)).prod (nnrealExpMeasure s)

/-- Definitional equation for `expRenewalRewardMeasure`. -/
theorem expRenewalRewardMeasure_def (r : ℝ≥0) (s : ℝ) :
    expRenewalRewardMeasure r s =
      Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure (r : ℝ)).prod (nnrealExpMeasure s) :=
  (rfl)

/-- For positive rates `0 < r` and `0 < s`, `expRenewalRewardMeasure r s` is a probability
measure. -/
theorem isProbabilityMeasure_expRenewalRewardMeasure {r : ℝ≥0} {s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    IsProbabilityMeasure (expRenewalRewardMeasure r s) := by
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (by exact_mod_cast hr)
  have : IsProbabilityMeasure (nnrealExpMeasure s) := isProbabilityMeasure_nnrealExpMeasure hs
  rw [expRenewalRewardMeasure_def]
  infer_instance

private lemma iIndepFun_pair_expRenewalRewardMeasure {r : ℝ≥0} {s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    iIndepFun (fun k (ω : ℕ → ℝ≥0 × ℝ≥0) ↦ ((ω k).1, ((ω k).2 : ℝ)))
      (expRenewalRewardMeasure r s) := by
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (by exact_mod_cast hr)
  have : IsProbabilityMeasure (nnrealExpMeasure s) := isProbabilityMeasure_nnrealExpMeasure hs
  rw [expRenewalRewardMeasure_def]
  exact (iIndepFun_eval_infinitePi _).comp
    (fun _ (p : ℝ≥0 × ℝ≥0) ↦ (p.1, (p.2 : ℝ)))
    (fun _ ↦ measurable_fst.prodMk (measurable_coe_nnreal_real.comp measurable_snd))

private lemma hasLaw_fst_expRenewalRewardMeasure {r : ℝ≥0} {s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ((ω k).1 : ℝ)) (expMeasure (r : ℝ))
      (expRenewalRewardMeasure r s) := by
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (by exact_mod_cast hr)
  have : IsProbabilityMeasure (nnrealExpMeasure s) := isProbabilityMeasure_nnrealExpMeasure hs
  have hm : Measurable (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ((ω k).1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_fst.comp (measurable_pi_apply k))
  refine ⟨hm.aemeasurable, ?_⟩
  have hcomp : (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ((ω k).1 : ℝ)) =
      (((↑) : ℝ≥0 → ℝ) ∘ Prod.fst) ∘ (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ω k) := rfl
  rw [hcomp, ← Measure.map_map (measurable_coe_nnreal_real.comp measurable_fst)
      (measurable_pi_apply k),
    expRenewalRewardMeasure_def, Measure.infinitePi_map_eval,
    ← Measure.map_map measurable_coe_nnreal_real measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul, map_coe_nnrealExpMeasure]

private lemma hasLaw_snd_expRenewalRewardMeasure {r : ℝ≥0} {s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ((ω k).2 : ℝ)) (expMeasure s)
      (expRenewalRewardMeasure r s) := by
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (by exact_mod_cast hr)
  have : IsProbabilityMeasure (nnrealExpMeasure s) := isProbabilityMeasure_nnrealExpMeasure hs
  have hm : Measurable (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ((ω k).2 : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_snd.comp (measurable_pi_apply k))
  refine ⟨hm.aemeasurable, ?_⟩
  have hcomp : (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ((ω k).2 : ℝ)) =
      (((↑) : ℝ≥0 → ℝ) ∘ Prod.snd) ∘ (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ω k) := rfl
  rw [hcomp, ← Measure.map_map (measurable_coe_nnreal_real.comp measurable_snd)
      (measurable_pi_apply k),
    expRenewalRewardMeasure_def, Measure.infinitePi_map_eval,
    ← Measure.map_map measurable_coe_nnreal_real measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, map_coe_nnrealExpMeasure]

private lemma identDistrib_snd_expRenewalRewardMeasure {r : ℝ≥0} {s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ((ω n).2 : ℝ))
      (fun ω ↦ ((ω 0).2 : ℝ)) (expRenewalRewardMeasure r s) (expRenewalRewardMeasure r s) := by
  have hlawR := hasLaw_snd_expRenewalRewardMeasure hr hs
  exact ⟨(hlawR n).aemeasurable, (hlawR 0).aemeasurable,
    (hlawR n).map_eq.trans (hlawR 0).map_eq.symm⟩

private lemma measurable_fst_pi_apply (n : ℕ) :
    Measurable (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ (ω n).1) :=
  measurable_fst.comp (measurable_pi_apply n)

private lemma measurable_coe_snd_pi_apply (n : ℕ) :
    Measurable (fun ω : ℕ → ℝ≥0 × ℝ≥0 ↦ ((ω n).2 : ℝ)) :=
  measurable_coe_nnreal_real.comp (measurable_snd.comp (measurable_pi_apply n))

/-- **Exact Finite-Horizon Expectation for Compound Exponential Renewal-Reward Cycles.**
Under `expRenewalRewardMeasure r s` (`0 < r`, `0 < s`), the inclusive cumulative reward at every
horizon `t : ℝ≥0` has exact expectation `(1 + r * t) / s`. -/
theorem integral_inclusiveRenewalReward_expRenewalRewardMeasure {r : ℝ≥0} {s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (t : ℝ≥0) :
    ∫ ω, inclusiveRenewalReward (fun k (ω : ℕ → ℝ≥0 × ℝ≥0) ↦ (ω k).1)
        (fun k ω ↦ ((ω k).2 : ℝ)) t ω ∂expRenewalRewardMeasure r s =
      (1 + (r : ℝ) * (t : ℝ)) / s := by
  have := isProbabilityMeasure_expRenewalRewardMeasure hr hs
  have hindep := iIndepFun_pair_expRenewalRewardMeasure hr hs
  have hlawT := hasLaw_fst_expRenewalRewardMeasure hr hs
  have hlawR0 := hasLaw_snd_expRenewalRewardMeasure hr hs 0
  rw [integral_inclusiveRenewalReward measurable_fst_pi_apply measurable_coe_snd_pi_apply hindep
      (fun n ↦ (hlawT n).identDistrib_nnreal (hlawT 0))
      (identDistrib_snd_expRenewalRewardMeasure hr hs)
      (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlawT 0))
      (integrable_of_hasLaw_expMeasure hs hlawR0)
      (fun k ω ↦ ((ω k).2).coe_nonneg) t,
    hlawR0.integral_eq, integral_id_expMeasure hs,
    integral_renewalCountNat_of_expMeasure (iIndepFun_fst_of_pair hindep) hlawT t,
    inv_mul_eq_div]

/-- **Almost-Sure Asymptotic Rate for Compound Exponential Renewal-Reward Cycles.** -/
theorem ae_tendsto_completedRenewalReward_div_expRenewalRewardMeasure {r : ℝ≥0} {s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    ∀ᵐ ω ∂expRenewalRewardMeasure r s,
      Tendsto (fun t : ℝ≥0 ↦ completedRenewalReward (fun k (ω : ℕ → ℝ≥0 × ℝ≥0) ↦ (ω k).1)
        (fun k ω ↦ ((ω k).2 : ℝ)) t ω / (t : ℝ)) atTop (𝓝 ((r : ℝ) / s)) := by
  have := isProbabilityMeasure_expRenewalRewardMeasure hr hs
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hindep := iIndepFun_pair_expRenewalRewardMeasure hr hs
  have hindepT := iIndepFun_fst_of_pair hindep
  have hindepR : iIndepFun (fun k (ω : ℕ → ℝ≥0 × ℝ≥0) ↦ ((ω k).2 : ℝ))
      (expRenewalRewardMeasure r s) :=
    hindep.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
  have hlawT := hasLaw_fst_expRenewalRewardMeasure hr hs
  have hlawR0 := hasLaw_snd_expRenewalRewardMeasure hr hs 0
  have hlim := ae_tendsto_completedRenewalReward_div
    (fun _ _ hij ↦ hindepT.indepFun hij)
    (fun n ↦ (hlawT n).identDistrib_nnreal (hlawT 0))
    (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlawT 0))
    (integrable_of_hasLaw_expMeasure hr' (hlawT 0))
    (fun _ _ hij ↦ hindepR.indepFun hij)
    (identDistrib_snd_expRenewalRewardMeasure hr hs)
    (integrable_of_hasLaw_expMeasure hs hlawR0)
  rwa [hlawR0.integral_eq, integral_id_expMeasure hs, (hlawT 0).integral_eq,
    integral_id_expMeasure hr', div_inv_eq_mul, inv_mul_eq_div] at hlim

/-- **Almost-Sure Asymptotic Rate for Compound Exponential Inclusive Renewal-Reward Cycles.** -/
theorem ae_tendsto_inclusiveRenewalReward_div_expRenewalRewardMeasure {r : ℝ≥0} {s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    ∀ᵐ ω ∂expRenewalRewardMeasure r s,
      Tendsto (fun t : ℝ≥0 ↦ inclusiveRenewalReward (fun k (ω : ℕ → ℝ≥0 × ℝ≥0) ↦ (ω k).1)
        (fun k ω ↦ ((ω k).2 : ℝ)) t ω / (t : ℝ)) atTop (𝓝 ((r : ℝ) / s)) := by
  have := isProbabilityMeasure_expRenewalRewardMeasure hr hs
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hindep := iIndepFun_pair_expRenewalRewardMeasure hr hs
  have hindepT := iIndepFun_fst_of_pair hindep
  have hindepR : iIndepFun (fun k (ω : ℕ → ℝ≥0 × ℝ≥0) ↦ ((ω k).2 : ℝ))
      (expRenewalRewardMeasure r s) :=
    hindep.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
  have hlawT := hasLaw_fst_expRenewalRewardMeasure hr hs
  have hlawR0 := hasLaw_snd_expRenewalRewardMeasure hr hs 0
  have hlim := ae_tendsto_inclusiveRenewalReward_div
    (fun _ _ hij ↦ hindepT.indepFun hij)
    (fun n ↦ (hlawT n).identDistrib_nnreal (hlawT 0))
    (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlawT 0))
    (integrable_of_hasLaw_expMeasure hr' (hlawT 0))
    (fun _ _ hij ↦ hindepR.indepFun hij)
    (identDistrib_snd_expRenewalRewardMeasure hr hs)
    (integrable_of_hasLaw_expMeasure hs hlawR0)
  rwa [hlawR0.integral_eq, integral_id_expMeasure hs, (hlawT 0).integral_eq,
    integral_id_expMeasure hr', div_inv_eq_mul, inv_mul_eq_div] at hlim

/-- **Expected Asymptotic Rate for Compound Exponential Renewal-Reward Cycles.** -/
theorem tendsto_integral_completedRenewalReward_div_expRenewalRewardMeasure {r : ℝ≥0} {s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun t : ℝ≥0 ↦
      (∫ ω, completedRenewalReward (fun k (ω : ℕ → ℝ≥0 × ℝ≥0) ↦ (ω k).1)
        (fun k ω ↦ ((ω k).2 : ℝ)) t ω ∂expRenewalRewardMeasure r s) / (t : ℝ))
      atTop (𝓝 ((r : ℝ) / s)) := by
  have := isProbabilityMeasure_expRenewalRewardMeasure hr hs
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlawT := hasLaw_fst_expRenewalRewardMeasure hr hs
  have hlawR0 := hasLaw_snd_expRenewalRewardMeasure hr hs 0
  have hlim := tendsto_integral_completedRenewalReward_div
    measurable_fst_pi_apply measurable_coe_snd_pi_apply
    (iIndepFun_pair_expRenewalRewardMeasure hr hs)
    (fun n ↦ (hlawT n).identDistrib_nnreal (hlawT 0))
    (identDistrib_snd_expRenewalRewardMeasure hr hs)
    (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlawT 0))
    (integrable_of_hasLaw_expMeasure hr' (hlawT 0))
    (integrable_of_hasLaw_expMeasure hs hlawR0)
    fun k ω ↦ ((ω k).2).coe_nonneg
  rwa [hlawR0.integral_eq, integral_id_expMeasure hs, (hlawT 0).integral_eq,
    integral_id_expMeasure hr', div_inv_eq_mul, inv_mul_eq_div] at hlim

/-- **Expected Asymptotic Rate for Compound Exponential Inclusive Renewal-Reward Cycles.** -/
theorem tendsto_integral_inclusiveRenewalReward_div_expRenewalRewardMeasure {r : ℝ≥0} {s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun t : ℝ≥0 ↦
      (∫ ω, inclusiveRenewalReward (fun k (ω : ℕ → ℝ≥0 × ℝ≥0) ↦ (ω k).1)
        (fun k ω ↦ ((ω k).2 : ℝ)) t ω ∂expRenewalRewardMeasure r s) / (t : ℝ))
      atTop (𝓝 ((r : ℝ) / s)) := by
  have := isProbabilityMeasure_expRenewalRewardMeasure hr hs
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlawT := hasLaw_fst_expRenewalRewardMeasure hr hs
  have hlawR0 := hasLaw_snd_expRenewalRewardMeasure hr hs 0
  have hlim := tendsto_integral_inclusiveRenewalReward_div
    measurable_fst_pi_apply measurable_coe_snd_pi_apply
    (iIndepFun_pair_expRenewalRewardMeasure hr hs)
    (fun n ↦ (hlawT n).identDistrib_nnreal (hlawT 0))
    (identDistrib_snd_expRenewalRewardMeasure hr hs)
    (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlawT 0))
    (integrable_of_hasLaw_expMeasure hr' (hlawT 0))
    (integrable_of_hasLaw_expMeasure hs hlawR0)
    fun k ω ↦ ((ω k).2).coe_nonneg
  rwa [hlawR0.integral_eq, integral_id_expMeasure hs, (hlawT 0).integral_eq,
    integral_id_expMeasure hr', div_inv_eq_mul, inv_mul_eq_div] at hlim

private lemma hasLaw_eval_nnrealExpMeasure {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ≥0 ↦ (ω k : ℝ)) (expMeasure (r : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ)) := by
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (by exact_mod_cast hr)
  refine ⟨(measurable_coe_nnreal_real.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
  have hcomp : (fun ω : ℕ → ℝ≥0 ↦ (ω k : ℝ)) =
      ((↑) : ℝ≥0 → ℝ) ∘ (fun ω : ℕ → ℝ≥0 ↦ ω k) := rfl
  rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply k),
    Measure.infinitePi_map_eval, map_coe_nnrealExpMeasure]

private lemma integral_sq_eval_nnrealExpMeasure {r : ℝ≥0} (hr : 0 < r) :
    ∫ ω : ℕ → ℝ≥0, (ω 0 : ℝ) ^ 2 ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ)) =
      2 / (r : ℝ) ^ 2 := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have h : (∫ ω : ℕ → ℝ≥0, (ω 0 : ℝ) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ))) =
      ∫ x : ℝ, x ^ 2 ∂expMeasure (r : ℝ) :=
    (hasLaw_eval_nnrealExpMeasure hr 0).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable
  exact h.trans (integral_sq_expMeasure hr')

private lemma measurable_sq_pi_apply (n : ℕ) :
    Measurable (fun ω : ℕ → ℝ≥0 ↦ (ω n : ℝ) ^ 2) :=
  (measurable_coe_nnreal_real.comp (measurable_pi_apply n)).pow_const 2

private lemma iIndepFun_pair_sq_nnrealExpMeasure {r : ℝ≥0} (hr : 0 < r) :
    iIndepFun (fun k (ω : ℕ → ℝ≥0) ↦ (ω k, (ω k : ℝ) ^ 2))
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ)) := by
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (by exact_mod_cast hr)
  exact (iIndepFun_eval_infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ)).comp
    (fun _ u ↦ (u, (u : ℝ) ^ 2))
    fun _ ↦ measurable_id.prodMk (measurable_coe_nnreal_real.pow_const 2)

/-- **Within-Cycle Dependent Exponential Witness (Wald Completed-Cycle Identity).**
Under `(nnrealExpMeasure r)^{⊗ℕ}` (`0 < r`) with `T k ω = ω k` and quadratic cycle reward
`R k ω = (ω k : ℝ) ^ 2` (so `T k` and `R k` are functionally dependent within each cycle),
`∫ ω, inclusiveRenewalReward T R t ω = (2 / r ^ 2) * (1 + r * t)` for every `t : ℝ≥0`. -/
theorem integral_inclusiveRenewalReward_sq_nnrealExpMeasure {r : ℝ≥0} (hr : 0 < r) (t : ℝ≥0) :
    ∫ ω, inclusiveRenewalReward (fun k (ω : ℕ → ℝ≥0) ↦ ω k)
        (fun k ω ↦ (ω k : ℝ) ^ 2) t ω ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ)) =
      (2 / (r : ℝ) ^ 2) * (1 + (r : ℝ) * (t : ℝ)) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure hr'
  have hindep := iIndepFun_pair_sq_nnrealExpMeasure hr
  have hlawT := hasLaw_eval_nnrealExpMeasure hr
  have hidT (n : ℕ) := (nnrealExpMeasure (r : ℝ)).identDistrib_eval_infinitePi n 0
  rw [integral_inclusiveRenewalReward measurable_pi_apply measurable_sq_pi_apply hindep hidT
      (fun n ↦ (hidT n).comp (measurable_coe_nnreal_real.pow_const 2))
      (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlawT 0))
      ((hlawT 0).integrable_comp (integrable_pow_expMeasure hr' 2))
      (fun _ _ ↦ sq_nonneg _) t,
    integral_sq_eval_nnrealExpMeasure hr,
    integral_renewalCountNat_of_expMeasure (iIndepFun_fst_of_pair hindep) hlawT t]

/-- **Within-Cycle Dependent Exponential Witness (Almost-Sure Asymptotic Rate `2 / r`).** -/
theorem ae_tendsto_completedRenewalReward_div_sq_nnrealExpMeasure {r : ℝ≥0} (hr : 0 < r) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ)),
      Tendsto (fun t : ℝ≥0 ↦ completedRenewalReward (fun k (ω : ℕ → ℝ≥0) ↦ ω k)
        (fun k ω ↦ (ω k : ℝ) ^ 2) t ω / (t : ℝ)) atTop (𝓝 (2 / (r : ℝ))) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure hr'
  have hindep := iIndepFun_pair_sq_nnrealExpMeasure hr
  have hindepT := iIndepFun_fst_of_pair hindep
  have hindepR := iIndepFun_snd_of_pair hindep
  have hlawT := hasLaw_eval_nnrealExpMeasure hr
  have hidT (n : ℕ) := (nnrealExpMeasure (r : ℝ)).identDistrib_eval_infinitePi n 0
  have hlim := ae_tendsto_completedRenewalReward_div
    (fun _ _ hij ↦ hindepT.indepFun hij) hidT
    (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlawT 0))
    (integrable_of_hasLaw_expMeasure hr' (hlawT 0))
    (fun _ _ hij ↦ hindepR.indepFun hij)
    (fun n ↦ (hidT n).comp (measurable_coe_nnreal_real.pow_const 2))
    ((hlawT 0).integrable_comp (integrable_pow_expMeasure hr' 2))
  have hval : (2 / (r : ℝ) ^ 2) / (r : ℝ)⁻¹ = 2 / (r : ℝ) := by field_simp [hr'.ne']
  rwa [integral_sq_eval_nnrealExpMeasure hr, (hlawT 0).integral_eq,
    integral_id_expMeasure hr', hval] at hlim

/-- **Within-Cycle Dependent Exponential Witness (`inclusiveRenewalReward` Almost-Sure Rate
`2 / r`).** -/
theorem ae_tendsto_inclusiveRenewalReward_div_sq_nnrealExpMeasure {r : ℝ≥0} (hr : 0 < r) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ)),
      Tendsto (fun t : ℝ≥0 ↦ inclusiveRenewalReward (fun k (ω : ℕ → ℝ≥0) ↦ ω k)
        (fun k ω ↦ (ω k : ℝ) ^ 2) t ω / (t : ℝ)) atTop (𝓝 (2 / (r : ℝ))) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure hr'
  have hindep := iIndepFun_pair_sq_nnrealExpMeasure hr
  have hindepT := iIndepFun_fst_of_pair hindep
  have hindepR := iIndepFun_snd_of_pair hindep
  have hlawT := hasLaw_eval_nnrealExpMeasure hr
  have hidT (n : ℕ) := (nnrealExpMeasure (r : ℝ)).identDistrib_eval_infinitePi n 0
  have hlim := ae_tendsto_inclusiveRenewalReward_div
    (fun _ _ hij ↦ hindepT.indepFun hij) hidT
    (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlawT 0))
    (integrable_of_hasLaw_expMeasure hr' (hlawT 0))
    (fun _ _ hij ↦ hindepR.indepFun hij)
    (fun n ↦ (hidT n).comp (measurable_coe_nnreal_real.pow_const 2))
    ((hlawT 0).integrable_comp (integrable_pow_expMeasure hr' 2))
  have hval : (2 / (r : ℝ) ^ 2) / (r : ℝ)⁻¹ = 2 / (r : ℝ) := by field_simp [hr'.ne']
  rwa [integral_sq_eval_nnrealExpMeasure hr, (hlawT 0).integral_eq,
    integral_id_expMeasure hr', hval] at hlim

/-- **Within-Cycle Dependent Exponential Witness (Expected Asymptotic Rate `2 / r`).** -/
theorem tendsto_integral_completedRenewalReward_div_sq_nnrealExpMeasure {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun t : ℝ≥0 ↦
      (∫ ω, completedRenewalReward (fun k (ω : ℕ → ℝ≥0) ↦ ω k)
        (fun k ω ↦ (ω k : ℝ) ^ 2) t ω
        ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ))) / (t : ℝ))
      atTop (𝓝 (2 / (r : ℝ))) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure hr'
  have hlawT := hasLaw_eval_nnrealExpMeasure hr
  have hidT (n : ℕ) := (nnrealExpMeasure (r : ℝ)).identDistrib_eval_infinitePi n 0
  have hlim := tendsto_integral_completedRenewalReward_div
    measurable_pi_apply measurable_sq_pi_apply (iIndepFun_pair_sq_nnrealExpMeasure hr) hidT
    (fun n ↦ (hidT n).comp (measurable_coe_nnreal_real.pow_const 2))
    (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlawT 0))
    (integrable_of_hasLaw_expMeasure hr' (hlawT 0))
    ((hlawT 0).integrable_comp (integrable_pow_expMeasure hr' 2))
    fun _ _ ↦ sq_nonneg _
  have hval : (2 / (r : ℝ) ^ 2) / (r : ℝ)⁻¹ = 2 / (r : ℝ) := by field_simp [hr'.ne']
  rwa [integral_sq_eval_nnrealExpMeasure hr, (hlawT 0).integral_eq,
    integral_id_expMeasure hr', hval] at hlim

/-- **Within-Cycle Dependent Exponential Witness (`inclusiveRenewalReward` Expected Rate
`2 / r`).** -/
theorem tendsto_integral_inclusiveRenewalReward_div_sq_nnrealExpMeasure {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun t : ℝ≥0 ↦
      (∫ ω, inclusiveRenewalReward (fun k (ω : ℕ → ℝ≥0) ↦ ω k)
        (fun k ω ↦ (ω k : ℝ) ^ 2) t ω
        ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ))) / (t : ℝ))
      atTop (𝓝 (2 / (r : ℝ))) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure hr'
  have hlawT := hasLaw_eval_nnrealExpMeasure hr
  have hidT (n : ℕ) := (nnrealExpMeasure (r : ℝ)).identDistrib_eval_infinitePi n 0
  have hlim := tendsto_integral_inclusiveRenewalReward_div
    measurable_pi_apply measurable_sq_pi_apply (iIndepFun_pair_sq_nnrealExpMeasure hr) hidT
    (fun n ↦ (hidT n).comp (measurable_coe_nnreal_real.pow_const 2))
    (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlawT 0))
    (integrable_of_hasLaw_expMeasure hr' (hlawT 0))
    ((hlawT 0).integrable_comp (integrable_pow_expMeasure hr' 2))
    fun _ _ ↦ sq_nonneg _
  have hval : (2 / (r : ℝ) ^ 2) / (r : ℝ)⁻¹ = 2 / (r : ℝ) := by field_simp [hr'.ne']
  rwa [integral_sq_eval_nnrealExpMeasure hr, (hlawT 0).integral_eq,
    integral_id_expMeasure hr', hval] at hlim

/-- **Deterministic Lattice Step Witness (`completedRenewalReward` Closed Form).**
For constant waiting time `a > 0` and constant cycle reward `c`,
`completedRenewalReward (fun _ _ ↦ a) (fun _ _ ↦ c) t ω = (⌊t / a⌋₊ : ℝ) * c`. -/
theorem completedRenewalReward_const_step {Ω : Type*} {a : ℝ≥0} (ha : 0 < a) (c : ℝ)
    (t : ℝ≥0) (ω : Ω) :
    completedRenewalReward (fun _ _ ↦ a) (fun _ _ ↦ c) t ω = (⌊t / a⌋₊ : ℝ) * c := by
  simp [ha]

/-- **Deterministic Lattice Step Witness (`inclusiveRenewalReward` Closed Form).**
For constant waiting time `a > 0` and constant cycle reward `c`,
`inclusiveRenewalReward (fun _ _ ↦ a) (fun _ _ ↦ c) t ω = ((⌊t / a⌋₊ : ℝ) + 1) * c`. -/
theorem inclusiveRenewalReward_const_step {Ω : Type*} {a : ℝ≥0} (ha : 0 < a) (c : ℝ)
    (t : ℝ≥0) (ω : Ω) :
    inclusiveRenewalReward (fun _ _ ↦ a) (fun _ _ ↦ c) t ω = ((⌊t / a⌋₊ : ℝ) + 1) * c := by
  simp [ha]

/-- **Deterministic Lattice Step Strict Finite-Horizon Gap at `t = 0`.**
For constant waiting time `0 < a` and positive cycle reward `0 < c`,
`completedRenewalReward (fun _ _ ↦ a) (fun _ _ ↦ c) 0 ω = 0 < c =
inclusiveRenewalReward (fun _ _ ↦ a) (fun _ _ ↦ c) 0 ω`. -/
theorem completedRenewalReward_zero_lt_inclusiveRenewalReward_zero_const_step {Ω : Type*}
    {a : ℝ≥0} {c : ℝ} (ha : 0 < a) (hc : 0 < c) (ω : Ω) :
    completedRenewalReward (fun _ _ ↦ a) (fun _ _ ↦ c) 0 ω = 0 ∧
      0 < c ∧
      c = inclusiveRenewalReward (fun _ _ ↦ a) (fun _ _ ↦ c) 0 ω :=
  ⟨completedRenewalReward_zero_of_pos (T := fun _ _ ↦ a) (ω := ω) ha (fun _ _ ↦ c), hc,
    (inclusiveRenewalReward_zero_of_pos (T := fun _ _ ↦ a) (ω := ω) ha (fun _ _ ↦ c)).symm⟩

private lemma const_step_arrival_rate_aux {Ω : Type*} {a : ℝ≥0} (ha : 0 < a) (c : ℝ) (ω : Ω) :
    Tendsto (fun n ↦ arrival (fun (_ : ℕ) (_ : Ω) ↦ a) n ω) atTop atTop ∧
      Tendsto (fun t : ℝ≥0 ↦
        (renewalCountNat (fun (_ : ℕ) (_ : Ω) ↦ a) t ω : ℝ) / (t : ℝ)) atTop (𝓝 (a : ℝ)⁻¹) ∧
      Tendsto (fun n : ℕ ↦ (∑ _k ∈ Finset.range n, c) / (n : ℝ)) atTop (𝓝 c) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have harr (n : ℕ) : arrival (fun (_ : ℕ) (_ : Ω) ↦ a) n ω = (n : ℝ≥0) * a := by
    simp [arrival_def]
  have hω : Tendsto (fun n ↦ arrival (fun (_ : ℕ) (_ : Ω) ↦ a) n ω) atTop atTop := by
    simpa only [harr] using Tendsto.atTop_mul_const ha (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  refine ⟨hω, ?_, ?_⟩
  · refine tendsto_renewalCountNat_div_of_tendsto ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [harr, NNReal.coe_mul, NNReal.coe_natCast]
    field_simp [hn0, ha'.ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [Nat.cast_ne_zero.2 hn.ne']

/-- **Deterministic Lattice Step Asymptotic Rate (`completedRenewalReward`).** -/
theorem tendsto_completedRenewalReward_const_step_div {Ω : Type*} {a : ℝ≥0} (ha : 0 < a)
    (c : ℝ) (ω : Ω) :
    Tendsto (fun t : ℝ≥0 ↦ completedRenewalReward (fun _ _ ↦ a) (fun _ _ ↦ c) t ω / (t : ℝ))
      atTop (𝓝 (c / (a : ℝ))) := by
  obtain ⟨hω, hrate, hrew⟩ := const_step_arrival_rate_aux ha c ω
  simpa only [div_eq_mul_inv] using
    tendsto_completedRenewalReward_div_of_tendsto hω hrate hrew

/-- **Deterministic Lattice Step Asymptotic Rate (`inclusiveRenewalReward`).** -/
theorem tendsto_inclusiveRenewalReward_const_step_div {Ω : Type*} {a : ℝ≥0} (ha : 0 < a)
    (c : ℝ) (ω : Ω) :
    Tendsto (fun t : ℝ≥0 ↦ inclusiveRenewalReward (fun _ _ ↦ a) (fun _ _ ↦ c) t ω / (t : ℝ))
      atTop (𝓝 (c / (a : ℝ))) := by
  obtain ⟨hω, hrate, hrew⟩ := const_step_arrival_rate_aux ha c ω
  simpa only [div_eq_mul_inv] using
    tendsto_inclusiveRenewalReward_div_of_tendsto hω hrate hrew

/-- **Infinite-Mean Renewal-Reward Rate Vanishing (`completedRenewalReward`, Almost Sure).**
When `∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P = ⊤` with `P {ω | T 0 ω = 0} < 1` and integrable `R 0`, almost
surely `completedRenewalReward T R t ω / t → 0` as `t → ∞`. -/
theorem ae_tendsto_completedRenewalReward_div_of_lintegral_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ}
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hmean : ∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P = ⊤)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hintR : Integrable (R 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ completedRenewalReward T R t ω / (t : ℝ)) atTop (𝓝 0) := by
  simpa only [hmean, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero] using
    ae_tendsto_completedRenewalReward_div_ennreal hindepT hidT hzero hindepR hidR hintR

/-- **Infinite-Mean Renewal-Reward Rate Vanishing (`inclusiveRenewalReward`, Almost Sure).** -/
theorem ae_tendsto_inclusiveRenewalReward_div_of_lintegral_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ}
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hmean : ∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P = ⊤)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hintR : Integrable (R 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ inclusiveRenewalReward T R t ω / (t : ℝ)) atTop (𝓝 0) := by
  simpa only [hmean, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero] using
    ae_tendsto_inclusiveRenewalReward_div_ennreal hindepT hidT hzero hindepR hidR hintR

/-- **Infinite-Mean Expected Renewal-Reward Rate Vanishing (`completedRenewalReward`).** -/
theorem tendsto_integral_completedRenewalReward_div_of_lintegral_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hR : ∀ n, Measurable (R n))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hmean : ∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P = ⊤)
    (hintR : Integrable (R 0) P) (hnonnegR : ∀ k ω, 0 ≤ R k ω) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, completedRenewalReward T R t ω ∂P) / (t : ℝ)) atTop (𝓝 0) := by
  simpa only [hmean, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero] using
    tendsto_integral_completedRenewalReward_div_ennreal hT hR hindep hidT hidR hzero hintR hnonnegR

/-- **Infinite-Mean Expected Renewal-Reward Rate Vanishing (`inclusiveRenewalReward`).** -/
theorem tendsto_integral_inclusiveRenewalReward_div_of_lintegral_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hR : ∀ n, Measurable (R n))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hidR : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hmean : ∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P = ⊤)
    (hintR : Integrable (R 0) P) (hnonnegR : ∀ k ω, 0 ≤ R k ω) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, inclusiveRenewalReward T R t ω ∂P) / (t : ℝ)) atTop (𝓝 0) := by
  simpa only [hmean, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero] using
    tendsto_integral_inclusiveRenewalReward_div_ennreal hT hR hindep hidT hidR hzero hintR hnonnegR

/-- The scale-`1`, index-`1` Pareto probability measure on `ℝ≥0`, realized as the pushforward of
`expMeasure 1` under `x ↦ Real.toNNReal (Real.exp x)`. -/
def scaleOneParetoNNRealMeasure : Measure ℝ≥0 :=
  (expMeasure 1).map fun x : ℝ ↦ Real.toNNReal (Real.exp x)

/-- Definitional equation for `scaleOneParetoNNRealMeasure`. -/
theorem scaleOneParetoNNRealMeasure_def :
    scaleOneParetoNNRealMeasure = (expMeasure 1).map fun x : ℝ ↦ Real.toNNReal (Real.exp x) :=
  (rfl)

/-- `scaleOneParetoNNRealMeasure` is a probability measure on `ℝ≥0`. -/
theorem isProbabilityMeasure_scaleOneParetoNNRealMeasure :
    IsProbabilityMeasure scaleOneParetoNNRealMeasure := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [scaleOneParetoNNRealMeasure_def]
  infer_instance

/-- `scaleOneParetoNNRealMeasure` assigns zero mass to `{0}` (it is supported on `[1, ∞)`). -/
@[simp]
theorem scaleOneParetoNNRealMeasure_singleton_zero : scaleOneParetoNNRealMeasure {0} = 0 := by
  have hm : Measurable fun x : ℝ ↦ Real.toNNReal (Real.exp x) :=
    measurable_real_toNNReal.comp Real.measurable_exp
  rw [scaleOneParetoNNRealMeasure_def, Measure.map_apply hm (measurableSet_singleton 0)]
  have hempty : (fun x : ℝ ↦ Real.toNNReal (Real.exp x)) ⁻¹' {0} = ∅ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Real.toNNReal_eq_zero, mem_empty_iff_false,
      iff_false, not_le]
    exact Real.exp_pos x
  rw [hempty, measure_empty]

/-- `scaleOneParetoNNRealMeasure` has infinite extended first moment `∫⁻ u, (u : ℝ≥0∞) = ⊤`. -/
@[simp]
theorem lintegral_coe_scaleOneParetoNNRealMeasure_eq_top :
    ∫⁻ u, (u : ℝ≥0∞) ∂scaleOneParetoNNRealMeasure = ⊤ := by
  have hm : Measurable fun x : ℝ ↦ Real.toNNReal (Real.exp x) :=
    measurable_real_toNNReal.comp Real.measurable_exp
  rw [scaleOneParetoNNRealMeasure_def, lintegral_map measurable_coe_nnreal_ennreal hm]
  have hcongr : (∫⁻ x, (Real.toNNReal (Real.exp x) : ℝ≥0∞) ∂expMeasure 1) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (1 * x)) ∂expMeasure 1 :=
    lintegral_congr fun x ↦ by
      rw [one_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_nonneg x)]
  rw [hcongr]
  by_contra hne
  have hint : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (expMeasure 1) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Eventually.of_forall fun x ↦ Real.exp_nonneg _)).1 hne
  exact lt_irrefl (1 : ℝ) ((integrable_exp_mul_expMeasure_iff one_pos).1 hint)

/-- **Concrete Infinite-Mean Sharpness Witness.**
On `ℕ → ℝ≥0` equipped with `P = Measure.infinitePi (fun _ ↦ scaleOneParetoNNRealMeasure)`, the
coordinate waiting times `T k ω = ω k` and unit rewards `R k ω = 1` satisfy
`IsProbabilityMeasure P`, `P {ω | T 0 ω = 0} = 0 < 1`, `∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P = ⊤`, and
`∫ ω, R 0 ω ∂P = 1 > 0`, yet both `completedRenewalReward T R t ω / t → 0` and
`inclusiveRenewalReward T R t ω / t → 0` hold almost surely and in expectation. -/
theorem infiniteMeanRenewalReward_sharpness :
    let P : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ scaleOneParetoNNRealMeasure
    let T : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun k ω ↦ ω k
    let R : ℕ → (ℕ → ℝ≥0) → ℝ := fun _ _ ↦ 1
    IsProbabilityMeasure P ∧
      P {ω | T 0 ω = 0} = 0 ∧
      ∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P = ⊤ ∧
      ∫ ω, R 0 ω ∂P = 1 ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ completedRenewalReward T R t ω / (t : ℝ)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ inclusiveRenewalReward T R t ω / (t : ℝ)) atTop (𝓝 0)) ∧
      Tendsto (fun t : ℝ≥0 ↦ (∫ ω, completedRenewalReward T R t ω ∂P) / (t : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ≥0 ↦ (∫ ω, inclusiveRenewalReward T R t ω ∂P) / (t : ℝ)) atTop (𝓝 0) := by
  intro P T R
  have := isProbabilityMeasure_scaleOneParetoNNRealMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  have hT : ∀ n, Measurable (T n) := measurable_pi_apply
  have hR : ∀ n, Measurable (R n) := fun _ ↦ measurable_const
  have hindepT : iIndepFun T P := iIndepFun_eval_infinitePi _
  have hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P :=
    hindepT.comp (fun _ u ↦ (u, (1 : ℝ))) fun _ ↦ measurable_id.prodMk measurable_const
  have hindepR : iIndepFun R P :=
    hindep.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
  have hidT (n : ℕ) := scaleOneParetoNNRealMeasure.identDistrib_eval_infinitePi n 0
  have hidR (n : ℕ) : IdentDistrib (R n) (R 0) P P :=
    IdentDistrib.refl measurable_const.aemeasurable
  have hmap0 : P.map (T 0) = scaleOneParetoNNRealMeasure := Measure.infinitePi_map_eval _ 0
  have hpre : {ω : ℕ → ℝ≥0 | T 0 ω = 0} = T 0 ⁻¹' {0} := rfl
  have hzero_eq : P {ω | T 0 ω = 0} = 0 := by
    rw [hpre, ← Measure.map_apply (hT 0) (measurableSet_singleton 0),
      hmap0, scaleOneParetoNNRealMeasure_singleton_zero]
  have hzero : P {ω | T 0 ω = 0} < 1 := hzero_eq.trans_lt zero_lt_one
  have hmean : ∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P = ⊤ := by
    rw [← lintegral_map measurable_coe_nnreal_ennreal (hT 0), hmap0,
      lintegral_coe_scaleOneParetoNNRealMeasure_eq_top]
  have hintR : Integrable (R 0) P := integrable_const 1
  have hmeanR : ∫ ω, R 0 ω ∂P = 1 := by simp [R]
  exact ⟨hP, hzero_eq, hmean, hmeanR,
    ae_tendsto_completedRenewalReward_div_of_lintegral_eq_top
      (fun _ _ hij ↦ hindepT.indepFun hij) hidT hzero hmean
      (fun _ _ hij ↦ hindepR.indepFun hij) hidR hintR,
    ae_tendsto_inclusiveRenewalReward_div_of_lintegral_eq_top
      (fun _ _ hij ↦ hindepT.indepFun hij) hidT hzero hmean
      (fun _ _ hij ↦ hindepR.indepFun hij) hidR hintR,
    tendsto_integral_completedRenewalReward_div_of_lintegral_eq_top hT hR hindep hidT hidR
      hzero hmean hintR (fun _ _ ↦ zero_le_one),
    tendsto_integral_inclusiveRenewalReward_div_of_lintegral_eq_top hT hR hindep hidT hidR
      hzero hmean hintR (fun _ _ ↦ zero_le_one)⟩

end Benchmarks

end TauCeti.Probability
