module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Order.IntermediateValue

/-!
# Randomized Hazard Stopping Times, Regularized Payoffs, and Empirical Hoeffding Bounds

This module develops deterministic and probabilistic calculus for capped randomized hazard
stopping times, their regularized payoff functionals, stability under uniform approximation and
right-continuous limits, and finite-sample Hoeffding concentration bounds for empirical averages
of bounded independent random variables, all formalized under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.cappedHazardStoppingTime`: capped deterministic hitting time of a
  path `A : ℝ → ℝ` at threshold `z` on `[0, T]`.
* `PaperLib.ProbabilityTheory.regularizedHazardPayoff`: regularized deterministic payoff
  functional `(∫ t in 0..T, y t * g t * ϱ (A t)) + y T * (1 - ∫ z in 0..(A T), ϱ z)`.

## Main results

* `PaperLib.ProbabilityTheory.integral_Ioi_cappedHazardStoppingTime_mul_density`: pushforward
  integration identity over `(0, ∞)` recovering `regularizedHazardPayoff`.
* `PaperLib.ProbabilityTheory.integral_prod_cappedHazardStoppingTime_min` and
  `PaperLib.ProbabilityTheory.integral_prod_cappedHazardStoppingTime`: product-space Fubini
  representations for stopped payoffs.
* `PaperLib.ProbabilityTheory.integral_indepFun_cappedHazardStoppingTime_min` and
  `PaperLib.ProbabilityTheory.integral_indepFun_cappedHazardStoppingTime`: Fubini representations
  under `IndepFun`.
* `PaperLib.ProbabilityTheory.limsup_abs_sub_stopped_sq_le`: `limsup` stability bound under
  uniform convergence of squared hazard integrands on `K ×ˢ Icc 0 T`.
* `PaperLib.ProbabilityTheory.tendsto_integral_min_of_rightContinuous`: dominated convergence for
  right-continuous payoffs as stopping times converge almost surely from above.
* `PaperLib.ProbabilityTheory.hoeffding_avg_ge_le`,
  `PaperLib.ProbabilityTheory.hoeffding_avg_le_le`,
  `PaperLib.ProbabilityTheory.hoeffding_unit_avg_ge_le`, and
  `PaperLib.ProbabilityTheory.hoeffding_unit_avg_le_le`: finite-sample Hoeffding tail bounds for
  empirical averages of bounded independent random variables.
* `PaperLib.ProbabilityTheory.not_cappedHazardStoppingTime_le_iff_at_horizon`,
  `PaperLib.ProbabilityTheory.not_tendsto_integral_min_of_not_rightContinuous`, and
  `PaperLib.ProbabilityTheory.exists_hoeffding_mean_hypothesis_counterexample`: sharpness
  counterexamples for the horizon bound, right-continuity, and mean hypotheses.

## References

* C. Bayer, P. P. Hager, S. Riedel, and J. Schoenmakers, *Optimal stopping with signatures*,
  Appendix B.
* P. Dupuis and H. Wang, *Optimal stopping with random intervention times*, Advances in Applied
  Probability 34 (2002), 141–157, doi:10.1017/s0001867800011435.
* Y. S. Chow and H. Robbins, *On optimal stopping rules*, Zeitschrift für
  Wahrscheinlichkeitstheorie und Verwandte Gebiete 2 (1963), 33–49, doi:10.1007/bf00535296.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963), 13–30, doi:10.1080/01621459.1963.10500830.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Capped Hazard Stopping Time and Deterministic Properties -/

/-- Capped deterministic hitting time of `A : ℝ → ℝ` at threshold `z` on `[0, T]`. -/
@[expose]
def cappedHazardStoppingTime (T : ℝ) (A : ℝ → ℝ) (z : ℝ) : ℝ := by
  classical exact if ∃ t ∈ Icc 0 T, z ≤ A t then sInf {t ∈ Icc 0 T | z ≤ A t} else T

/-- Definitional unfolding of `cappedHazardStoppingTime`. -/
theorem cappedHazardStoppingTime_def (T : ℝ) (A : ℝ → ℝ) (z : ℝ) :
    cappedHazardStoppingTime T A z =
      by classical exact if ∃ t ∈ Icc 0 T, z ≤ A t then sInf {t ∈ Icc 0 T | z ≤ A t} else T :=
  rfl

private lemma capped_pos {T z : ℝ} {A : ℝ → ℝ} (h : ∃ t ∈ Icc 0 T, z ≤ A t) :
    cappedHazardStoppingTime T A z = sInf {t ∈ Icc 0 T | z ≤ A t} := by
  classical rw [cappedHazardStoppingTime_def]; split_ifs; rfl

private lemma capped_neg {T z : ℝ} {A : ℝ → ℝ} (h : ¬∃ t ∈ Icc 0 T, z ≤ A t) :
    cappedHazardStoppingTime T A z = T := by
  classical rw [cappedHazardStoppingTime_def]; split_ifs; rfl

/-- At horizon `0`, `cappedHazardStoppingTime 0 A z` equals `0`. -/
@[simp, grind =]
theorem cappedHazardStoppingTime_zero (A : ℝ → ℝ) (z : ℝ) : cappedHazardStoppingTime 0 A z = 0 := by
  by_cases h : ∃ t ∈ Icc (0 : ℝ) 0, z ≤ A t
  · rcases h with ⟨t, ht, hzt⟩; obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [capped_pos ⟨0, ⟨le_rfl, le_rfl⟩, hzt⟩, show {s ∈ Icc (0 : ℝ) 0 | z ≤ A s} = {0} from
      Set.ext fun s ↦ ⟨fun hs ↦ le_antisymm hs.1.2 hs.1.1,
        fun hs ↦ hs.symm ▸ ⟨⟨le_rfl, le_rfl⟩, hzt⟩⟩, csInf_singleton]
  · exact capped_neg h

/-- `cappedHazardStoppingTime T A z` never exceeds `T`. -/
theorem cappedHazardStoppingTime_le (T : ℝ) (A : ℝ → ℝ) (z : ℝ) :
    cappedHazardStoppingTime T A z ≤ T := by
  by_cases h : ∃ t ∈ Icc 0 T, z ≤ A t
  · rcases h with ⟨t, ht, hzt⟩
    have hb0 : BddBelow {s ∈ Icc 0 T | z ≤ A s} := ⟨0, fun _ hs ↦ hs.1.1⟩
    exact (capped_pos ⟨t, ht, hzt⟩).trans_le ((csInf_le hb0 ⟨ht, hzt⟩).trans ht.2)
  · exact (capped_neg h).le

/-- For `0 ≤ T`, `cappedHazardStoppingTime T A z` is nonnegative. -/
theorem cappedHazardStoppingTime_nonneg {T : ℝ} (hT : 0 ≤ T) (A : ℝ → ℝ) (z : ℝ) :
    0 ≤ cappedHazardStoppingTime T A z := by
  by_cases h : ∃ t ∈ Icc 0 T, z ≤ A t
  · rw [capped_pos h]; exact le_csInf h fun _ hs ↦ hs.1.1
  · exact hT.trans_eq (capped_neg h).symm

/-- For `0 ≤ T`, `cappedHazardStoppingTime T A z` lies in `Set.Icc 0 T`. -/
theorem cappedHazardStoppingTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) (A : ℝ → ℝ) (z : ℝ) :
    cappedHazardStoppingTime T A z ∈ Icc 0 T :=
  ⟨cappedHazardStoppingTime_nonneg hT A z, cappedHazardStoppingTime_le T A z⟩

private lemma capped_le_of_le {T t z : ℝ} {A : ℝ → ℝ} (ht : t ∈ Icc 0 T) (hz : z ≤ A t) :
    cappedHazardStoppingTime T A z ≤ t :=
  (capped_pos ⟨t, ht, hz⟩).trans_le (csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩ ⟨ht, hz⟩)

private lemma le_apply_capped {T z : ℝ} {A : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 T))
    (hex : ∃ t ∈ Icc 0 T, z ≤ A t) : z ≤ A (cappedHazardStoppingTime T A z) := by
  rw [capped_pos hex]; exact ((hA.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    hex ⟨0, fun _ hs ↦ hs.1.1⟩).2

/-- For `A` monotone on `[0, T]` and `A T < z`, `cappedHazardStoppingTime T A z = T`. -/
theorem cappedHazardStoppingTime_eq_of_lt {T z : ℝ} {A : ℝ → ℝ} (hmono : MonotoneOn A (Icc 0 T))
    (hz : A T < z) : cappedHazardStoppingTime T A z = T :=
  capped_neg fun ⟨_, ht, hzt⟩ ↦ ((hmono ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2).trans_lt hz).not_ge hzt

/-- Truncating `cappedHazardStoppingTime T A z` at `s ≤ T` gives `cappedHazardStoppingTime s A z`.
-/
theorem min_cappedHazardStoppingTime_eq {T s : ℝ} (hsT : s ≤ T) (A : ℝ → ℝ) (z : ℝ) :
    min (cappedHazardStoppingTime T A z) s = cappedHazardStoppingTime s A z := by
  by_cases hs : ∃ t ∈ Icc 0 s, z ≤ A t
  · rcases hs with ⟨u, hu, hzu⟩
    have hT_ex : ∃ t ∈ Icc 0 T, z ≤ A t := ⟨u, ⟨hu.1, hu.2.trans hsT⟩, hzu⟩
    have hb0 : BddBelow {t ∈ Icc 0 s | z ≤ A t} := ⟨0, fun _ hv ↦ hv.1.1⟩
    rw [capped_pos hT_ex, capped_pos ⟨u, hu, hzu⟩, show sInf {t ∈ Icc 0 T | z ≤ A t} =
      sInf {t ∈ Icc 0 s | z ≤ A t} from le_antisymm (csInf_le_csInf ⟨0, fun _ ht ↦ ht.1.1⟩
        ⟨u, hu, hzu⟩ fun _ ht ↦ ⟨⟨ht.1.1, ht.1.2.trans hsT⟩, ht.2⟩) (le_csInf hT_ex fun t ht ↦
          (le_or_gt t s).elim (fun hts ↦ csInf_le hb0 ⟨⟨ht.1.1, hts⟩, ht.2⟩)
            fun hst ↦ (csInf_le hb0 ⟨hu, hzu⟩).trans (hu.2.trans hst.le)),
      min_eq_left ((csInf_le hb0 ⟨hu, hzu⟩).trans hu.2)]
  · rw [capped_neg hs, min_eq_right]
    by_cases hT_ex : ∃ t ∈ Icc 0 T, z ≤ A t
    · rw [capped_pos hT_ex]; exact le_csInf hT_ex fun t ht ↦ by
        by_contra hts; exact hs ⟨t, ⟨ht.1.1, le_of_not_ge hts⟩, ht.2⟩
    · exact hsT.trans_eq (capped_neg hT_ex).symm

/-- Exact hitting identity `A (cappedHazardStoppingTime T A z) = z` when `A 0 ≤ z ≤ A T`. -/
theorem apply_cappedHazardStoppingTime_eq {T z : ℝ} {A : ℝ → ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hz0 : A 0 ≤ z) (hzT : z ≤ A T) :
    A (cappedHazardStoppingTime T A z) = z := by
  have ht₀ := cappedHazardStoppingTime_mem_Icc hT A z
  obtain ⟨s, hs, hAs⟩ := intermediate_value_Icc ht₀.1 (hA.mono (Icc_subset_Icc_right ht₀.2))
    ⟨hz0, le_apply_capped hA ⟨T, ⟨hT, le_rfl⟩, hzT⟩⟩
  exact le_antisymm (capped_le_of_le ⟨hs.1, hs.2.trans ht₀.2⟩ hAs.symm.le) hs.2 ▸ hAs

/-- Sublevel equivalence on `[0, T)`: `cappedHazardStoppingTime T A z ≤ t ↔ z ≤ A t`. -/
theorem cappedHazardStoppingTime_le_iff {T t z : ℝ} {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Icc 0 T))
    (hA_mono : MonotoneOn A (Icc 0 T)) (ht : t ∈ Ico 0 T) :
    cappedHazardStoppingTime T A z ≤ t ↔ z ≤ A t := by
  refine ⟨fun hle ↦ ?_, capped_le_of_le ⟨ht.1, ht.2.le⟩⟩
  have hex : ∃ s ∈ Icc 0 T, z ≤ A s := by by_contra hno; exact ht.2.not_ge (capped_neg hno ▸ hle)
  exact (le_apply_capped hA_cont hex).trans
    (hA_mono (cappedHazardStoppingTime_mem_Icc (ht.1.trans ht.2.le) A z) ⟨ht.1, ht.2.le⟩ hle)

/-- `z ↦ cappedHazardStoppingTime T A z` is monotone nondecreasing. -/
theorem monotone_cappedHazardStoppingTime (T : ℝ) (A : ℝ → ℝ) :
    Monotone (cappedHazardStoppingTime T A) := fun z₁ z₂ hz ↦ by
  by_cases h₂ : ∃ t ∈ Icc 0 T, z₂ ≤ A t
  · rcases h₂ with ⟨u, hu, hzu⟩; rw [capped_pos ⟨u, hu, hz.trans hzu⟩, capped_pos ⟨u, hu, hzu⟩]
    exact csInf_le_csInf ⟨0, fun _ hs ↦ hs.1.1⟩ ⟨u, hu, hzu⟩ fun _ hs ↦ ⟨hs.1, hz.trans hs.2⟩
  · exact (cappedHazardStoppingTime_le T A z₁).trans_eq (capped_neg h₂).symm

/-- `z ↦ cappedHazardStoppingTime T A z` is Borel measurable. -/
@[fun_prop]
theorem measurable_cappedHazardStoppingTime (T : ℝ) (A : ℝ → ℝ) :
    Measurable (cappedHazardStoppingTime T A) := (monotone_cappedHazardStoppingTime T A).measurable

/-- Joint Borel measurability of `(ω, z) ↦ cappedHazardStoppingTime T (A ω) z`. -/
theorem measurable_uncurry_cappedHazardStoppingTime {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    (hT : 0 ≤ T) {A : Ω → ℝ → ℝ} (hA_cont : ∀ ω, ContinuousOn (A ω) (Icc 0 T))
    (hA_mono : ∀ ω, MonotoneOn (A ω) (Icc 0 T))
    (hA_meas : ∀ t ∈ Icc 0 T, Measurable fun ω ↦ A ω t) :
    Measurable fun p : Ω × ℝ ↦ cappedHazardStoppingTime T (A p.1) p.2 := by
  refine measurable_of_Iic fun c ↦ ?_
  change MeasurableSet {p : Ω × ℝ | cappedHazardStoppingTime T (A p.1) p.2 ≤ c}
  by_cases hc0 : c < 0
  · convert MeasurableSet.empty using 1; ext p
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hc0.trans_le (cappedHazardStoppingTime_nonneg hT (A p.1) p.2)
  · push Not at hc0; by_cases hcT : T ≤ c
    · convert MeasurableSet.univ using 1; ext p; simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (cappedHazardStoppingTime_le T (A p.1) p.2).trans hcT
    · push Not at hcT
      rw [show {p : Ω × ℝ | cappedHazardStoppingTime T (A p.1) p.2 ≤ c} = {p | p.2 ≤ A p.1 c} from
        Set.ext fun p ↦ cappedHazardStoppingTime_le_iff (hA_cont p.1) (hA_mono p.1) ⟨hc0, hcT⟩]
      exact measurableSet_le measurable_snd ((hA_meas c ⟨hc0, hcT.le⟩).comp measurable_fst)

/-! ### 2. Deterministic Pushforward Identity and Regularized Payoff Functional -/

/-- Regularized deterministic payoff functional
`(∫ t in 0..T, y t * g t * ϱ (A t)) + y T * (1 - ∫ z in 0..(A T), ϱ z)`. -/
@[expose]
def regularizedHazardPayoff (T : ℝ) (ϱ y g A : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, y t * g t * ϱ (A t)) + y T * (1 - ∫ z in (0 : ℝ)..(A T), ϱ z)

/-- Definitional unfolding of `regularizedHazardPayoff`. -/
theorem regularizedHazardPayoff_def (T : ℝ) (ϱ y g A : ℝ → ℝ) :
    regularizedHazardPayoff T ϱ y g A =
      (∫ t in (0 : ℝ)..T, y t * g t * ϱ (A t)) + y T * (1 - ∫ z in (0 : ℝ)..(A T), ϱ z) := rfl

/-- At horizon `0`, `regularizedHazardPayoff 0 ϱ y g A` equals `y 0` whenever `A 0 = 0`. -/
@[simp, grind =]
theorem regularizedHazardPayoff_zero (ϱ y g : ℝ → ℝ) {A : ℝ → ℝ} (hA0 : A 0 = 0) :
    regularizedHazardPayoff 0 ϱ y g A = y 0 := by simp [regularizedHazardPayoff_def, hA0]

private lemma intervalIntegrable_sub {a b T : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 T) volume)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : IntervalIntegrable g volume a b :=
  intervalIntegrable_iff.mpr (uIoc_of_le hab ▸ hg.mono_set
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)))

section Pushforward
variable {T : ℝ} (hT : 0 ≤ T) {y g A ϱ : ℝ → ℝ}
  (hy_meas : Measurable y) (hy_bdd : ∃ C, ∀ t ∈ Icc 0 T, |y t| ≤ C)
  (hg_int : IntegrableOn g (Icc 0 T) volume) (hg_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ g t)
  (hA : ∀ t ∈ Icc 0 T, A t = ∫ s in (0 : ℝ)..t, g s) (hϱ_one : ∫ z in Ioi (0 : ℝ), ϱ z = 1)

private lemma hazard_cont_mono (hT : 0 ≤ T) (hg_int : IntegrableOn g (Icc 0 T) volume)
    (hg_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ g t) (hA : ∀ t ∈ Icc 0 T, A t = ∫ s in (0 : ℝ)..t, g s) :
    ContinuousOn A (Icc 0 T) ∧ MonotoneOn A (Icc 0 T) := by
  refine ⟨?_, fun s hs t ht hst ↦ ?_⟩
  · have hp := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T)
      (by rwa [uIcc_of_le hT])
    rw [uIcc_of_le hT] at hp; exact hp.congr hA
  · rw [hA s hs, hA t ht, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub hg_int le_rfl hs.1 hs.2)
      (intervalIntegrable_sub hg_int hs.1 hst ht.2)]
    linarith [show 0 ≤ ∫ u in s..t, g u from intervalIntegral.integral_nonneg hst fun u hu ↦
      hg_nonneg u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩]

private lemma withDensity_Icc_sub {a b : ℝ} (hg_int : IntegrableOn g (Icc 0 T) volume)
    (hg_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ g t) (hA : ∀ t ∈ Icc 0 T, A t = ∫ s in (0 : ℝ)..t, g s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ((volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (g t)) (Icc a b) =
      ENNReal.ofReal (A b - A a) := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left hsub, ← ofReal_integral_eq_lintegral_ofReal (hg_int.mono_set hsub)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hg_nonneg t (hsub ht)),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    hA b ⟨ha.trans hab, hb⟩, hA a ⟨ha, hab.trans hb⟩,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub hg_int le_rfl ha (hab.trans hb))
      (intervalIntegrable_sub hg_int ha hab hb), add_sub_cancel_left]

private lemma map_clamp_withDensity_eq (hT : 0 ≤ T) (hg_int : IntegrableOn g (Icc 0 T) volume)
    (hg_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ g t) (hA : ∀ t ∈ Icc 0 T, A t = ∫ s in (0 : ℝ)..t, g s) :
    Measure.map (fun t ↦ A (max 0 (min t T)))
        ((volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (g t)) =
      volume.restrict (Ioc 0 (A T)) := by
  -- Step 1: Set up the clamped hazard map and verify finite measure on `(-∞, u]`.
  set μ_g := (volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (g t)
  set A_c := fun t ↦ A (max 0 (min t T))
  obtain ⟨hA_cont, hA_mono⟩ := hazard_cont_mono hT hg_int hg_nonneg hA
  have hA0 : A 0 = 0 := by simp [hA 0 ⟨le_rfl, hT⟩]
  have hAc_cont : Continuous A_c := hA_cont.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    fun _ ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hAc_eq : ∀ t ∈ Icc 0 T, A_c t = A t := fun t ht ↦ by
    dsimp [A_c]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have : IsFiniteMeasure (Measure.map A_c μ_g) := ⟨by
    rw [Measure.map_apply hAc_cont.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (le_abs_self (g x))).trans_eq
      (Real.eNorm_eq_ofReal_abs _).symm).trans_lt hg_int.2⟩
  refine Measure.ext_of_Iic _ _ fun u ↦ ?_
  rw [Measure.map_apply hAc_cont.measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  have heq_set : {t ∈ Icc 0 T | A t ≤ u} = (A_c ⁻¹' Iic u) ∩ Icc 0 T := Set.ext fun t ↦
    ⟨fun ⟨ht1, ht2⟩ ↦ ⟨by rwa [mem_preimage, mem_Iic, hAc_eq t ht1], ht1⟩,
      fun ⟨ht2, ht1⟩ ↦ ⟨ht1, by rwa [← hAc_eq t ht1]⟩⟩
  have hms : MeasurableSet {t ∈ Icc 0 T | A t ≤ u} :=
    heq_set ▸ (hAc_cont.measurable measurableSet_Iic).inter measurableSet_Icc
  rw [show μ_g (A_c ⁻¹' Iic u) = μ_g {t ∈ Icc 0 T | A t ≤ u} by
    rw [withDensity_apply _ (hAc_cont.measurable measurableSet_Iic), withDensity_apply _ hms,
      Measure.restrict_restrict (hAc_cont.measurable measurableSet_Iic),
      Measure.restrict_restrict hms, heq_set, inter_assoc, inter_self]]
  -- Step 2: Handle `u < 0` (both sides empty) and `0 ≤ u` via the maximal preimage endpoint.
  by_cases hu0 : u < 0
  · rw [show {t ∈ Icc 0 T | A t ≤ u} = ∅ from Set.ext fun t ↦
      ⟨fun ⟨ht, htu⟩ ↦ (hu0.trans_le (hA0 ▸ hA_mono ⟨le_rfl, hT⟩ ht ht.1)).not_ge htu, False.elim⟩,
      show Iic u ∩ Ioc 0 (A T) = ∅ from Set.ext fun _ ↦
        ⟨fun ⟨h1, h2, _⟩ ↦ (h2.trans_le h1).not_gt hu0, False.elim⟩, measure_empty, measure_empty]
  · push Not at hu0; set v := min u (A T)
    have hv0 : 0 ≤ v := le_min hu0 (hA0 ▸ hA_mono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT)
    set S_v := {t ∈ Icc 0 T | A t ≤ v}; have hSv_bdd : BddAbove S_v := ⟨T, fun _ ht ↦ ht.1.2⟩
    have hb_mem : sSup S_v ∈ S_v := (hA_cont.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic).csSup_mem ⟨0, ⟨le_rfl, hT⟩, hA0.trans_le hv0⟩ hSv_bdd
    obtain ⟨s, hs, hAs⟩ := intermediate_value_Icc hb_mem.1.2
      (hA_cont.mono (Icc_subset_Icc_left hb_mem.1.1)) ⟨hb_mem.2, min_le_right _ _⟩
    have hAb : A (sSup S_v) = v :=
      le_antisymm hs.1 (le_csSup hSv_bdd ⟨⟨hb_mem.1.1.trans hs.1, hs.2⟩, hAs.le⟩) ▸ hAs
    rw [show {t ∈ Icc 0 T | A t ≤ u} = Icc 0 (sSup S_v) from Set.ext fun t ↦
        ⟨fun ⟨ht, htu⟩ ↦ ⟨ht.1, le_csSup hSv_bdd ⟨ht, le_min htu (hA_mono ht ⟨hT, le_rfl⟩ ht.2)⟩⟩,
          fun ht ↦ ⟨⟨ht.1, ht.2.trans hb_mem.1.2⟩,
            ((hA_mono ⟨ht.1, ht.2.trans hb_mem.1.2⟩ hb_mem.1 ht.2).trans hAb.le).trans
              (min_le_left _ _)⟩⟩,
      withDensity_Icc_sub hg_int hg_nonneg hA le_rfl hb_mem.1.1 hb_mem.1.2, hAb, hA0, sub_zero,
      show Iic u ∩ Ioc 0 (A T) = Ioc 0 v from Set.ext fun _ ↦
        ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, le_min h1 h3⟩,
          fun ⟨h2, h1⟩ ↦ ⟨h1.trans (min_le_left _ _), h2, h1.trans (min_le_right _ _)⟩⟩,
      Real.volume_Ioc, sub_zero]

private lemma ae_capped_comp_eq (hT : 0 ≤ T) (hg_int : IntegrableOn g (Icc 0 T) volume)
    (hg_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ g t) (hA : ∀ t ∈ Icc 0 T, A t = ∫ s in (0 : ℝ)..t, g s) :
    ∀ᵐ t ∂((volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (g t)),
      t ∈ Icc 0 T ∧ cappedHazardStoppingTime T A (A t) = t := by
  set μ_g := (volume.restrict (Icc 0 T)).withDensity fun t ↦ ENNReal.ofReal (g t)
  obtain ⟨hA_cont, hA_mono⟩ := hazard_cont_mono hT hg_int hg_nonneg hA
  have h_compl : μ_g (Icc 0 T)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict
      measurableSet_Icc.compl, compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  set E : ℚ → Set ℝ := fun q ↦ {t ∈ Icc 0 T | (q : ℝ) ∈ Icc 0 T ∧ (q : ℝ) < t ∧ A t = A q}
  have hE_null : ∀ q : ℚ, μ_g (E q) = 0 := fun q ↦ by
    by_cases hne : (E q).Nonempty
    · rcases hne with ⟨_, ht₀⟩; have hq : (q : ℝ) ∈ Icc 0 T := ht₀.2.1
      set F_q := {t ∈ Icc (q : ℝ) T | A t ≤ A q}
      have hFq_bdd : BddAbove F_q := ⟨T, fun _ ht ↦ ht.1.2⟩
      have hb_mem : sSup F_q ∈ F_q :=
        ((hA_cont.mono (Icc_subset_Icc_left hq.1)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic).csSup_mem ⟨q, ⟨le_rfl, hq.2⟩, le_rfl⟩ hFq_bdd
      have hAb : A (sSup F_q) = A q :=
        le_antisymm hb_mem.2 (hA_mono hq ⟨hq.1.trans hb_mem.1.1, hb_mem.1.2⟩ hb_mem.1.1)
      refine nonpos_iff_eq_zero.mp ((measure_mono (s := E q) (t := Icc (q : ℝ) (sSup F_q))
        fun _ ht ↦ ⟨ht.2.2.1.le, le_csSup hFq_bdd ⟨⟨ht.2.2.1.le, ht.1.2⟩, ht.2.2.2.le⟩⟩).trans ?_)
      rw [withDensity_Icc_sub hg_int hg_nonneg hA hq.1 hb_mem.1.1 hb_mem.1.2, hAb, sub_self,
        ENNReal.ofReal_zero]
    · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
  refine ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_)
    (measure_union_null h_compl (measure_iUnion_null hE_null)))
  by_cases ht_mem : t ∈ Icc 0 T
  · right; have hs_lt := lt_of_le_of_ne (capped_le_of_le ht_mem le_rfl) fun heq ↦ ht ⟨ht_mem, heq⟩
    have hs_mem := cappedHazardStoppingTime_mem_Icc hT A (A t)
    rcases exists_rat_btwn hs_lt with ⟨q, hsq, hqt⟩
    have hq_mem : (q : ℝ) ∈ Icc 0 T := ⟨hs_mem.1.trans hsq.le, hqt.le.trans ht_mem.2⟩
    exact mem_iUnion.mpr ⟨q, ht_mem, hq_mem, hqt, le_antisymm
      ((le_apply_capped hA_cont ⟨t, ht_mem, le_rfl⟩).trans (hA_mono hs_mem hq_mem hsq.le))
      (hA_mono hq_mem ht_mem hqt.le)⟩
  · exact Or.inl ht_mem

private lemma integrableOn_of_integral_Ioi_eq_one (h : ∫ z in Ioi (0 : ℝ), ϱ z = 1) :
    IntegrableOn ϱ (Ioi 0) volume := by by_contra hni; linarith [integral_undef hni]

include hT hy_meas hy_bdd hg_int hg_nonneg hA hϱ_one in
/-- Deterministic pushforward / change-of-variables identity on `(0, ∞)` when `∫_{Ioi 0} ϱ = 1`. -/
theorem integral_Ioi_cappedHazardStoppingTime_mul_density :
    ∫ z in Ioi (0 : ℝ), y (cappedHazardStoppingTime T A z) * ϱ z =
      regularizedHazardPayoff T ϱ y g A := by
  -- Step 1: Verify integrability of the integrand on `(0, ∞)` and split at `A T`.
  rcases hy_bdd with ⟨C, hC⟩; have hϱ_int := integrableOn_of_integral_Ioi_eq_one hϱ_one
  obtain ⟨hA_cont, hA_mono⟩ := hazard_cont_mono hT hg_int hg_nonneg hA
  have hAT_nn : 0 ≤ A T :=
    (by simp [hA 0 ⟨le_rfl, hT⟩] : A 0 = 0) ▸ hA_mono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  set f : ℝ → ℝ := fun z ↦ y (cappedHazardStoppingTime T A z) * ϱ z
  have hf_int : IntegrableOn f (Ioi 0) volume := (hϱ_int.norm.const_mul C).mono'
    ((hy_meas.comp (measurable_cappedHazardStoppingTime T A)).aestronglyMeasurable.mul
      hϱ_int.aestronglyMeasurable) (ae_of_all _ fun z ↦ by
      simp only [f, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC _ (cappedHazardStoppingTime_mem_Icc hT A z))
        (abs_nonneg _))
  have hsplit : Ioc (0 : ℝ) (A T) ∪ Ioi (A T) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hAT_nn
  rw [← hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi hAT_nn)),
    regularizedHazardPayoff_def]
  -- Step 2: Push forward `(0, A T]` along `A` and evaluate the constant tail `(A T, ∞)`.
  congr 1
  · set A_c := fun t ↦ A (max 0 (min t T))
    have hAc_cont : Continuous A_c := hA_cont.comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      fun _ ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
    have hmap := map_clamp_withDensity_eq hT hg_int hg_nonneg hA
    have hae_eq : (fun t ↦ f (A_c t)) =ᵐ[(volume.restrict (Icc 0 T)).withDensity
        fun t ↦ ENNReal.ofReal (g t)] fun t ↦ y t * ϱ (A t) :=
      (ae_capped_comp_eq hT hg_int hg_nonneg hA).mono fun t ⟨ht, hhit⟩ ↦ by
        simp only [f, A_c, min_eq_left ht.2, max_eq_right ht.1, hhit]
    rw [← hmap, integral_map hAc_cont.measurable.aemeasurable
      (hmap ▸ (hf_int.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable),
      integral_congr_ae hae_eq, integral_withDensity_eq_integral_toReal_smul₀
        hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      show ∫ t in Icc 0 T, (ENNReal.ofReal (g t)).toReal • (y t * ϱ (A t)) =
        ∫ t in Icc 0 T, y t * g t * ϱ (A t) from setIntegral_congr_fun measurableSet_Icc fun t ht ↦
          by rw [smul_eq_mul, ENNReal.toReal_ofReal (hg_nonneg t ht)]; ring,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  · rw [show ∫ z in Ioi (A T), f z = ∫ z in Ioi (A T), y T * ϱ z from
      setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
        simp only [f, cappedHazardStoppingTime_eq_of_lt hA_mono hz], integral_const_mul]
    congr 1
    have hϱ_split : (∫ z in Ioc 0 (A T), ϱ z) + (∫ z in Ioi (A T), ϱ z) = 1 := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hϱ_int.mono_set Ioc_subset_Ioi_self) (hϱ_int.mono_set (Ioi_subset_Ioi hAT_nn)), hsplit,
        hϱ_one]
    rw [intervalIntegral.integral_of_le hAT_nn]; linarith
end Pushforward

/-! ### 3. Probabilistic Fubini Identities on Product Spaces and Under `IndepFun` -/

private lemma isProb_withDensity_Ioi {ϱ : ℝ → ℝ} (hϱ_nn : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ ϱ z)
    (hϱ_one : ∫ z in Ioi (0 : ℝ), ϱ z = 1) :
    IsProbabilityMeasure ((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun z ↦ ENNReal.ofReal (ϱ z)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_of_integral_Ioi_eq_one hϱ_one)
      (ae_restrict_of_forall_mem measurableSet_Ioi hϱ_nn), hϱ_one, ENNReal.ofReal_one]⟩

private lemma integral_withDensity_Ioi_eq_regularized {T s C : ℝ} (hs : s ∈ Icc 0 T)
    {y g A ϱ : ℝ → ℝ} (hy_meas : Measurable y) (hy_bdd : ∀ t ∈ Icc 0 T, |y t| ≤ C)
    (hg_int : IntegrableOn g (Icc 0 T) volume) (hg_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hA : ∀ t ∈ Icc 0 T, A t = ∫ u in (0 : ℝ)..t, g u)
    (hϱ_nonneg : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ ϱ z) (hϱ_one : ∫ z in Ioi (0 : ℝ), ϱ z = 1) :
    ∫ z, y (min (cappedHazardStoppingTime T A z) s)
      ∂((volume.restrict (Ioi (0 : ℝ))).withDensity fun z ↦ ENNReal.ofReal (ϱ z)) =
      regularizedHazardPayoff s ϱ y g A := by
  have hϱ_int := integrableOn_of_integral_Ioi_eq_one hϱ_one
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hϱ_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show ∫ z in Ioi (0 : ℝ), (ENNReal.ofReal (ϱ z)).toReal •
        y (min (cappedHazardStoppingTime T A z) s) =
      ∫ z in Ioi (0 : ℝ), y (cappedHazardStoppingTime s A z) * ϱ z from
      setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
        simp only [smul_eq_mul, ENNReal.toReal_ofReal (hϱ_nonneg z hz),
          min_cappedHazardStoppingTime_eq hs.2, mul_comm],
    integral_Ioi_cappedHazardStoppingTime_mul_density hs.1 hy_meas
      ⟨C, fun t ht ↦ hy_bdd t ⟨ht.1, ht.2.trans hs.2⟩⟩ (hg_int.mono_set (Icc_subset_Icc_right hs.2))
      (fun t ht ↦ hg_nonneg t ⟨ht.1, ht.2.trans hs.2⟩) (fun t ht ↦ hA t ⟨ht.1, ht.2.trans hs.2⟩)
      hϱ_one]

private lemma measurable_stopped_min {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    {Y g : ℝ → Ω → ℝ} {A : Ω → ℝ → ℝ} {S : Ω → ℝ} (hY : Measurable (Function.uncurry Y))
    (hg_int : ∀ ω, IntegrableOn (fun t ↦ g t ω) (Icc 0 T) volume)
    (hg_nn : ∀ ω, ∀ t ∈ Icc 0 T, 0 ≤ g t ω)
    (hA : ∀ ω, ∀ t ∈ Icc 0 T, A ω t = ∫ s in (0 : ℝ)..t, g s ω)
    (hA_meas : ∀ t ∈ Icc 0 T, Measurable fun ω ↦ A ω t) (hS : Measurable S) :
    Measurable fun p : Ω × ℝ ↦ Y (min (cappedHazardStoppingTime T (A p.1) p.2) (S p.1)) p.1 :=
  hY.comp (((measurable_uncurry_cappedHazardStoppingTime hT
    (fun ω ↦ (hazard_cont_mono hT (hg_int ω) (hg_nn ω) (hA ω)).1)
    (fun ω ↦ (hazard_cont_mono hT (hg_int ω) (hg_nn ω) (hA ω)).2) hA_meas).min
      (hS.comp measurable_fst)).prodMk measurable_fst)

section FubiniProd
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SigmaFinite P] {T : ℝ} (hT : 0 ≤ T)
  {Y g : ℝ → Ω → ℝ} {A : Ω → ℝ → ℝ} {S M : Ω → ℝ} {ϱ : ℝ → ℝ}
  (hY_meas : Measurable (Function.uncurry Y)) (hM_int : Integrable M P)
  (hY_bound : ∀ ω, ∀ t ∈ Icc 0 T, |Y t ω| ≤ M ω)
  (hg_int : ∀ ω, IntegrableOn (fun t ↦ g t ω) (Icc 0 T) volume)
  (hg_nonneg : ∀ ω, ∀ t ∈ Icc 0 T, 0 ≤ g t ω)
  (hA : ∀ ω, ∀ t ∈ Icc 0 T, A ω t = ∫ s in (0 : ℝ)..t, g s ω)
  (hA_meas : ∀ t ∈ Icc 0 T, Measurable fun ω ↦ A ω t)

include hT hY_meas hM_int hY_bound hg_int hg_nonneg hA hA_meas in
/-- Product-space Fubini representation stopped at a measurable `[0, T]`-valued random time `S`. -/
theorem integral_prod_cappedHazardStoppingTime_min (hS_meas : Measurable S)
    (hS_mem : ∀ ω, S ω ∈ Icc 0 T) (hϱ_nonneg : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ ϱ z)
    (hϱ_one : ∫ z in Ioi (0 : ℝ), ϱ z = 1) :
    ∫ p, Y (min (cappedHazardStoppingTime T (A p.1) p.2) (S p.1)) p.1
      ∂(P.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity fun z ↦ ENNReal.ofReal (ϱ z))) =
      ∫ ω, regularizedHazardPayoff (S ω) ϱ (fun t ↦ Y t ω) (fun t ↦ g t ω) (A ω) ∂P := by
  set μZ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun z ↦ ENNReal.ofReal (ϱ z)
  have : IsProbabilityMeasure μZ := isProb_withDensity_Ioi hϱ_nonneg hϱ_one
  have hΦ := measurable_stopped_min hT hY_meas hg_int hg_nonneg hA hA_meas hS_meas
  rw [integral_prod _ ((hM_int.comp_fst μZ).mono' hΦ.aestronglyMeasurable (ae_of_all _ fun p ↦
    Real.norm_eq_abs _ ▸ hY_bound p.1 _ ⟨le_min (cappedHazardStoppingTime_nonneg hT (A p.1) p.2)
      (hS_mem p.1).1, (min_le_right _ _).trans (hS_mem p.1).2⟩))]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ integral_withDensity_Ioi_eq_regularized (hS_mem ω)
    (show Measurable fun t ↦ Y t ω from hY_meas.comp (measurable_id.prodMk measurable_const))
    (hY_bound ω) (hg_int ω) (hg_nonneg ω) (hA ω) hϱ_nonneg hϱ_one)

include hT hY_meas hM_int hY_bound hg_int hg_nonneg hA hA_meas in
/-- Product-space Fubini representation at fixed horizon `T`. -/
theorem integral_prod_cappedHazardStoppingTime (hϱ_nonneg : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ ϱ z)
    (hϱ_one : ∫ z in Ioi (0 : ℝ), ϱ z = 1) :
    ∫ p, Y (cappedHazardStoppingTime T (A p.1) p.2) p.1
      ∂(P.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity fun z ↦ ENNReal.ofReal (ϱ z))) =
      ∫ ω, regularizedHazardPayoff T ϱ (fun t ↦ Y t ω) (fun t ↦ g t ω) (A ω) ∂P := by
  simpa only [min_eq_left (cappedHazardStoppingTime_le T _ _)] using
    integral_prod_cappedHazardStoppingTime_min hT hY_meas hM_int hY_bound hg_int hg_nonneg hA
      hA_meas measurable_const (fun _ ↦ ⟨hT, le_rfl⟩) hϱ_nonneg hϱ_one
end FubiniProd

section FubiniIndep
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) {X : Ω → E} {Z : Ω → ℝ} {Y g : ℝ → E → ℝ}
  {A : E → ℝ → ℝ} {S M : E → ℝ} {ϱ : ℝ → ℝ} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
  (h_indep : IndepFun X Z P)
  (hZ_law : P.map Z = (volume.restrict (Ioi (0 : ℝ))).withDensity fun z ↦ ENNReal.ofReal (ϱ z))
  (hY_meas : Measurable (Function.uncurry Y)) (hM_meas : Measurable M)
  (hM_int : Integrable (fun ω ↦ M (X ω)) P) (hY_bound : ∀ e, ∀ t ∈ Icc 0 T, |Y t e| ≤ M e)
  (hg_int : ∀ e, IntegrableOn (fun t ↦ g t e) (Icc 0 T) volume)
  (hg_nonneg : ∀ e, ∀ t ∈ Icc 0 T, 0 ≤ g t e)
  (hA : ∀ e, ∀ t ∈ Icc 0 T, A e t = ∫ s in (0 : ℝ)..t, g s e)
  (hA_meas : ∀ t ∈ Icc 0 T, Measurable fun e ↦ A e t)

include hT hX_meas hZ_meas h_indep hZ_law hY_meas hM_meas hM_int hY_bound hg_int hg_nonneg hA
  hA_meas in
/-- `IndepFun` Fubini representation stopped at `S (X ω)` when `Z` has density `ϱ` on `(0, ∞)`. -/
theorem integral_indepFun_cappedHazardStoppingTime_min (hS_meas : Measurable S)
    (hS_mem : ∀ e, S e ∈ Icc 0 T) (hϱ_nonneg : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ ϱ z)
    (hϱ_one : ∫ z in Ioi (0 : ℝ), ϱ z = 1) :
    ∫ ω, Y (min (cappedHazardStoppingTime T (A (X ω)) (Z ω)) (S (X ω))) (X ω) ∂P =
      ∫ ω, regularizedHazardPayoff (S (X ω)) ϱ (fun t ↦ Y t (X ω))
        (fun t ↦ g t (X ω)) (A (X ω)) ∂P := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun z ↦ ENNReal.ofReal (ϱ z)) := isProb_withDensity_Ioi hϱ_nonneg hϱ_one
  have hΦ := measurable_stopped_min hT hY_meas hg_int hg_nonneg hA hA_meas hS_meas
  rw [← integral_map (hX_meas.prodMk hZ_meas).aemeasurable hΦ.aestronglyMeasurable,
    h_indep.map_prod_eq_prod_map_map hX_meas.aemeasurable hZ_meas.aemeasurable, hZ_law,
    integral_prod_cappedHazardStoppingTime_min hT hY_meas
      ((integrable_map_measure hM_meas.aestronglyMeasurable hX_meas.aemeasurable).mpr hM_int)
      hY_bound hg_int hg_nonneg hA hA_meas hS_meas hS_mem hϱ_nonneg hϱ_one]
  have hΨ_meas : Measurable fun e ↦ regularizedHazardPayoff (S e) ϱ (fun t ↦ Y t e)
      (fun t ↦ g t e) (A e) := (funext fun e ↦ (integral_withDensity_Ioi_eq_regularized (hS_mem e)
    (show Measurable fun t ↦ Y t e from hY_meas.comp (measurable_id.prodMk measurable_const))
    (hY_bound e) (hg_int e) (hg_nonneg e) (hA e) hϱ_nonneg hϱ_one).symm) ▸
      hΦ.stronglyMeasurable.integral_prod_right'.measurable
  exact integral_map hX_meas.aemeasurable hΨ_meas.aestronglyMeasurable

include hT hX_meas hZ_meas h_indep hZ_law hY_meas hM_meas hM_int hY_bound hg_int hg_nonneg hA
  hA_meas in
/-- `IndepFun` Fubini representation at fixed horizon `T`. -/
theorem integral_indepFun_cappedHazardStoppingTime (hϱ_nonneg : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ ϱ z)
    (hϱ_one : ∫ z in Ioi (0 : ℝ), ϱ z = 1) :
    ∫ ω, Y (cappedHazardStoppingTime T (A (X ω)) (Z ω)) (X ω) ∂P =
      ∫ ω, regularizedHazardPayoff T ϱ (fun t ↦ Y t (X ω))
        (fun t ↦ g t (X ω)) (A (X ω)) ∂P := by
  simpa only [min_eq_left (cappedHazardStoppingTime_le T _ _)] using
    integral_indepFun_cappedHazardStoppingTime_min hT hX_meas hZ_meas h_indep hZ_law hY_meas
      hM_meas hM_int hY_bound hg_int hg_nonneg hA hA_meas measurable_const
      (fun _ ↦ ⟨hT, le_rfl⟩) hϱ_nonneg hϱ_one
end FubiniIndep

/-! ### 4. Uniform-Approximation `limsup` Bound and Right-Approximation Convergence -/

private lemma tendsto_regularized_of_tendstoUniformlyOn {T : ℝ} (hT : 0 ≤ T)
    {y g A ϱ : ℝ → ℝ} {g_n A_n : ℕ → ℝ → ℝ} (hy_meas : Measurable y)
    (hy_bdd : ∃ C, ∀ t ∈ Icc 0 T, |y t| ≤ C) (hg_cont : ContinuousOn g (Icc 0 T))
    (hg_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ g t) (hgn_cont : ∀ n, ContinuousOn (g_n n) (Icc 0 T))
    (hgn_nonneg : ∀ n, ∀ t ∈ Icc 0 T, 0 ≤ g_n n t)
    (hA : ∀ t ∈ Icc 0 T, A t = ∫ s in (0 : ℝ)..t, g s)
    (hAn : ∀ n, ∀ t ∈ Icc 0 T, A_n n t = ∫ s in (0 : ℝ)..t, g_n n s)
    (hϱ_cont : ContinuousOn ϱ (Ici 0)) (hunif : TendstoUniformlyOn g_n g atTop (Icc 0 T)) :
    Tendsto (fun n ↦ regularizedHazardPayoff T ϱ y (g_n n) (A_n n)) atTop
      (𝓝 (regularizedHazardPayoff T ϱ y g A)) := by
  -- Step 1: Establish uniform bounds on `g_n` and its cumulative integrals `A_n`.
  rcases hy_bdd with ⟨C, hC⟩; have hC0 : 0 ≤ C := (abs_nonneg (y 0)).trans (hC 0 ⟨le_rfl, hT⟩)
  obtain ⟨Bg, hBg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  set B₁ : ℝ := |Bg| + 1; have hB₁ : 0 < B₁ := by positivity
  have hgn_ev : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, |g_n n t| ≤ B₁ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif 1 one_pos] with n hn t ht
    have hd : |g_n n t - g t| < 1 := by simpa [Real.dist_eq, abs_sub_comm] using hn t ht
    linarith [(Real.norm_eq_abs _ ▸ hBg t ht).trans (le_abs_self Bg),
      abs_sub_abs_le_abs_sub (g_n n t) (g t)]
  have h_mem : ∀ {q H : ℝ → ℝ}, (∀ t ∈ Icc 0 T, 0 ≤ q t) → (∀ t ∈ Icc 0 T, |q t| ≤ B₁) →
      (∀ t ∈ Icc 0 T, H t = ∫ s in (0 : ℝ)..t, q s) → ∀ t ∈ Icc 0 T, H t ∈ Icc 0 (B₁ * T) :=
    fun {q H} hq0 hqb hH t ht ↦ ⟨hH t ht ▸ intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      hq0 s ⟨hs.1, hs.2.trans ht.2⟩, (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hH t ht ▸
        intervalIntegral.norm_integral_le_of_norm_le_const (C := B₁) fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs; exact Real.norm_eq_abs _ ▸ hqb s ⟨hs.1.le, hs.2.trans ht.2⟩
        ).trans (by
          rw [sub_zero, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left ht.2 hB₁.le))⟩
  have hA_mem := h_mem hg_nonneg (fun t ht ↦ (Real.norm_eq_abs _ ▸ hBg t ht).trans
    ((le_abs_self Bg).trans (by linarith))) hA
  have hAn_mem := hgn_ev.mono fun n hn ↦ h_mem (hgn_nonneg n) hn (hAn n)
  -- Step 2: Deduce pointwise convergence `A_n n t → A t` and convergence of the boundary term.
  have hA_lim : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ A_n n t) atTop (𝓝 (A t)) := fun t ht ↦ by
    simp_rw [hAn _ t ht, hA t ht]
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B₁)
      (Eventually.of_forall fun n ↦ by
        rw [uIoc_of_le ht.1]; exact ((hgn_cont n).mono (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_right ht.2))).aestronglyMeasurable measurableSet_Ioc)
      (hgn_ev.mono fun n hn ↦ ae_of_all _ fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; exact Real.norm_eq_abs _ ▸ hn s ⟨hs.1.le, hs.2.trans ht.2⟩)
      intervalIntegrable_const (ae_of_all _ fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; exact hunif.tendsto_at ⟨hs.1.le, hs.2.trans ht.2⟩)
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := 0) (b := B₁ * T)).exists_bound_of_continuousOn
    (hϱ_cont.mono Icc_subset_Ici_self)
  have hBT0 : 0 ≤ B₁ * T := mul_nonneg hB₁.le hT
  have hF_cont := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0)
    (b := B₁ * T) (by
      rw [uIcc_of_le hBT0]; exact (hϱ_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
  rw [uIcc_of_le hBT0] at hF_cont
  have hF_lim := (hF_cont (A T) (hA_mem T ⟨hT, le_rfl⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hA_lim T ⟨hT, le_rfl⟩, hAn_mem.mono fun n hn ↦ hn T ⟨hT, le_rfl⟩⟩)
  -- Step 3: Apply dominated convergence to the interval integral over `[0, T]`.
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ C * B₁ * |B₂|) (Eventually.of_forall fun n ↦ ?_) ?_ intervalIntegrable_const
    (ae_of_all _ fun t ht ↦ ?_)).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hF_lim))
  · have hcp : ContinuousOn (fun t ↦ g_n n t * ϱ (A_n n t)) (Icc 0 T) := (hgn_cont n).mul
      (hϱ_cont.comp (hazard_cont_mono hT (hgn_cont n).integrableOn_Icc (hgn_nonneg n) (hAn n)).1
        fun t ht ↦ hAn n t ht ▸ intervalIntegral.integral_nonneg ht.1
          fun s hs ↦ hgn_nonneg n s ⟨hs.1, hs.2.trans ht.2⟩)
    rw [uIoc_of_le hT, show (fun t ↦ y t * g_n n t * ϱ (A_n n t)) =
      fun t ↦ y t * (g_n n t * ϱ (A_n n t)) from funext fun _ ↦ mul_assoc _ _ _]
    exact hy_meas.aestronglyMeasurable.mul
      ((hcp.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  · filter_upwards [hgn_ev, hAn_mem] with n hgn_b hAn_b
    exact ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le hT] at ht; have htI : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hC t htI) (hgn_b t htI) (abs_nonneg _) hC0)
        ((Real.norm_eq_abs _ ▸ hB₂ _ (hAn_b t htI)).trans (le_abs_self B₂))
        (abs_nonneg _) (mul_nonneg hC0 hB₁.le)
  · rw [uIoc_of_le hT] at ht; have htI : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    exact (tendsto_const_nhds.mul (hunif.tendsto_at htI)).mul
      ((hϱ_cont (A t) (hA_mem t htI).1).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hA_lim t htI, hAn_mem.mono fun n hn ↦ (hn t htI).1⟩))

private lemma integrable_and_bound_regularized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ} (hT : 0 ≤ T) {Y q : ℝ → Ω → ℝ} {B : Ω → ℝ → ℝ} {M ϱ : _}
    (hY_meas : Measurable (Function.uncurry Y)) (hM_int : Integrable M P)
    (hY_bound : ∀ ω, ∀ t ∈ Icc 0 T, |Y t ω| ≤ M ω)
    (hq_cont : ∀ ω, ContinuousOn (fun t ↦ q t ω) (Icc 0 T)) (hq_nn : ∀ ω, ∀ t ∈ Icc 0 T, 0 ≤ q t ω)
    (hB : ∀ ω, ∀ t ∈ Icc 0 T, B ω t = ∫ s in (0 : ℝ)..t, q s ω)
    (hB_meas : ∀ t ∈ Icc 0 T, Measurable fun ω ↦ B ω t)
    (hϱ_nn : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ ϱ z) (hϱ_one : ∫ z in Ioi (0 : ℝ), ϱ z = 1) :
    Integrable (fun ω ↦ regularizedHazardPayoff T ϱ (fun t ↦ Y t ω) (fun t ↦ q t ω) (B ω)) P ∧
      ∀ ω, |regularizedHazardPayoff T ϱ (fun t ↦ Y t ω) (fun t ↦ q t ω) (B ω)| ≤ M ω := by
  set μZ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun z ↦ ENNReal.ofReal (ϱ z)
  have : IsProbabilityMeasure μZ := isProb_withDensity_Ioi hϱ_nn hϱ_one
  have hΦ : Measurable fun p : Ω × ℝ ↦ Y (cappedHazardStoppingTime T (B p.1) p.2) p.1 := by
    simpa only [min_eq_left (cappedHazardStoppingTime_le T _ _)] using measurable_stopped_min hT
      hY_meas (fun ω ↦ (hq_cont ω).integrableOn_Icc) hq_nn hB hB_meas (measurable_const (a := T))
  have h_eq : ∀ ω, regularizedHazardPayoff T ϱ (fun t ↦ Y t ω) (fun t ↦ q t ω) (B ω) =
      ∫ z, Y (cappedHazardStoppingTime T (B ω) z) ω ∂μZ := fun ω ↦ by
    simpa only [min_eq_left (cappedHazardStoppingTime_le T _ _)] using
      (integral_withDensity_Ioi_eq_regularized ⟨hT, le_rfl⟩
        (show Measurable fun t ↦ Y t ω from hY_meas.comp (measurable_id.prodMk measurable_const))
        (hY_bound ω) (hq_cont ω).integrableOn_Icc (hq_nn ω) (hB ω) hϱ_nn hϱ_one).symm
  have hΦ_int := (hM_int.comp_fst μZ).mono' hΦ.aestronglyMeasurable (ae_of_all _ fun p ↦
    Real.norm_eq_abs _ ▸ hY_bound p.1 _ (cappedHazardStoppingTime_mem_Icc hT (B p.1) p.2))
  refine ⟨(funext h_eq) ▸ hΦ_int.integral_prod_left, fun ω ↦ ?_⟩
  rw [h_eq ω, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (μ := μZ) (C := M ω) (ae_of_all _ fun z ↦
    Real.norm_eq_abs _ ▸ hY_bound ω _ (cappedHazardStoppingTime_mem_Icc hT (B ω) z))).trans_eq
    (by simp)

/-- Squared-policy `limsup` bound on the product space under uniform convergence on `K ×ˢ Icc 0 T`.
-/
theorem limsup_abs_sub_stopped_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SigmaFinite P] {T : ℝ} (hT : 0 ≤ T) {K : Set Ω} (hK : MeasurableSet K)
    {Y ϕ : ℝ → Ω → ℝ} {A : Ω → ℝ → ℝ} {ϕ_n : ℕ → ℝ → Ω → ℝ} {A_n : ℕ → Ω → ℝ → ℝ} {ϱ : ℝ → ℝ}
    (hY_meas : Measurable (Function.uncurry Y))
    (hY_bdd : ∀ ω, BddAbove ((fun t ↦ |Y t ω|) '' Icc 0 T))
    (hY_sup_int : Integrable (fun ω ↦ sSup ((fun t ↦ |Y t ω|) '' Icc 0 T)) P)
    (hϕ_cont : ∀ ω, ContinuousOn (fun t ↦ ϕ t ω) (Icc 0 T))
    (hϕn_cont : ∀ n ω, ContinuousOn (fun t ↦ ϕ_n n t ω) (Icc 0 T))
    (hA : ∀ ω, ∀ t ∈ Icc 0 T, A ω t = ∫ s in (0 : ℝ)..t, ϕ s ω ^ 2)
    (hAn : ∀ n ω, ∀ t ∈ Icc 0 T, A_n n ω t = ∫ s in (0 : ℝ)..t, ϕ_n n s ω ^ 2)
    (hA_meas : ∀ t ∈ Icc 0 T, Measurable fun ω ↦ A ω t)
    (hAn_meas : ∀ n, ∀ t ∈ Icc 0 T, Measurable fun ω ↦ A_n n ω t)
    (hϱ_cont : ContinuousOn ϱ (Ici 0)) (hϱ_nonneg : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ ϱ z)
    (hϱ_one : ∫ z in Ioi (0 : ℝ), ϱ z = 1)
    (hunif : TendstoUniformlyOn (fun n (p : Ω × ℝ) ↦ ϕ_n n p.2 p.1) (fun p ↦ ϕ p.2 p.1) atTop
      (K ×ˢ Icc 0 T)) :
    limsup (fun n ↦
      |(∫ p, Y (cappedHazardStoppingTime T (A_n n p.1) p.2) p.1
          ∂(P.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity fun z ↦ ENNReal.ofReal (ϱ z)))) -
        ∫ p, Y (cappedHazardStoppingTime T (A p.1) p.2) p.1
          ∂(P.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity fun z ↦ ENNReal.ofReal (ϱ z)))|)
      atTop ≤ 2 * ∫ ω in Kᶜ, sSup ((fun t ↦ |Y t ω|) '' Icc 0 T) ∂P := by
  -- Step 1: Rewrite product integrals via `regularizedHazardPayoff` and bound by `M ω`.
  set M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |Y t ω|) '' Icc 0 T)
  have hsup_le : ∀ ω, ∀ t ∈ Icc 0 T, |Y t ω| ≤ M ω := fun ω t ht ↦ le_csSup (hY_bdd ω) ⟨t, ht, rfl⟩
  have hgc : ∀ ω, ContinuousOn (fun t ↦ ϕ t ω ^ 2) (Icc 0 T) :=
    fun ω ↦ (continuous_pow 2).comp_continuousOn (hϕ_cont ω)
  have hgnc : ∀ n ω, ContinuousOn (fun t ↦ ϕ_n n t ω ^ 2) (Icc 0 T) :=
    fun n ω ↦ (continuous_pow 2).comp_continuousOn (hϕn_cont n ω)
  simp_rw [fun n ↦ integral_prod_cappedHazardStoppingTime hT hY_meas hY_sup_int hsup_le
    (fun ω ↦ (hgnc n ω).integrableOn_Icc) (fun _ _ _ ↦ sq_nonneg _) (hAn n) (hAn_meas n)
    hϱ_nonneg hϱ_one,
    integral_prod_cappedHazardStoppingTime hT hY_meas hY_sup_int hsup_le
      (fun ω ↦ (hgc ω).integrableOn_Icc) (fun _ _ _ ↦ sq_nonneg _) hA hA_meas hϱ_nonneg hϱ_one]
  set R : Ω → ℝ := fun ω ↦ regularizedHazardPayoff T ϱ (fun t ↦ Y t ω) (fun t ↦ ϕ t ω ^ 2) (A ω)
  set R_n : ℕ → Ω → ℝ := fun n ω ↦
    regularizedHazardPayoff T ϱ (fun t ↦ Y t ω) (fun t ↦ ϕ_n n t ω ^ 2) (A_n n ω)
  obtain ⟨hR_int, hR_b⟩ := integrable_and_bound_regularized hT hY_meas hY_sup_int hsup_le hgc
    (fun _ _ _ ↦ sq_nonneg _) hA hA_meas hϱ_nonneg hϱ_one
  have hRn_ib := fun n ↦ integrable_and_bound_regularized hT hY_meas hY_sup_int hsup_le (hgnc n)
    (fun _ _ _ ↦ sq_nonneg _) (hAn n) (hAn_meas n) hϱ_nonneg hϱ_one
  -- Step 2: Upgrade `ϕ_n → ϕ` to `ϕ_n^2 → ϕ^2` uniformly on `[0, T]` for `ω ∈ K` and apply DCT.
  have h_sq_unif : ∀ ω ∈ K, TendstoUniformlyOn (fun n t ↦ ϕ_n n t ω ^ 2) (fun t ↦ ϕ t ω ^ 2)
      atTop (Icc 0 T) := fun ω hω ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hϕ_cont ω)
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢; intro ε hε
    filter_upwards [hunif (min 1 (ε / (2 * |B| + 2)))
      (lt_min one_pos (div_pos hε (by positivity)))] with n hn t ht
    have hd1 : |ϕ_n n t ω - ϕ t ω| < 1 := by
      simpa [Real.dist_eq, abs_sub_comm] using (hn (ω, t) ⟨hω, ht⟩).trans_le (min_le_left _ _)
    have hd2 : |ϕ_n n t ω - ϕ t ω| < ε / (2 * |B| + 2) := by
      simpa [Real.dist_eq, abs_sub_comm] using (hn (ω, t) ⟨hω, ht⟩).trans_le (min_le_right _ _)
    have hsum : |ϕ t ω + ϕ_n n t ω| ≤ 2 * |B| + 2 := by
      have hϕ_le : |ϕ t ω| ≤ |B| := (Real.norm_eq_abs _ ▸ hB t ht).trans (le_abs_self B)
      linarith [abs_sub_abs_le_abs_sub (ϕ_n n t ω) (ϕ t ω), abs_add_le (ϕ t ω) (ϕ_n n t ω)]
    rw [Real.dist_eq, show ϕ t ω ^ 2 - ϕ_n n t ω ^ 2 = (ϕ t ω - ϕ_n n t ω) * (ϕ t ω + ϕ_n n t ω)
      by ring, abs_mul, abs_sub_comm]
    exact ((mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hd2 (by positivity))).trans_eq (div_mul_cancel₀ ε (by positivity))
  have hK_lim : Tendsto (fun n ↦ ∫ ω in K, (R_n n ω - R ω) ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ)) (fun ω ↦ 2 * M ω)
      (fun n ↦ ((hRn_ib n).1.sub hR_int).restrict.aestronglyMeasurable)
      (hY_sup_int.const_mul 2).restrict
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith [(hRn_ib n).2 ω, hR_b ω]))
      ((ae_restrict_mem hK).mono fun ω hω ↦ by
        have hlim := tendsto_regularized_of_tendstoUniformlyOn hT
          (show Measurable fun t ↦ Y t ω from hY_meas.comp (measurable_id.prodMk measurable_const))
          ⟨M ω, hsup_le ω⟩ (hgc ω) (fun _ _ ↦ sq_nonneg _) (fun n ↦ hgnc n ω)
          (fun _ _ _ ↦ sq_nonneg _) (hA ω) (fun n ↦ hAn n ω) hϱ_cont (h_sq_unif ω hω)
        simpa [R_n, R, sub_self] using hlim.sub (tendsto_const_nhds (x := R ω)))
  -- Step 3: Split `P` across `K` and `Kᶜ` to obtain the `limsup` bound.
  refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ abs_nonneg _)) ?_
  filter_upwards [hK_lim.abs.eventually (eventually_le_nhds (by simpa using hε))] with n hn
  have hdiff : Integrable (fun ω ↦ R_n n ω - R ω) P := (hRn_ib n).1.sub hR_int
  rw [← integral_sub (hRn_ib n).1 hR_int, ← integral_add_compl hK hdiff]
  have h_compl : |∫ ω in Kᶜ, (R_n n ω - R ω) ∂P| ≤ 2 * ∫ ω in Kᶜ, M ω ∂P :=
    (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le (hY_sup_int.const_mul 2).restrict
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [(hRn_ib n).2 ω, hR_b ω]))).trans_eq
      (integral_const_mul 2 _)
  exact (abs_add_le _ _).trans (by linarith)

/-- Right-approximation convergence for right-continuous payoffs as `τ_n → τ` a.s. from above. -/
theorem tendsto_integral_min_of_rightContinuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ} (hT : 0 ≤ T) {Y : ℝ → Ω → ℝ} {M : Ω → ℝ} {τ_n : ℕ → Ω → ℝ} {τ : Ω → ℝ}
    (hY_meas : Measurable (Function.uncurry Y))
    (hY_rc : ∀ ω, ∀ t ∈ Ico 0 T, ContinuousWithinAt (fun s ↦ Y s ω) (Ici t) t)
    (hM_int : Integrable M P) (hY_bound : ∀ ω, ∀ t ∈ Icc 0 T, |Y t ω| ≤ M ω)
    (hτn_meas : ∀ n, AEMeasurable (τ_n n) P) (hτn_nonneg : ∀ n, ∀ᵐ ω ∂P, 0 ≤ τ_n n ω)
    (hτ_nonneg : ∀ᵐ ω ∂P, 0 ≤ τ ω) (hτ_le : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ ω ≤ τ_n n ω)
    (hτ_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ τ_n n ω) atTop (𝓝 (τ ω))) :
    Tendsto (fun n ↦ ∫ ω, Y (min (τ_n n ω) T) ω ∂P) atTop (𝓝 (∫ ω, Y (min (τ ω) T) ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence M
    (fun n ↦ (hY_meas.comp_aemeasurable (((hτn_meas n).min (aemeasurable_const (b := T))).prodMk
      aemeasurable_id)).aestronglyMeasurable) hM_int
    (fun n ↦ (hτn_nonneg n).mono fun ω hω ↦
      Real.norm_eq_abs _ ▸ hY_bound ω _ ⟨le_min hω hT, min_le_right _ _⟩) ?_
  filter_upwards [hτ_nonneg, hτ_le, hτ_tendsto] with ω hτ0 hle hlim
  rcases le_or_gt T (τ ω) with hTτ | hτT
  · refine tendsto_const_nhds.congr' (hle.mono fun _ hn ↦ ?_)
    dsimp only; rw [min_eq_right hTτ, min_eq_right (hTτ.trans hn)]
  · rw [min_eq_left hτT.le]
    exact (hY_rc ω (τ ω) ⟨hτ0, hτT⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨min_eq_left hτT.le ▸ hlim.min tendsto_const_nhds, hle.mono fun _ hn ↦ le_min hn hτT.le⟩)

/-! ### 5. Bounded-Variable Empirical Hoeffding Inequalities and Sharpness Counterexamples -/

section Hoeffding
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {R : ℕ}
  (hR : 1 ≤ R) {a b μ ε : ℝ} {X : Fin R → Ω → ℝ} (h_indep : iIndepFun X P)
  (h_meas : ∀ i, AEMeasurable (X i) P)

include hR h_indep h_meas in
/-- Upper-tail **Hoeffding inequality** for empirical averages of `R ≥ 1` independent
`[a, b]`-valued random variables (`a < b`) with `∀ i, ∫ ω, X i ω ∂P ≤ μ`. -/
theorem hoeffding_avg_ge_le (hab : a < b) (h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc a b)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P ≤ μ) (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ (R : ℝ)⁻¹ * (∑ i : Fin R, X i ω) - μ} ≤
      Real.exp (-2 * (R : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR; have hba_pos : 0 < b - a := sub_pos.mpr hab
  set Y : Fin R → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂P
  have hY_indep : iIndepFun Y P := h_indep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂P) fun _ ↦ by fun_prop
  have hY_subG : ∀ i ∈ (Finset.univ : Finset (Fin R)),
      HasSubgaussianMGF (Y i) ((‖b - a‖₊ / 2) ^ 2) P :=
    fun i _ ↦ hasSubgaussianMGF_of_mem_Icc (h_meas i) (h_mem i)
  have hsub : {ω | ε ≤ (R : ℝ)⁻¹ * (∑ i : Fin R, X i ω) - μ} ⊆
      {ω | (R : ℝ) * ε ≤ ∑ i : Fin R, Y i ω} := fun ω hω ↦ by
    have hsum : ∑ i : Fin R, ∫ ω', X i ω' ∂P ≤ (R : ℝ) * μ := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) fun (i : Fin R) _ ↦ h_mean i
    have h1 := mul_le_mul_of_nonneg_left hω hR_pos.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h1
    simp only [mem_ofPred_eq, Y, Finset.sum_sub_distrib]; linarith
  refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)).trans
    ((HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG
      (mul_nonneg hR_pos.le hε)).trans_eq ?_)
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
    Real.norm_eq_abs, abs_of_pos hba_pos]
  have hR_ne : (R : ℝ) ≠ 0 := hR_pos.ne'; have hba_ne : b - a ≠ 0 := hba_pos.ne'; field_simp

include hR h_indep h_meas in
/-- Lower-tail **Hoeffding inequality** for empirical averages of `R ≥ 1` independent
`[a, b]`-valued random variables (`a < b`) with `∀ i, μ ≤ ∫ ω, X i ω ∂P`. -/
theorem hoeffding_avg_le_le (hab : a < b) (h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc a b)
    (h_mean : ∀ i, μ ≤ ∫ ω, X i ω ∂P) (hε : 0 ≤ ε) :
    P.real {ω | (R : ℝ)⁻¹ * (∑ i : Fin R, X i ω) ≤ μ - ε} ≤
      Real.exp (-2 * (R : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have h := hoeffding_avg_ge_le hR (X := fun i ω ↦ -X i ω)
    (h_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) (fun i ↦ (h_meas i).neg) (neg_lt_neg hab)
    (fun i ↦ (h_mem i).mono fun _ hω ↦ ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩)
    (fun i ↦ by rw [integral_neg]; exact neg_le_neg (h_mean i)) hε
  convert h using 2
  · ext ω; simp only [mem_ofPred_eq, Finset.sum_neg_distrib, mul_neg]
    exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
  · ring_nf

include hR h_indep h_meas in
/-- Upper-tail Hoeffding inequality specialized to `[0, 1]`-valued random variables. -/
theorem hoeffding_unit_avg_ge_le (h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc (0 : ℝ) 1)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P ≤ μ) (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ (R : ℝ)⁻¹ * (∑ i : Fin R, X i ω) - μ} ≤ Real.exp (-2 * (R : ℝ) * ε ^ 2) := by
  simpa using hoeffding_avg_ge_le hR h_indep h_meas zero_lt_one h_mem h_mean hε

include hR h_indep h_meas in
/-- Lower-tail Hoeffding inequality specialized to `[0, 1]`-valued random variables. -/
theorem hoeffding_unit_avg_le_le (h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc (0 : ℝ) 1)
    (h_mean : ∀ i, μ ≤ ∫ ω, X i ω ∂P) (hε : 0 ≤ ε) :
    P.real {ω | (R : ℝ)⁻¹ * (∑ i : Fin R, X i ω) ≤ μ - ε} ≤ Real.exp (-2 * (R : ℝ) * ε ^ 2) := by
  simpa using hoeffding_avg_le_le hR h_indep h_meas zero_lt_one h_mem h_mean hε
end Hoeffding

private theorem cappedHazardStoppingTime_exponential_indicator_witness :
    ∫ z in Ioi (0 : ℝ),
      (Ici (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (cappedHazardStoppingTime 1 id z) * Real.exp (-z) =
      Real.exp (-1) := by
  rw [integral_Ioi_cappedHazardStoppingTime_mul_density zero_le_one
    (measurable_const.indicator measurableSet_Ici)
    ⟨1, fun t _ ↦ by by_cases ht : t ∈ Ici (1 : ℝ) <;> simp [ht]⟩
    continuousOn_const.integrableOn_Icc (fun _ _ ↦ zero_le_one) (fun _ _ ↦ by simp)
    integral_exp_neg_Ioi_zero, regularizedHazardPayoff_def]
  have h0 : ∫ t in (0 : ℝ)..1, (Ici (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) t * 1 * Real.exp (-t) =
      0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ ht ↦ by simp [not_le.mpr ht.2]
  have h1 := integrableOn_of_integral_Ioi_eq_one integral_exp_neg_Ioi_zero
  have hsplit : (∫ z in Ioc (0 : ℝ) 1, Real.exp (-z)) + ∫ z in Ioi (1 : ℝ), Real.exp (-z) =
      ∫ z in Ioi (0 : ℝ), Real.exp (-z) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h1.mono_set Ioc_subset_Ioi_self) (h1.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [integral_exp_neg_Ioi 1, integral_exp_neg_Ioi_zero] at hsplit
  dsimp only [id_eq]; rw [h0, intervalIntegral.integral_of_le zero_le_one]
  simp only [Set.mem_Ici, le_refl, Set.indicator_of_mem, zero_add]
  linarith

/-- Sharpness counterexample for `t < T` in `cappedHazardStoppingTime_le_iff` at `t = T = 1`. -/
theorem not_cappedHazardStoppingTime_le_iff_at_horizon :
    ¬(cappedHazardStoppingTime 1 id 2 ≤ 1 ↔ (2 : ℝ) ≤ id 1) := by
  simp [cappedHazardStoppingTime_le 1 id 2]

/-- Sharpness counterexample for pathwise right-continuity in
`tendsto_integral_min_of_rightContinuous`. -/
theorem not_tendsto_integral_min_of_not_rightContinuous :
    ¬Tendsto (fun n : ℕ ↦ ∫ _ : Unit, (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
      (min ((n + 2 : ℝ)⁻¹) 1) ∂Measure.dirac ()) atTop
      (𝓝 (∫ _ : Unit, (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (min 0 1) ∂Measure.dirac ())) := by
  simp [fun n : ℕ ↦ lt_min (by positivity : (0 : ℝ) < (n + 2 : ℝ)⁻¹) zero_lt_one]

private theorem exists_nontrivial_hoeffding_unit_avg_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X : Fin 1 → Bool → ℝ),
      iIndepFun X P ∧ (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, ∫ ω, X i ω ∂P ≤ (1 : ℝ) / 2) ∧
      0 < P.real {ω | (1 : ℝ) / 2 ≤ ((1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin 1, X i ω) - 1 / 2} ∧
      P.real {ω | (1 : ℝ) / 2 ≤ ((1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin 1, X i ω) - 1 / 2} ≤
        Real.exp (-1 / 2) ∧ Real.exp (-1 / 2) < 1 := by
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0; let X : Fin 1 → Bool → ℝ := fun _ ↦ f
  have hind : iIndepFun X ν := iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets _ ↦ by
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
    · rw [show (⋂ j ∈ (∅ : Finset (Fin 1)), X j ⁻¹' sets j) = univ by ext; simp, measure_univ,
        Finset.prod_empty]
    · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j _ ↦ Subsingleton.elim j i⟩]; simp
  have hmem : ∀ i, ∀ᵐ b ∂ν, X i b ∈ Icc (0 : ℝ) 1 :=
    fun _ ↦ ae_of_all _ fun b ↦ by cases b <;> simp [X, f]
  have hmean : ∀ i, ∫ b, X i b ∂ν ≤ (1 : ℝ) / 2 := fun _ ↦ by
    rw [integral_fintype (Integrable.of_finite (f := f) (μ := ν))]; simp [f, ν, Measure.real]
  refine ⟨ν, inferInstance, X, hind, hmem, hmean, ?_,
    (hoeffding_unit_avg_ge_le le_rfl hind (fun _ ↦ Measurable.of_discrete.aemeasurable) hmem hmean
      (by positivity : (0 : ℝ) ≤ 1 / 2)).trans_eq (by congr 1; push_cast; norm_num),
    Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hsub : ({true} : Set Bool) ⊆
      {b | (1 : ℝ) / 2 ≤ ((1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin 1, X i b) - 1 / 2} := by
    intro b hb; subst hb; norm_num [X, f]
  exact ENNReal.toReal_pos (ne_of_gt ((by simp [ν] : 0 < ν {true}).trans_le (measure_mono hsub)))
    (measure_ne_top ν _)

/-- Sharpness counterexample when `∫ X i ≤ μ` is omitted in `hoeffding_unit_avg_ge_le`. -/
theorem exists_hoeffding_mean_hypothesis_counterexample :
    ∃ (P : Measure (Fin 1 → Unit)) (_ : IsProbabilityMeasure P)
      (X : Fin 1 → (Fin 1 → Unit) → ℝ),
      iIndepFun X P ∧ (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc (0 : ℝ) 1) ∧
      Real.exp (-2 * (1 : ℝ) * 1 ^ 2) <
        P.real {ω | (1 : ℝ) ≤ (1 : ℝ)⁻¹ * (∑ i : Fin 1, X i ω) - 0} :=
  ⟨Measure.pi fun _ ↦ Measure.dirac (), inferInstance, fun _ _ ↦ 1,
    iIndepFun_pi fun _ ↦ aemeasurable_const, fun _ ↦ ae_of_all _ fun _ ↦ by simp,
    by simp [Measure.real]⟩

end PaperLib.ProbabilityTheory
