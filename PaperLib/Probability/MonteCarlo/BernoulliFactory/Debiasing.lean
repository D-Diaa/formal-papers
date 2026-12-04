module

public import PaperLib.Probability.MonteCarlo.BernoulliFactory.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Hurwitz Zeta Truncation and Coupled Hypergeometric Debiasing

This module formalizes the Hurwitz zeta truncation law, the coupled Rhee–Glynn hypergeometric
estimator, and its unbiasedness, deterministic `[0, 1]` support, variance `≤ f(p)(1 - f(p)) ≤ 1/4`
bounds, and canonical product probability space realizations, working under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Hurwitz zeta tail series** (`PaperLib.Real.hurwitzZetaTail`): summability
  (`PaperLib.Real.summable_nat_add_rpow_neg`), positivity (`PaperLib.Real.hurwitzZetaTail_pos`),
  tail recursion (`PaperLib.Real.hurwitzZetaTail_eq_add_succ`), antitonicity
  (`PaperLib.Real.hurwitzZetaTail_antitone_nat`), shifted indicator summation
  (`PaperLib.Real.hasSum_hurwitzZetaTail_Ici`), and two-sided power sandwich bounds
  (`PaperLib.Real.hurwitzZetaTail_bounds`).
- **Hurwitz power-law truncation measure** (`PaperLib.ProbabilityTheory.hurwitzZetaMeasure`):
  probability measure property
  (`PaperLib.ProbabilityTheory.isProbabilityMeasure_hurwitzZetaMeasure`), singleton mass and
  survival probability formulas
  (`PaperLib.ProbabilityTheory.hurwitzZetaMeasure_real_singleton`,
  `PaperLib.ProbabilityTheory.hurwitzZetaMeasure_real_Ici`,
  `PaperLib.ProbabilityTheory.hurwitzZetaMeasure_real_Ici_pos`), and almost-sure truncation support
  (`PaperLib.ProbabilityTheory.ae_le_of_hasLaw_hurwitzZetaMeasure`).
- **Coupled Rhee–Glynn hypergeometric estimator**
  (`PaperLib.ProbabilityTheory.debiasedBernsteinEstimator`): base-level evaluation
  (`PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_at_base`), dual involution
  (`PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_one_sub`), one-sided ladder bounds
  (`PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_nonneg`,
  `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_le_one`), Tonelli unbiasedness for lower
  and upper ladders (`PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_lower_unbiased`,
  `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_upper_unbiased`), quantitative `[0, 1]`
  support and `f(p)(1 - f(p)) ≤ 1 / 4` variance bounds
  (`PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_mem_Icc_eventually`,
  `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_unbiased_mem_Icc_and_variance_le`), and
  the canonical two- and three-factor product probability spaces
  (`PaperLib.ProbabilityTheory.hurwitzBernoulliMeasure`,
  `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure`, and exact `Ber(f(p))` output law
  `PaperLib.ProbabilityTheory.hasLaw_debiasedIndicator_hurwitzBernoulliUniformMeasure`).

## Main definitions

- `PaperLib.Real.hurwitzZetaTail`: the Hurwitz zeta tail series `∑_{j = 0}^∞ (j + k)^(-s)` for
  `s > 1` and `k ≥ 1`.
- `PaperLib.ProbabilityTheory.hurwitzZetaMeasure`: the `(s, k)`-Hurwitz power-law truncation
  probability measure on `ℕ`.
- `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator`: the coupled Rhee–Glynn hypergeometric
  debiasing estimator associated with a triangular array `a`.
- `PaperLib.ProbabilityTheory.hurwitzBernoulliMeasure`: the canonical product probability measure
  `hurwitzZetaMeasure s k ⊗ Ber(p)^ℕ` on `ℕ × (ℕ → ℕ)`.
- `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure`: the three-factor product
  probability measure `hurwitzZetaMeasure s k ⊗ Ber(p)^ℕ ⊗ Unif[0, 1]` on `ℕ × (ℕ → ℕ) × ℝ`.

## Main results

- `PaperLib.Real.hurwitzZetaTail_def`, `PaperLib.Real.hurwitzZetaTail_of_gt`,
  `PaperLib.Real.hurwitzZetaTail_of_le_one`, `PaperLib.Real.hurwitzZetaTail_zero_right`,
  `PaperLib.Real.summable_nat_add_rpow_neg`, `PaperLib.Real.hurwitzZetaTail_pos`,
  `PaperLib.Real.hurwitzZetaTail_eq_add_succ`, `PaperLib.Real.hurwitzZetaTail_antitone_nat`,
  `PaperLib.Real.hasSum_hurwitzZetaTail_Ici`, `PaperLib.Real.hurwitzZetaTail_bounds`.
- `PaperLib.ProbabilityTheory.hurwitzZetaMeasure_def`,
  `PaperLib.ProbabilityTheory.hurwitzZetaMeasure_of_le_one`,
  `PaperLib.ProbabilityTheory.hurwitzZetaMeasure_zero_right`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_hurwitzZetaMeasure`,
  `PaperLib.ProbabilityTheory.hurwitzZetaMeasure_real_singleton`,
  `PaperLib.ProbabilityTheory.hurwitzZetaMeasure_real_Ici`,
  `PaperLib.ProbabilityTheory.hurwitzZetaMeasure_real_Ici_self`,
  `PaperLib.ProbabilityTheory.hurwitzZetaMeasure_real_Ici_pos`,
  `PaperLib.ProbabilityTheory.ae_le_of_hasLaw_hurwitzZetaMeasure`.
- `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_def`,
  `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_at_base`,
  `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_one_sub`,
  `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_nonneg`,
  `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_le_one`,
  `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_lower_unbiased`,
  `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_upper_unbiased`,
  `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_mem_Icc_eventually`,
  `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator_unbiased_mem_Icc_and_variance_le`.
- `PaperLib.ProbabilityTheory.hurwitzBernoulliMeasure_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_hurwitzBernoulliMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_fst_hurwitzBernoulliMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun_snd_hurwitzBernoulliMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_snd_hurwitzBernoulliMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_eval_snd_hurwitzBernoulliMeasure`,
  `PaperLib.ProbabilityTheory.indepFun_fst_snd_hurwitzBernoulliMeasure`.
- `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_hurwitzBernoulliUniformMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_fst_hurwitzBernoulliUniformMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_fst_snd_hurwitzBernoulliUniformMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun_eval_snd_hurwitzBernoulliUniformMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_eval_snd_hurwitzBernoulliUniformMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_snd_snd_hurwitzBernoulliUniformMeasure`,
  `PaperLib.ProbabilityTheory.indepFun_fst_snd_hurwitzBernoulliUniformMeasure`,
  `PaperLib.ProbabilityTheory.indepFun_snd_snd_fst_snd_hurwitzBernoulliUniformMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_debiasedIndicator_hurwitzBernoulliUniformMeasure`.

## References

- L. Devroye, *Non-Uniform Random Variate Generation*, Springer (1986),
  DOI: `10.1007/978-1-4613-8643-8`.
- Ş. Nacu and Y. Peres, *Fast simulation of new coins from old*, The Annals of Applied
  Probability (2005), DOI: `10.1214/105051604000000549`.
- K. Łatuszyński, I. Kosmidis, O. Papaspiliopoulos, and G. O. Roberts, *Simulating events of
  unknown probabilities via reverse time martingales*, Random Structures and Algorithms (2010),
  DOI: `10.1002/rsa.20333`.
- C.-H. Rhee and P. W. Glynn, *Unbiased Estimation with Square Root Convergence for SDE Models*,
  Operations Research (2015), DOI: `10.1287/opre.2015.1404`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

/-! ### Hurwitz zeta tail series and power sandwich bounds -/

namespace PaperLib.Real

open _root_.Real

/-- The Hurwitz zeta tail series `∑_{j = 0}^∞ (j + k)^(-s)` for `s > 1` and `k ≥ 1`, and `0`
otherwise. -/
noncomputable def hurwitzZetaTail (s : ℝ) (k : ℕ) : ℝ :=
  if 1 < s ∧ 1 ≤ k then ∑' j : ℕ, ((j + k : ℕ) : ℝ) ^ (-s) else 0

/-- Definitional expansion of `PaperLib.Real.hurwitzZetaTail`. -/
lemma hurwitzZetaTail_def (s : ℝ) (k : ℕ) :
    hurwitzZetaTail s k = if 1 < s ∧ 1 ≤ k then ∑' j : ℕ, ((j + k : ℕ) : ℝ) ^ (-s) else 0 := by
  rfl

/-- Unfolding of `PaperLib.Real.hurwitzZetaTail` in the convergent domain `1 < s` and `1 ≤ k`. -/
lemma hurwitzZetaTail_of_gt {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) :
    hurwitzZetaTail s k = ∑' j : ℕ, ((j + k : ℕ) : ℝ) ^ (-s) := by
  rw [hurwitzZetaTail_def, ite_eq_left ⟨hs, hk⟩]

/-- `PaperLib.Real.hurwitzZetaTail s k` vanishes when `s ≤ 1`. -/
@[simp, grind =]
lemma hurwitzZetaTail_of_le_one {s : ℝ} (hs : s ≤ 1) (k : ℕ) : hurwitzZetaTail s k = 0 := by
  rw [hurwitzZetaTail_def, ite_eq_right (fun h ↦ not_lt_of_ge hs h.1)]

/-- `PaperLib.Real.hurwitzZetaTail s 0` vanishes. -/
@[simp, grind =]
lemma hurwitzZetaTail_zero_right (s : ℝ) : hurwitzZetaTail s 0 = 0 := by
  rw [hurwitzZetaTail_def, ite_eq_right (fun h ↦ Nat.not_succ_le_zero 0 h.2)]

/-- Summability of the shifted `p`-series `j ↦ (j + k)^(-s)` for `1 < s` and any `k : ℕ`. -/
theorem summable_nat_add_rpow_neg {s : ℝ} (hs : 1 < s) (k : ℕ) :
    Summable (fun j : ℕ ↦ ((j + k : ℕ) : ℝ) ^ (-s)) :=
  (summable_nat_add_iff k).mpr (_root_.Real.summable_nat_rpow.mpr (by linarith))

/-- Strict positivity of `PaperLib.Real.hurwitzZetaTail s k` for `1 < s` and `1 ≤ k`. -/
theorem hurwitzZetaTail_pos {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) :
    0 < hurwitzZetaTail s k := by
  rw [hurwitzZetaTail_of_gt hs hk]
  have hsum := summable_nat_add_rpow_neg hs k
  have h0_pos : 0 < ((0 + k : ℕ) : ℝ) ^ (-s) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simpa only [zero_add] using _root_.Real.rpow_pos_of_pos hk_pos (-s)
  exact hsum.tsum_pos (fun j ↦ by positivity) 0 h0_pos

/-- First-term splitting identity `hurwitzZetaTail s k = k^(-s) + hurwitzZetaTail s (k + 1)` for
`1 < s` and `1 ≤ k`. -/
theorem hurwitzZetaTail_eq_add_succ {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) :
    hurwitzZetaTail s k = (k : ℝ) ^ (-s) + hurwitzZetaTail s (k + 1) := by
  rw [hurwitzZetaTail_of_gt hs hk, hurwitzZetaTail_of_gt hs (by omega),
    (summable_nat_add_rpow_neg hs k).tsum_eq_zero_add]
  congr 1
  · simp
  · refine tsum_congr fun j ↦ ?_
    rw [show j + 1 + k = j + (k + 1) by omega]

/-- Antitonicity of `PaperLib.Real.hurwitzZetaTail s` in the positive truncation offset `k`. -/
theorem hurwitzZetaTail_antitone_nat {s : ℝ} (hs : 1 < s) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    hurwitzZetaTail s n ≤ hurwitzZetaTail s k := by
  induction hkn with
  | refl => exact le_rfl
  | @step n' hn' ih =>
    have hn1 : 1 ≤ n' := hk.trans hn'
    have hrec := hurwitzZetaTail_eq_add_succ hs hn1
    have hnonneg : 0 ≤ (n' : ℝ) ^ (-s) := by positivity
    linarith

/-- Indicator `HasSum` representation of `PaperLib.Real.hurwitzZetaTail s k` over `n ≥ k` in `ℕ`. -/
theorem hasSum_hurwitzZetaTail_Ici {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ if k ≤ n then (n : ℝ) ^ (-s) else 0) (hurwitzZetaTail s k) := by
  have hsum : HasSum (fun j : ℕ ↦ ((j + k : ℕ) : ℝ) ^ (-s)) (hurwitzZetaTail s k) := by
    rw [hurwitzZetaTail_of_gt hs hk]
    exact (summable_nat_add_rpow_neg hs k).hasSum
  have hpref : ∑ i ∈ Finset.range k, (if k ≤ i then (i : ℝ) ^ (-s) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi))
  have hshift :
      HasSum (fun j : ℕ ↦ if k ≤ j + k then ((j + k : ℕ) : ℝ) ^ (-s) else 0)
        (hurwitzZetaTail s k) := by
    refine hsum.congr_fun fun j ↦ ?_
    rw [ite_eq_left (Nat.le_add_left k j)]
  have hadd := (hasSum_nat_add_iff (f := fun n : ℕ ↦ if k ≤ n then (n : ℝ) ^ (-s) else 0) k).mp
    hshift
  rwa [hpref, add_zero] at hadd

private lemma rpow_neg_step_bounds {s : ℝ} (hs : 1 < s) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ ((m : ℝ) ^ (1 - s) - ((m + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ∧
      ((m : ℝ) ^ (1 - s) - ((m + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ≤ (m : ℝ) ^ (-s) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs.ne'
  let g : ℝ → ℝ := fun x ↦ x ^ (1 - s) / (s - 1)
  have hg_cont : ContinuousOn g (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
    intro x hx
    have hx_ne : x ≠ 0 := (hm_pos.trans_le hx.1).ne'
    exact ((_root_.Real.continuousAt_rpow_const x (1 -
      s) (Or.inl hx_ne)).div_const _).continuousWithinAt
  have hg_deriv : ∀ x ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1), HasDerivAt g (-(x ^ (-s))) x := by
    intro x hx
    have hx_ne : x ≠ 0 := (hm_pos.trans hx.1).ne'
    have hdr := (_root_.Real.hasDerivAt_rpow_const (x := x) (p :=
      1 - s) (Or.inl hx_ne)).div_const (s - 1)
    have hval : (1 - s) * x ^ ((1 - s) - 1) / (s - 1) = -(x ^ (-s)) := by
      rw [show (1 - s) - 1 = -s by ring, show (1 - s) = -(s - 1) by ring]
      field_simp [hs1_ne]
    rwa [hval] at hdr
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ -(x ^ (-s)))
    (by linarith : (m : ℝ) < (m : ℝ) + 1) hg_cont hg_deriv
  have hc_pos : 0 < c := hm_pos.trans hc_mem.1
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hslope : c ^ (-s) = ((m : ℝ) ^ (1 - s) - ((m + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
    have hdenom : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
    rw [hdenom, div_one] at hc_eq
    have hneg : c ^ (-s) = -(g ((m : ℝ) + 1) - g (m : ℝ)) := by linarith
    rw [hneg]
    dsimp [g]
    push_cast
    ring
  rw [← hslope]
  have h_le_m : c ^ (-s) ≤ (m : ℝ) ^ (-s) :=
    _root_.Real.rpow_le_rpow_of_nonpos hm_pos hc_mem.1.le (by linarith)
  have hm1_le_c : ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ c ^ (-s) := by
    push_cast
    exact _root_.Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
  exact ⟨hm1_le_c, h_le_m⟩

/-- Two-sided power sandwich bounds for `PaperLib.Real.hurwitzZetaTail s k` when `1 < s` and
`1 ≤ k`: `k^(1-s)/(s-1) ≤ hurwitzZetaTail s k ≤ k^(-s) + k^(1-s)/(s-1) ≤ (s/(s-1)) * k^(1-s)`.
-/
theorem hurwitzZetaTail_bounds {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (1 - s) / (s - 1) ≤ hurwitzZetaTail s k ∧
      hurwitzZetaTail s k ≤ (k : ℝ) ^ (-s) + (k : ℝ) ^ (1 - s) / (s - 1) ∧
      hurwitzZetaTail s k ≤ (s / (s - 1)) * (k : ℝ) ^ (1 - s) := by
  have hs1_pos : 0 < s - 1 := sub_pos.mpr hs
  have hsum := summable_nat_add_rpow_neg hs k
  have htend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, ((j + k : ℕ) : ℝ) ^ (-s)) atTop
      (𝓝 (hurwitzZetaTail s k)) := by
    rw [hurwitzZetaTail_of_gt hs hk]
    exact hsum.hasSum.tendsto_sum_nat
  have htail_zero : Tendsto (fun N : ℕ ↦ ((N + k : ℕ) : ℝ) ^ (1 - s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((N + k : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_add] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun x : ℝ ↦ x ^ (-(s - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hs1_pos
    simpa only [Function.comp_def, neg_sub] using h2.comp h1
  have hlow_N : ∀ N : ℕ,
      ((k : ℝ) ^ (1 - s) - ((N + k : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ≤
        ∑ j ∈ Finset.range N, ((j + k : ℕ) : ℝ) ^ (-s) := by
    intro N
    have htel : ∑ j ∈ Finset.range N,
        (((j + k : ℕ) : ℝ) ^ (1 - s) - ((j + 1 + k : ℕ) : ℝ) ^ (1 - s)) =
        (k : ℝ) ^ (1 - s) - ((N + k : ℕ) : ℝ) ^ (1 - s) := by
      have hsub := Finset.sum_range_sub' (fun j : ℕ ↦ ((j + k : ℕ) : ℝ) ^ (1 - s)) N
      simpa only [zero_add, Nat.add_right_comm] using hsub
    rw [← htel, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hstep := (rpow_neg_step_bounds hs (by omega : 1 ≤ j + k)).2
    rwa [show j + k + 1 = j + 1 + k by omega] at hstep
  have hlow_tend : Tendsto (fun N : ℕ ↦ ((k : ℝ) ^ (1 - s) - ((N + k : ℕ) : ℝ) ^ (1 - s)) / (s - 1))
      atTop (𝓝 ((k : ℝ) ^ (1 - s) / (s - 1))) := by
    simpa only [sub_zero] using ((tendsto_const_nhds.sub htail_zero).div_const (s - 1))
  have hlow : (k : ℝ) ^ (1 - s) / (s - 1) ≤ hurwitzZetaTail s k :=
    le_of_tendsto_of_tendsto hlow_tend htend (Eventually.of_forall hlow_N)
  have hupp_N : ∀ N : ℕ,
      ∑ j ∈ Finset.range (N + 1), ((j + k : ℕ) : ℝ) ^ (-s) ≤
        (k : ℝ) ^ (-s) + (k : ℝ) ^ (1 - s) / (s - 1) := by
    intro N
    rw [Finset.sum_range_succ']
    simp only [zero_add, add_comm _ ((k : ℝ) ^ (-s))]
    refine add_le_add le_rfl ?_
    have htel : ∑ j ∈ Finset.range N,
        (((j + k : ℕ) : ℝ) ^ (1 - s) - ((j + 1 + k : ℕ) : ℝ) ^ (1 - s)) =
        (k : ℝ) ^ (1 - s) - ((N + k : ℕ) : ℝ) ^ (1 - s) := by
      have hsub := Finset.sum_range_sub' (fun j : ℕ ↦ ((j + k : ℕ) : ℝ) ^ (1 - s)) N
      simpa only [zero_add, Nat.add_right_comm] using hsub
    have hsum_le : ∑ j ∈ Finset.range N, ((j + 1 + k : ℕ) : ℝ) ^ (-s) ≤
        ((k : ℝ) ^ (1 - s) - ((N + k : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
      rw [← htel, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hstep := (rpow_neg_step_bounds hs (by omega : 1 ≤ j + k)).1
      rwa [show j + k + 1 = j + 1 + k by omega] at hstep
    refine hsum_le.trans (div_le_div_of_nonneg_right ?_ hs1_pos.le)
    linarith [_root_.Real.rpow_nonneg (Nat.cast_nonneg (N + k)) (1 - s)]
  have hupp : hurwitzZetaTail s k ≤ (k : ℝ) ^ (-s) + (k : ℝ) ^ (1 - s) / (s - 1) :=
    le_of_tendsto (htend.comp (tendsto_add_atTop_nat 1)) (Eventually.of_forall hupp_N)
  have hpow_le : (k : ℝ) ^ (-s) ≤ (k : ℝ) ^ (1 - s) :=
    _root_.Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by linarith)
  have hthird : hurwitzZetaTail s k ≤ (s / (s - 1)) * (k : ℝ) ^ (1 - s) := by
    calc
      hurwitzZetaTail s k
        ≤ (k : ℝ) ^ (-s) + (k : ℝ) ^ (1 - s) / (s - 1) := hupp
      _ ≤ (k : ℝ) ^ (1 - s) + (k : ℝ) ^ (1 - s) / (s - 1) := add_le_add hpow_le le_rfl
      _ = (s / (s - 1)) * (k : ℝ) ^ (1 - s) := by field_simp [hs1_pos.ne']; ring
  exact ⟨hlow, hupp, hthird⟩

end PaperLib.Real

/-! ### Hurwitz power-law truncation measure and coupled debiased estimator -/

namespace PaperLib.ProbabilityTheory

open Filter MeasureTheory _root_.ProbabilityTheory Set

/-- The `(s, k)`-Hurwitz power-law truncation probability measure on `ℕ`, assigning mass
`n^(-s) / PaperLib.Real.hurwitzZetaTail s k` to `n ≥ k` when `1 < s` and `1 ≤
  k`, and `0` otherwise. -/
noncomputable def hurwitzZetaMeasure (s : ℝ) (k : ℕ) : MeasureTheory.Measure ℕ :=
  if 1 < s ∧ 1 ≤ k then
    MeasureTheory.Measure.sum (fun n : ℕ ↦
      (if k ≤ n then ENNReal.ofReal ((n : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k) else 0) •
        MeasureTheory.Measure.dirac n)
  else 0

/-- Definitional expansion of `PaperLib.ProbabilityTheory.hurwitzZetaMeasure`. -/
lemma hurwitzZetaMeasure_def (s : ℝ) (k : ℕ) :
    hurwitzZetaMeasure s k =
      if 1 < s ∧ 1 ≤ k then
        MeasureTheory.Measure.sum (fun n : ℕ ↦
          (if k ≤ n then
            ENNReal.ofReal ((n : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k)
          else 0) •
            MeasureTheory.Measure.dirac n)
      else 0 := by
  rfl

/-- `PaperLib.ProbabilityTheory.hurwitzZetaMeasure s k` is the zero measure when `s ≤ 1`. -/
@[simp]
lemma hurwitzZetaMeasure_of_le_one {s : ℝ} (hs : s ≤ 1) (k : ℕ) :
    hurwitzZetaMeasure s k = 0 := by
  rw [hurwitzZetaMeasure_def, ite_eq_right (fun h ↦ not_lt_of_ge hs h.1)]

/-- `PaperLib.ProbabilityTheory.hurwitzZetaMeasure s 0` is the zero measure. -/
@[simp]
lemma hurwitzZetaMeasure_zero_right (s : ℝ) : hurwitzZetaMeasure s 0 = 0 := by
  rw [hurwitzZetaMeasure_def, ite_eq_right (fun h ↦ Nat.not_succ_le_zero 0 h.2)]

/-- For `1 < s` and `1 ≤ k`, `PaperLib.ProbabilityTheory.hurwitzZetaMeasure s k` is a
probability measure on `ℕ`. -/
theorem isProbabilityMeasure_hurwitzZetaMeasure {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) :
    MeasureTheory.IsProbabilityMeasure (hurwitzZetaMeasure s k) := by
  constructor
  rw [hurwitzZetaMeasure_def, ite_eq_left ⟨hs, hk⟩, Measure.sum_apply _ MeasurableSet.univ]
  have hz_pos : 0 < PaperLib.Real.hurwitzZetaTail s k := PaperLib.Real.hurwitzZetaTail_pos hs hk
  have hsum : HasSum (fun n : ℕ ↦ if k ≤
    n then (n : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k else 0)
      1 := by
    have hdiv :=
      (PaperLib.Real.hasSum_hurwitzZetaTail_Ici hs hk).div_const (PaperLib.Real.hurwitzZetaTail s k)
    rw [div_self hz_pos.ne'] at hdiv
    refine hdiv.congr_fun fun n ↦ ?_
    split_ifs <;> simp
  have hnonneg : ∀ n : ℕ, 0 ≤ if k ≤
    n then (n : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k else 0 := by
    intro n; split_ifs <;> positivity
  have htsum_eq :
      (∑' n : ℕ, if k ≤
        n then ENNReal.ofReal ((n : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k) else 0) =
        ENNReal.ofReal
          (∑' n : ℕ, if k ≤ n then (n : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k else 0) := by
    have hcongr :
        (fun n : ℕ ↦
          if k ≤ n then ENNReal.ofReal ((n : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k)
          else 0) =
        fun n ↦
          ENNReal.ofReal (if k ≤
            n then (n : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k else 0) := by
      funext n; split_ifs <;> simp
    rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable]
  have hterm :
      (∑' n : ℕ,
        ((if k ≤ n then ENNReal.ofReal ((n : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k)
          else 0) •
          Measure.dirac n) Set.univ) =
      ∑' n : ℕ,
        if k ≤ n then ENNReal.ofReal ((n : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k)
        else 0 := by
    refine tsum_congr fun n ↦ ?_
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [hterm, htsum_eq, hsum.tsum_eq, ENNReal.ofReal_one]

/-- Singleton probability mass of `PaperLib.ProbabilityTheory.hurwitzZetaMeasure s k` for
`1 < s` and `1 ≤ k`. -/
theorem hurwitzZetaMeasure_real_singleton {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (hurwitzZetaMeasure s k).real {n} =
      if k ≤ n then (n : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k else 0 := by
  rw [measureReal_def, hurwitzZetaMeasure_def, ite_eq_left ⟨hs, hk⟩,
    Measure.sum_smul_dirac_singleton]
  have hz_pos : 0 < PaperLib.Real.hurwitzZetaTail s k := PaperLib.Real.hurwitzZetaTail_pos hs hk
  split_ifs with hkn
  · exact ENNReal.toReal_ofReal (by positivity)
  · simp

/-- Survival probability `(hurwitzZetaMeasure s k).real (Set.Ici n)` for `1 < s` and `1 ≤ k ≤ n`. -/
theorem hurwitzZetaMeasure_real_Ici {s : ℝ} (hs : 1 < s) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (hurwitzZetaMeasure s k).real (Set.Ici n) =
      PaperLib.Real.hurwitzZetaTail s n / PaperLib.Real.hurwitzZetaTail s k := by
  have hz_pos : 0 < PaperLib.Real.hurwitzZetaTail s k := PaperLib.Real.hurwitzZetaTail_pos hs hk
  have hn_ge : 1 ≤ n := hk.trans hkn
  have hsum :
      HasSum (fun m : ℕ ↦ if n ≤ m then (m : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k else 0)
        (PaperLib.Real.hurwitzZetaTail s n / PaperLib.Real.hurwitzZetaTail s k) := by
    have hdiv :=
      (PaperLib.Real.hasSum_hurwitzZetaTail_Ici hs hn_ge).div_const
        (PaperLib.Real.hurwitzZetaTail s k)
    refine hdiv.congr_fun fun m ↦ ?_
    split_ifs <;> simp
  have hnonneg :
      ∀ m : ℕ, 0 ≤ if n ≤ m then (m : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k else 0 := by
    intro m; split_ifs <;> positivity
  have hmeas_eq :
      (hurwitzZetaMeasure s k) (Set.Ici n) =
        ENNReal.ofReal (PaperLib.Real.hurwitzZetaTail s n / PaperLib.Real.hurwitzZetaTail s k) := by
    rw [hurwitzZetaMeasure_def, ite_eq_left ⟨hs, hk⟩, Measure.sum_apply _ measurableSet_Ici]
    have hterm :
        (fun m : ℕ ↦
          ((if k ≤ m then ENNReal.ofReal ((m : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k)
            else 0) •
            Measure.dirac m) (Set.Ici n)) =
          fun m : ℕ ↦ ENNReal.ofReal
            (if n ≤ m then (m : ℝ) ^ (-s) / PaperLib.Real.hurwitzZetaTail s k else 0) := by
      funext m
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici,
        Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
      by_cases hnm : n ≤ m
      · simp only [hnm, hkn.trans hnm, ↓reduceIte, mul_one]
      · simp only [hnm, ↓reduceIte, mul_zero, ENNReal.ofReal_zero]
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq]
  rw [measureReal_def, hmeas_eq, ENNReal.toReal_ofReal]
  exact div_nonneg (PaperLib.Real.hurwitzZetaTail_pos hs hn_ge).le hz_pos.le

/-- Survival probability at the truncation threshold `k` equals `1` for `1 < s` and `1 ≤ k`. -/
@[simp]
lemma hurwitzZetaMeasure_real_Ici_self {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) :
    (hurwitzZetaMeasure s k).real (Set.Ici k) = 1 := by
  rw [hurwitzZetaMeasure_real_Ici hs hk le_rfl,
    div_self (PaperLib.Real.hurwitzZetaTail_pos hs hk).ne']

/-- Positivity of the survival probability `(hurwitzZetaMeasure s k).real (Set.Ici n)` for `1 < s`
and `1 ≤ k ≤ n`. -/
theorem hurwitzZetaMeasure_real_Ici_pos {s : ℝ} (hs : 1 < s) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < (hurwitzZetaMeasure s k).real (Set.Ici n) := by
  rw [hurwitzZetaMeasure_real_Ici hs hk hkn]
  exact div_pos (PaperLib.Real.hurwitzZetaTail_pos hs (hk.trans hkn))
    (PaperLib.Real.hurwitzZetaTail_pos hs hk)

/-- Any random variable with law `PaperLib.ProbabilityTheory.hurwitzZetaMeasure s k` (`1 < s`,
`1 ≤ k`) is almost surely at least `k`. -/
theorem ae_le_of_hasLaw_hurwitzZetaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {L : Ω → ℕ} {s : ℝ} {k : ℕ} (hs : 1 < s) (hk : 1 ≤ k)
    (hL : HasLaw L (hurwitzZetaMeasure s k) P) : ∀ᵐ ω ∂P, k ≤ L ω := by
  rw [hL.ae_iff Measurable.of_discrete, ae_iff, hurwitzZetaMeasure_def, ite_eq_left ⟨hs, hk⟩,
    Measure.sum_apply _ (measurableSet_setOfPred.mpr Measurable.of_discrete), tsum_eq_zero_iff]
  intro n
  by_cases hkn : k ≤ n
  · simp [Measure.dirac_apply' _ (measurableSet_setOfPred.mpr Measurable.of_discrete), hkn]
  · simp [hkn]

/-- The coupled Rhee–Glynn hypergeometric debiasing estimator `ψ_a(s, k; L, S)` associated with a
triangular array `a`, Hurwitz exponent `s`, truncation offset `k`, sample size `L`, and head count
`S`. -/
noncomputable def debiasedBernsteinEstimator (a : ℕ → ℕ → ℝ) (s : ℝ) (k L S : ℕ) : ℝ :=
  hypergeomLift a L (k - 1) S +
    ∑ n ∈ Finset.Icc k L,
      (hypergeomLift a L n S - hypergeomLift a L (n - 1) S) /
        (hurwitzZetaMeasure s k).real (Set.Ici n)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator`. -/
lemma debiasedBernsteinEstimator_def (a : ℕ → ℕ → ℝ) (s : ℝ) (k L S : ℕ) :
    debiasedBernsteinEstimator a s k L S =
      hypergeomLift a L (k - 1) S +
        ∑ n ∈ Finset.Icc k L,
          (hypergeomLift a L n S - hypergeomLift a L (n - 1) S) /
            (hurwitzZetaMeasure s k).real (Set.Ici n) := by
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator` at the base horizon
`L = k` recovers `a k S` for `1 < s`, `1 ≤ k`, and `S ≤ k`. -/
theorem debiasedBernsteinEstimator_at_base (a : ℕ → ℕ → ℝ) {s : ℝ} (hs : 1 < s) {k S : ℕ}
    (hk : 1 ≤ k) (hSk : S ≤ k) :
    debiasedBernsteinEstimator a s k k S = a k S := by
  rw [debiasedBernsteinEstimator_def, Finset.Icc_self, Finset.sum_singleton,
    hurwitzZetaMeasure_real_Ici_self hs hk, div_one, hypergeomLift_self hSk]
  ring

/-- Dual involution identity for `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator`: replacing
`b` by `1 - b` transforms the estimator into `1 - debiasedBernsteinEstimator b s k L S` whenever
`k ≤ L` and `S ≤ L`. -/
theorem debiasedBernsteinEstimator_one_sub (b : ℕ → ℕ → ℝ) {s : ℝ} {k L S : ℕ}
    (hkL : k ≤ L) (hSL : S ≤ L) :
    debiasedBernsteinEstimator (fun n j ↦ 1 - b n j) s k L S =
      1 - debiasedBernsteinEstimator b s k L S := by
  rw [debiasedBernsteinEstimator_def, debiasedBernsteinEstimator_def,
    hypergeomLift_one_sub b ((Nat.sub_le k 1).trans hkL) hSL]
  have hsum :
      ∑ n ∈ Finset.Icc k L,
        (hypergeomLift (fun n' j ↦ 1 - b n' j) L n S -
            hypergeomLift (fun n' j ↦ 1 - b n' j) L (n - 1) S) /
          (hurwitzZetaMeasure s k).real (Set.Ici n) =
      -∑ n ∈ Finset.Icc k L,
        (hypergeomLift b L n S - hypergeomLift b L (n - 1) S) /
          (hurwitzZetaMeasure s k).real (Set.Ici n) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_mem := Finset.mem_Icc.mp hn
    rw [hypergeomLift_one_sub b hn_mem.2 hSL,
      hypergeomLift_one_sub b (Nat.le_trans (Nat.sub_le n 1) hn_mem.2) hSL]
    ring
  rw [hsum]
  ring

/-- Nonnegativity of `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator` for any lower
Bernstein ladder `a`, `1 < s`, `1 ≤ k ≤ L`, and `S ≤ L`. -/
theorem debiasedBernsteinEstimator_nonneg {a : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (ha : IsLowerBernsteinLadder a f) {s : ℝ} (hs : 1 < s) {k L S : ℕ} (hk : 1 ≤ k) (hkL : k ≤ L)
    (hSL : S ≤ L) :
    0 ≤ debiasedBernsteinEstimator a s k L S := by
  rw [debiasedBernsteinEstimator_def]
  have hbase : 0 ≤ hypergeomLift a L (k - 1) S :=
    hypergeomLift_nonneg (by omega) hSL fun i hi ↦ (ha.1 (k - 1) i hi).1
  have hsum : 0 ≤ ∑ n ∈ Finset.Icc k L,
      (hypergeomLift a L n S - hypergeomLift a L (n - 1) S) /
        (hurwitzZetaMeasure s k).real (Set.Ici n) := by
    refine Finset.sum_nonneg fun n hn ↦ ?_
    have hn_mem := Finset.mem_Icc.mp hn
    have hnum := ha.hypergeomLift_sub_nonneg (hk.trans hn_mem.1) hn_mem.2 hSL
    have hden := hurwitzZetaMeasure_real_Ici_pos hs hk hn_mem.1
    exact div_nonneg hnum hden.le
  exact add_nonneg hbase hsum

private lemma isLowerBernsteinLadder_one_sub {b : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (hb : IsUpperBernsteinLadder b f) :
    IsLowerBernsteinLadder (fun n j ↦ 1 - b n j) (fun x ↦ 1 - f x) := by
  refine (isLowerBernsteinLadder_def _ _).mpr ⟨?_, ?_, ?_⟩
  · intro n j hj
    have hmem := hb.1 n j hj
    exact ⟨sub_nonneg.mpr hmem.2, sub_le_self 1 hmem.1⟩
  · intro m n j hmn hjn
    rw [hypergeomLift_one_sub b hmn hjn]
    exact sub_le_sub_left (hb.2.1 m n j hmn hjn) 1
  · intro x hx
    have hlim := tendsto_const_nhds (x := (1 : ℝ)).sub (hb.2.2 x hx)
    refine hlim.congr fun n ↦ ?_
    rw [bernsteinCoeffPoly_fun_sub, bernsteinCoeffPoly_const]

/-- Upper bound `≤ 1` for `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator` of any upper
Bernstein ladder `b`, `1 < s`, `1 ≤ k ≤ L`, and `S ≤ L`. -/
theorem debiasedBernsteinEstimator_le_one {b : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (hb : IsUpperBernsteinLadder b f) {s : ℝ} (hs : 1 < s) {k L S : ℕ} (hk : 1 ≤ k) (hkL : k ≤ L)
    (hSL : S ≤ L) :
    debiasedBernsteinEstimator b s k L S ≤ 1 := by
  have hnonneg :=
    debiasedBernsteinEstimator_nonneg (isLowerBernsteinLadder_one_sub hb) hs hk hkL hSL
  rw [debiasedBernsteinEstimator_one_sub b hkL hSL] at hnonneg
  linarith

private lemma measurable_prod_nat_apply {β : Type*} [MeasurableSpace β]
    (f : ℕ → (ℕ → ℕ) → β) (hf : ∀ m : ℕ, Measurable (f m)) :
    Measurable (fun p : ℕ × (ℕ → ℕ) ↦ f p.1 p.2) := by
  intro s hs
  have heq : (fun p : ℕ × (ℕ → ℕ) ↦ f p.1 p.2) ⁻¹' s =
      ⋃ m : ℕ, (({m} : Set ℕ) ×ˢ ((f m) ⁻¹' s)) := by
    ext ⟨m, x⟩
    simp [Set.mem_iUnion, Set.mem_prod]
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod (hf m hs)

private lemma ae_le_and_sum_le_of_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) {p : unitInterval}
    {L : Ω → ℕ} {X : ℕ → Ω → ℕ}
    (hX_law : ∀ i : ℕ, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 p) P)
    (hL_law : HasLaw L (hurwitzZetaMeasure s k) P) :
    ∀ᵐ ω ∂P, k ≤ L ω ∧ ∑ i ∈ Finset.range (L ω), X i ω ≤ L ω := by
  have hL_ae : ∀ᵐ ω ∂P, k ≤ L ω := ae_le_of_hasLaw_hurwitzZetaMeasure hs hk hL_law
  have hX_le_one : ∀ i : ℕ, ∀ᵐ ω ∂P, X i ω ≤ 1 := by
    intro i
    rw [(hX_law i).ae_iff (p := fun x : ℕ ↦ x ≤ 1) Measurable.of_discrete, ae_iff]
    simp [bernoulliMeasure_def]
  have hX_all : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ≤ 1 := ae_all_iff.mpr hX_le_one
  filter_upwards [hL_ae, hX_all] with ω hLω hXω
  refine ⟨hLω, ?_⟩
  calc
    ∑ i ∈ Finset.range (L ω), X i ω ≤ ∑ _i ∈ Finset.range (L ω), 1 :=
      Finset.sum_le_sum fun i _ ↦ hXω i
    _ = L ω := by simp

private lemma lintegral_ite_le_eq_tsum_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℝ} {k : ℕ}
    {p : unitInterval} {L : Ω → ℕ} {X : ℕ → Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 p) P)
    (hL_law : HasLaw L (hurwitzZetaMeasure s k) P)
    (hLX_indep : IndepFun L (fun ω i ↦ X i ω) P)
    (m₀ : ℕ) (g : ℕ → ℕ → ℝ) (hg_nonneg : ∀ m u, 0 ≤ g m u)
    (hg_int : ∀ m, Integrable (g m) (binomial m p)) :
    (∫⁻ ω, (if m₀ ≤ L ω then
        ENNReal.ofReal (g (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) else 0) ∂P) =
      ∑' m : ℕ, if m₀ ≤ m then
        (hurwitzZetaMeasure s k) {m} * ENNReal.ofReal (∫ u, g m u ∂(binomial m p))
      else 0 := by
  have hdecomp : ∀ ω : Ω,
      (if m₀ ≤ L ω then ENNReal.ofReal (g (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) else 0) =
      ∑' m : ℕ, if m₀ ≤ m then
        (if L ω = m then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (g m (∑ i ∈ Finset.range m, X i ω))
      else 0 := by
    intro ω
    rw [tsum_eq_single (L ω)]
    · by_cases hm : m₀ ≤ L ω <;> simp [hm]
    · intro m hm; split_ifs with hm₀ heq
      · exact False.elim (hm heq.symm)
      · simp
      · rfl
  simp_rw [hdecomp]
  have hae_m : ∀ m : ℕ, AEMeasurable (fun ω ↦ if m₀ ≤ m then
      (if L ω = m then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (g m (∑ i ∈ Finset.range m, X i ω)) else 0) P := by
    intro m; by_cases hm : m₀ ≤ m
    · simp only [hm, ↓reduceIte]
      have h1 : AEMeasurable (fun ω ↦ if L ω = m then (1 : ℝ≥0∞) else 0) P :=
        (Measurable.of_discrete
          (f := fun l : ℕ ↦ if l = m then (1 : ℝ≥0∞) else 0)).comp_aemeasurable
          hL_law.aemeasurable
      have hS_ae : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) P :=
        Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX_law i).aemeasurable
      have h2 : AEMeasurable (fun ω ↦ ENNReal.ofReal (g m (∑ i ∈ Finset.range m, X i ω))) P :=
        (Measurable.of_discrete (f := fun u : ℕ ↦ ENNReal.ofReal (g m u))).comp_aemeasurable hS_ae
      exact h1.mul h2
    · simp only [hm, ↓reduceIte]; exact aemeasurable_const
  rw [lintegral_tsum hae_m]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m₀ ≤ m
  · simp only [hm, ↓reduceIte]
    let Sm : Ω → ℕ := fun ω ↦ ∑ i ∈ Finset.range m, X i ω
    have hL_indep_Sm : IndepFun L Sm P := hLX_indep.comp measurable_id
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    let f₁ : ℕ → ℝ≥0∞ := fun l ↦ if l = m then 1 else 0
    let f₂ : ℕ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (g m u)
    have hind_factor : IndepFun (fun ω ↦ f₁ (L ω)) (fun ω ↦ f₂ (Sm ω)) P :=
      hL_indep_Sm.comp (Measurable.of_discrete (f := f₁)) (Measurable.of_discrete (f := f₂))
    have h1_ae : AEMeasurable (fun ω ↦ f₁ (L ω)) P :=
      (Measurable.of_discrete (f := f₁)).comp_aemeasurable hL_law.aemeasurable
    have hSm_law : HasLaw Sm (binomial m p) P := by
      have hX_fin : iIndepFun (fun i : Fin m ↦ X i.1) P := hX_indep.precomp Fin.val_injective
      have hbin := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hX_fin fun i ↦ hX_law i.1
      rw [Fintype.card_fin] at hbin
      rwa [show (fun ω ↦ ∑ i : Fin m, X i.1 ω) = Sm from
        funext fun ω ↦ Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) m] at hbin
    have h2_ae : AEMeasurable (fun ω ↦ f₂ (Sm ω)) P :=
      (Measurable.of_discrete (f := f₂)).comp_aemeasurable hSm_law.aemeasurable
    change (∫⁻ ω, f₁ (L ω) * f₂ (Sm ω) ∂P) = _
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' h1_ae h2_ae hind_factor]
    have hleft : (∫⁻ ω, f₁ (L ω) ∂P) = (hurwitzZetaMeasure s k) {m} := by
      rw [hL_law.lintegral_comp (Measurable.of_discrete (f := f₁)).aemeasurable,
        show f₁ = ({m} : Set ℕ).indicator 1 from funext fun l ↦ by simp [f₁, Set.indicator_apply,
          eq_comm], lintegral_indicator_one (measurableSet_singleton m)]
    have hright : (∫⁻ ω, f₂ (Sm ω) ∂P) = ENNReal.ofReal (∫ u, g m u ∂(binomial m p)) := by
      rw [hSm_law.lintegral_comp (Measurable.of_discrete (f := f₂)).aemeasurable]
      exact (ofReal_integral_eq_lintegral_ofReal (hg_int m) (ae_of_all _ (hg_nonneg m))).symm
    rw [hleft, hright]
  · simp [hm]

private lemma tsum_singleton_ite_ge {s : ℝ} (hs : 1 < s) {k n : ℕ} (hk : 1 ≤ k) :
    (∑' m : ℕ, if n ≤ m then (hurwitzZetaMeasure s k) {m} else 0) =
      (hurwitzZetaMeasure s k) (Set.Ici n) := by
  have : IsProbabilityMeasure (hurwitzZetaMeasure s k) :=
    isProbabilityMeasure_hurwitzZetaMeasure hs hk
  rw [← Measure.tsum_indicator_apply_singleton (hurwitzZetaMeasure s k) (Set.Ici n)
    measurableSet_Ici]
  refine tsum_congr fun m ↦ ?_
  simp [Set.indicator_apply]

/-- Unbiasedness and integrability of `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator` for
any lower Bernstein ladder `a`: when `L ~ hurwitzZetaMeasure s k` and `X` is an i.i.d. `Ber(p)`
sequence independent of `L`, the estimator is almost surely nonnegative, integrable, and has
expectation `f p`. -/
theorem debiasedBernsteinEstimator_lower_unbiased
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {a : ℕ → ℕ → ℝ} {f : ℝ → ℝ} (ha : IsLowerBernsteinLadder a f)
    {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) {p : unitInterval}
    {L : Ω → ℕ} {X : ℕ → Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 p) P)
    (hL_law : HasLaw L (hurwitzZetaMeasure s k) P)
    (hLX_indep : IndepFun L (fun ω i ↦ X i ω) P) :
    (∀ᵐ ω ∂P, 0 ≤ debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) ∧
      MeasureTheory.Integrable
        (fun ω ↦ debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) P ∧
      (∫ ω, debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω) ∂P) =
        f (p : ℝ) := by
  have : IsProbabilityMeasure (hurwitzZetaMeasure s k) :=
    isProbabilityMeasure_hurwitzZetaMeasure hs hk
  let ψ : Ω → ℝ := fun ω ↦ debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)
  have hsupport : ∀ᵐ ω ∂P, k ≤ L ω ∧ ∑ i ∈ Finset.range (L ω), X i ω ≤ L ω :=
    ae_le_and_sum_le_of_bernoulli hs hk hX_law hL_law
  have hψ_nonneg : ∀ᵐ ω ∂P, 0 ≤ ψ ω :=
    hsupport.mono fun _ ⟨hLω, hSω⟩ ↦ debiasedBernsteinEstimator_nonneg ha hs hk hLω hSω
  have hLX_ae : AEMeasurable (fun ω ↦ (L ω, fun i ↦ X i ω)) P :=
    hL_law.aemeasurable.prodMk (aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable)
  have hψ_meas_prod : Measurable (fun q : ℕ × (ℕ → ℕ) ↦
      debiasedBernsteinEstimator a s k q.1 (∑ i ∈ Finset.range q.1, q.2 i)) :=
    measurable_prod_nat_apply (fun m x ↦ debiasedBernsteinEstimator a s k m
      (∑ i ∈ Finset.range m, x i)) fun m ↦
      (Measurable.of_discrete (f := fun S : ℕ ↦ debiasedBernsteinEstimator a s k m S)).comp
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have hψ_ae : AEMeasurable ψ P := hψ_meas_prod.comp_aemeasurable hLX_ae
  let Z_base : Ω → ℝ≥0∞ := fun ω ↦ if k ≤ L ω then
    ENNReal.ofReal (hypergeomLift a (L ω) (k - 1) (∑ i ∈ Finset.range (L ω), X i ω)) else 0
  let Z_step : ℕ → Ω → ℝ≥0∞ := fun r ω ↦ if k + r ≤ L ω then
    ENNReal.ofReal ((hypergeomLift a (L ω) (k + r) (∑ i ∈ Finset.range (L ω), X i ω) -
      hypergeomLift a (L ω) (k + r - 1) (∑ i ∈ Finset.range (L ω), X i ω)) /
      (hurwitzZetaMeasure s k).real (Set.Ici (k + r))) else 0
  have hψ_expand :
      (fun ω ↦ ENNReal.ofReal (ψ ω)) =ᵐ[P] fun ω ↦ Z_base ω + ∑' r : ℕ, Z_step r ω := by
    filter_upwards [hsupport] with ω ⟨hLω, hSω⟩
    have hbase_nn : 0 ≤ hypergeomLift a (L ω) (k - 1) (∑ i ∈ Finset.range (L ω), X i ω) :=
      hypergeomLift_nonneg (by omega) hSω fun i hi ↦ (ha.1 (k - 1) i hi).1
    have hterm_nn : ∀ r : ℕ, k + r ≤ L ω →
        0 ≤ (hypergeomLift a (L ω) (k + r) (∑ i ∈ Finset.range (L ω), X i ω) -
          hypergeomLift a (L ω) (k + r - 1) (∑ i ∈ Finset.range (L ω), X i ω)) /
          (hurwitzZetaMeasure s k).real (Set.Ici (k + r)) := fun r hr ↦
      div_nonneg (ha.hypergeomLift_sub_nonneg (by omega) hr hSω)
        (hurwitzZetaMeasure_real_Ici_pos hs hk (by omega)).le
    have hsum_fin :
        (∑ n ∈ Finset.Icc k (L ω),
          (hypergeomLift a (L ω) n (∑ i ∈ Finset.range (L ω), X i ω) -
            hypergeomLift a (L ω) (n - 1) (∑ i ∈ Finset.range (L ω), X i ω)) /
            (hurwitzZetaMeasure s k).real (Set.Ici n)) =
        ∑ r ∈ Finset.range (L ω - k + 1),
          (hypergeomLift a (L ω) (k + r) (∑ i ∈ Finset.range (L ω), X i ω) -
            hypergeomLift a (L ω) (k + r - 1) (∑ i ∈ Finset.range (L ω), X i ω)) /
            (hurwitzZetaMeasure s k).real (Set.Ici (k + r)) := by
      refine Finset.sum_bij (fun n _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro n hn; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega)
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 := (Finset.mem_Icc.mp hn₁).1; have h2 := (Finset.mem_Icc.mp hn₂).1; omega
      · intro r hr; have := Finset.mem_range.mp hr
        exact ⟨k + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; rw [Nat.add_sub_of_le (Finset.mem_Icc.mp hn).1]
    have htsum_step :
        (∑' r : ℕ, Z_step r ω) =
          ENNReal.ofReal (∑ r ∈ Finset.range (L ω - k + 1),
            (hypergeomLift a (L ω) (k + r) (∑ i ∈ Finset.range (L ω), X i ω) -
              hypergeomLift a (L ω) (k + r - 1) (∑ i ∈ Finset.range (L ω), X i ω)) /
              (hurwitzZetaMeasure s k).real (Set.Ici (k + r))) := by
      rw [tsum_eq_sum (s := Finset.range (L ω - k + 1))]
      · rw [ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_lt := Finset.mem_range.mp hr; dsimp [Z_step]; rw [ite_eq_left (by omega)]
        · intro r hr; exact hterm_nn r (by have := Finset.mem_range.mp hr; omega)
      · intro r hr; dsimp [Z_step]; rw [ite_eq_right (by rw [Finset.mem_range] at hr; omega)]
    dsimp only [ψ]
    rw [debiasedBernsteinEstimator_def, hsum_fin,
      ENNReal.ofReal_add hbase_nn (Finset.sum_nonneg fun r hr ↦
        hterm_nn r (by have := Finset.mem_range.mp hr; omega)), ← htsum_step]
    dsimp [Z_base]; rw [ite_eq_left hLω]
  have hmeas_fn : ∀ g : ℕ → ℕ → ℝ≥0∞,
      AEMeasurable (fun ω ↦ g (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) P := fun g ↦
    (measurable_prod_nat_apply (fun m x ↦ g m (∑ i ∈ Finset.range m, x i)) fun m ↦
      (Measurable.of_discrete (f := fun S : ℕ ↦ g m S)).comp
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)).comp_aemeasurable hLX_ae
  have hZ_base_ae : AEMeasurable Z_base P :=
    hmeas_fn fun m S ↦ if k ≤ m then ENNReal.ofReal (hypergeomLift a m (k - 1) S) else 0
  have hZ_step_ae : ∀ r : ℕ, AEMeasurable (Z_step r) P := fun r ↦
    hmeas_fn fun m S ↦ if k + r ≤ m then
      ENNReal.ofReal ((hypergeomLift a m (k + r) S - hypergeomLift a m (k + r - 1) S) /
        (hurwitzZetaMeasure s k).real (Set.Ici (k + r))) else 0
  have hint_lift : ∀ m r : ℕ, r ≤ m → Integrable (hypergeomLift a m r) (binomial m p) := by
    intro m r hrm
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ ?_)
    by_cases hum : u ≤ m
    · have hm := hypergeomLift_mem_Icc hrm hum fun i hi ↦ ha.1 r i hi
      rw [_root_.Real.norm_of_nonneg hm.1]; exact hm.2
    · rw [hypergeomLift_def, ite_eq_right (fun h ↦ hum h.2), norm_zero]; exact zero_le_one
  let g_base : ℕ → ℕ → ℝ := fun m u ↦ if k ≤ m then hypergeomLift a m (k - 1) u else 0
  have hg_base_nn : ∀ m u, 0 ≤ g_base m u := by
    intro m u; dsimp [g_base]; split_ifs with hkm
    · by_cases hum : u ≤ m
      · exact hypergeomLift_nonneg (by omega) hum fun i hi ↦ (ha.1 (k - 1) i hi).1
      · rw [hypergeomLift_def, ite_eq_right (fun h ↦ hum h.2)]
    · exact le_rfl
  have hg_base_int : ∀ m, Integrable (g_base m) (binomial m p) := by
    intro m; dsimp [g_base]; split_ifs with hkm
    · exact hint_lift m (k - 1) (by omega)
    · exact integrable_zero _ _ _
  have hlint_base :
      (∫⁻ ω, Z_base ω ∂P) = ENNReal.ofReal (bernsteinCoeffPoly (a (k - 1)) (k - 1) (p : ℝ)) := by
    have hZ_eq : Z_base = fun ω ↦ if k ≤ L ω then
        ENNReal.ofReal (g_base (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) else 0 := by
      funext ω; dsimp [Z_base, g_base]; by_cases h : k ≤ L ω <;> simp [h]
    rw [hZ_eq, lintegral_ite_le_eq_tsum_binomial hX_indep hX_law hL_law hLX_indep k g_base
      hg_base_nn hg_base_int]
    have hterm : ∀ m : ℕ, (if k ≤ m then
        (hurwitzZetaMeasure s k) {m} * ENNReal.ofReal (∫ u, g_base m u ∂(binomial m p)) else 0) =
        (if k ≤ m then (hurwitzZetaMeasure s k) {m} else 0) *
          ENNReal.ofReal (bernsteinCoeffPoly (a (k - 1)) (k - 1) (p : ℝ)) := by
      intro m; split_ifs with hkm
      · have hg_eq : g_base m = hypergeomLift a m (k - 1) := by
          funext u; dsimp [g_base]; exact ite_eq_left hkm
        rw [hg_eq, integral_hypergeomLift_binomial a (by omega) p]
      · simp
    simp_rw [hterm, ENNReal.tsum_mul_right, tsum_singleton_ite_ge hs hk]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (hurwitzZetaMeasure s k) (Set.Ici k)),
      ← measureReal_def, hurwitzZetaMeasure_real_Ici_self hs hk, ENNReal.ofReal_one, one_mul]
  have hlint_step : ∀ r : ℕ,
      (∫⁻ ω, Z_step r ω ∂P) =
        ENNReal.ofReal (bernsteinCoeffPoly (a (k + r)) (k + r) (p : ℝ) -
          bernsteinCoeffPoly (a (k + r - 1)) (k + r - 1) (p : ℝ)) := by
    intro r; let n := k + r; let surv := (hurwitzZetaMeasure s k).real (Set.Ici n)
    have hsurv_pos : 0 < surv := hurwitzZetaMeasure_real_Ici_pos hs hk (by omega : k ≤ n)
    let g_step : ℕ → ℕ → ℝ := fun m u ↦
      if n ≤ m then (hypergeomLift a m n u - hypergeomLift a m (n - 1) u) / surv else 0
    have hg_step_nn : ∀ m u, 0 ≤ g_step m u := by
      intro m u; dsimp [g_step]; split_ifs with hnm
      · by_cases hum : u ≤ m
        · exact div_nonneg (ha.hypergeomLift_sub_nonneg (by omega) hnm hum) hsurv_pos.le
        · rw [hypergeomLift_def, ite_eq_right (fun h ↦ hum h.2), hypergeomLift_def,
            ite_eq_right (fun h ↦ hum h.2), sub_self, zero_div]
      · exact le_rfl
    have hg_step_int : ∀ m, Integrable (g_step m) (binomial m p) := by
      intro m; dsimp [g_step]; split_ifs with hnm
      · exact ((hint_lift m n hnm).sub (hint_lift m (n - 1) (by omega))).div_const surv
      · exact integrable_zero _ _ _
    have hZ_eq : Z_step r = fun ω ↦ if n ≤ L ω then
        ENNReal.ofReal (g_step (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) else 0 := by
      funext ω; dsimp [Z_step, g_step, n, surv]; by_cases h : k + r ≤ L ω <;> simp [h]
    rw [hZ_eq, lintegral_ite_le_eq_tsum_binomial hX_indep hX_law hL_law hLX_indep n g_step
      hg_step_nn hg_step_int]
    have hterm : ∀ m : ℕ, (if n ≤ m then
        (hurwitzZetaMeasure s k) {m} * ENNReal.ofReal (∫ u, g_step m u ∂(binomial m p)) else 0) =
        (if n ≤ m then (hurwitzZetaMeasure s k) {m} else 0) *
          ENNReal.ofReal ((bernsteinCoeffPoly (a n) n (p : ℝ) -
            bernsteinCoeffPoly (a (n - 1)) (n - 1) (p : ℝ)) / surv) := by
      intro m; split_ifs with hnm
      · have hg_eq : g_step m =
            fun u ↦ (hypergeomLift a m n u - hypergeomLift a m (n - 1) u) / surv := by
          funext u; dsimp [g_step]; exact ite_eq_left hnm
        rw [hg_eq, integral_div,
          integral_sub (hint_lift m n hnm) (hint_lift m (n - 1) (by omega)),
          integral_hypergeomLift_binomial a hnm p,
          integral_hypergeomLift_binomial a (by omega : n - 1 ≤ m) p]
      · simp
    simp_rw [hterm, ENNReal.tsum_mul_right, tsum_singleton_ite_ge hs hk]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (hurwitzZetaMeasure s k) (Set.Ici n)),
      ← measureReal_def]
    change ENNReal.ofReal surv * ENNReal.ofReal
      ((bernsteinCoeffPoly (a n) n (p : ℝ) -
        bernsteinCoeffPoly (a (n - 1)) (n - 1) (p : ℝ)) / surv) = _
    rw [← ENNReal.ofReal_mul hsurv_pos.le, mul_div_cancel₀ _ hsurv_pos.ne']
  have htel_hasSum :
      HasSum (fun r : ℕ ↦ bernsteinCoeffPoly (a (k + r)) (k + r) (p : ℝ) -
          bernsteinCoeffPoly (a (k + r - 1)) (k + r - 1) (p : ℝ))
        (f (p : ℝ) - bernsteinCoeffPoly (a (k - 1)) (k - 1) (p : ℝ)) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun r ↦
      sub_nonneg.mpr (ha.bernsteinCoeffPoly_mono p.2 (by omega : k + r - 1 ≤ k + r))) _).mpr ?_
    have hpart : ∀ N : ℕ,
        (∑ r ∈ Finset.range N, (bernsteinCoeffPoly (a (k + r)) (k + r) (p : ℝ) -
          bernsteinCoeffPoly (a (k + r - 1)) (k + r - 1) (p : ℝ))) =
        bernsteinCoeffPoly (a (k - 1 + N)) (k - 1 + N) (p : ℝ) -
          bernsteinCoeffPoly (a (k - 1)) (k - 1) (p : ℝ) := by
      intro N
      have hsub := Finset.sum_range_sub (fun r : ℕ ↦ bernsteinCoeffPoly (a (k - 1 + r))
        (k - 1 + r) (p : ℝ)) N
      simp only [add_zero] at hsub
      rw [← hsub]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show k - 1 + (r + 1) = k + r by omega, show k - 1 + r = k + r - 1 by omega]
    simp_rw [hpart]
    have htend := (ha.2.2 (p : ℝ) p.2).comp (tendsto_add_atTop_nat (k - 1))
    simpa only [Function.comp_def, add_comm _ (k - 1)] using htend.sub tendsto_const_nhds
  have hbase_nn_p : 0 ≤ bernsteinCoeffPoly (a (k - 1)) (k - 1) (p : ℝ) :=
    bernsteinCoeffPoly_nonneg p.2 fun j hj ↦ (ha.1 (k - 1) j hj).1
  have hf_ge_base : bernsteinCoeffPoly (a (k - 1)) (k - 1) (p : ℝ) ≤ f (p : ℝ) :=
    ha.bernsteinCoeffPoly_le (k - 1) p.2
  have hlint_total : (∫⁻ ω, ENNReal.ofReal (ψ ω) ∂P) = ENNReal.ofReal (f (p : ℝ)) := by
    rw [lintegral_congr_ae hψ_expand, lintegral_add_left' hZ_base_ae, lintegral_tsum hZ_step_ae,
      hlint_base]
    simp_rw [hlint_step]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦
        sub_nonneg.mpr (ha.bernsteinCoeffPoly_mono p.2 (by omega))) htel_hasSum.summable,
      htel_hasSum.tsum_eq, ← ENNReal.ofReal_add hbase_nn_p (sub_nonneg.mpr hf_ge_base),
      add_sub_cancel]
  have hψ_int : Integrable ψ P :=
    ⟨hψ_ae.aestronglyMeasurable, by rw [hasFiniteIntegral_iff_ofReal hψ_nonneg, hlint_total]; simp⟩
  have hψ_mean : ∫ ω, ψ ω ∂P = f (p : ℝ) := by
    have hof : ENNReal.ofReal (∫ ω, ψ ω ∂P) = ENNReal.ofReal (f (p : ℝ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hψ_int hψ_nonneg, hlint_total]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hψ_nonneg)
      (hbase_nn_p.trans hf_ge_base)).mp hof
  exact ⟨hψ_nonneg, hψ_int, hψ_mean⟩

/-- Dual unbiasedness and integrability of `PaperLib.ProbabilityTheory.debiasedBernsteinEstimator`
for any upper Bernstein ladder `b`. -/
theorem debiasedBernsteinEstimator_upper_unbiased
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {b : ℕ → ℕ → ℝ} {f : ℝ → ℝ} (hb : IsUpperBernsteinLadder b f)
    {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) {p : unitInterval}
    {L : Ω → ℕ} {X : ℕ → Ω → ℕ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 p) P)
    (hL_law : HasLaw L (hurwitzZetaMeasure s k) P)
    (hLX_indep : IndepFun L (fun ω i ↦ X i ω) P) :
    (∀ᵐ ω ∂P,
        debiasedBernsteinEstimator b s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω) ≤ 1) ∧
      MeasureTheory.Integrable
        (fun ω ↦ debiasedBernsteinEstimator b s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) P ∧
      (∫ ω, debiasedBernsteinEstimator b s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω) ∂P) =
        f (p : ℝ) := by
  have hlow := debiasedBernsteinEstimator_lower_unbiased (isLowerBernsteinLadder_one_sub hb) hs hk
    hX_indep hX_law hL_law hLX_indep
  have hsupport : ∀ᵐ ω ∂P, k ≤ L ω ∧ ∑ i ∈ Finset.range (L ω), X i ω ≤ L ω :=
    ae_le_and_sum_le_of_bernoulli hs hk hX_law hL_law
  have hae_eq :
      (fun ω ↦ 1 - debiasedBernsteinEstimator (fun n j ↦ 1 - b n j) s k (L ω)
          (∑ i ∈ Finset.range (L ω), X i ω)) =ᵐ[P]
        fun ω ↦ debiasedBernsteinEstimator b s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω) := by
    filter_upwards [hsupport] with ω ⟨hLω, hSω⟩
    rw [debiasedBernsteinEstimator_one_sub b hLω hSω]
    ring
  have hle_one : ∀ᵐ ω ∂P,
      debiasedBernsteinEstimator b s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω) ≤ 1 := by
    filter_upwards [hlow.1, hae_eq] with ω hnn heq
    linarith
  have hint : Integrable
      (fun ω ↦ debiasedBernsteinEstimator b s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) P :=
    ((integrable_const (1 : ℝ)).sub hlow.2.1).congr hae_eq
  have hmean :
      (∫ ω, debiasedBernsteinEstimator b s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω) ∂P) =
        f (p : ℝ) := by
    rw [← integral_congr_ae hae_eq, integral_sub (integrable_const (1 : ℝ)) hlow.2.1,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hlow.2.2]
    ring
  exact ⟨hle_one, hint, hmean⟩

private lemma continuousOn_of_sandwich_bernstein {f : ℝ → ℝ} {a b : ℕ → ℕ → ℝ} {C η : ℝ}
    (hη : 0 < η) (ha : IsLowerBernsteinLadder a f) (hb : IsUpperBernsteinLadder b f)
    (hrate : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤ C * (n : ℝ) ^ (-η / 2)) :
    ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]; intro x₀ hx₀ ε hε
  have hrate_tend : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-η / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, neg_div] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (half_pos hη)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn1, hn_lt⟩ :=
    ((eventually_ge_atTop 1).and (hrate_tend.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (continuous_bernsteinCoeffPoly (a n) n).continuousAt (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    (continuous_bernsteinCoeffPoly (b n) n).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx hdist ↦ ?_⟩
  have hg_dist : |bernsteinCoeffPoly (a n) n x - bernsteinCoeffPoly (a n) n x₀| < ε / 2 := by
    simpa only [_root_.Real.dist_eq] using hδ₁ (hdist.trans_le (min_le_left _ _))
  have hh_dist : |bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (b n) n x₀| < ε / 2 := by
    simpa only [_root_.Real.dist_eq] using hδ₂ (hdist.trans_le (min_le_right _ _))
  have hgx := ha.bernsteinCoeffPoly_le n hx
  have hhx := hb.le_bernsteinCoeffPoly n hx
  have hgx₀ := ha.bernsteinCoeffPoly_le n hx₀
  have hhx₀ := hb.le_bernsteinCoeffPoly n hx₀
  have hgap := (hrate n hn1 x₀ hx₀).trans_lt hn_lt
  rw [_root_.Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have h1 := (le_abs_self _).trans_lt (by simpa only [abs_sub_comm] using hg_dist)
    linarith
  · have h2 := (le_abs_self _).trans_lt hh_dist
    linarith

/-- Quantitative deterministic `[0, 1]` support for
`PaperLib.ProbabilityTheory.debiasedBernsteinEstimator` when `f([0, 1]) ⊆ (0, 1)`, `(a, b)` is a
Bernstein ladder pair with uniform polynomial gap
`≤ C * n^(-η / 2)` for `η > 3`, and `1 < s < (η - 1) / 2`. -/
theorem debiasedBernsteinEstimator_mem_Icc_eventually
    {f : ℝ → ℝ} (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    {a b : ℕ → ℕ → ℝ} {C η s : ℝ}
    (hs1 : 1 < s) (hs2 : s < (η - 1) / 2)
    (ha : IsLowerBernsteinLadder a f) (hb : IsUpperBernsteinLadder b f)
    (hab : ∀ n j : ℕ, j ≤ n → a n j ≤ b n j)
    (hrate : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤ C * (n : ℝ) ^ (-η / 2)) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ L ≥ k, ∀ S ≤ L,
      debiasedBernsteinEstimator a s k L S ∈ Set.Icc (0 : ℝ) 1 := by
  have hη : 3 < η := by linarith
  have hC_nn : 0 ≤ C :=
    (sub_le_of_bernsteinCoeffPoly_sub_le (le_refl 1) (hab 1) (hrate 1 le_rfl)).1
  have hη_pos : 0 < η := by linarith only [hη]
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    continuousOn_of_sandwich_bernstein hη_pos ha hb hrate
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hf_cont
  let ε₀ : ℝ := (1 - f x₁) / 3
  have hε₀_pos : 0 < ε₀ := div_pos (sub_pos.mpr (hf_maps x₁ hx₁_mem).2) (by norm_num)
  have hf_upper : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ 1 - 3 * ε₀ := fun x hx ↦ by
    have hle : f x ≤ f x₁ := hx₁_max hx
    dsimp [ε₀]; linarith
  have hrate_tend : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-η / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, neg_div] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by linarith only [hη])).comp tendsto_natCast_atTop_atTop)
  obtain ⟨m₀, hm₀_ge, hm₀_le⟩ :=
    ((eventually_ge_atTop 1).and
      ((hrate_tend.eventually (gt_mem_nhds hε₀_pos)).mono fun _ h ↦ h.le)).exists
  have hm₀_poly : ∀ x ∈ Set.Icc (0 : ℝ) 1, bernsteinCoeffPoly (b m₀) m₀ x ≤ 1 - 2 * ε₀ := by
    intro x hx; have := ha.bernsteinCoeffPoly_le m₀ hx
    have := (hrate m₀ hm₀_ge x hx).trans hm₀_le; linarith [hf_upper x hx]
  have hratio_tend : Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((N : ℝ) - (m₀ : ℝ))) ^ m₀ * (1 - 2 * ε₀))
      atTop (𝓝 (1 - 2 * ε₀)) := by
    have hdiv_zero : Tendsto (fun N : ℕ ↦ (m₀ : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hbase : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - (m₀ : ℝ))) atTop (𝓝 1) := by
      have hinv : Tendsto (fun N : ℕ ↦ (1 - (m₀ : ℝ) / (N : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa only [sub_zero, inv_one] using
          (tendsto_const_nhds.sub hdiv_zero).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop (m₀ + 1)] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNm_pos : (0 : ℝ) < (N : ℝ) - (m₀ : ℝ) := by
        have : (m₀ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      field_simp [hN_pos.ne', hNm_pos.ne']
    simpa only [one_pow, one_mul] using (hbase.pow m₀).mul_const (1 - 2 * ε₀)
  obtain ⟨N₁', hN₁'⟩ := eventually_atTop.mp
    ((hratio_tend.eventually (gt_mem_nhds (by linarith : 1 - 2 * ε₀ < 1 - ε₀))).mono fun _ h ↦ h.le)
  let N₁ : ℕ := max (m₀ + 1) N₁'
  let q : ℝ := (η + 1) / 2 - s
  have hq : 1 < q := by dsimp [q]; linarith
  let K₀ : ℝ :=
    C * _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * (2 : ℝ) ^ ((η - 1) / 2) * s
  have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have htail_tend : Tendsto (fun k : ℕ ↦ K₀ * (q / (q - 1)) * (k : ℝ) ^ ((3 - η) / 2))
      atTop (𝓝 0) := by
    have hpow := tendsto_rpow_neg_atTop (by linarith only [hη] : 0 < (η - 3) / 2)
    simpa only [Function.comp_def, mul_zero, neg_div,
      show -((η - 3) / 2) = (3 - η) / 2 by ring] using
      tendsto_const_nhds.mul (hpow.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₂', hN₂'⟩ := eventually_atTop.mp
    ((htail_tend.eventually (gt_mem_nhds hε₀_pos)).mono fun _ h ↦ h.le)
  let N₂ : ℕ := max 2 N₂'; let k₀ : ℕ := max N₁ N₂
  refine ⟨k₀, le_trans (by omega : 1 ≤ N₂) (le_max_right N₁ N₂), fun k hk L hkL S hSL ↦ ?_⟩
  have hk_ge_1 : 1 ≤ k := (by omega : 1 ≤ N₂).trans ((le_max_right N₁ N₂).trans hk)
  have hk_ge_N₁ : N₁ ≤ k := (le_max_left N₁ N₂).trans hk
  have hk_ge_N₂ : N₂ ≤ k := (le_max_right N₁ N₂).trans hk
  have hk_ge_2 : 2 ≤ k := (le_max_left 2 N₂').trans hk_ge_N₂
  have hm₀_lt_L : m₀ < L := by have := le_max_left (m₀ + 1) N₁'; omega
  have hbase_bound : hypergeomLift a L (k - 1) S ≤ 1 - ε₀ := by
    have h1 := hypergeomLift_mono (by omega : k - 1 ≤ L) hSL (hab (k - 1))
    have h2 : hypergeomLift b L (k - 1) S ≤ hypergeomLift b L m₀ S := by
      rw [← hypergeomLift_trans b (by omega : m₀ ≤ k - 1) (by omega : k - 1 ≤ L) hSL]
      exact hypergeomLift_mono (by omega) hSL fun j hj ↦ hb.2.1 m₀ (k - 1) j (by omega) hj
    have h3 := hypergeomLift_le_pow_mul_bernsteinCoeffPoly b hm₀_lt_L hSL
      fun i hi ↦ (hb.1 m₀ i hi).1
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLm_pos : (0 : ℝ) < (L : ℝ) - (m₀ : ℝ) := by
      have : (m₀ : ℝ) < (L : ℝ) := Nat.cast_lt.mpr hm₀_lt_L; linarith
    have hSL_mem : (S : ℝ) / (L : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg S) hL_pos.le, (div_le_one hL_pos).mpr (Nat.cast_le.mpr hSL)⟩
    have h4 := mul_le_mul_of_nonneg_left (hm₀_poly _ hSL_mem) (by positivity :
      0 ≤ ((L : ℝ) / ((L : ℝ) - (m₀ : ℝ))) ^ m₀)
    exact h1.trans (h2.trans (h3.trans (h4.trans (hN₁' L ((le_max_right (m₀ + 1) N₁').trans
      (hk_ge_N₁.trans hkL))))))
  have hsum_bound : (∑ n ∈ Finset.Icc k L,
      (hypergeomLift a L n S - hypergeomLift a L (n - 1) S) /
        (hurwitzZetaMeasure s k).real (Set.Ici n)) ≤ ε₀ := by
    have hterm_bound : ∀ n ∈ Finset.Icc k L,
        (hypergeomLift a L n S - hypergeomLift a L (n - 1) S) /
          (hurwitzZetaMeasure s k).real (Set.Ici n) ≤ K₀ * (k : ℝ) ^ (1 - s) * (n : ℝ) ^ (-q) := by
      intro n hn
      have hn_mem := Finset.mem_Icc.mp hn
      have hn2 : 2 ≤ n := hk_ge_2.trans hn_mem.1
      have hn1 : 1 ≤ n - 1 := by omega
      have hnum1 := hypergeomLift_sub_le_of_isUpperBernsteinLadder hb (by omega) hn_mem.2
        hSL (hab n)
      have hgap_n1 := (sub_le_of_bernsteinCoeffPoly_sub_le hn1 (hab (n - 1))
        (hrate (n - 1) hn1)).2
      have hnum2 := hypergeomLift_le_of_le (a := fun m' i ↦ b m' i - a m' i)
        (by omega : n - 1 ≤ L) hSL hgap_n1
      have hhalf_le : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_n1 : ((n - 1 : ℕ) : ℝ) ^ ((1 - η) / 2) ≤
          (2 : ℝ) ^ ((η - 1) / 2) * (n : ℝ) ^ ((1 - η) / 2) := by
        refine (_root_.Real.rpow_le_rpow_of_nonpos (z := (1 - η) / 2) (by positivity)
          hhalf_le (by linarith)).trans_eq ?_
        rw [_root_.Real.div_rpow (Nat.cast_nonneg n) zero_le_two,
          show (1 - η) / 2 = -((η - 1) / 2) by ring, _root_.Real.rpow_neg zero_le_two,
          div_inv_eq_mul]; ring
      have hnum : hypergeomLift a L n S - hypergeomLift a L (n - 1) S ≤
          C * _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * (2 : ℝ) ^ ((η - 1) / 2) *
            (n : ℝ) ^ ((1 - η) / 2) :=
        (hnum1.trans hnum2).trans ((mul_le_mul_of_nonneg_left hpow_n1 (by positivity)).trans_eq
          (by ring))
      have hz_k := (PaperLib.Real.hurwitzZetaTail_bounds hs1 hk_ge_1).2.2
      have hz_n := (PaperLib.Real.hurwitzZetaTail_bounds hs1 (by omega : 1 ≤ n)).1
      have hs1_pos : 0 < s - 1 := sub_pos.mpr hs1
      have hsurv_pos := hurwitzZetaMeasure_real_Ici_pos hs1 hk_ge_1 hn_mem.1
      have hinv_le : ((hurwitzZetaMeasure s k).real (Set.Ici n))⁻¹ ≤
          s * (k : ℝ) ^ (1 - s) * (n : ℝ) ^ (s - 1) := by
        rw [hurwitzZetaMeasure_real_Ici hs1 hk_ge_1 hn_mem.1, inv_div]
        refine (div_le_div₀ (by positivity) hz_k (by positivity) hz_n).trans_eq ?_
        rw [show s / (s - 1) * (k : ℝ) ^ (1 - s) / ((n : ℝ) ^ (1 - s) / (s - 1)) =
            s * (k : ℝ) ^ (1 - s) * ((n : ℝ) ^ (1 - s))⁻¹ by field_simp [hs1_pos.ne'],
          ← _root_.Real.rpow_neg hn_pos.le, neg_sub]
      rw [div_eq_mul_inv]
      refine (mul_le_mul hnum hinv_le (inv_nonneg.mpr hsurv_pos.le) (by positivity)).trans_eq ?_
      have hpow_comb : (n : ℝ) ^ ((1 - η) / 2) * (n : ℝ) ^ (s - 1) = (n : ℝ) ^ (-q) := by
        rw [← _root_.Real.rpow_add hn_pos]; congr 1; dsimp [q]; ring
      calc
        C * _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * (2 : ℝ) ^ ((η - 1) / 2) *
            (n : ℝ) ^ ((1 - η) / 2) * (s * (k : ℝ) ^ (1 - s) * (n : ℝ) ^ (s - 1))
          = K₀ * (k : ℝ) ^ (1 - s) * ((n : ℝ) ^ ((1 - η) / 2) * (n : ℝ) ^ (s - 1)) := by
            dsimp [K₀]; ring
        _ = K₀ * (k : ℝ) ^ (1 - s) * (n : ℝ) ^ (-q) := by rw [hpow_comb]
    have hsum_q : (∑ n ∈ Finset.Icc k L, (n : ℝ) ^ (-q)) ≤ PaperLib.Real.hurwitzZetaTail q k := by
      have hhas := PaperLib.Real.hasSum_hurwitzZetaTail_Ici hq hk_ge_1
      have heq_ite : (∑ n ∈ Finset.Icc k L, (n : ℝ) ^ (-q)) =
          ∑ n ∈ Finset.Icc k L, if k ≤ n then (n : ℝ) ^ (-q) else 0 :=
        Finset.sum_congr rfl fun n hn ↦ (ite_eq_left (Finset.mem_Icc.mp hn).1).symm
      rw [heq_ite, ← hhas.tsum_eq]
      exact hhas.summable.sum_le_tsum (Finset.Icc k L) fun n _ ↦ by split_ifs <;> positivity
    have htail_q := (PaperLib.Real.hurwitzZetaTail_bounds hq hk_ge_1).2.2
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge_1
    have hpow_k : (k : ℝ) ^ (1 - s) * (k : ℝ) ^ (1 - q) = (k : ℝ) ^ ((3 - η) / 2) := by
      rw [← _root_.Real.rpow_add hk_pos]; congr 1; dsimp [q]; ring
    calc
      ∑ n ∈ Finset.Icc k L,
          (hypergeomLift a L n S - hypergeomLift a L (n - 1) S) /
            (hurwitzZetaMeasure s k).real (Set.Ici n)
        ≤ ∑ n ∈ Finset.Icc k L, K₀ * (k : ℝ) ^ (1 - s) * (n : ℝ) ^ (-q) :=
          Finset.sum_le_sum hterm_bound
      _ = K₀ * (k : ℝ) ^ (1 - s) * ∑ n ∈ Finset.Icc k L, (n : ℝ) ^ (-q) := by rw [Finset.mul_sum]
      _ ≤ K₀ * (k : ℝ) ^ (1 - s) * ((q / (q - 1)) * (k : ℝ) ^ (1 - q)) :=
          mul_le_mul_of_nonneg_left (hsum_q.trans htail_q) (mul_nonneg hK₀_nn (by positivity))
      _ = K₀ * (q / (q - 1)) * (k : ℝ) ^ ((3 - η) / 2) := by
          calc
            K₀ * (k : ℝ) ^ (1 - s) * ((q / (q - 1)) * (k : ℝ) ^ (1 - q))
              = K₀ * (q / (q - 1)) * ((k : ℝ) ^ (1 - s) * (k : ℝ) ^ (1 - q)) := by ring
            _ = K₀ * (q / (q - 1)) * (k : ℝ) ^ ((3 - η) / 2) := by rw [hpow_k]
      _ ≤ ε₀ := hN₂' k ((le_max_right 2 N₂').trans hk_ge_N₂)
  refine ⟨debiasedBernsteinEstimator_nonneg ha hs1 hk_ge_1 hkL hSL, ?_⟩
  rw [debiasedBernsteinEstimator_def]; linarith

/-- Combined unbiasedness, `[0, 1]` support, and `f(p)(1 - f(p)) ≤ 1 / 4` variance bounds for
`PaperLib.ProbabilityTheory.debiasedBernsteinEstimator`: above smoothness `η > 3` and
`1 < s < (η - 1) / 2`, for sufficiently large `k ≥ k₀` (independent of `p` and the probability
space), the coupled estimator lies in `[0, 1]` almost surely, is integrable with expectation `f p`,
and has variance at most `f p * (1 - f p) ≤ 1 / 4`. -/
theorem debiasedBernsteinEstimator_unbiased_mem_Icc_and_variance_le.{u}
    {f : ℝ → ℝ} (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    {a b : ℕ → ℕ → ℝ} {C η s : ℝ}
    (hs1 : 1 < s) (hs2 : s < (η - 1) / 2)
    (ha : IsLowerBernsteinLadder a f) (hb : IsUpperBernsteinLadder b f)
    (hab : ∀ n j : ℕ, j ≤ n → a n j ≤ b n j)
    (hrate : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤ C * (n : ℝ) ^ (-η / 2)) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧
      ∀ k ≥ k₀, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
        [MeasureTheory.IsProbabilityMeasure P] {p : unitInterval}
        {L : Ω → ℕ} {X : ℕ → Ω → ℕ},
        iIndepFun X P →
        (∀ i : ℕ, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 p) P) →
        HasLaw L (hurwitzZetaMeasure s k) P →
        IndepFun L (fun ω i ↦ X i ω) P →
        (∀ᵐ ω ∂P, debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω) ∈
          Set.Icc (0 : ℝ) 1) ∧
        MeasureTheory.Integrable
          (fun ω ↦ debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) P ∧
        (∫ ω, debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω) ∂P) =
          f (p : ℝ) ∧
        _root_.ProbabilityTheory.variance
          (fun ω ↦ debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) P ≤
          f (p : ℝ) * (1 - f (p : ℝ)) ∧
        _root_.ProbabilityTheory.variance
          (fun ω ↦ debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) P ≤
          1 / 4 := by
  obtain ⟨k₀, hk₀, hmem⟩ :=
    debiasedBernsteinEstimator_mem_Icc_eventually hf_maps hs1 hs2 ha hb hab hrate
  refine ⟨k₀, hk₀, fun k hk {Ω} _ {P} _ {p} {L} {X} hX_indep hX_law hL_law hLX_indep ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hunb := debiasedBernsteinEstimator_lower_unbiased ha hs1 hk1 hX_indep hX_law hL_law hLX_indep
  have hsupport : ∀ᵐ ω ∂P, k ≤ L ω ∧ ∑ i ∈ Finset.range (L ω), X i ω ≤ L ω :=
    ae_le_and_sum_le_of_bernoulli hs1 hk1 hX_law hL_law
  let ψ : Ω → ℝ := fun ω ↦ debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)
  have hae_mem : ∀ᵐ ω ∂P, ψ ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hsupport] with ω ⟨hLω, hSω⟩
    exact hmem k hk (L ω) hLω (∑ i ∈ Finset.range (L ω), X i ω) hSω
  have hmemLp : MemLp ψ 2 P := memLp_of_bounded hae_mem hunb.2.1.aestronglyMeasurable 2
  have hsq_le : (fun ω ↦ (ψ ^ 2) ω) ≤ᵐ[P] ψ :=
    hae_mem.mono fun ω hω ↦ by simp only [Pi.pow_apply]; nlinarith [hω.1, hω.2]
  have hmean_sq : ∫ ω, (ψ ^ 2) ω ∂P ≤ f (p : ℝ) :=
    (integral_mono_ae hmemLp.integrable_sq hunb.2.1 hsq_le).trans_eq hunb.2.2
  have hvar_fp : _root_.ProbabilityTheory.variance ψ P ≤ f (p : ℝ) * (1 - f (p : ℝ)) := by
    rw [_root_.ProbabilityTheory.variance_eq_sub hmemLp, hunb.2.2]
    linarith
  have hvar_quarter : _root_.ProbabilityTheory.variance ψ P ≤ 1 / 4 := by
    nlinarith [sq_nonneg (f (p : ℝ) - 1 / 2)]
  exact ⟨hae_mem, hunb.2.1, hunb.2.2, hvar_fp, hvar_quarter⟩

/-! ### Canonical product probability space construction -/

/-- Canonical product probability measure `hurwitzZetaMeasure s k ⊗ Ber(p)^ℕ` on `ℕ × (ℕ → ℕ)`,
carrying the Hurwitz truncation horizon `L = ω.1` independently of the i.i.d. `Ber(p)` coin
stream `(X_i(ω) = ω.2 i)_{i ∈ ℕ}`. -/
noncomputable def hurwitzBernoulliMeasure (s : ℝ) (k : ℕ) (p : unitInterval) :
    MeasureTheory.Measure (ℕ × (ℕ → ℕ)) :=
  (hurwitzZetaMeasure s k).prod
    (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.hurwitzBernoulliMeasure`. -/
lemma hurwitzBernoulliMeasure_def (s : ℝ) (k : ℕ) (p : unitInterval) :
    hurwitzBernoulliMeasure s k p =
      (hurwitzZetaMeasure s k).prod
        (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p) := by
  rfl

/-- For `1 < s` and `1 ≤ k`, `PaperLib.ProbabilityTheory.hurwitzBernoulliMeasure s k p` is a
probability measure on `ℕ × (ℕ → ℕ)`. -/
theorem isProbabilityMeasure_hurwitzBernoulliMeasure {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k)
    (p : unitInterval) :
    MeasureTheory.IsProbabilityMeasure (hurwitzBernoulliMeasure s k p) := by
  have : IsProbabilityMeasure (hurwitzZetaMeasure s k) :=
    isProbabilityMeasure_hurwitzZetaMeasure hs hk
  rw [hurwitzBernoulliMeasure_def]; infer_instance

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliMeasure s k p`, the first coordinate
projection has law `PaperLib.ProbabilityTheory.hurwitzZetaMeasure s k`. -/
theorem hasLaw_fst_hurwitzBernoulliMeasure (s : ℝ) (k : ℕ) (p : unitInterval) :
    HasLaw Prod.fst (hurwitzZetaMeasure s k) (hurwitzBernoulliMeasure s k p) := by
  rw [hurwitzBernoulliMeasure_def]; exact measurePreserving_fst.hasLaw

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliMeasure s k p` (`1 < s`, `1 ≤ k`), the coin
coordinate maps `ω ↦ ω.2 i` are mutually independent. -/
theorem iIndepFun_snd_hurwitzBernoulliMeasure {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k)
    (p : unitInterval) :
    iIndepFun (fun (i : ℕ) (ω : ℕ × (ℕ → ℕ)) ↦ ω.2 i) (hurwitzBernoulliMeasure s k p) := by
  have : IsProbabilityMeasure (hurwitzZetaMeasure s k) :=
    isProbabilityMeasure_hurwitzZetaMeasure hs hk
  have : IsProbabilityMeasure (hurwitzBernoulliMeasure s k p) :=
    isProbabilityMeasure_hurwitzBernoulliMeasure hs hk p
  let μ_pi : Measure (ℕ → ℕ) :=
    Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p
  have hsnd_eq : (hurwitzBernoulliMeasure s k p).map Prod.snd = μ_pi := by
    rw [hurwitzBernoulliMeasure_def]; exact measurePreserving_snd.map_eq
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦
    (measurable_pi_apply i).comp
      (measurable_snd : Measurable (Prod.snd : ℕ × (ℕ → ℕ) → ℕ → ℕ))).mpr ?_
  change (hurwitzBernoulliMeasure s k p).map Prod.snd = _
  rw [hsnd_eq]; dsimp [μ_pi]; congr 1; funext i
  rw [← Measure.map_map (measurable_pi_apply i)
    (measurable_snd : Measurable (Prod.snd : ℕ × (ℕ → ℕ) → ℕ → ℕ)), hsnd_eq,
    Measure.infinitePi_map_eval]

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliMeasure s k p` (`1 < s`, `1 ≤ k`), the second
coordinate projection has law `Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure 1 0 p`. -/
theorem hasLaw_snd_hurwitzBernoulliMeasure {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k)
    (p : unitInterval) :
    HasLaw Prod.snd
      (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p)
      (hurwitzBernoulliMeasure s k p) := by
  have : IsProbabilityMeasure (hurwitzZetaMeasure s k) :=
    isProbabilityMeasure_hurwitzZetaMeasure hs hk
  rw [hurwitzBernoulliMeasure_def]; exact measurePreserving_snd.hasLaw

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliMeasure s k p` (`1 < s`, `1 ≤ k`), each
coordinate coin `ω ↦ ω.2 i` has law `bernoulliMeasure 1 0 p`. -/
theorem hasLaw_eval_snd_hurwitzBernoulliMeasure {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k)
    (p : unitInterval) (i : ℕ) :
    HasLaw (fun ω : ℕ × (ℕ → ℕ) ↦ ω.2 i) (bernoulliMeasure (1 : ℕ) 0 p)
      (hurwitzBernoulliMeasure s k p) :=
  (measurePreserving_eval_infinitePi _ i).hasLaw.comp
    (hasLaw_snd_hurwitzBernoulliMeasure hs hk p)

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliMeasure s k p` (`1 < s`, `1 ≤ k`), the
sample horizon `Prod.fst` is independent of the coin stream `Prod.snd`. -/
theorem indepFun_fst_snd_hurwitzBernoulliMeasure {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k)
    (p : unitInterval) :
    IndepFun Prod.fst Prod.snd (hurwitzBernoulliMeasure s k p) := by
  have : IsProbabilityMeasure (hurwitzZetaMeasure s k) :=
    isProbabilityMeasure_hurwitzZetaMeasure hs hk
  rw [hurwitzBernoulliMeasure_def]; exact indepFun_prod measurable_id measurable_id

private lemma isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, _root_.Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- Three-factor canonical product probability measure
`hurwitzZetaMeasure s k ⊗ Ber(p)^ℕ ⊗ Unif[0, 1]` on `ℕ × (ℕ → ℕ) × ℝ`, carrying the truncation
horizon `L = ω.1`, the i.i.d. `Ber(p)` input stream `X_i(ω) = ω.2.1 i`, and an independent
auxiliary `Unif[0, 1]` coin-flip threshold `U(ω) = ω.2.2`. -/
noncomputable def hurwitzBernoulliUniformMeasure (s : ℝ) (k : ℕ) (p : unitInterval) :
    MeasureTheory.Measure (ℕ × (ℕ → ℕ) × ℝ) :=
  (hurwitzZetaMeasure s k).prod
    ((MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p).prod
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure`. -/
lemma hurwitzBernoulliUniformMeasure_def (s : ℝ) (k : ℕ) (p : unitInterval) :
    hurwitzBernoulliUniformMeasure s k p =
      (hurwitzZetaMeasure s k).prod
        ((MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p).prod
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))) := by
  rfl

/-- For `1 < s` and `1 ≤ k`, `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure s k p` is
a probability measure on `ℕ × (ℕ → ℕ) × ℝ`. -/
theorem isProbabilityMeasure_hurwitzBernoulliUniformMeasure {s : ℝ} (hs : 1 < s) {k : ℕ}
    (hk : 1 ≤ k) (p : unitInterval) :
    MeasureTheory.IsProbabilityMeasure (hurwitzBernoulliUniformMeasure s k p) := by
  have : IsProbabilityMeasure (hurwitzZetaMeasure s k) :=
    isProbabilityMeasure_hurwitzZetaMeasure hs hk
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  rw [hurwitzBernoulliUniformMeasure_def]; infer_instance

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure s k p`, the horizon
projection `Prod.fst` has law `PaperLib.ProbabilityTheory.hurwitzZetaMeasure s k`. -/
theorem hasLaw_fst_hurwitzBernoulliUniformMeasure (s : ℝ) (k : ℕ) (p : unitInterval) :
    HasLaw Prod.fst (hurwitzZetaMeasure s k) (hurwitzBernoulliUniformMeasure s k p) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  rw [hurwitzBernoulliUniformMeasure_def]; exact measurePreserving_fst.hasLaw

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure s k p` (`1 < s`, `1 ≤ k`),
the coin stream projection `ω ↦ ω.2.1` has law `Measure.infinitePi fun _ ↦ Ber(p)`. -/
theorem hasLaw_fst_snd_hurwitzBernoulliUniformMeasure {s : ℝ} (hs : 1 < s) {k : ℕ}
    (hk : 1 ≤ k) (p : unitInterval) :
    HasLaw (fun ω : ℕ × (ℕ → ℕ) × ℝ ↦ ω.2.1)
      (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p)
      (hurwitzBernoulliUniformMeasure s k p) := by
  have : IsProbabilityMeasure (hurwitzZetaMeasure s k) :=
    isProbabilityMeasure_hurwitzZetaMeasure hs hk
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  rw [hurwitzBernoulliUniformMeasure_def]
  exact (measurePreserving_fst.comp measurePreserving_snd).hasLaw

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure s k p` (`1 < s`, `1 ≤ k`),
the coordinate coins `ω ↦ ω.2.1 i` are mutually independent. -/
theorem iIndepFun_eval_snd_hurwitzBernoulliUniformMeasure {s : ℝ} (hs : 1 < s) {k : ℕ}
    (hk : 1 ≤ k) (p : unitInterval) :
    iIndepFun (fun (i : ℕ) (ω : ℕ × (ℕ → ℕ) × ℝ) ↦ ω.2.1 i)
      (hurwitzBernoulliUniformMeasure s k p) := by
  have : IsProbabilityMeasure (hurwitzBernoulliUniformMeasure s k p) :=
    isProbabilityMeasure_hurwitzBernoulliUniformMeasure hs hk p
  have hsnd_eq : (hurwitzBernoulliUniformMeasure s k p).map (fun ω ↦ ω.2.1) =
      Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p :=
    (hasLaw_fst_snd_hurwitzBernoulliUniformMeasure hs hk p).map_eq
  have hpi : Measurable (fun ω : ℕ × (ℕ → ℕ) × ℝ ↦ ω.2.1) :=
    (measurable_fst (α := ℕ → ℕ) (β := ℝ)).comp measurable_snd
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦
    (measurable_pi_apply i).comp hpi).mpr ?_
  change (hurwitzBernoulliUniformMeasure s k p).map (fun ω ↦ ω.2.1) = _
  rw [hsnd_eq]; congr 1; funext i
  rw [← Measure.map_map (measurable_pi_apply i) hpi, hsnd_eq, Measure.infinitePi_map_eval]

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure s k p` (`1 < s`, `1 ≤ k`),
each coordinate coin `ω ↦ ω.2.1 i` has law `bernoulliMeasure 1 0 p`. -/
theorem hasLaw_eval_snd_hurwitzBernoulliUniformMeasure {s : ℝ} (hs : 1 < s) {k : ℕ}
    (hk : 1 ≤ k) (p : unitInterval) (i : ℕ) :
    HasLaw (fun ω : ℕ × (ℕ → ℕ) × ℝ ↦ ω.2.1 i) (bernoulliMeasure (1 : ℕ) 0 p)
      (hurwitzBernoulliUniformMeasure s k p) :=
  (measurePreserving_eval_infinitePi _ i).hasLaw.comp
    (hasLaw_fst_snd_hurwitzBernoulliUniformMeasure hs hk p)

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure s k p` (`1 < s`, `1 ≤ k`),
the auxiliary randomization coordinate `ω ↦ ω.2.2` has law `volume.restrict (Icc 0 1)`. -/
theorem hasLaw_snd_snd_hurwitzBernoulliUniformMeasure {s : ℝ} (hs : 1 < s) {k : ℕ}
    (hk : 1 ≤ k) (p : unitInterval) :
    HasLaw (fun ω : ℕ × (ℕ → ℕ) × ℝ ↦ ω.2.2)
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (hurwitzBernoulliUniformMeasure s k p) := by
  have : IsProbabilityMeasure (hurwitzZetaMeasure s k) :=
    isProbabilityMeasure_hurwitzZetaMeasure hs hk
  rw [hurwitzBernoulliUniformMeasure_def]
  exact (measurePreserving_snd.comp measurePreserving_snd).hasLaw

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure s k p` (`1 < s`, `1 ≤ k`),
the sample horizon `Prod.fst` is independent of the coin stream `ω ↦ ω.2.1`. -/
theorem indepFun_fst_snd_hurwitzBernoulliUniformMeasure {s : ℝ} (hs : 1 < s) {k : ℕ}
    (hk : 1 ≤ k) (p : unitInterval) :
    IndepFun Prod.fst (fun ω : ℕ × (ℕ → ℕ) × ℝ ↦ ω.2.1)
      (hurwitzBernoulliUniformMeasure s k p) := by
  have : IsProbabilityMeasure (hurwitzZetaMeasure s k) :=
    isProbabilityMeasure_hurwitzZetaMeasure hs hk
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  rw [hurwitzBernoulliUniformMeasure_def]; exact indepFun_prod measurable_id measurable_fst

/-- Under `PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure s k p` (`1 < s`, `1 ≤ k`),
the `Unif[0, 1]` coordinate `ω ↦ ω.2.2` is independent of the horizon-and-coins pair
`ω ↦ (ω.1, ω.2.1)`. -/
theorem indepFun_snd_snd_fst_snd_hurwitzBernoulliUniformMeasure {s : ℝ} (hs : 1 < s) {k : ℕ}
    (hk : 1 ≤ k) (p : unitInterval) :
    IndepFun (fun ω : ℕ × (ℕ → ℕ) × ℝ ↦ ω.2.2) (fun ω : ℕ × (ℕ → ℕ) × ℝ ↦ (ω.1, ω.2.1))
      (hurwitzBernoulliUniformMeasure s k p) := by
  have : IsProbabilityMeasure (hurwitzZetaMeasure s k) :=
    isProbabilityMeasure_hurwitzZetaMeasure hs hk
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  have : IsProbabilityMeasure (hurwitzBernoulliUniformMeasure s k p) :=
    isProbabilityMeasure_hurwitzBernoulliUniformMeasure hs hk p
  let μL := hurwitzZetaMeasure s k
  let μX := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 p
  let μU := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hmp := measurePreserving_prodAssoc μL μX μU
  have hU_meas : Measurable (fun ω : ℕ × (ℕ → ℕ) × ℝ ↦ ω.2.2) :=
    measurable_snd.comp measurable_snd
  have hLX_meas : Measurable (fun ω : ℕ × (ℕ → ℕ) × ℝ ↦ (ω.1, ω.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine (indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hLX_meas.aemeasurable).mpr ?_
  have hmap_all : (hurwitzBernoulliUniformMeasure s k p).map (fun ω ↦ (ω.2.2, (ω.1, ω.2.1))) =
      μU.prod (μL.prod μX) := by
    rw [hurwitzBernoulliUniformMeasure_def, ← hmp.map_eq,
      Measure.map_map (hU_meas.prodMk hLX_meas) MeasurableEquiv.prodAssoc.measurable]
    have hind : IndepFun (Prod.snd : (ℕ × (ℕ → ℕ)) × ℝ → ℝ) Prod.fst ((μL.prod μX).prod μU) :=
      (indepFun_prod (measurable_id (α := ℕ × (ℕ → ℕ))) (measurable_id (α := ℝ))).symm
    exact (hind.map_prod_eq_prod_map_map measurable_snd.aemeasurable
      measurable_fst.aemeasurable).trans (by
        rw [measurePreserving_snd.map_eq, measurePreserving_fst.map_eq])
  have hmap_LX : (hurwitzBernoulliUniformMeasure s k p).map (fun ω ↦ (ω.1, ω.2.1)) =
      μL.prod μX := by
    rw [hurwitzBernoulliUniformMeasure_def, ← hmp.map_eq,
      Measure.map_map hLX_meas MeasurableEquiv.prodAssoc.measurable]
    exact measurePreserving_fst.map_eq
  rw [hmap_all, (hasLaw_snd_snd_hurwitzBernoulliUniformMeasure hs hk p).map_eq, hmap_LX]

/-- Exact Bernoulli-factory realization on the canonical three-factor space
`PaperLib.ProbabilityTheory.hurwitzBernoulliUniformMeasure`: under the hypotheses of
`debiasedBernsteinEstimator_unbiased_mem_Icc_and_variance_le`, for all `k ≥ k₀` and
`p : unitInterval`, the indicator `Z_k(ω) = 1_{ω.2.2 ≤ ψ_a(s, k; ω.1, ∑_{i < ω.1} ω.2.1 i)}`
has exact law `bernoulliMeasure 1 0 ⟨f p, ...⟩`. -/
theorem hasLaw_debiasedIndicator_hurwitzBernoulliUniformMeasure
    {f : ℝ → ℝ} (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    {a b : ℕ → ℕ → ℝ} {C η s : ℝ}
    (hs1 : 1 < s) (hs2 : s < (η - 1) / 2)
    (ha : IsLowerBernsteinLadder a f) (hb : IsUpperBernsteinLadder b f)
    (hab : ∀ n j : ℕ, j ≤ n → a n j ≤ b n j)
    (hrate : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤ C * (n : ℝ) ^ (-η / 2)) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ p : unitInterval,
      HasLaw (fun ω : ℕ × (ℕ → ℕ) × ℝ ↦
        if ω.2.2 ≤ debiasedBernsteinEstimator a s k ω.1 (∑ i ∈ Finset.range ω.1, ω.2.1 i)
        then (1 : ℕ) else 0)
        (bernoulliMeasure (1 : ℕ) 0
          ⟨f (p : ℝ), (hf_maps (p : ℝ) p.2).1.le, (hf_maps (p : ℝ) p.2).2.le⟩)
        (hurwitzBernoulliUniformMeasure s k p) := by
  obtain ⟨k₀, hk₀, hmain⟩ := debiasedBernsteinEstimator_unbiased_mem_Icc_and_variance_le
    hf_maps hs1 hs2 ha hb hab hrate
  refine ⟨k₀, hk₀, fun k hk p ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  have : IsProbabilityMeasure (hurwitzBernoulliUniformMeasure s k p) :=
    isProbabilityMeasure_hurwitzBernoulliUniformMeasure hs1 hk1 p
  have hm := hmain k hk (iIndepFun_eval_snd_hurwitzBernoulliUniformMeasure hs1 hk1 p)
    (hasLaw_eval_snd_hurwitzBernoulliUniformMeasure hs1 hk1 p)
    (hasLaw_fst_hurwitzBernoulliUniformMeasure s k p)
    (indepFun_fst_snd_hurwitzBernoulliUniformMeasure hs1 hk1 p)
  have hY_meas : Measurable (fun q : ℕ × (ℕ → ℕ) ↦
      debiasedBernsteinEstimator a s k q.1 (∑ i ∈ Finset.range q.1, q.2 i)) :=
    measurable_prod_nat_apply (fun m x ↦ debiasedBernsteinEstimator a s k m
      (∑ i ∈ Finset.range m, x i)) fun m ↦
      (Measurable.of_discrete (f := fun S : ℕ ↦ debiasedBernsteinEstimator a s k m S)).comp
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  exact hasLaw_bernoulli_of_unbiased_ae_mem_Icc hm.2.1 hm.2.2.1 hm.1
    (hasLaw_snd_snd_hurwitzBernoulliUniformMeasure hs1 hk1 p)
    ((indepFun_snd_snd_fst_snd_hurwitzBernoulliUniformMeasure hs1 hk1 p).comp
      measurable_id hY_meas)

end PaperLib.ProbabilityTheory
