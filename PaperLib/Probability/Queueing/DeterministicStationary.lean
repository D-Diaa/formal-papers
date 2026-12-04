/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Probability.Queueing.DeterministicWaiting
public import PaperLib.Probability.Renewal.PollaczekKhinchine.Ruin
public import TauCeti.Probability.Distributions.IrwinHall.Cdf

/-!
# Pollaczek–Khinchine Stationary Law, Monotonicity, Lambert-W Threshold, and Ruin Duality

This module proves the Pollaczek–Khinchine Irwin–Hall compound-geometric representation of the
stationary $M/D/1$ waiting-time distribution unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), establishes continuity on $[0, \infty)$ and exact range
$(0, \rho]$, proves strict antitonicity in the waiting threshold $T$ and strict monotonicity in
both the service time $T_{\mathrm{s}}$ and server load $\rho$, derives the Lambert-$W$ threshold
equivalence
$1 - \omega_{\min} \le \bar{W}_{\mathrm{M/D/1}}(\rho, T_{\mathrm{s}}, T_{\mathrm{s}}) \iff
1 + W_0(-\omega_{\min}/e) \le \rho$
together with unconditional convexity of every waiting-time sublevel set, constructs the Borel
probability measure realization `ProbabilityTheory.md1StationaryMeasure`, and proves exact
Cramér–Lundberg duality with deterministic claims $\delta_{T_{\mathrm{s}}}$.

## Main definitions

* `ProbabilityTheory.md1StationaryMeasure`: canonical compound-geometric Irwin–Hall Borel
  probability measure realizing the stationary $M/D/1$ waiting-time law.

## Main results

* `ProbabilityTheory.md1NormalizedWaitCDF_eq_tsum_irwinHall`,
  `ProbabilityTheory.md1NormalizedWaitCCDF_eq_tsum_irwinHall`,
  `ProbabilityTheory.md1NormalizedWaitCCDF_eq_tsum_diff`: Pollaczek–Khinchine Irwin–Hall and
  Abel-difference series representations.
* `ProbabilityTheory.continuousOn_md1NormalizedWaitCDF_Ici_zero`,
  `ProbabilityTheory.continuousOn_md1NormalizedWaitCCDF_Ici_zero`,
  `ProbabilityTheory.continuousOn_md1WaitCCDF_Ici_zero`,
  `ProbabilityTheory.md1NormalizedWaitCDF_nonneg`,
  `ProbabilityTheory.md1NormalizedWaitCCDF_le_self`,
  `ProbabilityTheory.md1NormalizedWaitCCDF_pos`,
  `ProbabilityTheory.md1WaitCCDF_pos`,
  `ProbabilityTheory.md1WaitCCDF_le_self`: continuity on $[0, \infty)$ and exact range $(0, \rho]$.
* `ProbabilityTheory.antitone_md1NormalizedWaitCCDF`,
  `ProbabilityTheory.strictAntiOn_md1NormalizedWaitCCDF_Ici_zero`,
  `ProbabilityTheory.antitoneOn_md1WaitCCDF_Ici_zero`,
  `ProbabilityTheory.strictAntiOn_md1WaitCCDF_Ici_zero`,
  `ProbabilityTheory.strictMonoOn_md1WaitCCDF_serviceTime`,
  `ProbabilityTheory.strictMonoOn_md1WaitCCDF_load`: monotonicity and strict monotonicity in the
  waiting threshold $T$, service time $T_{\mathrm{s}}$, and server load $\rho$.
* `ProbabilityTheory.one_add_lambertW_neg_div_exp_pos`,
  `ProbabilityTheory.one_add_lambertW_neg_div_exp_lt_one`,
  `ProbabilityTheory.md1WaitCCDF_self_le_iff_le_lambertW`,
  `ProbabilityTheory.self_le_of_md1WaitCCDF_le`,
  `ProbabilityTheory.one_add_lambertW_four_fifths_bounds`,
  `ProbabilityTheory.convex_sublevel_md1NormalizedWaitCCDF`,
  `ProbabilityTheory.convex_sublevel_md1WaitCCDF`: Lambert-$W$ zero-gap optimality threshold and
  unconditional sublevel-set convexity.
* `ProbabilityTheory.isProbabilityMeasure_md1StationaryMeasure`,
  `ProbabilityTheory.md1StationaryMeasure_real_Iic`,
  `ProbabilityTheory.md1StationaryMeasure_real_Ioi`,
  `ProbabilityTheory.strictRuinProb_dirac_eq_md1WaitCCDF`: Borel probability realization and
  Cramér–Lundberg ruin duality.

## References

* D. G. Kendall, *Some Problems in the Theory of Queues*, J. R. Stat. Soc. Ser. B **13** (1951),
  no. 2, 151–173, doi:10.1111/j.2517-6161.1951.tb00080.x.
* L. Takács, *Investigation of waiting time problems by reduction to Markov processes*, Acta Math.
  Acad. Sci. Hungar. **6** (1955), no. 1–2, 101–129, doi:10.1007/bf02021270.
* V. B. Iversen and L. Staalhagen, *Waiting time distribution in $M/D/1$ queueing systems*,
  Electron. Lett. **35** (1999), no. 25, 2184–2185, doi:10.1049/el:19991500.
* S. Asmussen, *Applied Probability and Queues*, 2nd ed., Springer (2003), doi:10.1007/b97236.
* S. Asmussen and H. Albrecher, *Ruin Probabilities*, 2nd ed., World Scientific (2010),
  doi:10.1142/7431.

## Tags

queueing theory, deterministic service, Pollaczek-Khinchine formula, Irwin-Hall distribution,
Lambert W function, Cramer-Lundberg model, ruin probability
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### Pollaczek–Khinchine Irwin–Hall series -/

private lemma cdf_irwinHallMeasure_nonneg (n : ℕ) (t : ℝ) :
    0 ≤ cdf (irwinHallMeasure n) t :=
  cdf_nonneg _ t

private lemma cdf_irwinHallMeasure_le_one (n : ℕ) (t : ℝ) :
    cdf (irwinHallMeasure n) t ≤ 1 :=
  cdf_le_one _ t

private lemma cdf_irwinHallMeasure_lt_one_of_lt {m : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (htm : t < (m : ℝ)) :
    cdf (irwinHallMeasure m) t < 1 := by
  have hs := (strictMonoOn_cdf_irwinHallMeasure m)
    (mem_Icc.2 ⟨ht, htm.le⟩) (mem_Icc.2 ⟨Nat.cast_nonneg m, le_rfl⟩) htm
  rwa [cdf_irwinHallMeasure_of_natCast_le m le_rfl] at hs

private lemma cdf_dirac_zero_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    cdf (Measure.dirac (0 : ℝ)) t = 1 := by
  simp [cdf_eq_real, ht]

private lemma cdf_dirac_zero_of_lt {t : ℝ} (ht : t < 0) :
    cdf (Measure.dirac (0 : ℝ)) t = 0 := by
  simp [cdf_eq_real, not_le_of_gt ht]

private lemma summable_pow_mul_cdf_irwinHall {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℝ) :
    Summable fun n : ℕ ↦ ρ ^ n * cdf (irwinHallMeasure n) t :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg hρ0 n) (cdf_irwinHallMeasure_nonneg n t))
    (fun n ↦ mul_le_of_le_one_right (pow_nonneg hρ0 n) (cdf_irwinHallMeasure_le_one n t))
    (summable_geometric_of_lt_one hρ0 hρ1)

private lemma cdf_irwinHallMeasure_eq_finset_sum {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    cdf (irwinHallMeasure n) t =
      ∑ ν ∈ Finset.range (Nat.floor t + 1),
        if ν ≤ n then (ν - t) ^ ν / (ν.factorial : ℝ) * (t - ν) ^ (n - ν) /
          ((n - ν).factorial : ℝ) else 0 := by
  set k : ℕ := Nat.floor t
  cases n with
  | zero =>
    -- Step 1: For n = 0, only the ν = 0 summand survives and evaluates to 1 = δ_0((-∞, t]).
    rw [irwinHallMeasure_zero, cdf_dirac_zero_of_nonneg ht]
    have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.succ_pos k)
    rw [Finset.sum_eq_single 0]
    · simp
    · intro ν _ hν0
      have hnot : ¬ (ν ≤ 0) := by omega
      simp [hnot]
    · intro hmem
      exact absurd h0 hmem
  | succ m =>
    -- Step 2: For n = m + 1, truncate the spline formula at ν ≤ min k (m + 1).
    have hm : 0 < m + 1 := Nat.succ_pos m
    rw [cdf_irwinHallMeasure_eq hm t, Finset.sum_div]
    have hle1 : min k (m + 1) + 1 ≤ m + 2 := Nat.add_le_add_right (min_le_right k (m + 1)) 1
    have hle2 : min k (m + 1) + 1 ≤ k + 1 := Nat.add_le_add_right (min_le_left k (m + 1)) 1
    have hsplit_left :
        (∑ ν ∈ Finset.range (m + 2), (-1 : ℝ) ^ ν * ((m + 1).choose ν : ℝ) *
          max (t - ν) 0 ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        ∑ ν ∈ Finset.range (min k (m + 1) + 1),
          (-1 : ℝ) ^ ν * ((m + 1).choose ν : ℝ) * (t - ν) ^ (m + 1) /
            ((m + 1).factorial : ℝ) := by
      rw [← Finset.sum_subset (Finset.range_mono hle1) fun ν hν1 hν2 ↦ ?_]
      · refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have hνk : ν ≤ k := Nat.le_of_lt_succ ((Finset.mem_range.1 hν).trans_le hle2)
        have hvk : (ν : ℝ) ≤ k := by exact_mod_cast hνk
        have hvt : 0 ≤ t - (ν : ℝ) := by linarith [Nat.floor_le ht]
        rw [max_eq_left hvt]
      · simp only [Finset.mem_range, not_lt] at hν1 hν2
        have hmin : min k (m + 1) = k := by
          rcases le_total k (m + 1) with hk | hm1
          · exact min_eq_left hk
          · exfalso; rw [min_eq_right hm1] at hν2; omega
        have hkvR : (k : ℝ) + 1 ≤ (ν : ℝ) := by exact_mod_cast (hmin ▸ hν2)
        have hlt : t - (ν : ℝ) < 0 := by linarith [Nat.lt_floor_add_one t]
        rw [max_eq_right hlt.le, zero_pow hm.ne', mul_zero, zero_div]
    -- Step 3: Truncate the target sum at min k (m + 1) and rewrite each binomial summand.
    have hsplit_right :
        (∑ ν ∈ Finset.range (k + 1),
          if ν ≤ m + 1 then (ν - t) ^ ν / (ν.factorial : ℝ) * (t - ν) ^ (m + 1 - ν) /
            ((m + 1 - ν).factorial : ℝ) else 0) =
        ∑ ν ∈ Finset.range (min k (m + 1) + 1),
          (-1 : ℝ) ^ ν * ((m + 1).choose ν : ℝ) * (t - ν) ^ (m + 1) /
            ((m + 1).factorial : ℝ) := by
      rw [← Finset.sum_subset (Finset.range_mono hle2) fun ν hν1 hν2 ↦ ?_]
      · refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have hle : ν ≤ m + 1 := Nat.le_of_lt_succ ((Finset.mem_range.1 hν).trans_le hle1)
        rw [ite_eq_left hle]
        have hpow : (t - (ν : ℝ)) ^ (m + 1) = (t - ν) ^ ν * (t - ν) ^ (m + 1 - ν) := by
          rw [← pow_add, Nat.add_sub_cancel' hle]
        have hneg : ((-1 : ℝ) ^ ν) * (t - ν) ^ ν = (ν - t) ^ ν := by
          rw [← mul_pow]
          congr 1
          ring
        have hchoose : ((m + 1).choose ν : ℝ) * (ν.factorial : ℝ) *
            ((m + 1 - ν).factorial : ℝ) = ((m + 1).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
        have hf1 : (ν.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hf2 : ((m + 1 - ν).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hf3 : ((m + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        rw [hpow, ← mul_assoc, mul_right_comm ((-1 : ℝ) ^ ν), hneg]
        field_simp
        rw [← hchoose]
        ring
      · simp only [Finset.mem_range, not_lt] at hν1 hν2
        have hνk : ν ≤ k := Nat.lt_succ_iff.mp hν1
        have hnot : ¬ (ν ≤ m + 1) := by
          intro hle
          have hmin : ν ≤ min k (m + 1) := le_min hνk hle
          omega
        exact ite_eq_right hnot
    exact hsplit_left.trans hsplit_right.symm

private lemma hasSum_shifted_exp_term (ρ t : ℝ) (ν : ℕ) :
    HasSum (fun n : ℕ ↦
      if ν ≤ n then ρ ^ n * ((ν - t) ^ ν / (ν.factorial : ℝ) *
        (t - ν) ^ (n - ν) / ((n - ν).factorial : ℝ)) else 0)
      ((ρ * (ν - t)) ^ ν / (ν.factorial : ℝ) * Real.exp (-ρ * (ν - t))) := by
  have hexp : HasSum (fun m : ℕ ↦ (ρ * (t - ν)) ^ m / (m.factorial : ℝ))
      (Real.exp (ρ * (t - ν))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (ρ * (t - ν))
  have hmul : HasSum
      (fun m : ℕ ↦ ((ρ * (ν - t)) ^ ν / (ν.factorial : ℝ)) *
        ((ρ * (t - ν)) ^ m / (m.factorial : ℝ)))
      ((ρ * (ν - t)) ^ ν / (ν.factorial : ℝ) * Real.exp (-ρ * (ν - t))) := by
    convert hexp.mul_left ((ρ * (ν - t)) ^ ν / (ν.factorial : ℝ)) using 2
    ring_nf
  have hrange : (∑ i ∈ Finset.range ν,
      if ν ≤ i then ρ ^ i * ((ν - t) ^ ν / (ν.factorial : ℝ) *
        (t - ν) ^ (i - ν) / ((i - ν).factorial : ℝ)) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right (not_le_of_gt (Finset.mem_range.1 hi))
  rw [← hasSum_nat_add_iff' ν, hrange, sub_zero]
  convert hmul using 1
  ext m
  rw [ite_eq_left (Nat.le_add_left ν m), Nat.add_sub_cancel, pow_add, mul_pow, mul_pow]
  ring

/-- **Pollaczek–Khinchine Irwin–Hall series**: for every `ρ t : ℝ`,
`md1NormalizedWaitCDF ρ t = (1 - ρ) * ∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t`. -/
theorem md1NormalizedWaitCDF_eq_tsum_irwinHall (ρ t : ℝ) :
    md1NormalizedWaitCDF ρ t =
      (1 - ρ) * ∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t := by
  by_cases ht : t < 0
  · rw [md1NormalizedWaitCDF_of_neg ρ ht]
    have hzero : (fun n : ℕ ↦ ρ ^ n * cdf (irwinHallMeasure n) t) = fun _ ↦ 0 := by
      ext n
      rcases n with _ | m
      · rw [irwinHallMeasure_zero, cdf_dirac_zero_of_lt ht, mul_zero]
      · rw [cdf_irwinHallMeasure_of_nonpos (Nat.succ_pos m) ht.le, mul_zero]
    rw [hzero, tsum_zero, mul_zero]
  · push Not at ht
    rw [md1NormalizedWaitCDF_of_nonneg ρ ht]
    congr 1
    set k : ℕ := Nat.floor t
    let f : ℕ → ℕ → ℝ := fun ν n ↦
      if ν ≤ n then ρ ^ n * ((ν - t) ^ ν / (ν.factorial : ℝ) *
        (t - ν) ^ (n - ν) / ((n - ν).factorial : ℝ)) else 0
    have hsum : ∀ ν ∈ Finset.range (k + 1), Summable (f ν) := fun ν _ ↦
      (hasSum_shifted_exp_term ρ t ν).summable
    have hexch : (∑' n : ℕ, ∑ ν ∈ Finset.range (k + 1), f ν n) =
        ∑ ν ∈ Finset.range (k + 1), ∑' n : ℕ, f ν n :=
      Summable.tsum_finsetSum hsum
    have hlhs : (∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t) =
        ∑' n : ℕ, ∑ ν ∈ Finset.range (k + 1), f ν n := by
      congr 1
      ext n
      rw [cdf_irwinHallMeasure_eq_finset_sum ht n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp only [f]
      split_ifs <;> simp
    rw [hlhs, hexch]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    exact (hasSum_shifted_exp_term ρ t ν).tsum_eq.symm

/-- Pollaczek–Khinchine Irwin–Hall series for the normalized $M/D/1$ waiting-time CCDF. -/
theorem md1NormalizedWaitCCDF_eq_tsum_irwinHall (ρ t : ℝ) :
    md1NormalizedWaitCCDF ρ t =
      1 - (1 - ρ) * ∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t := by
  rw [md1NormalizedWaitCCDF_def, md1NormalizedWaitCDF_eq_tsum_irwinHall ρ t]

/-- Abel-summed positive-increment series for the normalized $M/D/1$ waiting-time CCDF on `[0, ∞)`:
`md1NormalizedWaitCCDF ρ t = ∑' n : ℕ, ρ ^ (n + 1) * (cdf (irwinHallMeasure n) t -
cdf (irwinHallMeasure (n + 1)) t)`. -/
theorem md1NormalizedWaitCCDF_eq_tsum_diff {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    md1NormalizedWaitCCDF ρ t =
      ∑' n : ℕ, ρ ^ (n + 1) *
        (cdf (irwinHallMeasure n) t - cdf (irwinHallMeasure (n + 1)) t) := by
  rw [md1NormalizedWaitCCDF_eq_tsum_irwinHall ρ t]
  have hs0 := summable_pow_mul_cdf_irwinHall hρ0 hρ1 t
  have hs1 : Summable fun n : ℕ ↦ ρ ^ (n + 1) * cdf (irwinHallMeasure n) t := by
    simpa [pow_succ', mul_assoc] using hs0.mul_left ρ
  have hs2 : Summable fun n : ℕ ↦ ρ ^ (n + 1) * cdf (irwinHallMeasure (n + 1)) t := by
    simpa using (summable_nat_add_iff 1).2 hs0
  have hshift : (∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t) =
      1 + ∑' n : ℕ, ρ ^ (n + 1) * cdf (irwinHallMeasure (n + 1)) t := by
    rw [hs0.tsum_eq_zero_add]
    simp [irwinHallMeasure_zero, cdf_dirac_zero_of_nonneg ht]
  have hmul : ρ * (∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t) =
      ∑' n : ℕ, ρ ^ (n + 1) * cdf (irwinHallMeasure n) t := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    rw [pow_succ', mul_assoc]
  have hsub : (∑' n : ℕ, ρ ^ (n + 1) * cdf (irwinHallMeasure n) t) -
      (∑' n : ℕ, ρ ^ (n + 1) * cdf (irwinHallMeasure (n + 1)) t) =
      ∑' n : ℕ, ρ ^ (n + 1) *
        (cdf (irwinHallMeasure n) t - cdf (irwinHallMeasure (n + 1)) t) := by
    rw [← hs1.tsum_sub hs2]
    congr 1
    ext n
    ring
  linarith

/-! ### Continuity and range on $[0, \infty)$ -/

/-- Continuity of `md1NormalizedWaitCDF ρ` on `[0, ∞)`. -/
theorem continuousOn_md1NormalizedWaitCDF_Ici_zero (ρ : ℝ) :
    ContinuousOn (md1NormalizedWaitCDF ρ) (Ici 0) := by
  have hIcc : ∀ n : ℕ, ContinuousOn (md1NormalizedWaitCDF ρ) (Icc 0 (n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      simp [continuousOn_singleton]
    | succ k ih =>
      have hunion : Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) =
          Icc (0 : ℝ) (k : ℝ) ∪ Icc (k : ℝ) ((k : ℝ) + 1) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (Icc_union_Icc_eq_Icc (Nat.cast_nonneg k) (by linarith)).symm
      rw [hunion]
      refine ContinuousOn.union_of_isClosed ih ?_ isClosed_Icc isClosed_Icc
      let g : ℝ → ℝ := fun x ↦ (1 - ρ) * ∑ ν ∈ Finset.range (k + 1),
        (ρ * ((ν : ℝ) - x)) ^ ν / (ν.factorial : ℝ) * Real.exp (-ρ * ((ν : ℝ) - x))
      have hg : Continuous g := by
        unfold g
        fun_prop
      exact hg.continuousOn.congr fun x hx ↦
        md1NormalizedWaitCDF_eq_sum_of_Icc ρ k hx.1 hx.2
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hcw : ContinuousWithinAt (md1NormalizedWaitCDF ρ) (Icc 0 (n : ℝ)) t :=
    (hIcc n) t ⟨ht, hn.le⟩
  have hmem : Icc (0 : ℝ) (n : ℝ) ∈ 𝓝[Ici 0] t := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hn), self_mem_nhdsWithin] with x hxn hx0
    exact ⟨hx0, hxn.le⟩
  exact hcw.mono_of_mem_nhdsWithin hmem

/-- Continuity of `md1NormalizedWaitCCDF ρ` on `[0, ∞)`. -/
theorem continuousOn_md1NormalizedWaitCCDF_Ici_zero (ρ : ℝ) :
    ContinuousOn (md1NormalizedWaitCCDF ρ) (Ici 0) :=
  continuousOn_const.sub (continuousOn_md1NormalizedWaitCDF_Ici_zero ρ)

/-- Continuity of the unnormalized waiting-time CCDF `md1WaitCCDF ρ Ts` on `[0, ∞)`. -/
theorem continuousOn_md1WaitCCDF_Ici_zero (ρ : ℝ) {Ts : ℝ} (hTs : 0 < Ts) :
    ContinuousOn (md1WaitCCDF ρ Ts) (Ici 0) := by
  have hdiv : ContinuousOn (fun T : ℝ ↦ T / Ts) (Ici 0) :=
    (continuous_id.div_const Ts).continuousOn
  have hmaps : MapsTo (fun T : ℝ ↦ T / Ts) (Ici 0) (Ici 0) := fun T hT ↦
    div_nonneg hT hTs.le
  exact (continuousOn_md1NormalizedWaitCCDF_Ici_zero ρ).comp hdiv hmaps

/-- Nonnegativity of `md1NormalizedWaitCDF ρ t` for `0 ≤ ρ < 1`. -/
theorem md1NormalizedWaitCDF_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℝ) :
    0 ≤ md1NormalizedWaitCDF ρ t := by
  rw [md1NormalizedWaitCDF_eq_tsum_irwinHall ρ t]
  exact mul_nonneg (sub_nonneg.2 hρ1.le)
    (tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hρ0 n) (cdf_irwinHallMeasure_nonneg n t))

/-- Upper bound `md1NormalizedWaitCCDF ρ t ≤ ρ` for `0 ≤ ρ < 1` and `0 ≤ t`. -/
theorem md1NormalizedWaitCCDF_le_self {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    md1NormalizedWaitCCDF ρ t ≤ ρ := by
  rw [md1NormalizedWaitCCDF_eq_tsum_irwinHall ρ t]
  have hs := summable_pow_mul_cdf_irwinHall hρ0 hρ1 t
  have hge : 1 ≤ ∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t := by
    calc (1 : ℝ) = ρ ^ 0 * cdf (irwinHallMeasure 0) t := by
          simp [irwinHallMeasure_zero, cdf_dirac_zero_of_nonneg ht]
      _ ≤ ∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t :=
          hs.le_tsum 0 fun n _ ↦ mul_nonneg (pow_nonneg hρ0 n) (cdf_irwinHallMeasure_nonneg n t)
  have h1 : 1 - ρ ≤ (1 - ρ) * ∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t :=
    le_mul_of_one_le_right (sub_nonneg.2 hρ1.le) hge
  linarith

/-- Strict positivity `0 < md1NormalizedWaitCCDF ρ t` for `0 < ρ < 1` and `0 ≤ t`. -/
theorem md1NormalizedWaitCCDF_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < md1NormalizedWaitCCDF ρ t := by
  rw [md1NormalizedWaitCCDF_eq_tsum_irwinHall ρ t]
  have hs := summable_pow_mul_cdf_irwinHall hρ0.le hρ1 t
  have hgeom := summable_geometric_of_lt_one hρ0.le hρ1
  set m : ℕ := Nat.floor t + 1
  have hm_strict : cdf (irwinHallMeasure m) t < 1 :=
    cdf_irwinHallMeasure_lt_one_of_lt ht (by exact_mod_cast Nat.lt_floor_add_one t)
  have hlt : (∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t) < ∑' n : ℕ, ρ ^ n := by
    refine hs.tsum_lt_tsum (i := m)
      (fun n ↦ mul_le_of_le_one_right (pow_nonneg hρ0.le n) (cdf_irwinHallMeasure_le_one n t))
      (mul_lt_of_lt_one_right (pow_pos hρ0 m) hm_strict) hgeom
  rw [tsum_geometric_of_lt_one hρ0.le hρ1] at hlt
  have hmul : (1 - ρ) * (∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t) < 1 := by
    have h1 := mul_lt_mul_of_pos_left hlt (sub_pos.2 hρ1)
    rwa [mul_inv_cancel₀ (sub_ne_zero.2 hρ1.ne')] at h1
  linarith

/-- Strict positivity `0 < md1WaitCCDF ρ Ts T` for `0 < ρ < 1`, `0 < Ts`, and `0 ≤ T`. -/
theorem md1WaitCCDF_pos {ρ Ts T : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hTs : 0 < Ts) (hT : 0 ≤ T) :
    0 < md1WaitCCDF ρ Ts T :=
  md1NormalizedWaitCCDF_pos hρ0 hρ1 (div_nonneg hT hTs.le)

/-- Upper bound `md1WaitCCDF ρ Ts T ≤ ρ` for `0 ≤ ρ < 1`, `0 < Ts`, and `0 ≤ T`. -/
theorem md1WaitCCDF_le_self {ρ Ts T : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hTs : 0 < Ts) (hT : 0 ≤ T) :
    md1WaitCCDF ρ Ts T ≤ ρ :=
  md1NormalizedWaitCCDF_le_self hρ0 hρ1 (div_nonneg hT hTs.le)

/-! ### Monotonicity in threshold $T$, service time $T_{\mathrm{s}}$, and load $\rho$ -/

private lemma cdf_irwinHallMeasure_succ_le (n : ℕ) (t : ℝ) :
    cdf (irwinHallMeasure (n + 1)) t ≤ cdf (irwinHallMeasure n) t := by
  rw [cdf_irwinHallMeasure_succ n t]
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ cdf (irwinHallMeasure n) (t - y)) volume 0 1 :=
    (Monotone.comp_antitone (monotone_cdf (irwinHallMeasure n))
      fun _ _ h ↦ sub_le_sub_left h t).intervalIntegrable
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ cdf (irwinHallMeasure n) t) volume 0 1 :=
    intervalIntegrable_const
  simpa using intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun y hy ↦
    monotone_cdf (irwinHallMeasure n) (by linarith [hy.1])

private lemma cdf_irwinHallMeasure_floor_add_one_lt {t : ℝ} (ht : 0 ≤ t) :
    cdf (irwinHallMeasure (Nat.floor t + 1)) t < cdf (irwinHallMeasure (Nat.floor t)) t := by
  have hkt : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht
  have htk1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
  cases hfl : Nat.floor t with
  | zero =>
    rw [irwinHallMeasure_zero, cdf_dirac_zero_of_nonneg ht, irwinHallMeasure_one,
      cdf_uniformMeasure zero_lt_one]
    rw [hfl] at htk1
    have ht1 : t < 1 := by simpa using htk1
    split_ifs <;> linarith
  | succ m =>
    rw [hfl] at hkt htk1
    have hk_eq : cdf (irwinHallMeasure (m + 1)) t = 1 :=
      cdf_irwinHallMeasure_of_natCast_le (m + 1) hkt
    have hlt : t < ((m + 2 : ℕ) : ℝ) := by
      push_cast at htk1 ⊢
      linarith
    have hm1_eq : cdf (irwinHallMeasure (m + 2)) t < 1 :=
      cdf_irwinHallMeasure_lt_one_of_lt ht hlt
    linarith

private lemma summable_pow_succ_mul_cdf_diff {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun n : ℕ ↦
      ρ ^ (n + 1) * (cdf (irwinHallMeasure n) t - cdf (irwinHallMeasure (n + 1)) t) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg hρ0 (n + 1)) (sub_nonneg.2 (cdf_irwinHallMeasure_succ_le n t)))
    (fun n ↦ ?_) ((summable_geometric_of_lt_one hρ0 hρ1).mul_left ρ)
  have hdiff_le : cdf (irwinHallMeasure n) t - cdf (irwinHallMeasure (n + 1)) t ≤ 1 :=
    (sub_le_self _ (cdf_irwinHallMeasure_nonneg (n + 1) t)).trans (cdf_irwinHallMeasure_le_one n t)
  rw [pow_succ']
  simpa using mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hρ0 (pow_nonneg hρ0 n))

/-- For `0 ≤ ρ < 1`, `md1NormalizedWaitCCDF ρ` is antitone on `ℝ`. -/
theorem antitone_md1NormalizedWaitCCDF {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Antitone (md1NormalizedWaitCCDF ρ) := by
  intro t1 t2 h12
  rw [md1NormalizedWaitCCDF_eq_tsum_irwinHall ρ t1,
    md1NormalizedWaitCCDF_eq_tsum_irwinHall ρ t2]
  have hs1 := summable_pow_mul_cdf_irwinHall hρ0 hρ1 t1
  have hs2 := summable_pow_mul_cdf_irwinHall hρ0 hρ1 t2
  have hsum : (∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t1) ≤
      ∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t2 :=
    hs1.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
      (monotone_cdf (irwinHallMeasure n) h12) (pow_nonneg hρ0 n)) hs2
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hρ1.le)
  linarith

/-- For `0 < ρ < 1`, `md1NormalizedWaitCCDF ρ` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_md1NormalizedWaitCCDF_Ici_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    StrictAntiOn (md1NormalizedWaitCCDF ρ) (Ici 0) := by
  intro t1 ht1 t2 ht2 h12
  rw [md1NormalizedWaitCCDF_eq_tsum_irwinHall ρ t1,
    md1NormalizedWaitCCDF_eq_tsum_irwinHall ρ t2]
  have hs1 := summable_pow_mul_cdf_irwinHall hρ0.le hρ1 t1
  have hs2 := summable_pow_mul_cdf_irwinHall hρ0.le hρ1 t2
  set m : ℕ := Nat.floor t2 + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_lt : cdf (irwinHallMeasure m) t1 < cdf (irwinHallMeasure m) t2 := by
    have ht2m : t2 < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one t2
    rcases eq_or_lt_of_le ht1 with rfl | ht1_pos
    · rw [cdf_irwinHallMeasure_of_nonpos hm_pos le_rfl]
      simpa [cdf_irwinHallMeasure_of_nonpos hm_pos le_rfl] using
        (strictMonoOn_cdf_irwinHallMeasure m)
          (mem_Icc.2 ⟨le_rfl, Nat.cast_nonneg m⟩) (mem_Icc.2 ⟨h12.le, ht2m.le⟩) h12
    · exact (strictMonoOn_cdf_irwinHallMeasure m)
        (mem_Icc.2 ⟨ht1_pos.le, (h12.trans ht2m).le⟩) (mem_Icc.2 ⟨ht2, ht2m.le⟩) h12
  have hlt : (∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t1) <
      ∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) t2 :=
    hs1.tsum_lt_tsum (i := m)
      (fun n ↦ mul_le_mul_of_nonneg_left
        (monotone_cdf (irwinHallMeasure n) h12.le) (pow_nonneg hρ0.le n))
      (mul_lt_mul_of_pos_left hm_lt (pow_pos hρ0 m)) hs2
  have hmul := mul_lt_mul_of_pos_left hlt (sub_pos.2 hρ1)
  linarith

/-- For `0 ≤ ρ < 1` and `0 < Ts`, `md1WaitCCDF ρ Ts` is antitone on `[0, ∞)`. -/
theorem antitoneOn_md1WaitCCDF_Ici_zero {ρ Ts : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hTs : 0 < Ts) :
    AntitoneOn (md1WaitCCDF ρ Ts) (Ici 0) := fun _ _ _ _ h12 ↦
  antitone_md1NormalizedWaitCCDF hρ0 hρ1 (div_le_div_of_nonneg_right h12 hTs.le)

/-- For `0 < ρ < 1` and `0 < Ts`, `md1WaitCCDF ρ Ts` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_md1WaitCCDF_Ici_zero {ρ Ts : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hTs : 0 < Ts) :
    StrictAntiOn (md1WaitCCDF ρ Ts) (Ici 0) := fun _ hT1 _ hT2 h12 ↦
  strictAntiOn_md1NormalizedWaitCCDF_Ici_zero hρ0 hρ1
    (div_nonneg hT1 hTs.le) (div_nonneg hT2 hTs.le) (div_lt_div_of_pos_right h12 hTs)

/-- Holding load `0 < ρ < 1` and threshold `0 < T` fixed, `Ts ↦ md1WaitCCDF ρ Ts T` is strictly
increasing on `(0, ∞)` (larger service time means slower service and larger waiting probability). -/
theorem strictMonoOn_md1WaitCCDF_serviceTime {ρ T : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hT : 0 < T) :
    StrictMonoOn (fun Ts : ℝ ↦ md1WaitCCDF ρ Ts T) (Ioi 0) := fun _ h1 _ h2 h12 ↦
  strictAntiOn_md1NormalizedWaitCCDF_Ici_zero hρ0 hρ1
    (div_nonneg hT.le (le_of_lt h2)) (div_nonneg hT.le (le_of_lt h1))
    (div_lt_div_of_pos_left hT h1 h12)

/-- Holding service time `0 < Ts` and threshold `0 ≤ T` fixed, `ρ ↦ md1WaitCCDF ρ Ts T` is
strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_md1WaitCCDF_load {Ts T : ℝ} (hTs : 0 < Ts) (hT : 0 ≤ T) :
    StrictMonoOn (fun ρ : ℝ ↦ md1WaitCCDF ρ Ts T) (Ico 0 1) := by
  intro ρ1 h1 ρ2 h2 h12
  -- Step 1: Expand both sides into positive-increment Abel series at t = T / Ts ≥ 0.
  set t : ℝ := T / Ts
  have ht : 0 ≤ t := div_nonneg hT hTs.le
  change md1NormalizedWaitCCDF ρ1 t < md1NormalizedWaitCCDF ρ2 t
  rw [md1NormalizedWaitCCDF_eq_tsum_diff h1.1 h1.2 ht,
    md1NormalizedWaitCCDF_eq_tsum_diff h2.1 h2.2 ht]
  have hs1 := summable_pow_succ_mul_cdf_diff (t := t) h1.1 h1.2
  have hs2 := summable_pow_succ_mul_cdf_diff (t := t) h2.1 h2.2
  -- Step 2: Compare termwise and obtain strict inequality at k = ⌊t⌋.
  set k : ℕ := Nat.floor t
  have hk_pos : 0 < cdf (irwinHallMeasure k) t - cdf (irwinHallMeasure (k + 1)) t :=
    sub_pos.2 (cdf_irwinHallMeasure_floor_add_one_lt ht)
  have hpow_lt : ρ1 ^ (k + 1) < ρ2 ^ (k + 1) :=
    pow_lt_pow_left₀ h12 h1.1 (Nat.succ_ne_zero k)
  exact hs1.tsum_lt_tsum (i := k)
    (fun n ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1.1 h12.le (n + 1))
      (sub_nonneg.2 (cdf_irwinHallMeasure_succ_le n t)))
    (mul_lt_mul_of_pos_right hpow_lt hk_pos) hs2

/-! ### Lambert-$W$ zero-gap optimality threshold and sublevel-set convexity -/

/-- For every `0 < ωmin < 1`, the Lambert-$W$ threshold `1 + Real.lambertW (-ωmin / Real.exp 1)`
is strictly positive. -/
theorem one_add_lambertW_neg_div_exp_pos {ωmin : ℝ} (hω1 : ωmin < 1) :
    0 < 1 + Real.lambertW (-ωmin / Real.exp 1) := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hgt : -Real.exp (-1) < -ωmin / Real.exp 1 := by
    rw [Real.exp_neg, neg_div, neg_lt_neg_iff, div_eq_mul_inv]
    exact mul_lt_of_lt_one_left (inv_pos.2 hexp_pos) hω1
  linarith [Real.lambertW_neg_one_lt hgt]

/-- For every `0 < ωmin ≤ 1`, the Lambert-$W$ threshold `1 + Real.lambertW (-ωmin / Real.exp 1)`
lies strictly below `1`. -/
theorem one_add_lambertW_neg_div_exp_lt_one {ωmin : ℝ} (hω0 : 0 < ωmin) (hω1 : ωmin ≤ 1) :
    1 + Real.lambertW (-ωmin / Real.exp 1) < 1 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hneg : -ωmin / Real.exp 1 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hω0) hexp_pos
  have hge : -Real.exp (-1) ≤ -ωmin / Real.exp 1 := by
    rw [Real.exp_neg, neg_div, neg_le_neg_iff, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_pos.2 hexp_pos).le hω1
  have hW : Real.lambertW (-ωmin / Real.exp 1) < 0 := by
    by_contra hle
    push Not at hle
    have hmul : -ωmin / Real.exp 1 ≥ 0 := by
      rw [← Real.lambertW_mul_exp hge]
      exact mul_nonneg hle (Real.exp_pos _).le
    linarith
  linarith

/-- **Lambert-$W$ waiting-tail threshold equivalence**: for `0 ≤ ρ`, `0 < Ts`, and
`-1 ≤ -ωmin / Real.exp 1`,
`1 - ωmin ≤ md1WaitCCDF ρ Ts Ts ↔ 1 + Real.lambertW (-ωmin / Real.exp 1) ≤ ρ`. -/
theorem md1WaitCCDF_self_le_iff_le_lambertW {ρ Ts ωmin : ℝ}
    (hρ0 : 0 ≤ ρ) (hTs : 0 < Ts) (hω : -Real.exp (-1) ≤ -ωmin / Real.exp 1) :
    1 - ωmin ≤ md1WaitCCDF ρ Ts Ts ↔ 1 + Real.lambertW (-ωmin / Real.exp 1) ≤ ρ := by
  rw [md1WaitCCDF_def, div_self hTs.ne', md1NormalizedWaitCCDF_one]
  set x : ℝ := -ωmin / Real.exp 1
  have h1 : 1 - ωmin ≤ 1 - (1 - ρ) * Real.exp ρ ↔
      x ≤ (ρ - 1) * Real.exp (ρ - 1) := by
    have hexp : Real.exp ρ = Real.exp 1 * Real.exp (ρ - 1) := by
      rw [← Real.exp_add]
      ring_nf
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [hexp, div_le_iff₀ hexp_pos]
    constructor <;> intro h <;> nlinarith
  have h2 : 1 + Real.lambertW x ≤ ρ ↔ Real.lambertW x ≤ ρ - 1 := by
    constructor <;> intro h <;> linarith
  rw [h1, h2, ← Real.lambertW_le_iff hω (by linarith)]

/-- **Zero-gap convexity regime theorem**: whenever `0 < ρ < 1`, `0 < Ts`, `0 ≤ T`,
`md1WaitCCDF ρ Ts T ≤ 1 - ωmin`, and `1 + Real.lambertW (-ωmin / Real.exp 1) ≤ ρ`, any feasible
waiting threshold `T` satisfies `Ts ≤ T`. -/
theorem self_le_of_md1WaitCCDF_le {ρ Ts T ωmin : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hTs : 0 < Ts) (hT : 0 ≤ T)
    (hccdf : md1WaitCCDF ρ Ts T ≤ 1 - ωmin)
    (hω : -Real.exp (-1) ≤ -ωmin / Real.exp 1)
    (hload : 1 + Real.lambertW (-ωmin / Real.exp 1) ≤ ρ) :
    Ts ≤ T := by
  have hself : 1 - ωmin ≤ md1WaitCCDF ρ Ts Ts :=
    (md1WaitCCDF_self_le_iff_le_lambertW hρ0.le hTs hω).2 hload
  by_contra hlt
  push Not at hlt
  have hstrict := strictAntiOn_md1WaitCCDF_Ici_zero hρ0 hρ1 hTs hT hTs.le hlt
  linarith

private lemma abs_exp_sub_taylor6_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)| ≤
      |x| ^ 6 * (7 / ((Nat.factorial 6 : ℝ) * 6)) := by
  have hx_abs : |x| ≤ 1 := by rwa [abs_of_nonneg hx0]
  simpa using Real.exp_bound (x := x) hx_abs (n := 6) (by norm_num)

/-- Baseline numerical bound for `ωmin = 4 / 5` (`0.8`):
`0.528 < 1 + Real.lambertW (-(4 / 5) / Real.exp 1) < 0.529`. -/
theorem one_add_lambertW_four_fifths_bounds :
    (528 / 1000 : ℝ) < 1 + Real.lambertW (-(4 / 5 : ℝ) / Real.exp 1) ∧
      1 + Real.lambertW (-(4 / 5 : ℝ) / Real.exp 1) < 529 / 1000 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hx_ge : -Real.exp (-1) < -(4 / 5 : ℝ) / Real.exp 1 := by
    rw [Real.exp_neg, neg_div, neg_lt_neg_iff, div_eq_mul_inv]
    exact mul_lt_of_lt_one_left (inv_pos.2 hexp_pos) (by norm_num)
  set x : ℝ := -(4 / 5 : ℝ) / Real.exp 1
  have hlow : -472 / 1000 < Real.lambertW x := by
    set w : ℝ := -472 / 1000
    have hw : -1 ≤ w := by norm_num
    have hexp_gt : (16951 / 10000 : ℝ) < Real.exp (528 / 1000) := by
      have hb := abs_exp_sub_taylor6_le (x := (528 / 1000 : ℝ)) (by norm_num) (by norm_num)
      have habs := (abs_sub_le_iff.1 hb).2
      norm_num [Finset.sum_range_succ] at habs ⊢
      linarith
    have hwx : w * Real.exp w < x := by
      rw [lt_div_iff₀ hexp_pos]
      have hcomb : w * Real.exp w * Real.exp 1 = -(472 / 1000 : ℝ) * Real.exp (528 / 1000) := by
        rw [mul_assoc, ← Real.exp_add]
        norm_num [w]
      rw [hcomb]
      linarith
    have hle : w ≤ Real.lambertW x := (Real.le_lambertW_iff hx_ge.le hw).2 hwx.le
    refine lt_of_le_of_ne hle fun h ↦ ?_
    have hmul : w * Real.exp w = x := h ▸ Real.lambertW_mul_exp hx_ge.le
    linarith
  have hhigh : Real.lambertW x ≤ -4715 / 10000 := by
    set w : ℝ := -4715 / 10000
    have hw : -1 ≤ w := by norm_num
    have hexp_lt : Real.exp (5285 / 10000) < (16965 / 10000 : ℝ) := by
      have hb := abs_exp_sub_taylor6_le (x := (5285 / 10000 : ℝ)) (by norm_num) (by norm_num)
      have habs := (abs_sub_le_iff.1 hb).1
      norm_num [Finset.sum_range_succ] at habs ⊢
      linarith
    have hwx : x ≤ w * Real.exp w := by
      rw [div_le_iff₀ hexp_pos]
      have hcomb : w * Real.exp w * Real.exp 1 =
          -(4715 / 10000 : ℝ) * Real.exp (5285 / 10000) := by
        rw [mul_assoc, ← Real.exp_add]
        norm_num [w]
      rw [hcomb]
      linarith
    exact (Real.lambertW_le_iff hx_ge.le hw).2 hwx
  exact ⟨by linarith, by linarith⟩

/-- Every sublevel set `{t ≥ 0 | md1NormalizedWaitCCDF ρ t ≤ c}` is unconditionally convex on `ℝ`
whenever `0 ≤ ρ < 1` (even when `ln 2 < ρ < 1` makes `md1NormalizedWaitCCDF ρ` non-convex). -/
theorem convex_sublevel_md1NormalizedWaitCCDF {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (c : ℝ) :
    Convex ℝ {t : ℝ | 0 ≤ t ∧ md1NormalizedWaitCCDF ρ t ≤ c} :=
  ((antitone_md1NormalizedWaitCCDF hρ0 hρ1).antitoneOn (Ici 0)).convex_le (convex_Ici 0) c

/-- Every unnormalized waiting-time sublevel set `{T ≥ 0 | md1WaitCCDF ρ Ts T ≤ c}` is
unconditionally convex on `ℝ` whenever `0 ≤ ρ < 1` and `0 < Ts`. -/
theorem convex_sublevel_md1WaitCCDF {ρ Ts : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hTs : 0 < Ts)
    (c : ℝ) :
    Convex ℝ {T : ℝ | 0 ≤ T ∧ md1WaitCCDF ρ Ts T ≤ c} :=
  (antitoneOn_md1WaitCCDF_Ici_zero hρ0 hρ1 hTs).convex_le (convex_Ici 0) c

/-! ### Compound-geometric stationary measure and Cramér–Lundberg ruin duality -/

/-- Canonical compound-geometric Irwin–Hall Borel probability measure representing the stationary
$M/D/1$ waiting-time distribution with load `ρ` and deterministic service time `Ts`. -/
@[expose] def md1StationaryMeasure (ρ Ts : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ρ) •
    Measure.sum fun n : ℕ ↦ ENNReal.ofReal (ρ ^ n) • (irwinHallMeasure n).map (fun x ↦ Ts * x)

/-- Definitional unfolding lemma for `ProbabilityTheory.md1StationaryMeasure`. -/
theorem md1StationaryMeasure_def (ρ Ts : ℝ) :
    md1StationaryMeasure ρ Ts =
      ENNReal.ofReal (1 - ρ) •
        Measure.sum fun n : ℕ ↦ ENNReal.ofReal (ρ ^ n) •
          (irwinHallMeasure n).map (fun x ↦ Ts * x) :=
  rfl

/-- For `0 ≤ ρ < 1` and `0 < Ts`, `md1StationaryMeasure ρ Ts` is a Borel probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_md1StationaryMeasure {ρ Ts : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IsProbabilityMeasure (md1StationaryMeasure ρ Ts) := by
  refine ⟨?_⟩
  rw [md1StationaryMeasure_def, smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul]
  have hmap : ∀ n : ℕ, (irwinHallMeasure n).map (fun x ↦ Ts * x) univ = 1 := fun n ↦ by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
  simp_rw [hmap, mul_one]
  have htsum : (∑' n : ℕ, ENNReal.ofReal (ρ ^ n)) = ENNReal.ofReal (1 - ρ)⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hρ0 n)
      (summable_geometric_of_lt_one hρ0 hρ1), tsum_geometric_of_lt_one hρ0 hρ1]
  rw [htsum, ← ENNReal.ofReal_mul (sub_nonneg.2 hρ1.le),
    mul_inv_cancel₀ (sub_ne_zero.2 hρ1.ne'), ENNReal.ofReal_one]

/-- On `[0, ∞)`, the cumulative distribution function of `md1StationaryMeasure ρ Ts` coincides
identically with `md1WaitCDF ρ Ts`. -/
theorem md1StationaryMeasure_real_Iic {ρ Ts T : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hTs : 0 < Ts) :
    (md1StationaryMeasure ρ Ts).real (Iic T) = md1WaitCDF ρ Ts T := by
  rw [md1WaitCDF_def, md1NormalizedWaitCDF_eq_tsum_irwinHall ρ (T / Ts)]
  rw [measureReal_def, md1StationaryMeasure_def, smul_apply, smul_eq_mul,
    Measure.sum_apply _ measurableSet_Iic, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.2 hρ1.le)]
  congr 1
  have hterm : ∀ n : ℕ,
      (ENNReal.ofReal (ρ ^ n) • (irwinHallMeasure n).map (fun x ↦ Ts * x)) (Iic T) =
        ENNReal.ofReal (ρ ^ n * cdf (irwinHallMeasure n) (T / Ts)) := fun n ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun x ↦ Ts * x) ⁻¹' Iic T = Iic (T / Ts) by
        ext x; simp [mul_comm Ts, le_div_iff₀ hTs],
      cdf_eq_real, measureReal_def,
      ← ENNReal.ofReal_toReal (measure_ne_top (irwinHallMeasure n) (Iic (T / Ts))),
      ← ENNReal.ofReal_mul (pow_nonneg hρ0 n),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  simp_rw [hterm]
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine tsum_congr fun n ↦ ENNReal.toReal_ofReal
    (mul_nonneg (pow_nonneg hρ0 n) (cdf_irwinHallMeasure_nonneg n (T / Ts)))

/-- On `[0, ∞)`, the strict upper-tail probability of `md1StationaryMeasure ρ Ts` coincides
identically with `md1WaitCCDF ρ Ts`. -/
theorem md1StationaryMeasure_real_Ioi {ρ Ts T : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hTs : 0 < Ts) :
    (md1StationaryMeasure ρ Ts).real (Ioi T) = md1WaitCCDF ρ Ts T := by
  have : IsProbabilityMeasure (md1StationaryMeasure ρ Ts) :=
    isProbabilityMeasure_md1StationaryMeasure hρ0 hρ1
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    md1StationaryMeasure_real_Iic hρ0 hρ1 hTs, md1WaitCCDF_def, md1NormalizedWaitCCDF_def]
  rfl

private lemma integratedTailMeasure_dirac {Ts : ℝ} (hTs : 0 < Ts) :
    PaperLib.MeasureTheory.Measure.integratedTailMeasure (Measure.dirac Ts) =
      uniformMeasure 0 Ts := by
  rw [PaperLib.MeasureTheory.Measure.integratedTailMeasure_def, uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hneTs : ∀ᵐ x : ℝ ∂volume, x ≠ Ts := by rw [ae_iff]; simp
  filter_upwards [hne0, hneTs] with x hx0 hxTs
  rw [uniformPDF_eq_ofReal_uniformPDFReal]
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · have hnmem : x ∉ Ioc 0 Ts := fun h ↦ hxneg.not_ge h.1.le
    rw [PaperLib.MeasureTheory.Measure.integratedTailDensity_of_nonpos _ hxneg.le,
      uniformPDFReal_of_notMem hnmem, ENNReal.ofReal_zero]
  · have hm : ∫ y, y ∂Measure.dirac Ts = Ts := by simp
    have hm_pos : 0 < ∫ y, y ∂Measure.dirac Ts := by rw [hm]; exact hTs
    have hreal : (Measure.dirac Ts).real (Ioi x) = if x < Ts then 1 else 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
      split_ifs with h <;> simp [h]
    rw [PaperLib.MeasureTheory.Measure.integratedTailDensity_of_pos hxpos
      (measure_lt_top _ _) hm_pos, hm, hreal]
    rcases lt_or_gt_of_ne hxTs with hxlt | hxgt
    · have hmem : x ∈ Ioc 0 Ts := ⟨hxpos, hxlt.le⟩
      rw [ite_eq_left hxlt, uniformPDFReal_of_mem hmem, sub_zero, div_eq_inv_mul, mul_one]
    · have hnmem : x ∉ Ioc 0 Ts := fun h ↦ hxgt.not_ge h.2
      rw [ite_eq_right hxgt.not_gt, uniformPDFReal_of_notMem hnmem, zero_div]

private lemma convolutionPower_uniformMeasure_zero_self {Ts : ℝ} (hTs : 0 < Ts) (n : ℕ) :
    (uniformMeasure 0 Ts).convolutionPower n = (irwinHallMeasure n).map (fun x ↦ Ts * x) := by
  have h1 : uniformMeasure 0 Ts = (irwinHallMeasure 1).map (fun x ↦ Ts * x) := by
    rw [irwinHallMeasure_one, ← map_uniformMeasure_affine hTs]
    congr 1
    ext x
    ring
  rw [h1]
  have hm : Measurable (AddMonoidHom.mulLeft Ts) := by
    change Measurable fun x : ℝ ↦ Ts * x
    fun_prop
  simpa [irwinHallMeasure_def] using
    (Measure.map_convolutionPower (μ := uniformMeasure 0 1) (AddMonoidHom.mulLeft Ts) hm n).symm

/-- **Cramér–Lundberg / $M/D/1$ ruin duality**: for a Cramér–Lundberg risk process with Poisson
claim arrivals of rate `lam > 0`, unit premium rate `c = 1`, and deterministic claim size `Ts > 0`
satisfying `lam * Ts < 1`, the strict ruin probability with initial reserve `u ≥ 0` equals
`md1WaitCCDF (lam * Ts) Ts u`. -/
theorem strictRuinProb_dirac_eq_md1WaitCCDF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ} {lam Ts u : ℝ}
    (hlam : 0 < lam) (hTs : 0 < Ts) (h_net : lam * Ts < 1) (hu : 0 ≤ u)
    (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) (Measure.dirac Ts) P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ U i ω) P) :
    strictRuinProb P u 1 N U = md1WaitCCDF (lam * Ts) Ts u := by
  -- Step 1: Apply the Pollaczek–Khinchine ruin series and identify the claim load ρ = lam * Ts.
  have hsupp : (Measure.dirac Ts) (Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio, indicator_of_notMem (by simp [hTs.le])]
  have hint : Integrable (fun x : ℝ ↦ |x|) (Measure.dirac Ts) := integrable_dirac (by simp)
  have hpos : 0 < ∫ x, x ∂Measure.dirac Ts := by simpa using hTs
  set ρ : ℝ := lam * Ts
  set ht : ℝ := u / Ts
  have hρ0 : 0 ≤ ρ := mul_nonneg hlam.le hTs.le
  have htu : 0 ≤ ht := div_nonneg hu hTs.le
  have hload : claimLoadRatio lam (Measure.dirac Ts) 1 = ρ := by simp [ρ]
  have hnet' : claimLoadRatio lam (Measure.dirac Ts) 1 < 1 := by rwa [hload]
  rw [strictRuinProb_eq_tsum_convolutionPower_Ioi hlam hT_meas h0 hΔ_indep hΔ_law hN
    hU_meas hU_indep hU_law h_indep hsupp hint hpos zero_lt_one hnet' hu,
    hload, md1WaitCCDF_def, md1NormalizedWaitCCDF_eq_tsum_irwinHall ρ ht]
  -- Step 2: Express the (n + 1)-fold integrated-tail convolution power via Irwin–Hall scaling.
  have htail : PaperLib.MeasureTheory.Measure.integratedTailMeasure (Measure.dirac Ts) =
      uniformMeasure 0 Ts :=
    integratedTailMeasure_dirac hTs
  have hterm : ∀ n : ℕ,
      ((PaperLib.MeasureTheory.Measure.integratedTailMeasure
          (Measure.dirac Ts)).convolutionPower (n + 1)).real (Ioi u) =
        1 - cdf (irwinHallMeasure (n + 1)) ht := by
    intro n
    rw [htail, convolutionPower_uniformMeasure_zero_self hTs (n + 1),
      measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ioi,
      show (fun x ↦ Ts * x) ⁻¹' Ioi u = Ioi ht by
        ext x; simp [ht, mul_comm Ts, div_lt_iff₀ hTs],
      ← measureReal_def, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      ← cdf_eq_real]
  simp_rw [hterm]
  -- Step 3: Shift the index using G_0(ht) = 1 and split the convergent geometric series.
  have hs1 : Summable fun n : ℕ ↦ ρ ^ n * (1 - cdf (irwinHallMeasure n) ht) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg hρ0 n) (sub_nonneg.2 (cdf_irwinHallMeasure_le_one n ht)))
      (fun n ↦ mul_le_of_le_one_right (pow_nonneg hρ0 n)
        (by linarith [cdf_irwinHallMeasure_nonneg n ht]))
      (summable_geometric_of_lt_one hρ0 h_net)
  have hshift : (∑' n : ℕ, ρ ^ (n + 1) * (1 - cdf (irwinHallMeasure (n + 1)) ht)) =
      ∑' n : ℕ, ρ ^ n * (1 - cdf (irwinHallMeasure n) ht) := by
    rw [hs1.tsum_eq_zero_add]
    simp [irwinHallMeasure_zero, cdf_dirac_zero_of_nonneg htu]
  have hsub : (∑' n : ℕ, ρ ^ n * (1 - cdf (irwinHallMeasure n) ht)) =
      (1 - ρ)⁻¹ - ∑' n : ℕ, ρ ^ n * cdf (irwinHallMeasure n) ht := by
    have hgeom := summable_geometric_of_lt_one hρ0 h_net
    have hcdf := summable_pow_mul_cdf_irwinHall hρ0 h_net ht
    rw [← tsum_geometric_of_lt_one hρ0 h_net, ← hgeom.tsum_sub hcdf]
    congr 1
    ext n
    ring
  rw [hshift, hsub, mul_sub, mul_inv_cancel₀ (sub_ne_zero.2 h_net.ne')]

end ProbabilityTheory
