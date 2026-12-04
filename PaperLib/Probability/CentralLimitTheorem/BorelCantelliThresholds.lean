module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Last-Passage Thresholds, Exponential Moments, and Stretched-Exponential Borel–Cantelli

This module develops quantitative first Borel–Cantelli threshold theory for sequences of events
and real-valued random variables:

* Summability and tail bounds for stretched-exponential series `n ↦ Real.exp (-c * Real.sqrt n)`.
* The last-passage threshold `PaperLib.MeasureTheory.lastPassageThreshold`, the least index `m : ℕ`
  past which a sample point `ω` avoids all events `E n` (`n ≥ m`), with measurability, tail union
  bounds, and almost-sure avoidance under the first Borel–Cantelli condition.
* Geometric Markov–Borel–Cantelli tails and finite exponential moments
  `Integrable (fun ω ↦ Real.exp (η * lastPassageThreshold ... ω)) P` for `η < -Real.log q`.
* Stretched-exponential Borel–Cantelli tail bounds and almost-sure eventual domination.

## Main definitions

* `PaperLib.MeasureTheory.lastPassageThreshold`: least index `m : ℕ` such that `ω ∉ E n` for all
  `n ≥ m`, returning `0` if `ω ∈ E n` for infinitely many `n`.

## Main results

* `PaperLib.Real.summable_exp_neg_mul_sqrt`, `PaperLib.Real.tsum_exp_neg_mul_sqrt_add_le`:
  summability and tail bound for `n ↦ Real.exp (-c * Real.sqrt n)` (`c > 0`).
* `PaperLib.MeasureTheory.lastPassageThreshold_def`,
  `PaperLib.MeasureTheory.lastPassageThreshold_eq_zero_of_forall_notMem`,
  `PaperLib.MeasureTheory.notMem_of_ge_lastPassageThreshold`,
  `PaperLib.MeasureTheory.lastPassageThreshold_le_of_forall_ge_notMem`,
  `PaperLib.MeasureTheory.lt_lastPassageThreshold_iff`,
  `PaperLib.MeasureTheory.setOf_lt_lastPassageThreshold_subset_biUnion`,
  `PaperLib.MeasureTheory.measurable_lastPassageThreshold`,
  `PaperLib.MeasureTheory.ae_notMem_of_ge_lastPassageThreshold`,
  `PaperLib.MeasureTheory.measure_lt_lastPassageThreshold_le_tsum`: API and measurability for
  `lastPassageThreshold`.
* `PaperLib.MeasureTheory.ae_eventually_le_of_integral_le_pow`: Markov and geometric
  Borel–Cantelli almost-sure bound from geometric expectation decay `∫ T n ≤ C * a ^ n`
  (`0 ≤ a < r`).
* `PaperLib.MeasureTheory.measure_lt_lastPassageThreshold_le_geometric`,
  `PaperLib.MeasureTheory.integrable_exp_mul_lastPassageThreshold_of_tail_le_pow`: geometric tail
  bound and exponential moment integrability for `lastPassageThreshold`.
* `PaperLib.MeasureTheory.measure_lt_lastPassageThreshold_le_stretchedExp`,
  `PaperLib.MeasureTheory.ae_eventually_le_exp_neg_sqrt_of_tail_le`: stretched-exponential
  Borel–Cantelli almost-sure bound and threshold tail bound.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, Cham, 2021, DOI: `10.1007/978-3-030-61871-1`.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer-Verlag, Berlin, 1991,
  DOI: `10.1007/978-3-642-20212-4`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, DOI: `10.1093/acprof:oso/9780199535255.001.0001`.
* W. B. Wu and X. Shao, *Limit theorems for iterated random functions*, Journal of Applied
  Probability 41 (2004), 425–436, DOI: `10.1239/jap/1082999076`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Stretched-exponential summability -/

namespace PaperLib.Real

/-- Elementary cubic lower bound for `exp x`: for `0 ≤ x`, `x ^ 3 / 6 ≤ exp x`. -/
private theorem cube_div_six_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have h4 := Real.sum_le_exp_of_nonneg hx 4
  have hsum : ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h4
  have h0 : 0 ≤ 1 + x + x ^ 2 / 2 := by positivity
  linarith

/-- For every `c > 0`, the stretched-exponential series `n ↦ exp (-c * √n)` is summable. -/
theorem summable_exp_neg_mul_sqrt {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ Real.exp (-c * Real.sqrt n)) := by
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun n : ℕ ↦ (6 / c ^ 3) * (1 / ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))) := by
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr h1).mul_left (6 / c ^ 3)
  refine hp.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
  set m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos n)
  have : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hx_nn : 0 ≤ c * Real.sqrt m := by positivity
  have hcube : (c * Real.sqrt m) ^ 3 / 6 ≤ Real.exp (c * Real.sqrt m) :=
    cube_div_six_le_exp hx_nn
  have hpow : Real.sqrt m ^ 3 = m ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hmul : (c * Real.sqrt m) ^ 3 / 6 = (c ^ 3 / 6) * m ^ ((3 : ℝ) / 2) := by
    rw [mul_pow, hpow]; ring
  rw [hmul] at hcube
  have hden_pos : 0 < (c ^ 3 / 6) * m ^ ((3 : ℝ) / 2) := by positivity
  have hexp_neg : Real.exp (-c * Real.sqrt m) = (Real.exp (c * Real.sqrt m))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp_neg]
  calc
    (Real.exp (c * Real.sqrt m))⁻¹ ≤ ((c ^ 3 / 6) * m ^ ((3 : ℝ) / 2))⁻¹ :=
      inv_anti₀ hden_pos hcube
    _ = (6 / c ^ 3) * (1 / m ^ ((3 : ℝ) / 2)) := by field_simp

/-- Tail bound for the stretched-exponential series: for `c > 0`, `m : ℕ`, and any `0 < c' < c`,
`∑' k, exp (-c * √(m + k)) ≤ (∑' k, exp (-(c - c') * √k)) * exp (-c' * √m)`. -/
theorem tsum_exp_neg_mul_sqrt_add_le {c c' : ℝ} (hc' : 0 < c') (hcc' : c' < c) (m : ℕ) :
    ∑' k : ℕ, Real.exp (-c * Real.sqrt (m + k : ℕ)) ≤
      (∑' k : ℕ, Real.exp (-(c - c') * Real.sqrt k)) * Real.exp (-c' * Real.sqrt m) := by
  have hdiff : 0 < c - c' := sub_pos.mpr hcc'
  have hsum_diff : Summable (fun k : ℕ ↦ Real.exp (-(c - c') * Real.sqrt k)) :=
    summable_exp_neg_mul_sqrt hdiff
  have hsum_shift : Summable (fun k : ℕ ↦ Real.exp (-c * Real.sqrt (m + k : ℕ))) := by
    have h0 := (summable_nat_add_iff m).mpr (summable_exp_neg_mul_sqrt (hc'.trans hcc'))
    simpa only [Nat.add_comm] using h0
  rw [← tsum_mul_right]
  refine hsum_shift.tsum_le_tsum (fun k ↦ ?_) (hsum_diff.mul_right _)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmk_m : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + k : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right m k)
  have hmk_k : Real.sqrt (k : ℝ) ≤ Real.sqrt ((m + k : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_left k m)
  nlinarith

end PaperLib.Real

/-! ### 2. Last-passage threshold and its API -/

namespace PaperLib.MeasureTheory

section LastPassageThreshold

variable {Ω : Type*}

/-- The **last-passage threshold** `lastPassageThreshold E ω` of a sequence of events
`E : ℕ → Set Ω`: the smallest index `m : ℕ` such that `ω ∉ E n` for all `n ≥ m`, or `0` when
`ω ∈ E n` for infinitely many `n`. -/
noncomputable def lastPassageThreshold (E : ℕ → Set Ω) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, ∀ n ≥ m, ω ∉ E n then Nat.find h else 0

/-- Definitional expansion of `PaperLib.MeasureTheory.lastPassageThreshold`. -/
theorem lastPassageThreshold_def (E : ℕ → Set Ω) (ω : Ω) :
    lastPassageThreshold E ω =
      @dite ℕ (∃ m : ℕ, ∀ n ≥ m, ω ∉ E n) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (fun m ↦ ∀ n ≥ m, ω ∉ E n)
          (fun _ ↦ Classical.propDecidable _) h)
        (fun _ ↦ 0) := by
  unfold lastPassageThreshold; rfl

/-- If `ω` eventually avoids `E`, then `lastPassageThreshold E ω = Nat.find hev`. -/
private theorem lastPassageThreshold_eq_find {E : ℕ → Set Ω} {ω : Ω}
    (hev : ∃ m : ℕ, ∀ n ≥ m, ω ∉ E n) :
    lastPassageThreshold E ω =
      @Nat.find (fun m ↦ ∀ n ≥ m, ω ∉ E n) (fun _ ↦ Classical.propDecidable _) hev := by
  classical
  dsimp only [lastPassageThreshold]
  exact dite_eq_left_of_eq_true (eq_true hev)

/-- If `ω` visits `E` infinitely often, then `lastPassageThreshold E ω = 0`. -/
private theorem lastPassageThreshold_eq_zero_of_not_ev {E : ℕ → Set Ω} {ω : Ω}
    (hnev : ¬ ∃ m : ℕ, ∀ n ≥ m, ω ∉ E n) :
    lastPassageThreshold E ω = 0 := by
  classical
  dsimp only [lastPassageThreshold]
  exact dite_eq_right_of_eq_false (eq_false hnev)

/-- If `ω ∉ E n` for every `n`, then `lastPassageThreshold E ω = 0`. -/
theorem lastPassageThreshold_eq_zero_of_forall_notMem {E : ℕ → Set Ω} {ω : Ω}
    (h : ∀ n : ℕ, ω ∉ E n) : lastPassageThreshold E ω = 0 := by
  classical
  have hex : ∃ m : ℕ, ∀ n ≥ m, ω ∉ E n := ⟨0, fun n _ ↦ h n⟩
  rw [lastPassageThreshold_eq_find hex]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (p := fun m ↦ ∀ n ≥ m, ω ∉ E n) hex (fun n _ ↦ h n))

/-- The last-passage threshold of the constant empty event sequence is `0`. -/
@[simp]
theorem lastPassageThreshold_empty (ω : Ω) :
    lastPassageThreshold (fun _ ↦ (∅ : Set Ω)) ω = 0 :=
  lastPassageThreshold_eq_zero_of_forall_notMem fun _ ↦ by simp

/-- If `ω` eventually avoids `E`, then `ω ∉ E n` for all `n ≥ lastPassageThreshold E ω`. -/
theorem notMem_of_ge_lastPassageThreshold {E : ℕ → Set Ω} {ω : Ω}
    (hev : ∃ m : ℕ, ∀ n ≥ m, ω ∉ E n) {n : ℕ} (hn : lastPassageThreshold E ω ≤ n) :
    ω ∉ E n := by
  classical
  rw [lastPassageThreshold_eq_find hev] at hn
  exact Nat.find_spec (p := fun m ↦ ∀ n ≥ m, ω ∉ E n) hev n hn

/-- Minimality characterization: if `∀ n ≥ m, ω ∉ E n`, then `lastPassageThreshold E ω ≤ m`. -/
theorem lastPassageThreshold_le_of_forall_ge_notMem {E : ℕ → Set Ω} {ω : Ω} {m : ℕ}
    (h : ∀ n ≥ m, ω ∉ E n) : lastPassageThreshold E ω ≤ m := by
  classical
  have hev : ∃ k : ℕ, ∀ n ≥ k, ω ∉ E n := ⟨m, h⟩
  rw [lastPassageThreshold_eq_find hev]
  exact Nat.find_min' (p := fun k ↦ ∀ n ≥ k, ω ∉ E n) hev h

/-- Strict lower-bound characterization under eventual avoidance:
`m < lastPassageThreshold E ω` if and only if `∃ n ≥ m, ω ∈ E n`. -/
theorem lt_lastPassageThreshold_iff {E : ℕ → Set Ω} {ω : Ω}
    (hev : ∃ k : ℕ, ∀ n ≥ k, ω ∉ E n) (m : ℕ) :
    m < lastPassageThreshold E ω ↔ ∃ n ≥ m, ω ∈ E n := by
  constructor
  · intro hlt
    by_contra hnone
    push Not at hnone
    exact (not_le_of_gt hlt) (lastPassageThreshold_le_of_forall_ge_notMem hnone)
  · rintro ⟨n, hmn, hnE⟩
    by_contra hle
    exact notMem_of_ge_lastPassageThreshold hev ((not_lt.mp hle).trans hmn) hnE

/-- Inclusion of the upper tail `{ω | m < lastPassageThreshold E ω}` into the tail union
`⋃ n ≥ m, E n` (valid unconditionally, with no eventual-avoidance hypothesis). -/
theorem setOf_lt_lastPassageThreshold_subset_biUnion (E : ℕ → Set Ω) (m : ℕ) :
    {ω : Ω | m < lastPassageThreshold E ω} ⊆ ⋃ n ≥ m, E n := by
  intro ω hω
  change m < lastPassageThreshold E ω at hω
  by_cases hev : ∃ k : ℕ, ∀ n ≥ k, ω ∉ E n
  · obtain ⟨n, hmn, hnE⟩ := (lt_lastPassageThreshold_iff hev m).mp hω
    exact Set.mem_iUnion₂.mpr ⟨n, hmn, hnE⟩
  · rw [lastPassageThreshold_eq_zero_of_not_ev hev] at hω
    exact (Nat.not_lt_zero m hω).elim

/-- The last-passage threshold is measurable whenever every event `E n` is measurable. -/
theorem measurable_lastPassageThreshold [MeasurableSpace Ω] {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) : Measurable (lastPassageThreshold E) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hEv : MeasurableSet {ω : Ω | ∃ m : ℕ, ∀ n ≥ m, ω ∉ E n} := by
    have h_eq : {ω : Ω | ∃ m : ℕ, ∀ n ≥ m, ω ∉ E n} = ⋃ m : ℕ, ⋂ n ≥ m, (E n)ᶜ := by
      ext ω; simp
    rw [h_eq]
    exact MeasurableSet.iUnion fun m ↦
      MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ (hE n).compl
  have hAll (m : ℕ) : MeasurableSet {ω : Ω | ∀ n ≥ m, ω ∉ E n} := by
    have h_eq : {ω : Ω | ∀ n ≥ m, ω ∉ E n} = ⋂ n ≥ m, (E n)ᶜ := by
      ext ω; simp
    rw [h_eq]
    exact MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ (hE n).compl
  cases k with
  | zero =>
    have h_eq : lastPassageThreshold E ⁻¹' {0} =
        {ω : Ω | ∀ n ≥ 0, ω ∉ E n} ∪ {ω : Ω | ∃ m : ℕ, ∀ n ≥ m, ω ∉ E n}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      by_cases hev : ∃ m : ℕ, ∀ n ≥ m, ω ∉ E n
      · simp only [hev, not_true_eq_false, or_false]
        exact ⟨fun h0 n _ ↦ notMem_of_ge_lastPassageThreshold hev (by omega),
          fun h0 ↦ Nat.eq_zero_of_le_zero (lastPassageThreshold_le_of_forall_ge_notMem h0)⟩
      · simp [hev, lastPassageThreshold_eq_zero_of_not_ev hev]
    rw [h_eq]
    exact (hAll 0).union hEv.compl
  | succ k =>
    have h_eq : lastPassageThreshold E ⁻¹' {k + 1} =
        {ω : Ω | ∀ n ≥ k + 1, ω ∉ E n} ∩ E k := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hev : ∃ m : ℕ, ∀ n ≥ m, ω ∉ E n
      · constructor
        · intro hk
          refine ⟨fun n hn ↦ notMem_of_ge_lastPassageThreshold hev (by omega), ?_⟩
          by_contra hkE
          have hle : lastPassageThreshold E ω ≤ k :=
            lastPassageThreshold_le_of_forall_ge_notMem fun n hn ↦ by
              rcases eq_or_lt_of_le hn with rfl | hlt
              · exact hkE
              · exact notMem_of_ge_lastPassageThreshold hev (by omega)
          omega
        · rintro ⟨hge, hkE⟩
          apply le_antisymm
          · exact lastPassageThreshold_le_of_forall_ge_notMem hge
          · by_contra hlt
            push Not at hlt
            exact notMem_of_ge_lastPassageThreshold hev (Nat.lt_succ_iff.mp hlt) hkE
      · rw [lastPassageThreshold_eq_zero_of_not_ev hev]
        exact ⟨fun h ↦ (Nat.succ_ne_zero k h.symm).elim,
          fun ⟨hge, _⟩ ↦ (hev ⟨k + 1, hge⟩).elim⟩
    rw [h_eq]
    exact (hAll (k + 1)).inter (hE k)

/-- Almost-everywhere avoidance past `lastPassageThreshold E` under the first Borel–Cantelli
summability condition `∑' n, P (E n) ≠ ∞`. -/
theorem ae_notMem_of_ge_lastPassageThreshold [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → Set Ω}
    (hsum : ∑' n : ℕ, P (E n) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ n ≥ lastPassageThreshold E ω, ω ∉ E n := by
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rw [Filter.eventually_atTop] at hω
  exact fun n hn ↦ notMem_of_ge_lastPassageThreshold hω hn

/-- Tail union bound for `lastPassageThreshold`: for every `m : ℕ`,
`P {ω | m < lastPassageThreshold E ω} ≤ ∑' k : ℕ, P (E (m + k))`. -/
theorem measure_lt_lastPassageThreshold_le_tsum [MeasurableSpace Ω] (P : Measure Ω)
    (E : ℕ → Set Ω) (m : ℕ) :
    P {ω | m < lastPassageThreshold E ω} ≤ ∑' k : ℕ, P (E (m + k)) := by
  calc
    P {ω | m < lastPassageThreshold E ω} ≤ P (⋃ n ≥ m, E n) :=
      measure_mono (setOf_lt_lastPassageThreshold_subset_biUnion E m)
    _ = P (⋃ k : ℕ, E (m + k)) := by
      congr 1
      ext ω
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨n, hmn, hn⟩ ↦ ⟨n - m, by rwa [Nat.add_sub_of_le hmn]⟩,
        fun ⟨k, hk⟩ ↦ ⟨m + k, Nat.le_add_right m k, hk⟩⟩
    _ ≤ ∑' k : ℕ, P (E (m + k)) := measure_iUnion_le _

end LastPassageThreshold

/-! ### 3. Geometric Markov–Borel–Cantelli tails and exponential moments -/

section GeometricBorelCantelli

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Geometric tail bound on `lastPassageThreshold E`: if `P (E n) ≤ ENNReal.ofReal (C * q ^ n)`
with `0 ≤ C` and `0 ≤ q < 1`, then
`P {ω | m < lastPassageThreshold E ω} ≤ ENNReal.ofReal ((C / (1 - q)) * q ^ m)`. -/
theorem measure_lt_lastPassageThreshold_le_geometric {E : ℕ → Set Ω} {C q : ℝ}
    (hC : 0 ≤ C) (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (htail : ∀ n : ℕ, P (E n) ≤ ENNReal.ofReal (C * q ^ n)) (m : ℕ) :
    P {ω | m < lastPassageThreshold E ω} ≤ ENNReal.ofReal ((C / (1 - q)) * q ^ m) := by
  have : 0 < 1 - q := sub_pos.mpr hq_lt
  have hsum : Summable (fun k : ℕ ↦ C * q ^ (m + k)) := by
    have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_nn hq_lt
    simpa only [pow_add, ← mul_assoc] using hgeom.mul_left (C * q ^ m)
  have htsum_eq : ∑' k : ℕ, C * q ^ (m + k) = (C / (1 - q)) * q ^ m := by
    have hgeom := tsum_geometric_of_lt_one hq_nn hq_lt
    calc
      ∑' k : ℕ, C * q ^ (m + k) = ∑' k : ℕ, (C * q ^ m) * q ^ k := by
        congr 1; ext k; rw [pow_add]; ring
      _ = (C * q ^ m) * ∑' k : ℕ, q ^ k := tsum_mul_left
      _ = (C * q ^ m) * (1 - q)⁻¹ := by rw [hgeom]
      _ = (C / (1 - q)) * q ^ m := by ring
  calc
    P {ω | m < lastPassageThreshold E ω}
        ≤ ∑' k : ℕ, P (E (m + k)) := measure_lt_lastPassageThreshold_le_tsum P E m
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * q ^ (m + k)) :=
        tsum_le_tsum fun k ↦ htail (m + k)
    _ = ENNReal.ofReal (∑' k : ℕ, C * q ^ (m + k)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum).symm
    _ = ENNReal.ofReal ((C / (1 - q)) * q ^ m) := by rw [htsum_eq]

/-- Geometric Borel–Cantelli almost-sure bound from geometric expectation decay:
if `0 ≤ᵐ[P] T n`, `Integrable (T n) P`, and `∫ T n ∂P ≤ C * a ^ n` with `0 ≤ C` and `0 ≤ a < r`,
then for almost every `ω`, `∀ n ≥ lastPassageThreshold (fun k ↦ {ω | r ^ k < T k ω}) ω`,
`T n ω ≤ r ^ n` (and in particular `∀ᶠ n in atTop, T n ω ≤ r ^ n`). -/
theorem ae_eventually_le_of_integral_le_pow {T : ℕ → Ω → ℝ} {C a r : ℝ}
    (hC : 0 ≤ C) (ha_nn : 0 ≤ a) (har : a < r)
    (hT_nn : ∀ n, 0 ≤ᵐ[P] T n) (hT_int : ∀ n, Integrable (T n) P)
    (hT_exp : ∀ n, ∫ ω, T n ω ∂P ≤ C * a ^ n) :
    ∀ᵐ ω ∂P, ∀ n ≥ lastPassageThreshold (fun k ↦ {ω' | r ^ k < T k ω'}) ω, T n ω ≤ r ^ n := by
  have hr_pos : 0 < r := ha_nn.trans_lt har
  have hq_nn : 0 ≤ a / r := div_nonneg ha_nn hr_pos.le
  have hq_lt : a / r < 1 := (div_lt_one hr_pos).mpr har
  have htail : ∀ n : ℕ, P {ω | r ^ n < T n ω} ≤ ENNReal.ofReal (C * (a / r) ^ n) := by
    intro n
    have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
    have hmarkov_en := mul_meas_ge_le_lintegral₀
      (hT_int n).aemeasurable.ennreal_ofReal (ENNReal.ofReal (r ^ n))
    have hsub : {ω | r ^ n < T n ω} ⊆ {ω | ENNReal.ofReal (r ^ n) ≤ ENNReal.ofReal (T n ω)} := by
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
    have hlint_eq : ∫⁻ ω, ENNReal.ofReal (T n ω) ∂P = ENNReal.ofReal (∫ ω, T n ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hT_int n) (hT_nn n)).symm
    have hmul_le : ENNReal.ofReal (r ^ n) * P {ω | r ^ n < T n ω} ≤
        ENNReal.ofReal (C * a ^ n) := by
      calc
        ENNReal.ofReal (r ^ n) * P {ω | r ^ n < T n ω}
            ≤ ENNReal.ofReal (r ^ n) *
                P {ω | ENNReal.ofReal (r ^ n) ≤ ENNReal.ofReal (T n ω)} :=
              mul_le_mul_right (measure_mono hsub) _
        _ ≤ ∫⁻ ω, ENNReal.ofReal (T n ω) ∂P := hmarkov_en
        _ = ENNReal.ofReal (∫ ω, T n ω ∂P) := hlint_eq
        _ ≤ ENNReal.ofReal (C * a ^ n) := ENNReal.ofReal_le_ofReal (hT_exp n)
    have hrn_ne_zero : ENNReal.ofReal (r ^ n) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hrn_pos).ne'
    have hmul_inv := mul_le_mul_right hmul_le (ENNReal.ofReal (r ^ n))⁻¹
    rw [← mul_assoc, ENNReal.inv_mul_cancel hrn_ne_zero ENNReal.ofReal_ne_top, one_mul] at hmul_inv
    refine hmul_inv.trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos hrn_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hrn_pos.le)]
    congr 1
    rw [div_pow]; field_simp
  have hsum_real : Summable (fun n : ℕ ↦ C * (a / r) ^ n) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left C
  have hsum_ne_top : ∑' n : ℕ, P {ω | r ^ n < T n ω} ≠ ∞ := by
    have hle : ∑' n : ℕ, P {ω | r ^ n < T n ω} ≤
        ENNReal.ofReal (∑' n : ℕ, C * (a / r) ^ n) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
      exact tsum_le_tsum htail
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  filter_upwards [ae_notMem_of_ge_lastPassageThreshold hsum_ne_top] with ω hω n hn
  exact not_lt.mp (hω n hn)

/-- Decomposition of the Lebesgue integral of a measurable function of an `ℕ`-valued random
variable into a `tsum` over fibers `N ⁻¹' {k}`. -/
private theorem lintegral_comp_nat_eq_tsum {N : Ω → ℕ} (hN : Measurable N) (f : ℕ → ℝ≥0∞) :
    ∫⁻ ω, f (N ω) ∂P = ∑' k : ℕ, f k * P (N ⁻¹' {k}) := by
  have huniv : (⋃ k : ℕ, N ⁻¹' {k}) = Set.univ := by
    ext ω; simp
  rw [← setLIntegral_univ, ← huniv, lintegral_iUnion]
  · refine tsum_congr fun k ↦ ?_
    have hcongr : ∀ ω ∈ N ⁻¹' {k}, f (N ω) = f k := fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      rw [hω]
    rw [setLIntegral_congr_fun (hN (measurableSet_singleton k)) hcongr, setLIntegral_const]
  · exact fun k ↦ hN (measurableSet_singleton k)
  · intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj)

/-- Split a `tsum` over `ℕ` in `ℝ≥0∞` into its `0` term and shifted tail. -/
private theorem ennreal_tsum_eq_zero_add (g : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, g k = g 0 + ∑' k : ℕ, g (k + 1) :=
  tsum_eq_zero_add' CompleteLattice.summable

/-- Exponential moment integrability of `lastPassageThreshold`: on a finite measure space,
if `E n` are measurable and satisfy the geometric tail bound
`P (E n) ≤ ENNReal.ofReal (C * q ^ n)` with `0 ≤ C` and `0 < q < 1`, then for every
`η < -Real.log q`, `ω ↦ Real.exp (η * (lastPassageThreshold E ω : ℝ))` is integrable. -/
theorem integrable_exp_mul_lastPassageThreshold_of_tail_le_pow [IsFiniteMeasure P]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    {C q η : ℝ} (hC : 0 ≤ C) (hq_pos : 0 < q) (hq_lt : q < 1)
    (hη_lt : η < -Real.log q)
    (htail : ∀ n : ℕ, P (E n) ≤ ENNReal.ofReal (C * q ^ n)) :
    Integrable (fun ω ↦ Real.exp (η * (lastPassageThreshold E ω : ℝ))) P := by
  have hN_meas : Measurable (lastPassageThreshold E) := measurable_lastPassageThreshold hE
  have hExp_meas : Measurable (fun ω ↦ Real.exp (η * (lastPassageThreshold E ω : ℝ))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_from_top.comp hN_meas))
  refine ⟨hExp_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all P fun ω ↦ (Real.exp_pos _).le)]
  have htsum_eq :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (lastPassageThreshold E ω : ℝ))) ∂P =
        ∑' k : ℕ,
          ENNReal.ofReal (Real.exp (η * (k : ℝ))) * P (lastPassageThreshold E ⁻¹' {k}) :=
    lintegral_comp_nat_eq_tsum hN_meas (fun k ↦ ENNReal.ofReal (Real.exp (η * (k : ℝ))))
  rw [htsum_eq, ennreal_tsum_eq_zero_add]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _)
  · have hr_lt_one : Real.exp η * q < 1 := by
      have h1 : Real.exp η * q = Real.exp (η + Real.log q) := by
        rw [Real.exp_add, Real.exp_log hq_pos]
      rw [h1, Real.exp_lt_one_iff]
      linarith
    have hr_nn : 0 ≤ Real.exp η * q := by positivity
    have : 0 < 1 - q := sub_pos.mpr hq_lt
    have hbound : ∀ k : ℕ,
        ENNReal.ofReal (Real.exp (η * ((k + 1 : ℕ) : ℝ))) *
            P (lastPassageThreshold E ⁻¹' {k + 1}) ≤
          ENNReal.ofReal ((C / (1 - q)) * Real.exp η * (Real.exp η * q) ^ k) := by
      intro k
      have hsub : lastPassageThreshold E ⁻¹' {k + 1} ⊆ {ω | k < lastPassageThreshold E ω} := by
        intro ω hω
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        change k < lastPassageThreshold E ω
        omega
      have hpk :
          P (lastPassageThreshold E ⁻¹' {k + 1}) ≤ ENNReal.ofReal ((C / (1 - q)) * q ^ k) :=
        (measure_mono hsub).trans
          (measure_lt_lastPassageThreshold_le_geometric hC hq_pos.le hq_lt htail k)
      calc
        ENNReal.ofReal (Real.exp (η * ((k + 1 : ℕ) : ℝ))) *
              P (lastPassageThreshold E ⁻¹' {k + 1})
            ≤ ENNReal.ofReal (Real.exp (η * ((k + 1 : ℕ) : ℝ))) *
                ENNReal.ofReal ((C / (1 - q)) * q ^ k) := mul_le_mul_right hpk _
        _ = ENNReal.ofReal (Real.exp (η * ((k + 1 : ℕ) : ℝ)) * ((C / (1 - q)) * q ^ k)) :=
              (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
        _ = ENNReal.ofReal ((C / (1 - q)) * Real.exp η * (Real.exp η * q) ^ k) := by
              congr 1
              have hexp : Real.exp (η * ((k + 1 : ℕ) : ℝ)) = Real.exp η * (Real.exp η) ^ k := by
                rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add,
                  mul_comm η (k : ℝ), Real.exp_nat_mul, mul_comm]
              rw [hexp, mul_pow]
              ring
    have hsum_geom : Summable (fun k : ℕ ↦ (C / (1 - q)) * Real.exp η * (Real.exp η * q) ^ k) :=
      (summable_geometric_of_lt_one hr_nn hr_lt_one).mul_left ((C / (1 - q)) * Real.exp η)
    have hle :
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (η * ((k + 1 : ℕ) : ℝ))) *
            P (lastPassageThreshold E ⁻¹' {k + 1}) ≤
          ENNReal.ofReal (∑' k : ℕ, (C / (1 - q)) * Real.exp η * (Real.exp η * q) ^ k) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_geom]
      exact tsum_le_tsum hbound
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

end GeometricBorelCantelli

/-! ### 4. Stretched-exponential Borel–Cantelli tails -/

section StretchedExpBorelCantelli

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Stretched-exponential tail bound on `lastPassageThreshold E`: if
`P (E n) ≤ ENNReal.ofReal (C * Real.exp (-c * Real.sqrt n))` with `0 ≤ C` and `0 < c' < c`, then
`P {ω | m < lastPassageThreshold E ω}` is at most
`ENNReal.ofReal (C * (∑' k, exp (-(c - c') * √k)) * exp (-c' * √m))`. -/
theorem measure_lt_lastPassageThreshold_le_stretchedExp {E : ℕ → Set Ω} {C c c' : ℝ}
    (hC : 0 ≤ C) (hc' : 0 < c') (hcc' : c' < c)
    (htail : ∀ n : ℕ, P (E n) ≤ ENNReal.ofReal (C * Real.exp (-c * Real.sqrt n))) (m : ℕ) :
    P {ω | m < lastPassageThreshold E ω} ≤
      ENNReal.ofReal
        (C * (∑' k : ℕ, Real.exp (-(c - c') * Real.sqrt k)) * Real.exp (-c' * Real.sqrt m)) := by
  have hc : 0 < c := hc'.trans hcc'
  have hsum_shift : Summable (fun k : ℕ ↦ C * Real.exp (-c * Real.sqrt (m + k : ℕ))) := by
    have h0 := (summable_nat_add_iff m).mpr (PaperLib.Real.summable_exp_neg_mul_sqrt hc)
    exact (by simpa only [Nat.add_comm] using h0 :
      Summable (fun k : ℕ ↦ Real.exp (-c * Real.sqrt (m + k : ℕ)))).mul_left C
  calc
    P {ω | m < lastPassageThreshold E ω}
        ≤ ∑' k : ℕ, P (E (m + k)) := measure_lt_lastPassageThreshold_le_tsum P E m
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * Real.exp (-c * Real.sqrt (m + k : ℕ))) :=
        tsum_le_tsum fun k ↦ htail (m + k)
    _ = ENNReal.ofReal (∑' k : ℕ, C * Real.exp (-c * Real.sqrt (m + k : ℕ))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_shift).symm
    _ = ENNReal.ofReal (C * ∑' k : ℕ, Real.exp (-c * Real.sqrt (m + k : ℕ))) := by
        rw [tsum_mul_left]
    _ ≤ ENNReal.ofReal
        (C * ((∑' k : ℕ, Real.exp (-(c - c') * Real.sqrt k)) * Real.exp (-c' * Real.sqrt m))) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (PaperLib.Real.tsum_exp_neg_mul_sqrt_add_le hc' hcc' m) hC)
    _ = ENNReal.ofReal
        (C * (∑' k : ℕ, Real.exp (-(c - c') * Real.sqrt k)) * Real.exp (-c' * Real.sqrt m)) := by
        rw [mul_assoc]

/-- Stretched-exponential Borel–Cantelli almost-sure bound: if
`P {ω | b n < T n ω} ≤ ENNReal.ofReal (C * Real.exp (-c * Real.sqrt n))` with `0 ≤ C` and `0 < c`,
then almost surely `T n ω ≤ b n` for all `n ≥ lastPassageThreshold (fun k ↦ {ω | b k < T k ω}) ω`
(and in particular `∀ᶠ n in atTop, T n ω ≤ b n`). -/
theorem ae_eventually_le_exp_neg_sqrt_of_tail_le {T : ℕ → Ω → ℝ} {b : ℕ → ℝ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (htail : ∀ n : ℕ, P {ω | b n < T n ω} ≤ ENNReal.ofReal (C * Real.exp (-c * Real.sqrt n))) :
    ∀ᵐ ω ∂P, ∀ n ≥ lastPassageThreshold (fun k ↦ {ω' | b k < T k ω'}) ω, T n ω ≤ b n := by
  have hsum_real : Summable (fun n : ℕ ↦ C * Real.exp (-c * Real.sqrt n)) :=
    (PaperLib.Real.summable_exp_neg_mul_sqrt hc).mul_left C
  have hsum_ne_top : ∑' n : ℕ, P {ω | b n < T n ω} ≠ ∞ := by
    have hle : ∑' n : ℕ, P {ω | b n < T n ω} ≤
        ENNReal.ofReal (∑' n : ℕ, C * Real.exp (-c * Real.sqrt n)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
      exact tsum_le_tsum htail
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  filter_upwards [ae_notMem_of_ge_lastPassageThreshold hsum_ne_top] with ω hω n hn
  exact not_lt.mp (hω n hn)

end StretchedExpBorelCantelli

end PaperLib.MeasureTheory
