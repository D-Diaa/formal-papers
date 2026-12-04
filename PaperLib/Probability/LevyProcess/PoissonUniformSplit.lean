module

public import PaperLib.Probability.LevyProcess.UnitPoissonProcess
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts
import TauCeti.Probability.RandomMeasure.Superposition

/-!
# Unit-Interval Uniform-Split Construction of a Unit-Rate Poisson Process

This module constructs a càdlàg unit-rate Poisson process by splitting independent unit-interval
Poisson counts `(X_k)_{k ≥ 0}` across uniform order points `(U_{k,j})_{k,j ≥ 0}` on `(0, 1]`.
Pathwise nonnegativity, monotonicity on `[0, ∞)`, right-continuity with left limits, measurability,
and integer-time partial-sum evaluations hold deterministically on every sample path, while the full
`ProbabilityTheory.IsUnitPoissonProcess` law follows by random-measure superposition and Laplace
characterization.

## Main declarations

- `ProbabilityTheory.uniformUnitSplitPoissonProcess`,
  `ProbabilityTheory.uniformUnitSplitPoissonProcess_def`: counting process obtained by placing
  `X_k(ω)` points `k + U_{k,j}(ω)` inside each unit time block `(k, k + 1]`.
- `ProbabilityTheory.uniformUnitSplitPoissonProcess_of_nonpos`,
  `ProbabilityTheory.uniformUnitSplitPoissonProcess_zero`,
  `ProbabilityTheory.uniformUnitSplitPoissonProcess_natCast`,
  `ProbabilityTheory.uniformUnitSplitPoissonProcess_between_nat`: elementary evaluation rules.
- `ProbabilityTheory.uniformUnitSplitPoissonProcess_nonneg`,
  `ProbabilityTheory.uniformUnitSplitPoissonProcess_monotoneOn`,
  `ProbabilityTheory.uniformUnitSplitPoissonProcess_isCadlag`: deterministic pathwise regularity.
- `ProbabilityTheory.measurable_uniformUnitSplitPoissonProcess`,
  `ProbabilityTheory.isUnitPoissonProcess_uniformUnitSplitPoissonProcess`: measurability and
  unit-rate Poisson process characterization under i.i.d. unit-Poisson counts and independent
  i.i.d. `Uniform(0, 1)` placements.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section PathwiseAPI

variable {Ω : Type*} (X : ℕ → Ω → ℕ) (U : ℕ → ℕ → Ω → ℝ)

/-- Real-valued counting process constructed from integer-block counts `X k ω` and within-block
fractional offsets `U k j ω`: `0` for `t ≤ 0`, and for `t > 0` with `m = ⌊t⌋₊`, the cumulative
count `∑ k < m, X k ω` plus the number of offsets `j < X m ω` satisfying `0 < U m j ω ≤ t - m`. -/
noncomputable def uniformUnitSplitPoissonProcess (t : ℝ) (ω : Ω) : ℝ := by
  classical
  exact if t ≤ 0 then 0 else
    let m : ℕ := ⌊t⌋₊
    (∑ k ∈ Finset.range m, (X k ω : ℝ)) +
      ∑ j ∈ Finset.range (X m ω),
        if 0 < U m j ω ∧ U m j ω ≤ t - (m : ℝ) then (1 : ℝ) else 0

/-- Definitional unfolding of `ProbabilityTheory.uniformUnitSplitPoissonProcess`. -/
theorem uniformUnitSplitPoissonProcess_def (t : ℝ) (ω : Ω) :
    uniformUnitSplitPoissonProcess X U t ω = by
      classical
      exact if t ≤ 0 then 0 else
        let m : ℕ := ⌊t⌋₊
        (∑ k ∈ Finset.range m, (X k ω : ℝ)) +
          ∑ j ∈ Finset.range (X m ω),
            if 0 < U m j ω ∧ U m j ω ≤ t - (m : ℝ) then (1 : ℝ) else 0 := by
  unfold uniformUnitSplitPoissonProcess; rfl

/-- `uniformUnitSplitPoissonProcess` vanishes identically at all nonpositive times. -/
@[simp, grind =]
theorem uniformUnitSplitPoissonProcess_of_nonpos {t : ℝ} (ht : t ≤ 0) (ω : Ω) :
    uniformUnitSplitPoissonProcess X U t ω = 0 := by
  classical
  rw [uniformUnitSplitPoissonProcess_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- `uniformUnitSplitPoissonProcess` vanishes at `t = 0`. -/
@[grind =]
theorem uniformUnitSplitPoissonProcess_zero (ω : Ω) :
    uniformUnitSplitPoissonProcess X U 0 ω = 0 :=
  uniformUnitSplitPoissonProcess_of_nonpos X U le_rfl ω

/-- Exact evaluation on unit intervals `[n, n + 1)`. -/
theorem uniformUnitSplitPoissonProcess_between_nat {n : ℕ} {t : ℝ}
    (hnt : (n : ℝ) ≤ t) (htn1 : t < (n : ℝ) + 1) (ω : Ω) :
    uniformUnitSplitPoissonProcess X U t ω =
      (∑ k ∈ Finset.range n, (X k ω : ℝ)) +
        ∑ j ∈ Finset.range (X n ω),
          if 0 < U n j ω ∧ U n j ω ≤ t - (n : ℝ) then (1 : ℝ) else 0 := by
  classical
  have hm : ⌊t⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hnt)).mpr ⟨hnt, htn1⟩
  by_cases ht : t ≤ 0
  · have htn0 : t = 0 := le_antisymm ht (le_trans (Nat.cast_nonneg n) hnt)
    have hn0 : n = 0 := Nat.cast_nonpos.mp (htn0 ▸ hnt)
    subst htn0 hn0
    have hz : ∑ j ∈ Finset.range (X 0 ω),
        (if 0 < U 0 j ω ∧ U 0 j ω ≤ (0 : ℝ) - (0 : ℝ) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hc ↦ ?_
      linarith [hc.1, hc.2]
    rw [uniformUnitSplitPoissonProcess_zero, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, hz]
  · rw [uniformUnitSplitPoissonProcess_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht, hm]

/-- At integer times `n : ℕ`, `uniformUnitSplitPoissonProcess` equals the partial sum of the
first `n` block counts. -/
@[simp, grind =]
theorem uniformUnitSplitPoissonProcess_natCast (n : ℕ) (ω : Ω) :
    uniformUnitSplitPoissonProcess X U (n : ℝ) ω = ∑ k ∈ Finset.range n, (X k ω : ℝ) := by
  classical
  rw [uniformUnitSplitPoissonProcess_between_nat X U le_rfl (lt_add_one (n : ℝ)) ω]
  have hz : ∑ j ∈ Finset.range (X n ω),
      (if 0 < U n j ω ∧ U n j ω ≤ (n : ℝ) - (n : ℝ) then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hc ↦ ?_
    linarith [hc.1, hc.2]
  rw [hz, add_zero]

/-- Every value of `uniformUnitSplitPoissonProcess` is nonnegative. -/
theorem uniformUnitSplitPoissonProcess_nonneg (t : ℝ) (ω : Ω) :
    0 ≤ uniformUnitSplitPoissonProcess X U t ω := by
  classical
  by_cases ht : t ≤ 0
  · rw [uniformUnitSplitPoissonProcess_of_nonpos X U ht ω]
  · rw [uniformUnitSplitPoissonProcess_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ ?_)
    split_ifs <;> norm_num

private lemma blockSum_le_natCast {n : ℕ} {t : ℝ} (ω : Ω) :
    (∑ j ∈ Finset.range (X n ω),
      if 0 < U n j ω ∧ U n j ω ≤ t - (n : ℝ) then (1 : ℝ) else 0) ≤ (X n ω : ℝ) := by
  classical
  calc
    (∑ j ∈ Finset.range (X n ω),
        if 0 < U n j ω ∧ U n j ω ≤ t - (n : ℝ) then (1 : ℝ) else 0)
        ≤ ∑ _ ∈ Finset.range (X n ω), (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> norm_num
    _ = (X n ω : ℝ) := by simp

/-- Every sample path of `uniformUnitSplitPoissonProcess` is monotone on `[0, ∞)`. -/
theorem uniformUnitSplitPoissonProcess_monotoneOn (ω : Ω) :
    MonotoneOn (uniformUnitSplitPoissonProcess X U · ω) (Ici 0) := by
  classical
  intro s hs t ht hst
  dsimp only
  have hs0 : 0 ≤ s := hs
  have hfs_nn : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hst
  rcases hfs_nn.eq_or_lt with hfeq | hflt
  · rw [uniformUnitSplitPoissonProcess_between_nat X U (Nat.floor_le hs0)
      (Nat.lt_floor_add_one s) ω,
      uniformUnitSplitPoissonProcess_between_nat X U (hfeq ▸ Nat.floor_le (hs0.trans hst))
      (hfeq ▸ Nat.lt_floor_add_one t) ω]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.trans (sub_le_sub_right hst _)⟩ h2
    · norm_num
    · exact le_rfl
  · have hm1 : ⌊s⌋₊ + 1 ≤ ⌊t⌋₊ := Nat.succ_le_of_lt hflt
    have hstep1 : uniformUnitSplitPoissonProcess X U s ω ≤
        ∑ k ∈ Finset.range (⌊s⌋₊ + 1), (X k ω : ℝ) := by
      rw [uniformUnitSplitPoissonProcess_between_nat X U (Nat.floor_le hs0)
        (Nat.lt_floor_add_one s) ω, Finset.sum_range_succ]
      exact add_le_add le_rfl (blockSum_le_natCast X U ω)
    have hstep2 : ∑ k ∈ Finset.range (⌊s⌋₊ + 1), (X k ω : ℝ) ≤
        ∑ k ∈ Finset.range ⌊t⌋₊, (X k ω : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm1) fun _ _ _ ↦ Nat.cast_nonneg _
    have hstep3 : ∑ k ∈ Finset.range ⌊t⌋₊, (X k ω : ℝ) ≤
        uniformUnitSplitPoissonProcess X U t ω := by
      rw [uniformUnitSplitPoissonProcess_between_nat X U (Nat.floor_le (hs0.trans hst))
        (Nat.lt_floor_add_one t) ω]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ ?_)
      split_ifs <;> norm_num
    exact (hstep1.trans hstep2).trans hstep3

private lemma eventually_const_right_uniformUnitSplitPoissonProcess (s : ℝ) (hs : 0 ≤ s)
    (ω : Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico s (s + δ),
      uniformUnitSplitPoissonProcess X U t ω = uniformUnitSplitPoissonProcess X U s ω := by
  classical
  let m : ℕ := ⌊s⌋₊
  let gap (j : ℕ) : ℝ :=
    if s - (m : ℝ) < U m j ω then U m j ω - (s - (m : ℝ)) else (m : ℝ) + 1 - s
  let S : Finset ℝ := insert ((m : ℝ) + 1 - s) ((Finset.range (X m ω)).image gap)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  have hm1_pos : 0 < (m : ℝ) + 1 - s := sub_pos.mpr (Nat.lt_floor_add_one s)
  have hS_pos : ∀ r ∈ S, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hm1_pos
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr'
      dsimp only [gap]
      split_ifs with hlt
      · exact sub_pos.mpr hlt
      · exact hm1_pos
  let δ : ℝ := S.min' hS_ne
  refine ⟨δ, (Finset.lt_min'_iff S hS_ne).mpr hS_pos, fun t ht ↦ ?_⟩
  have hδ_le : δ ≤ (m : ℝ) + 1 - s := Finset.min'_le S _ (Finset.mem_insert_self _ _)
  have hms : (m : ℝ) ≤ s := Nat.floor_le hs
  have hmt : (m : ℝ) ≤ t := hms.trans ht.1
  have htm1 : t < (m : ℝ) + 1 := by linarith [ht.2]
  have hsm1 : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
  rw [uniformUnitSplitPoissonProcess_between_nat X U hmt htm1 ω,
    uniformUnitSplitPoissonProcess_between_nat X U hms hsm1 ω]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have heq_cond : (0 < U m j ω ∧ U m j ω ≤ t - (m : ℝ)) ↔
      (0 < U m j ω ∧ U m j ω ≤ s - (m : ℝ)) := by
    refine ⟨fun ⟨h0, hut⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hus⟩ ↦ ⟨h0, hus.trans (sub_le_sub_right ht.1 _)⟩⟩
    by_contra hnot
    have hgt : s - (m : ℝ) < U m j ω := lt_of_not_ge hnot
    have hmem : U m j ω - (s - (m : ℝ)) ∈ S := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, ?_⟩)
      simp [gap, hgt]
    have hδ_gap : δ ≤ U m j ω - (s - (m : ℝ)) := Finset.min'_le S _ hmem
    linarith [ht.2]
  simp only [heq_cond]

/-- Every sample path of `uniformUnitSplitPoissonProcess` is càdlàg on `ℝ≥0`. -/
theorem uniformUnitSplitPoissonProcess_isCadlag (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 ↦ uniformUnitSplitPoissonProcess X U (t : ℝ) ω) := by
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨δ, hδ, hconst⟩ :=
      eventually_const_right_uniformUnitSplitPoissonProcess X U (s : ℝ) s.2 ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show s < s + ⟨δ, hδ.le⟩ by
      exact_mod_cast lt_add_of_pos_right (s : ℝ) hδ)] with t ht
    have ht_mem : (t : ℝ) ∈ Ico (s : ℝ) ((s : ℝ) + δ) := ⟨ht.1.le, ht.2⟩
    exact (hconst (t : ℝ) ht_mem).symm
  · have hmono : Monotone (fun t : ℝ≥0 ↦ uniformUnitSplitPoissonProcess X U (t : ℝ) ω) :=
      fun a b hab ↦ uniformUnitSplitPoissonProcess_monotoneOn X U ω a.2 b.2 hab
    exact ⟨_, hmono.tendsto_nhdsLT s⟩

/-- Each time slice `ω ↦ uniformUnitSplitPoissonProcess X U t ω` is measurable whenever all block
counts `X k` and fractional offsets `U k j` are measurable. -/
theorem measurable_uniformUnitSplitPoissonProcess [MeasurableSpace Ω]
    (hX : ∀ k, Measurable (X k)) (hU : ∀ k j, Measurable (U k j)) (t : ℝ) :
    Measurable (uniformUnitSplitPoissonProcess X U t) := by
  classical
  by_cases ht : t ≤ 0
  · rw [show uniformUnitSplitPoissonProcess X U t = fun _ ↦ (0 : ℝ) from
      funext fun ω ↦ uniformUnitSplitPoissonProcess_of_nonpos X U ht ω]
    exact measurable_const
  · let m : ℕ := ⌊t⌋₊
    have heq : uniformUnitSplitPoissonProcess X U t =
        (fun ω ↦ ∑ k ∈ Finset.range m, (X k ω : ℝ)) +
          fun ω ↦ (fun p : Ω × ℕ ↦ ∑ j ∈ Finset.range p.2,
            if 0 < U m j p.1 ∧ U m j p.1 ≤ t - (m : ℝ) then (1 : ℝ) else 0)
            (ω, X m ω) := by
      ext ω
      rw [uniformUnitSplitPoissonProcess_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      rfl
    rw [heq]
    refine (Finset.measurable_sum _ fun k _ ↦ (Measurable.of_discrete (f := Nat.cast)).comp
      (hX k)).add ?_
    have hprod : Measurable (fun p : Ω × ℕ ↦ ∑ j ∈ Finset.range p.2,
        if 0 < U m j p.1 ∧ U m j p.1 ≤ t - (m : ℝ) then (1 : ℝ) else 0) := by
      refine measurable_from_prod_countable_left (f := fun p : Ω × ℕ ↦ ∑ j ∈ Finset.range p.2,
        if 0 < U m j p.1 ∧ U m j p.1 ≤ t - (m : ℝ) then (1 : ℝ) else 0) fun n ↦ ?_
      refine Finset.measurable_sum (Finset.range n) fun j _ ↦ ?_
      have hset : MeasurableSet {ω : Ω | 0 < U m j ω ∧ U m j ω ≤ t - (m : ℝ)} :=
        (measurableSet_lt measurable_const (hU m j)).inter
          (measurableSet_le (hU m j) measurable_const)
      exact measurable_const.ite hset measurable_const
    exact hprod.comp (measurable_id.prodMk (hX m))

end PathwiseAPI

section PoissonLaw

private noncomputable def blockLift (k : ℕ) (y : ℝ) : ℝ × ℝ := ((k : ℝ) + y, (1 : ℝ))

private lemma measurable_blockLift (k : ℕ) : Measurable (blockLift k) :=
  (measurable_const.add measurable_id).prodMk measurable_const

private lemma lintegral_finset_sum_dirac {E : Type*} [MeasurableSpace E] (n : ℕ)
    (a : ℕ → E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(∑ j ∈ Finset.range n, Measure.dirac (a j)) = ∑ j ∈ Finset.range n, f (a j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, lintegral_add_measure, ih,
      lintegral_dirac' _ hf]

private lemma map_prod_infinitePi_block {μX : ℕ → Measure ℕ} {μU : ℕ → ℕ → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μX k)] [∀ k j, IsProbabilityMeasure (μU k j)] :
    ((Measure.infinitePi μX).prod (Measure.infinitePi fun k ↦ Measure.infinitePi (μU k))).map
        (fun q : (ℕ → ℕ) × (ℕ → ℕ → ℝ) ↦ fun k ↦ (q.1 k, q.2 k)) =
      Measure.infinitePi fun k ↦ (μX k).prod (Measure.infinitePi (μU k)) := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hφ : Measurable (fun q : (ℕ → ℕ) × (ℕ → ℕ → ℝ) ↦ fun k ↦ (q.1 k, q.2 k)) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).comp measurable_fst |>.prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  have hpi_meas : MeasurableSet ((s : Set ℕ).pi t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  have hpre_meas : MeasurableSet {q : (ℕ → ℕ) × (ℕ → ℕ → ℝ) | ∀ i ∈ s, (q.1 i, q.2 i) ∈ t i} := by
    have hpre : (fun q : (ℕ → ℕ) × (ℕ → ℕ → ℝ) ↦ fun k ↦ (q.1 k, q.2 k)) ⁻¹'
        ((s : Set ℕ).pi t) = {q | ∀ i ∈ s, (q.1 i, q.2 i) ∈ t i} := by ext q; simp
    exact hpre ▸ hφ hpi_meas
  rw [Measure.map_apply hφ hpi_meas]
  have hpre : (fun q : (ℕ → ℕ) × (ℕ → ℕ → ℝ) ↦ fun k ↦ (q.1 k, q.2 k)) ⁻¹' ((s : Set ℕ).pi t) =
      {q : (ℕ → ℕ) × (ℕ → ℕ → ℝ) | ∀ i ∈ s, (q.1 i, q.2 i) ∈ t i} := by
    ext q; simp
  rw [hpre, Measure.prod_apply hpre_meas]
  have hx_eq : ∀ x : ℕ → ℕ,
      (Measure.infinitePi fun k ↦ Measure.infinitePi (μU k))
          (Prod.mk x ⁻¹' {q | ∀ i ∈ s, (q.1 i, q.2 i) ∈ t i}) =
        ∏ i ∈ s, (Measure.infinitePi (μU i)) {v : ℕ → ℝ | (x i, v) ∈ t i} := by
    intro x
    have hsec : Prod.mk x ⁻¹' {q : (ℕ → ℕ) × (ℕ → ℕ → ℝ) | ∀ i ∈ s, (q.1 i, q.2 i) ∈ t i} =
        (s : Set ℕ).pi fun i ↦ {v : ℕ → ℝ | (x i, v) ∈ t i} := by
      ext u; simp
    rw [hsec, Measure.infinitePi_pi]
    intro i _
    exact (ht i).preimage (measurable_const.prodMk measurable_id)
  simp_rw [hx_eq]
  have hind : iIndepFun (fun i (x : ℕ → ℕ) ↦ x i) (Measure.infinitePi μX) :=
    iIndepFun_infinitePi (X := fun _ n ↦ n) fun _ ↦ measurable_id
  let g (i : ℕ) (n : ℕ) : ℝ≥0∞ := (Measure.infinitePi (μU i)) {v : ℕ → ℝ | (n, v) ∈ t i}
  let F (i : ℕ) (x : ℕ → ℕ) : ℝ≥0∞ := g i (x i)
  have hindg : iIndepFun F (Measure.infinitePi μX) :=
    hind.comp g fun _ ↦ Measurable.of_discrete
  change ∫⁻ x : ℕ → ℕ, ∏ i ∈ s, F i x ∂Measure.infinitePi μX = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s F hindg
    fun i ↦ (Measurable.of_discrete (f := g i)).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hev : (Measure.infinitePi μX).map (fun x : ℕ → ℕ ↦ x i) = μX i :=
    Measure.infinitePi_map_eval μX i
  change ∫⁻ x : ℕ → ℕ, g i (x i) ∂Measure.infinitePi μX = _
  rw [← lintegral_map (Measurable.of_discrete (f := g i)) (measurable_pi_apply i), hev,
    Measure.prod_apply (ht i)]
  rfl

private lemma map_uniformMeasure_zero_one_blockLift (k : ℕ) :
    (TauCeti.Probability.uniformMeasure 0 1).map (blockLift k) =
      (volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1))).prod (Measure.dirac (1 : ℝ)) := by
  have hunif : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioc (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
  have hadd : (volume.restrict (Ioc (0 : ℝ) 1)).map (fun y : ℝ ↦ (k : ℝ) + y) =
      volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1)) := by
    ext s hs
    have hmk : Measurable (fun y : ℝ ↦ (k : ℝ) + y) := measurable_const.add measurable_id
    rw [Measure.map_apply hmk hs, Measure.restrict_apply (hmk hs), Measure.restrict_apply hs]
    have hpre : ((fun y : ℝ ↦ (k : ℝ) + y) ⁻¹' s) ∩ Ioc 0 1 =
        (fun y : ℝ ↦ (k : ℝ) + y) ⁻¹' (s ∩ Ioc (k : ℝ) ((k : ℝ) + 1)) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioc]
      constructor <;> rintro ⟨h1, h2, h3⟩
      · exact ⟨h1, by linarith, by linarith⟩
      · exact ⟨h1, by linarith, by linarith⟩
    rw [hpre, MeasureTheory.measure_preimage_add volume (k : ℝ)]
  have hcomp : blockLift k = (fun x : ℝ ↦ (x, (1 : ℝ))) ∘ (fun y : ℝ ↦ (k : ℝ) + y) := rfl
  have hm1 : Measurable (fun x : ℝ ↦ (x, (1 : ℝ))) := by fun_prop
  have hm2 : Measurable (fun y : ℝ ↦ (k : ℝ) + y) := by fun_prop
  rw [hunif, hcomp, ← Measure.map_map hm1 hm2, hadd, ← Measure.prod_dirac]

private lemma sum_Ioc_nat_prod_dirac :
    (Measure.sum fun k : ℕ ↦
        (volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1))).prod (Measure.dirac (1 : ℝ))) =
      (volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ)) := by
  have hpart : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc (k : ℝ) ((k : ℝ) + 1) := by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]; constructor
    · intro hx
      have hceil_pos : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
      have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈x⌉₊ : ℝ) := by
        have : ⌈x⌉₊ - 1 + 1 = ⌈x⌉₊ := Nat.sub_add_cancel hceil_pos
        exact_mod_cast this
      refine ⟨⌈x⌉₊ - 1, ?_, ?_⟩
      · linarith [Nat.ceil_lt_add_one hx.le]
      · rw [hcast]
        exact Nat.le_ceil x
    · rintro ⟨k, hk1, _⟩; exact lt_of_le_of_lt (Nat.cast_nonneg k) hk1
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ Ioc (k : ℝ) ((k : ℝ) + 1)) := by
    intro i j hij
    dsimp only [Function.onFun]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [disjoint_left]; intro x h1 h2
      have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [h1.2, h2.1]
    · rw [disjoint_left]; intro x h1 h2
      have hji1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [h1.1, h2.2]
  have hvol : (volume.restrict (Ioi (0 : ℝ))) =
      Measure.sum fun k : ℕ ↦ volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1)) := by
    rw [hpart, Measure.restrict_iUnion hdisj fun _ ↦ measurableSet_Ioc]
  have heq_f : (fun k : ℕ ↦
        (volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1))).prod (Measure.dirac (1 : ℝ))) =
      fun k : ℕ ↦
        (volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1))).map (fun x : ℝ ↦ (x, (1 : ℝ))) :=
    funext fun k ↦ Measure.prod_dirac _
  have hm1 : Measurable (fun x : ℝ ↦ (x, (1 : ℝ))) := by fun_prop
  ext s hs
  rw [heq_f, Measure.sum_apply _ hs, Measure.prod_dirac,
    Measure.map_apply hm1 hs, hvol, Measure.sum_apply _ (hm1 hs)]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.map_apply hm1 hs]

/-- A uniform-split counting process built from an independent i.i.d. sequence of unit-rate Poisson
block counts `(X_k)_{k ≥ 0}` and an independent i.i.d. array of `Uniform(0, 1)` placements
`(U_{k,j})_{k,j ≥ 0}` is a unit-rate Poisson process. -/
theorem isUnitPoissonProcess_uniformUnitSplitPoissonProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℕ} {U : ℕ → ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k))
    (hU_meas : ∀ k j, Measurable (U k j))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ k, HasLaw (X k) (poissonMeasure 1) P)
    (hU_indep : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hXU_indep : IndepFun (fun ω k ↦ X k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P) :
    IsUnitPoissonProcess P (uniformUnitSplitPoissonProcess X U) := by
  classical
  let Φ₁ : Ω → (ℕ → ℕ) := fun ω k ↦ X k ω
  let Φ₂ : Ω → (ℕ → ℕ → ℝ) := fun ω k j ↦ U k j ω
  have hΦ₁_meas : Measurable Φ₁ := measurable_pi_iff.mpr hX_meas
  have hΦ₂_meas : Measurable Φ₂ :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦ hU_meas k j
  have hmap₁ : P.map Φ₁ = Measure.infinitePi (fun _ : ℕ ↦ poissonMeasure 1) := by
    rw [hX_indep.map_fun_eq_infinitePi_map hX_meas]
    congr 1; funext k; exact (hX_law k).map_eq
  have hU_flat_meas : Measurable (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) :=
    measurable_pi_iff.mpr fun p ↦ hU_meas p.1 p.2
  have hmap₂ : P.map Φ₂ =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)) := by
    have hraw : P.map (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) =
        Measure.infinitePi (fun _ : ℕ × ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) := by
      rw [hU_indep.map_fun_eq_infinitePi_map fun (p : ℕ × ℕ) ↦ hU_meas p.1 p.2]
      congr 1; funext p; exact (hU_law p.1 p.2).map_eq
    have hcomp : Φ₂ = (MeasurableEquiv.curry ℕ ℕ ℝ) ∘ (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) := by
      ext ω k j; rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry ℕ ℕ ℝ).measurable hU_flat_meas, hraw]
    exact Measure.infinitePi_map_curry (μ := fun _ _ ↦ TauCeti.Probability.uniformMeasure 0 1)
  have hΦ₁₂_indep : IndepFun Φ₁ Φ₂ P := by
    have hcomp : Φ₂ = (MeasurableEquiv.curry ℕ ℕ ℝ) ∘ (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) := by
      ext ω k j; rfl
    rw [hcomp]
    exact hXU_indep.comp measurable_id (MeasurableEquiv.curry ℕ ℕ ℝ).measurable
  have hmap₁₂ : P.map (fun ω ↦ (Φ₁ ω, Φ₂ ω)) =
      (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure 1).prod
        (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi
          (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)) := by
    rw [hΦ₁₂_indep.map_prod_eq_prod_map_map hΦ₁_meas.aemeasurable hΦ₂_meas.aemeasurable,
      hmap₁, hmap₂]
  let blockVar (k : ℕ) (ω : Ω) : ℕ × (ℕ → ℝ) := (X k ω, fun j ↦ U k j ω)
  have hblockVar_meas : ∀ k, Measurable (blockVar k) := fun k ↦
    (hX_meas k).prodMk (measurable_pi_iff.mpr fun j ↦ hU_meas k j)
  have hblockVar_map : P.map (fun ω k ↦ blockVar k ω) =
      Measure.infinitePi fun _ : ℕ ↦
        (poissonMeasure 1).prod
          (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) := by
    have hcomp : (fun ω k ↦ blockVar k ω) =
        (fun q : (ℕ → ℕ) × (ℕ → ℕ → ℝ) ↦ fun k ↦ (q.1 k, q.2 k)) ∘
          (fun ω ↦ (Φ₁ ω, Φ₂ ω)) := rfl
    have hψ : Measurable (fun q : (ℕ → ℕ) × (ℕ → ℕ → ℝ) ↦ fun k ↦ (q.1 k, q.2 k)) :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).comp measurable_fst |>.prodMk
        ((measurable_pi_apply k).comp measurable_snd)
    rw [hcomp, ← Measure.map_map hψ (hΦ₁_meas.prodMk hΦ₂_meas), hmap₁₂,
      map_prod_infinitePi_block]
  have hblockVar_indep : iIndepFun blockVar P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hblockVar_meas, hblockVar_map]
    congr 1; funext k
    have heval := congrArg (fun ν : Measure (ℕ → ℕ × (ℕ → ℝ)) ↦ ν.map (Function.eval k))
      hblockVar_map
    rw [Measure.map_map (measurable_pi_apply k) (measurable_pi_iff.mpr hblockVar_meas),
      Measure.infinitePi_map_eval] at heval
    exact heval.symm
  let baseMeasure (p : ℕ × (ℕ → ℝ)) : Measure ℝ :=
    ∑ j ∈ Finset.range p.1, Measure.dirac (p.2 j)
  have hbase_meas : Measurable baseMeasure := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hev : (fun p : ℕ × (ℕ → ℝ) ↦ baseMeasure p s) = fun p ↦
        (fun q : (ℕ → ℝ) × ℕ ↦ ∑ j ∈ Finset.range q.2,
          s.indicator 1 (q.1 j)) (p.2, p.1) := by
      ext p; simp [baseMeasure, sum_apply, Measure.dirac_apply' _ hs]
    rw [hev]
    refine (measurable_from_prod_countable_left (f := fun q : (ℕ → ℝ) × ℕ ↦
      ∑ j ∈ Finset.range q.2, s.indicator 1 (q.1 j)) fun n ↦
      Finset.measurable_sum (Finset.range n) fun j _ ↦
        (measurable_const.indicator hs).comp (measurable_pi_apply j)).comp
      (measurable_snd.prodMk measurable_fst)
  let η : ℕ → Ω → Measure (ℝ × ℝ) := fun k ω ↦ (baseMeasure (blockVar k ω)).map (blockLift k)
  have hη_meas : ∀ k, Measurable (η k) := fun k ↦
    (Measure.measurable_map _ (measurable_blockLift k)).comp
      (hbase_meas.comp (hblockVar_meas k))
  have hη_indep : iIndepFun η P :=
    hblockVar_indep.comp (fun k p ↦ (baseMeasure p).map (blockLift k))
      fun k ↦ (Measure.measurable_map _ (measurable_blockLift k)).comp hbase_meas
  let Λk (k : ℕ) : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1))).prod (Measure.dirac (1 : ℝ))
  have hη_law : ∀ k, P.map (η k) =
      (TauCeti.Probability.finitePoissonLaw 1 (TauCeti.Probability.uniformMeasure 0 1)).map
        (fun ξ : Measure ℝ ↦ ξ.map (blockLift k)) := fun k ↦ by
    have hblock_law : P.map (blockVar k) =
        (poissonMeasure 1).prod
          (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) := by
      have heval := congrArg (fun ν : Measure (ℕ → ℕ × (ℕ → ℝ)) ↦ ν.map (Function.eval k))
        hblockVar_map
      rw [Measure.map_map (measurable_pi_apply k) (measurable_pi_iff.mpr hblockVar_meas),
        Measure.infinitePi_map_eval] at heval
      exact heval
    have hm1 : Measurable (fun ξ : Measure ℝ ↦ ξ.map (blockLift k)) :=
      Measure.measurable_map _ (measurable_blockLift k)
    change P.map ((fun ξ : Measure ℝ ↦ ξ.map (blockLift k)) ∘ (baseMeasure ∘ blockVar k)) = _
    rw [← Measure.map_map hm1 (hbase_meas.comp (hblockVar_meas k)),
      ← Measure.map_map hbase_meas (hblockVar_meas k), hblock_law,
      ← TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi]
  let μ : Ω → Measure (ℝ × ℝ) := fun ω ↦ Measure.sum (fun k ↦ η k ω)
  have hμ_meas : Measurable μ := Measure.measurable_sum.comp (measurable_pi_iff.mpr hη_meas)
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))
  have hμ_prm : TauCeti.Probability.IsPoissonRandomMeasure P μ Λ := by
    refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional hμ_meas fun f hf ↦ ?_
    have hL : ∀ k, P.laplaceFunctional (η k) f =
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λk k) : ℝ≥0∞) := by
      intro k
      have hm_lift : Measurable (fun ξ : Measure ℝ ↦ ξ.map (blockLift k)) :=
        Measure.measurable_map _ (measurable_blockLift k)
      have h1 : P.laplaceFunctional (η k) f =
          (TauCeti.Probability.finitePoissonLaw 1
            (TauCeti.Probability.uniformMeasure 0 1)).laplaceFunctional
              (fun ξ : Measure ℝ ↦ ξ.map (blockLift k)) f := by
        rw [Measure.laplaceFunctional_def]
        let ψ : Measure (ℝ × ℝ) → ℝ≥0∞ := fun ξ ↦ (ENNReal.expNeg (∫⁻ x, f x ∂ξ) : ℝ≥0∞)
        have hψ : Measurable ψ := Measure.measurable_expNeg_lintegral measurable_id hf
        change ∫⁻ ω, ψ (η k ω) ∂P = _
        rw [← lintegral_map hψ (hη_meas k), hη_law k, lintegral_map hψ hm_lift]
        simp only [ψ, Measure.laplaceFunctional_def]
      have h2 : (TauCeti.Probability.finitePoissonLaw 1
            (TauCeti.Probability.uniformMeasure 0 1)).laplaceFunctional
              (fun ξ : Measure ℝ ↦ ξ.map (blockLift k)) f =
          (TauCeti.Probability.finitePoissonLaw 1
            (TauCeti.Probability.uniformMeasure 0 1)).laplaceFunctional id (f ∘ blockLift k) :=
        Measure.laplaceFunctional_map_measure _ id (measurable_blockLift k) hf
      rw [h1, h2, TauCeti.Probability.laplaceFunctional_finitePoissonLaw 1
        (TauCeti.Probability.uniformMeasure 0 1) (hf.comp (measurable_blockLift k))]
      congr 2
      have hΛk_eq : Λk k =
          (TauCeti.Probability.uniformMeasure 0 1).map (blockLift k) := by
        simp [Λk, map_uniformMeasure_zero_one_blockLift]
      let φ : ℝ × ℝ → ℝ≥0∞ := fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
      have hφ : Measurable φ := measurable_const.sub
        (Measurable.coe_nnreal_ennreal (ENNReal.measurable_expNeg.comp hf))
      change ∫⁻ x, φ (blockLift k x) ∂(((1 : ℝ≥0) : ℝ≥0∞) •
          TauCeti.Probability.uniformMeasure 0 1) = ∫⁻ x, φ x ∂Λk k
      rw [ENNReal.coe_one, one_smul, hΛk_eq, ← lintegral_map hφ (measurable_blockLift k)]
    have hsup := hη_indep.laplaceFunctional_sum_eq_expNeg hη_meas hf hL
    rw [hsup, sum_Ioc_nat_prod_dirac]
  let Q : Measure (Measure (ℝ × ℝ)) := Λ.poissonLaw
  have hQ_prm : TauCeti.Probability.IsPoissonRandomMeasure Q id Λ :=
    TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun _ hf ↦ Measure.laplaceFunctional_poissonLaw Λ hf
  have hμ_map : P.map μ = Q := by
    have h := (hμ_prm.identDistrib hQ_prm).map_eq
    simpa only [Measure.map_id] using h
  have hae_Ioc : ∀ᵐ ω ∂P, ∀ k j : ℕ, U k j ω ∈ Ioc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro j
    have hl := hU_law k j
    exact (ae_map_iff hl.aemeasurable measurableSet_Ioc).mp
      (hl.map_eq.symm ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
  have hae_eq : ∀ᵐ ω ∂P, ∀ t : ℝ,
      uniformUnitSplitPoissonProcess X U t ω = unitPoissonProcess t (μ ω) := by
    filter_upwards [hae_Ioc] with ω hω
    have hη_eval : ∀ k (g : ℝ × ℝ → ℝ≥0∞), Measurable g →
        ∫⁻ p, g p ∂(η k ω) = ∑ j ∈ Finset.range (X k ω), g (blockLift k (U k j ω)) := by
      intro k g hg
      dsimp only [η, baseMeasure, blockVar]
      rw [lintegral_map hg (measurable_blockLift k)]
      exact (lintegral_finset_sum_dirac (X k ω) (fun j ↦ U k j ω)
        (hg.comp (measurable_blockLift k))).trans rfl
    have hgood : ∀ N : ℕ,
        ∫⁻ p in Ioc (0 : ℝ) (N : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂(μ ω) < ∞ := by
      intro N
      let A : Set (ℝ × ℝ) := Ioc (0 : ℝ) (N : ℝ) ×ˢ Ioi (0 : ℝ)
      have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioi
      have hgA : Measurable (A.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) :=
        (ENNReal.measurable_ofReal.comp measurable_snd).indicator hA
      rw [← MeasureTheory.lintegral_indicator hA, lintegral_sum_measure]
      have hterm : ∀ k : ℕ, N < k →
          ∫⁻ p, A.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) p ∂(η k ω) = 0 := by
        intro k hk
        rw [hη_eval k _ hgA]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : blockLift k (U k j ω) ∉ A := by
          intro hmem
          dsimp only [A, blockLift, mem_prod, mem_Ioc] at hmem
          have h2 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
          linarith [hmem.1.2, (hω k j).1]
        simp [hnot]
      rw [tsum_eq_sum (s := Finset.range (N + 1)) fun k hk ↦
        hterm k (by rw [Finset.mem_range, not_lt] at hk; omega)]
      refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
      rw [hη_eval k _ hgA]
      refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
      by_cases hmem : blockLift k (U k j ω) ∈ A
      · rw [indicator_of_mem hmem]; simp [blockLift]
      · rw [indicator_of_notMem hmem]; simp
    intro t
    by_cases ht : t ≤ 0
    · rw [uniformUnitSplitPoissonProcess_of_nonpos X U ht ω,
        isUnitPoissonProcess_unitPoissonProcess.zero_of_nonpos (μ ω) ht]
    · have htpos : 0 < t := lt_of_not_ge ht
      let A : Set (ℝ × ℝ) := Ioc 0 t ×ˢ Ioi (0 : ℝ)
      have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioi
      have hgA : Measurable (A.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) :=
        (ENNReal.measurable_ofReal.comp measurable_snd).indicator hA
      have hunf : unitPoissonProcess t (μ ω) =
          (∫⁻ p in Ioc 0 t ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂(μ ω)).toReal := by
        rw [unitPoissonProcess_def, prmSubordinator_def]
        exact ite_eq_left_iff.mpr fun hc ↦
          absurd ⟨isSubordinatorLevyMeasure_dirac_one, htpos.le, hgood⟩ hc
      rw [hunf, ← MeasureTheory.lintegral_indicator hA, lintegral_sum_measure]
      let m : ℕ := ⌊t⌋₊
      have hterm_gt : ∀ k : ℕ, m < k →
          ∫⁻ p, A.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) p ∂(η k ω) = 0 := by
        intro k hk
        rw [hη_eval k _ hgA]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : blockLift k (U k j ω) ∉ A := by
          intro hmem
          dsimp only [A, blockLift, mem_prod, mem_Ioc] at hmem
          have hkm : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
          have htm : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
          linarith [hmem.1.2, (hω k j).1]
        simp [hnot]
      rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk ↦
        hterm_gt k (by rw [Finset.mem_range, not_lt] at hk; omega),
        Finset.sum_range_succ]
      have hterm_lt : ∀ k ∈ Finset.range m,
          ∫⁻ p, A.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) p ∂(η k ω) = (X k ω : ℝ≥0∞) := by
        intro k hk
        have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
        have hkmr : (k : ℝ) + 1 ≤ t :=
          le_trans (by exact_mod_cast hkm) (Nat.floor_le htpos.le)
        rw [hη_eval k _ hgA]
        calc
          ∑ j ∈ Finset.range (X k ω),
              A.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) (blockLift k (U k j ω))
              = ∑ _ ∈ Finset.range (X k ω), (1 : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hmem : blockLift k (U k j ω) ∈ A := by
              dsimp only [A, blockLift, mem_prod, mem_Ioc, mem_Ioi]
              exact ⟨⟨by linarith [(hω k j).1, Nat.cast_nonneg (α := ℝ) k],
                by linarith [(hω k j).2, hkmr]⟩, zero_lt_one⟩
            rw [indicator_of_mem hmem]; simp [blockLift]
          _ = (X k ω : ℝ≥0∞) := by simp
      have hterm_m : ∫⁻ p, A.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) p ∂(η m ω) =
          ∑ j ∈ Finset.range (X m ω),
            if 0 < U m j ω ∧ U m j ω ≤ t - (m : ℝ) then (1 : ℝ≥0∞) else 0 := by
        rw [hη_eval m _ hgA]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmem_iff : blockLift m (U m j ω) ∈ A ↔
            0 < U m j ω ∧ U m j ω ≤ t - (m : ℝ) := by
          simp only [A, blockLift, mem_prod, mem_Ioc, mem_Ioi, zero_lt_one, and_true]
          constructor
          · rintro ⟨_, hut⟩
            exact ⟨(hω m j).1, by linarith⟩
          · rintro ⟨h0, hut⟩
            exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], by linarith⟩
        by_cases hmem : blockLift m (U m j ω) ∈ A
        · have hcond := hmem_iff.mp hmem
          rw [indicator_of_mem hmem, ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn]
          simp [blockLift]
        · rw [indicator_of_notMem hmem, ite_eq_right_iff.mpr fun hc ↦ absurd (hmem_iff.mpr hc) hmem]
      rw [Finset.sum_congr rfl hterm_lt, hterm_m, ENNReal.toReal_add
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp).ne
        (ENNReal.sum_lt_top.mpr fun j _ ↦ by split_ifs <;> simp).ne,
        ENNReal.toReal_sum (fun _ _ ↦ by simp), ENNReal.toReal_sum (fun j _ ↦ by
          split_ifs <;> simp),
        uniformUnitSplitPoissonProcess_between_nat X U (Nat.floor_le htpos.le)
          (Nat.lt_floor_add_one t) ω]
      dsimp only [m]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
  have hunit := isUnitPoissonProcess_unitPoissonProcess
  have hPi_meas : ∀ t : ℝ, Measurable (uniformUnitSplitPoissonProcess X U t) :=
    measurable_uniformUnitSplitPoissonProcess X U hX_meas hU_meas
  have hPi_eq : ∀ t : ℝ,
      uniformUnitSplitPoissonProcess X U t =ᵐ[P] fun ω ↦ unitPoissonProcess t (μ ω) :=
    fun t ↦ hae_eq.mono fun ω hω ↦ hω t
  have hmp : MeasurePreserving μ P Q := ⟨hμ_meas, hμ_map⟩
  refine isUnitPoissonProcess_iff.mpr ⟨isSubordinator_iff.mpr ⟨isLevyProcess_iff.mpr
      ⟨isLevyProcessInProb_iff.mpr ⟨inferInstance, fun t _ ↦ hPi_meas t,
        ae_of_all _ fun ω ↦ uniformUnitSplitPoissonProcess_zero X U ω, ?_, ?_, ?_⟩,
        uniformUnitSplitPoissonProcess_isCadlag X U,
        fun ω ↦ uniformUnitSplitPoissonProcess_zero X U ω⟩,
      uniformUnitSplitPoissonProcess_monotoneOn X U⟩,
    fun ω t ht ↦ uniformUnitSplitPoissonProcess_of_nonpos X U ht ω,
    fun t ht ↦ ?_⟩
  · rw [hasIndepIncrements_iff_nat]
    intro t ht
    have hi := (hasIndepIncrements_iff_nat.mp hunit.isLevyProcess.hasIndepIncrements) t ht
    have hcomp : iIndepFun (fun k ω ↦
        unitPoissonProcess (t (k + 1) : ℝ) (μ ω) - unitPoissonProcess (t k : ℝ) (μ ω)) P := by
      have hi_meas : ∀ k, Measurable (fun ξ : Measure (ℝ × ℝ) ↦
          unitPoissonProcess (t (k + 1) : ℝ) ξ - unitPoissonProcess (t k : ℝ) ξ) := fun k ↦
        (hunit.isLevyProcess.measurable_eval (t (k + 1)).2).sub
          (hunit.isLevyProcess.measurable_eval (t k).2)
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
      intro S sets hsets
      have hpre : (⋂ k ∈ S, (fun ω ↦
          unitPoissonProcess (t (k + 1) : ℝ) (μ ω) - unitPoissonProcess (t k : ℝ) (μ ω)) ⁻¹'
            sets k) =
          μ ⁻¹' (⋂ k ∈ S, (fun ξ : Measure (ℝ × ℝ) ↦
            unitPoissonProcess (t (k + 1) : ℝ) ξ - unitPoissonProcess (t k : ℝ) ξ) ⁻¹' sets k) := by
        ext ω; simp
      rw [hpre, hmp.measure_preimage
        ((S.measurableSet_biInter fun k hk ↦ (hi_meas k) (hsets k hk))).nullMeasurableSet,
        hi S hsets]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      exact (hmp.measure_preimage (((hi_meas k) (hsets k hk)).nullMeasurableSet)).symm
    exact hcomp.congr (fun k ↦ ((hPi_eq (t (k + 1) : ℝ)).sub (hPi_eq (t k : ℝ))).symm)
  · intro s t hs hst
    have hsub_ae : (fun ω ↦ uniformUnitSplitPoissonProcess X U t ω -
        uniformUnitSplitPoissonProcess X U s ω) =ᵐ[P]
        fun ω ↦ unitPoissonProcess t (μ ω) - unitPoissonProcess s (μ ω) :=
      (hPi_eq t).sub (hPi_eq s)
    have hts_ae : uniformUnitSplitPoissonProcess X U (t - s) =ᵐ[P]
        fun ω ↦ unitPoissonProcess (t - s) (μ ω) := hPi_eq (t - s)
    rw [Measure.map_congr hsub_ae, Measure.map_congr hts_ae]
    have hm_sub : Measurable
        (fun ξ : Measure (ℝ × ℝ) ↦ unitPoissonProcess t ξ - unitPoissonProcess s ξ) :=
      (hunit.isLevyProcess.measurable_eval (hs.trans hst)).sub
        (hunit.isLevyProcess.measurable_eval hs)
    have hm_ts : Measurable (unitPoissonProcess (t - s)) :=
      hunit.isLevyProcess.measurable_eval (sub_nonneg.mpr hst)
    rw [show (fun ω ↦ unitPoissonProcess t (μ ω) - unitPoissonProcess s (μ ω)) =
        (fun ξ ↦ unitPoissonProcess t ξ - unitPoissonProcess s ξ) ∘ μ from rfl,
      show (fun ω ↦ unitPoissonProcess (t - s) (μ ω)) = unitPoissonProcess (t - s) ∘ μ from rfl,
      ← Measure.map_map hm_sub hμ_meas, ← Measure.map_map hm_ts hμ_meas, hμ_map]
    exact hunit.isLevyProcess.map_sub_eq hs hst
  · intro t ht ε hε
    have heq : (fun s : ℝ ↦ P {ω | ε < ‖uniformUnitSplitPoissonProcess X U s ω -
          uniformUnitSplitPoissonProcess X U t ω‖}) =
        fun s : ℝ ↦ Q {ξ : Measure (ℝ × ℝ) |
          ε < ‖unitPoissonProcess s ξ - unitPoissonProcess t ξ‖} := by
      funext s
      have hs_ae : {ω | ε < ‖uniformUnitSplitPoissonProcess X U s ω -
            uniformUnitSplitPoissonProcess X U t ω‖} =ᵐ[P]
          {ω | ε < ‖unitPoissonProcess s (μ ω) - unitPoissonProcess t (μ ω)‖} := by
        filter_upwards [hae_eq] with ω hω
        rw [hω s, hω t]
      rw [measure_congr hs_ae]
      have hm_s : Measurable (unitPoissonProcess s) := by
        by_cases hs0 : 0 ≤ s
        · exact hunit.isLevyProcess.measurable_eval hs0
        · rw [show unitPoissonProcess s = fun _ ↦ (0 : ℝ) from
            funext fun ξ ↦ hunit.zero_of_nonpos ξ (le_of_not_ge hs0)]
          exact measurable_const
      have hms : MeasurableSet {ξ : Measure (ℝ × ℝ) |
          ε < ‖unitPoissonProcess s ξ - unitPoissonProcess t ξ‖} :=
        measurableSet_lt measurable_const ((hm_s.sub (hunit.isLevyProcess.measurable_eval ht)).norm)
      exact hmp.measure_preimage hms.nullMeasurableSet
    rw [heq]
    exact hunit.isLevyProcess.tendsto_measure_norm_sub_gt ht hε
  · have hμ_hasLaw : HasLaw (fun ω ↦ unitPoissonProcess t (μ ω))
        ((poissonMeasure t.toNNReal).map (Nat.cast : ℕ → ℝ)) P :=
      (hunit.hasLaw ht).comp ⟨hμ_meas.aemeasurable, hμ_map⟩
    exact hμ_hasLaw.congr (hPi_eq t)

end PoissonLaw

end ProbabilityTheory
