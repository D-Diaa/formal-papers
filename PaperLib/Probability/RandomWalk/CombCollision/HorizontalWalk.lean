module

public import PaperLib.Probability.RandomWalk.CombCollision.NeighborSums

import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
import TauCeti.Probability.MarkovChain.Product.Basic

/-!
# Horizontal Coordinate Evolution and Meeting Times on Comb Graphs

This module develops the horizontal-coordinate stopping-time and supermartingale machinery for two
independent simple random walks on the two-sided comb graph `SimpleGraph.combGraph f` and the
first-quadrant comb graph `SimpleGraph.halfCombGraph f`:

1. **Almost-sure exit from horizontal boxes**:
   every finite horizontal box is exited in finite time almost surely
   (`SimpleGraph.combGraph_ae_exit_ball` and `SimpleGraph.halfCombGraph_ae_exit_ball`).
2. **Chen–Chen horizontal meeting bound before box exit**:
   for every `ε > 0`, there exists `d ≥ 2` such that for all `N ≥ 1` and all same-parity starting
   vertices inside the horizontal box of radius `N`, the probability that the `N`-th horizontal
   meeting occurs at or after the first exit from the box of radius `d * N` is strictly less than
   `ε` (`SimpleGraph.combGraph_horizMeetTime_ge_exitTime_lt` and
   `SimpleGraph.halfCombGraph_horizMeetTime_ge_exitTime_lt`).

## Main declarations

* `SimpleGraph.combGraph_ae_exit_ball`, `SimpleGraph.halfCombGraph_ae_exit_ball`.
* `SimpleGraph.combGraph_horizMeetTime_ge_exitTime_lt`,
  `SimpleGraph.halfCombGraph_horizMeetTime_ge_exitTime_lt`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set TauCeti.Probability
open scoped BigOperators ENNReal Finset

namespace SimpleGraph

/-! ### 1. General Comb-Walk Supermartingale and Horizontal Meeting Bound -/

section CombWalkBound

private structure CombWalkKernel {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (stepSupp : S → Finset S) (coordX : S → ℤ) (parity : S → ZMod 2) : Prop where
  stepSupp_mem : ∀ u w, w ∉ stepSupp u → κ u {w} = 0
  step_coordX_abs : ∀ u w, w ∈ stepSupp u → (coordX w - coordX u).natAbs ≤ 1
  step_parity : ∀ u w, w ∈ stepSupp u → parity w = parity u + 1
  step_backbone_parity : ∀ u w, w ∈ stepSupp u → coordX w ≠ coordX u →
    parity u = (coordX u : ZMod 2)
  step_drift_eq_zero : ∀ u, coordX u ≠ 0 →
    ∑ w ∈ stepSupp u, (κ u {w}).toReal * ((coordX w - coordX u : ℤ) : ℝ) = 0
  step_drift_nonneg : ∀ u, coordX u = 0 →
    0 ≤ ∑ w ∈ stepSupp u, (κ u {w}).toReal * ((coordX w - coordX u : ℤ) : ℝ)
  step_drift_zero_of_neg : ∀ u u', coordX u = 0 → coordX u' < 0 →
    ∑ w ∈ stepSupp u, (κ u {w}).toReal * ((coordX w - coordX u : ℤ) : ℝ) = 0
  ae_exit_ball : ∀ R : ℕ, 1 ≤ R → ∀ u : S,
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac u) κ, ∃ n : ℕ, R ≤ (coordX (ω n)).natAbs

private lemma countable_measurableSet {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (A : Set S) : MeasurableSet A :=
  A.to_countable.measurableSet

private lemma ae_iff_measure_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    (∀ᵐ x ∂μ, x ∈ s) ↔ μ s = 1 := by
  rw [← prob_compl_eq_zero_iff hs]
  exact ae_iff

private lemma sum_toReal_stepSupp_eq_one {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    {stepSupp : S → Finset S} (hsupp : ∀ u w, w ∉ stepSupp u → κ u {w} = 0) (u : S) :
    ∑ w ∈ stepSupp u, (κ u {w}).toReal = 1 := by
  have h1 : (∑' w : S, κ u {w}) = 1 := by
    have h := lintegral_countable' (μ := κ u) (fun _ ↦ (1 : ℝ≥0∞))
    simpa [lintegral_one] using h.symm
  have htsum : ∑' w : S, (κ u {w}).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), h1, ENNReal.toReal_one]
  rwa [tsum_eq_sum (s := stepSupp u) fun w hw ↦ by rw [hsupp u w hw, ENNReal.toReal_zero]] at htsum

private lemma lintegral_kernel_eq_sum {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S)
    {stepSupp : S → Finset S} (hsupp : ∀ u w, w ∉ stepSupp u → κ u {w} = 0)
    (u : S) (h : S → ℝ≥0∞) :
    ∫⁻ w, h w ∂(κ u) = ∑ w ∈ stepSupp u, κ u {w} * h w := by
  rw [lintegral_countable', tsum_eq_sum (s := stepSupp u)]
  · exact Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
  · intro w hw
    rw [hsupp u w hw, mul_zero]

private lemma lintegral_parallelComp_eq_sum {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {stepSupp : S → Finset S} (hsupp : ∀ u w, w ∉ stepSupp u → κ u {w} = 0)
    (u u' : S) (h : S × S → ℝ≥0∞) :
    ∫⁻ q, h q ∂((κ ∥ₖ κ) (u, u')) =
      ∑ w ∈ stepSupp u, ∑ w' ∈ stepSupp u', κ u {w} * κ u' {w'} * h (w, w') := by
  have hprod : ((κ ∥ₖ κ) (u, u')) = (κ u).prod (κ u') := by
    simp [Kernel.parallelComp_apply]
  rw [hprod, lintegral_prod _ (measurable_of_countable h).aemeasurable]
  rw [lintegral_kernel_eq_sum κ hsupp u]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [lintegral_kernel_eq_sum κ hsupp u', Finset.mul_sum]
  exact Finset.sum_congr rfl fun w' _ ↦ by ring

private lemma no_crossing_of_same_parity {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    {stepSupp : S → Finset S} {coordX : S → ℤ} {parity : S → ZMod 2}
    (hk : CombWalkKernel κ stepSupp coordX parity) {u u' w w' : S}
    (hp : parity u = parity u') (hw : w ∈ stepSupp u) (hw' : w' ∈ stepSupp u')
    (hlt : coordX u < coordX u') : coordX w ≤ coordX w' := by
  have h1 := hk.step_coordX_abs u w hw
  have h2 := hk.step_coordX_abs u' w' hw'
  by_cases hgap : coordX u + 2 ≤ coordX u'
  · omega
  · have hsucc : coordX u' = coordX u + 1 := by omega
    by_contra! hgt
    have hwu : coordX w ≠ coordX u := by omega
    have hwu' : coordX w' ≠ coordX u' := by omega
    have hpu := hk.step_backbone_parity u w hw hwu
    have hpu' := hk.step_backbone_parity u' w' hw' hwu'
    have hcast : ((coordX u : ZMod 2)) = ((coordX u' : ZMod 2)) := hpu.symm.trans (hp.trans hpu')
    rw [hsucc, Int.cast_add, Int.cast_one] at hcast
    have hzero : (1 : ZMod 2) = 0 := by
      have := congrArg (fun z : ZMod 2 ↦ z - (coordX u : ZMod 2)) hcast
      simpa using this.symm
    exact absurd hzero (by decide)

private lemma natAbs_sub_step_formula {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    {stepSupp : S → Finset S} {coordX : S → ℤ} {parity : S → ZMod 2}
    (hk : CombWalkKernel κ stepSupp coordX parity) {u u' w w' : S}
    (hp : parity u = parity u') (hw : w ∈ stepSupp u) (hw' : w' ∈ stepSupp u')
    (hne : coordX u ≠ coordX u') :
    ((coordX w' - coordX w).natAbs : ℝ) = ((coordX u' - coordX u).natAbs : ℝ) +
      (if coordX u < coordX u' then (1 : ℝ) else -1) *
        (((coordX w' - coordX u' : ℤ) : ℝ) - ((coordX w - coordX u : ℤ) : ℝ)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hww' := no_crossing_of_same_parity hk hp hw hw' hlt
    rw [ite_eq_left hlt, one_mul]
    have ha1 : ((coordX w' - coordX w).natAbs : ℤ) = coordX w' - coordX w :=
      Int.natAbs_of_nonneg (by omega)
    have ha2 : ((coordX u' - coordX u).natAbs : ℤ) = coordX u' - coordX u :=
      Int.natAbs_of_nonneg (by omega)
    have hz : ((coordX w' - coordX w).natAbs : ℤ) =
        ((coordX u' - coordX u).natAbs : ℤ) +
          ((coordX w' - coordX u') - (coordX w - coordX u)) := by
      omega
    simpa using congrArg (Int.cast : ℤ → ℝ) hz
  · have hww' := no_crossing_of_same_parity hk hp.symm hw' hw hgt
    rw [ite_eq_right (not_lt.mpr hgt.le)]
    have ha1 : ((coordX w' - coordX w).natAbs : ℤ) = -(coordX w' - coordX w) :=
      Int.ofNat_natAbs_of_nonpos (by omega)
    have ha2 : ((coordX u' - coordX u).natAbs : ℤ) = -(coordX u' - coordX u) :=
      Int.ofNat_natAbs_of_nonpos (by omega)
    have hz : ((coordX w' - coordX w).natAbs : ℤ) =
        ((coordX u' - coordX u).natAbs : ℤ) +
          (-1 : ℤ) * ((coordX w' - coordX u') - (coordX w - coordX u)) := by
      omega
    simpa using congrArg (Int.cast : ℤ → ℝ) hz

private noncomputable def combPotential (R : ℕ) (x x' : ℤ) : ℝ :=
  (x : ℝ) ^ 2 + (x' : ℝ) ^ 2 +
    2 * ((2 * R + 1 : ℕ) : ℝ) * ((x' - x).natAbs : ℝ) - ((x' - x).natAbs : ℝ) ^ 2

private lemma combPotential_nonneg {R : ℕ} {x x' : ℤ}
    (hx : x.natAbs ≤ R) (hx' : x'.natAbs ≤ R) :
    0 ≤ combPotential R x x' := by
  dsimp [combPotential]
  have hd : ((x' - x).natAbs : ℝ) ≤ 2 * ((2 * R + 1 : ℕ) : ℝ) := by
    have hnat : (x' - x).natAbs ≤ 2 * (2 * R + 1) := by omega
    exact_mod_cast hnat
  have h1 : 0 ≤ (x : ℝ) ^ 2 + (x' : ℝ) ^ 2 := by positivity
  have h2 : 0 ≤ ((x' - x).natAbs : ℝ) * (2 * ((2 * R + 1 : ℕ) : ℝ) - ((x' - x).natAbs : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hd)
  nlinarith

private lemma int_natAbs_sq_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := by simp

private lemma sq_le_combPotential {R : ℕ} {x x' : ℤ}
    (hx : x.natAbs ≤ R) (hx' : x'.natAbs ≤ R) (hexit : R ≤ x.natAbs ∨ R ≤ x'.natAbs) :
    (R : ℝ) ^ 2 ≤ combPotential R x x' := by
  dsimp [combPotential]
  have hd : ((x' - x).natAbs : ℝ) ≤ 2 * ((2 * R + 1 : ℕ) : ℝ) := by
    have hnat : (x' - x).natAbs ≤ 2 * (2 * R + 1) := by omega
    exact_mod_cast hnat
  have h2 : 0 ≤ ((x' - x).natAbs : ℝ) * (2 * ((2 * R + 1 : ℕ) : ℝ) - ((x' - x).natAbs : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hd)
  have hsq : (R : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 + (x' : ℝ) ^ 2 := by
    rcases hexit with h | h
    · have hR : (R : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 := by
        rw [← int_natAbs_sq_real x]
        exact pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr h) 2
      linarith [sq_nonneg (x' : ℝ)]
    · have hR : (R : ℝ) ^ 2 ≤ (x' : ℝ) ^ 2 := by
        rw [← int_natAbs_sq_real x']
        exact pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr h) 2
      linarith [sq_nonneg (x : ℝ)]
  nlinarith

private lemma sum_combPotential_step_ne {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    {stepSupp : S → Finset S} {coordX : S → ℤ} {parity : S → ZMod 2}
    (hk : CombWalkKernel κ stepSupp coordX parity) {R : ℕ} {u u' : S}
    (hp : parity u = parity u') (hu : (coordX u).natAbs < R) (hu' : (coordX u').natAbs < R)
    (hne : coordX u ≠ coordX u') :
    ∑ w ∈ stepSupp u, ∑ w' ∈ stepSupp u', (κ u {w}).toReal * (κ u' {w'}).toReal *
        combPotential R (coordX w) (coordX w') ≤
      combPotential R (coordX u) (coordX u') := by
  let s : ℝ := if coordX u < coordX u' then 1 else -1
  let d₀ : ℝ := ((coordX u' - coordX u).natAbs : ℝ)
  have hd₀_sq : d₀ ^ 2 = ((coordX u' : ℝ) - (coordX u : ℝ)) ^ 2 := by simp [d₀]
  have hsd₀ : (coordX u' : ℝ) - (coordX u : ℝ) = s * d₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs1 : s = 1 := ite_eq_left hlt
      have ha : ((coordX u' - coordX u).natAbs : ℤ) = coordX u' - coordX u :=
        Int.natAbs_of_nonneg (by omega)
      have haR : d₀ = (coordX u' : ℝ) - (coordX u : ℝ) := by
        simpa [d₀] using congrArg (Int.cast : ℤ → ℝ) ha
      rw [hs1, one_mul, haR]
    · have hs1 : s = -1 := ite_eq_right (not_lt.mpr hgt.le)
      have ha : ((coordX u' - coordX u).natAbs : ℤ) = -(coordX u' - coordX u) :=
        Int.ofNat_natAbs_of_nonpos (by omega)
      have haR : d₀ = -((coordX u' : ℝ) - (coordX u : ℝ)) := by
        simpa [d₀] using congrArg (Int.cast : ℤ → ℝ) ha
      rw [hs1, haR]; ring
  let c₁ : ℝ := 2 * ((coordX u : ℝ) - s * ((2 * R + 1 : ℕ) : ℝ) + s * d₀)
  let c₂ : ℝ := 2 * ((coordX u' : ℝ) + s * ((2 * R + 1 : ℕ) : ℝ) - s * d₀)
  have hpoint : ∀ w ∈ stepSupp u, ∀ w' ∈ stepSupp u',
      combPotential R (coordX w) (coordX w') =
        combPotential R (coordX u) (coordX u') +
          c₁ * ((coordX w - coordX u : ℤ) : ℝ) +
          c₂ * ((coordX w' - coordX u' : ℤ) : ℝ) +
          2 * ((coordX w - coordX u : ℤ) : ℝ) * ((coordX w' - coordX u' : ℤ) : ℝ) := by
    intro w hw w' hw'
    have hnat : ((coordX w' - coordX w).natAbs : ℝ) = d₀ +
        s * (((coordX w' - coordX u' : ℤ) : ℝ) - ((coordX w - coordX u : ℤ) : ℝ)) :=
      natAbs_sub_step_formula hk hp hw hw' hne
    have hsq : ((coordX w' - coordX w).natAbs : ℝ) ^ 2 =
        ((coordX w' : ℝ) - (coordX w : ℝ)) ^ 2 := by
      rw [int_natAbs_sq_real, Int.cast_sub]
    have hwx : (coordX w : ℝ) = (coordX u : ℝ) + ((coordX w - coordX u : ℤ) : ℝ) := by
      push_cast; ring
    have hw'x : (coordX w' : ℝ) = (coordX u' : ℝ) + ((coordX w' - coordX u' : ℤ) : ℝ) := by
      push_cast; ring
    dsimp only [combPotential, c₁, c₂]
    rw [hsq, hnat, hwx, hw'x, hd₀_sq, show (coordX u' : ℝ) = (coordX u : ℝ) + s * d₀ by linarith]
    ring
  have hsum1 := sum_toReal_stepSupp_eq_one hk.stepSupp_mem u
  have hsum2 := sum_toReal_stepSupp_eq_one hk.stepSupp_mem u'
  let E₁ : ℝ := ∑ w ∈ stepSupp u, (κ u {w}).toReal * ((coordX w - coordX u : ℤ) : ℝ)
  let E₂ : ℝ := ∑ w' ∈ stepSupp u', (κ u' {w'}).toReal * ((coordX w' - coordX u' : ℤ) : ℝ)
  have hexpand :
      (∑ w ∈ stepSupp u, ∑ w' ∈ stepSupp u', (κ u {w}).toReal * (κ u' {w'}).toReal *
          combPotential R (coordX w) (coordX w')) =
        combPotential R (coordX u) (coordX u') + c₁ * E₁ + c₂ * E₂ + 2 * E₁ * E₂ := by
    have hsplit : ∀ w ∈ stepSupp u,
        (∑ w' ∈ stepSupp u', (κ u {w}).toReal * (κ u' {w'}).toReal *
          combPotential R (coordX w) (coordX w')) =
        (κ u {w}).toReal * combPotential R (coordX u) (coordX u') +
          c₁ * ((κ u {w}).toReal * ((coordX w - coordX u : ℤ) : ℝ)) +
          c₂ * (κ u {w}).toReal * E₂ +
          2 * ((κ u {w}).toReal * ((coordX w - coordX u : ℤ) : ℝ)) * E₂ := by
      intro w hw
      have hterm : ∀ w' ∈ stepSupp u',
          (κ u {w}).toReal * (κ u' {w'}).toReal * combPotential R (coordX w) (coordX w') =
          (κ u' {w'}).toReal * ((κ u {w}).toReal * combPotential R (coordX u) (coordX u')) +
          (κ u' {w'}).toReal * (c₁ * ((κ u {w}).toReal * ((coordX w - coordX u : ℤ) : ℝ))) +
          (c₂ * (κ u {w}).toReal) * ((κ u' {w'}).toReal * ((coordX w' - coordX u' : ℤ) : ℝ)) +
          (2 * ((κ u {w}).toReal * ((coordX w - coordX u : ℤ) : ℝ))) *
            ((κ u' {w'}).toReal * ((coordX w' - coordX u' : ℤ) : ℝ)) := fun w' hw' ↦ by
        rw [hpoint w hw w' hw']; ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum2, one_mul]
      rfl
    rw [Finset.sum_congr rfl hsplit]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp_rw [← Finset.mul_sum, hsum1, one_mul, mul_one]
    change combPotential R (coordX u) (coordX u') + c₁ * E₁ + c₂ * E₂ + 2 * E₁ * E₂ = _
    rfl
  rw [hexpand]
  have hd_lt : d₀ < ((2 * R + 1 : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (by omega : (coordX u' - coordX u).natAbs < 2 * R + 1)
  have hcE₁ : c₁ * E₁ ≤ 0 := by
    by_cases hx0 : coordX u = 0
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc₁_le : c₁ ≤ 0 := by
          dsimp [c₁, s]; rw [ite_eq_left hlt, hx0, Int.cast_zero]; linarith
        exact mul_nonpos_of_nonpos_of_nonneg hc₁_le
          (by dsimp [E₁]; exact hk.step_drift_nonneg u hx0)
      · dsimp only [E₁]; rw [hk.step_drift_zero_of_neg u u' hx0 (by omega), mul_zero]
    · dsimp only [E₁]; rw [hk.step_drift_eq_zero u hx0, mul_zero]
  have hcE₂ : c₂ * E₂ ≤ 0 := by
    by_cases hx'0 : coordX u' = 0
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · dsimp only [E₂]; rw [hk.step_drift_zero_of_neg u' u hx'0 (by omega), mul_zero]
      · have hc₂_le : c₂ ≤ 0 := by
          dsimp [c₂, s]; rw [ite_eq_right (not_lt.mpr hgt.le), hx'0, Int.cast_zero]; linarith
        exact mul_nonpos_of_nonpos_of_nonneg hc₂_le
          (by dsimp [E₂]; exact hk.step_drift_nonneg u' hx'0)
    · dsimp only [E₂]; rw [hk.step_drift_eq_zero u' hx'0, mul_zero]
  have hE12 : E₁ * E₂ = 0 := by
    by_cases hx0 : coordX u = 0
    · dsimp only [E₂]; rw [hk.step_drift_eq_zero u' (by omega), mul_zero]
    · dsimp only [E₁]; rw [hk.step_drift_eq_zero u hx0, zero_mul]
  linarith

private noncomputable def auxCombKernel {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) (coordX : S → ℤ) :
    Kernel ((S × S) × ℕ) ((S × S) × ℕ) :=
  Kernel.ofFunOfCountable fun z ↦
    ((κ ∥ₖ κ) z.1).map fun q ↦ (q, z.2 + if HorizMeetStep coordX z.1 q then 1 else 0)

private instance {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (coordX : S → ℤ) :
    IsMarkovKernel (auxCombKernel κ coordX) :=
  ⟨fun z ↦ show IsProbabilityMeasure
    (((κ ∥ₖ κ) z.1).map fun q ↦ (q, z.2 + if HorizMeetStep coordX z.1 q then 1 else 0)) from
    inferInstance⟩

private lemma lintegral_auxCombKernel {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {stepSupp : S → Finset S} (hsupp : ∀ u w, w ∉ stepSupp u → κ u {w} = 0)
    (coordX : S → ℤ) (z : (S × S) × ℕ) (h : ((S × S) × ℕ) → ℝ≥0∞) :
    ∫⁻ y, h y ∂(auxCombKernel κ coordX z) =
      ∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
        κ z.1.1 {w} * κ z.1.2 {w'} *
          h ((w, w'), z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) := by
  have h1 : ∫⁻ y, h y ∂(auxCombKernel κ coordX z) =
      ∫⁻ y, h y ∂(((κ ∥ₖ κ) z.1).map fun q ↦
        (q, z.2 + if HorizMeetStep coordX z.1 q then 1 else 0)) := rfl
  rw [h1, lintegral_map (measurable_of_countable h) (measurable_of_countable _)]
  exact lintegral_parallelComp_eq_sum κ hsupp z.1.1 z.1.2 _

private noncomputable def combLyapunov {S : Type*} (coordX : S → ℤ) (parity : S → ZMod 2)
    (R N : ℕ) (z : (S × S) × ℕ) : ℝ :=
  if parity z.1.1 ≠ parity z.1.2 then 0
  else if R ≤ (coordX z.1.1).natAbs ∨ R ≤ (coordX z.1.2).natAbs then 1
  else if N ≤ z.2 then 0
  else
    (combPotential R (coordX z.1.1) (coordX z.1.2) +
      14 * (R : ℝ) * (2 * ((N - z.2 : ℕ) : ℝ) +
        if coordX z.1.1 = coordX z.1.2 then 1 else 0)) / (R : ℝ) ^ 2

private lemma combLyapunov_nonneg {S : Type*} (coordX : S → ℤ) (parity : S → ZMod 2)
    (R N : ℕ) (z : (S × S) × ℕ) : 0 ≤ combLyapunov coordX parity R N z := by
  dsimp [combLyapunov]
  by_cases h1 : parity z.1.1 ≠ parity z.1.2
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : R ≤ (coordX z.1.1).natAbs ∨ R ≤ (coordX z.1.2).natAbs
    · rw [ite_eq_left h2]; exact zero_le_one
    · rw [ite_eq_right h2]
      by_cases h3 : N ≤ z.2
      · rw [ite_eq_left h3]
      · rw [ite_eq_right h3]
        push Not at h2
        have hpot := combPotential_nonneg h2.1.le h2.2.le
        positivity

private lemma combLyapunov_superharmonic {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    {stepSupp : S → Finset S} {coordX : S → ℤ} {parity : S → ZMod 2}
    (hk : CombWalkKernel κ stepSupp coordX parity) {R N : ℕ} (hR : 1 ≤ R)
    (z : (S × S) × ℕ)
    (hz : z ∉ ({q : (S × S) × ℕ | R ≤ (coordX q.1.1).natAbs ∨ R ≤ (coordX q.1.2).natAbs} ∪
      {q : (S × S) × ℕ | N ≤ q.2 ∧ (coordX q.1.1).natAbs < R ∧ (coordX q.1.2).natAbs < R})) :
    ∫⁻ y, ENNReal.ofReal (combLyapunov coordX parity R N y) ∂(auxCombKernel κ coordX z) ≤
      ENNReal.ofReal (combLyapunov coordX parity R N z) := by
  rw [lintegral_auxCombKernel κ hk.stepSupp_mem coordX z]
  by_cases hp : parity z.1.1 = parity z.1.2
  · simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_le] at hz
    have hR1 : (coordX z.1.1).natAbs < R := hz.1.1
    have hR2 : (coordX z.1.2).natAbs < R := hz.1.2
    have hN : z.2 < N := not_le.mp fun hle ↦ hz.2 hle hR1 hR2
    let fstep : S × S → ℝ := fun q ↦
      (combPotential R (coordX q.1) (coordX q.2) + 14 * (R : ℝ) *
        (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 q then 1 else 0) : ℕ) : ℝ) +
          if coordX q.1 = coordX q.2 then 1 else 0)) / (R : ℝ) ^ 2
    have hf_nn : ∀ w ∈ stepSupp z.1.1, ∀ w' ∈ stepSupp z.1.2, 0 ≤ fstep (w, w') := by
      intro w hw w' hw'
      have hwR1 : (coordX w).natAbs ≤ R := by have := hk.step_coordX_abs z.1.1 w hw; omega
      have hwR2 : (coordX w').natAbs ≤ R := by have := hk.step_coordX_abs z.1.2 w' hw'; omega
      have hpot_nn := combPotential_nonneg hwR1 hwR2
      dsimp [fstep]; positivity
    have hle_step : ∀ w ∈ stepSupp z.1.1, ∀ w' ∈ stepSupp z.1.2,
        combLyapunov coordX parity R N
          ((w, w'), z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) ≤ fstep (w, w') := by
      intro w hw w' hw'
      have hp' : parity w = parity w' := by
        rw [hk.step_parity z.1.1 w hw, hk.step_parity z.1.2 w' hw', hp]
      have hwR1 : (coordX w).natAbs ≤ R := by have := hk.step_coordX_abs z.1.1 w hw; omega
      have hwR2 : (coordX w').natAbs ≤ R := by have := hk.step_coordX_abs z.1.2 w' hw'; omega
      dsimp [combLyapunov]
      rw [ite_eq_right (not_not.mpr hp')]
      by_cases hB : R ≤ (coordX w).natAbs ∨ R ≤ (coordX w').natAbs
      · rw [ite_eq_left hB]
        dsimp [fstep]
        have hR2_pos : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
        rw [one_le_div hR2_pos]
        have hsq := sq_le_combPotential hwR1 hwR2 hB
        have hrem : 0 ≤ 14 * (R : ℝ) *
            (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) : ℕ) : ℝ) +
              if coordX w = coordX w' then 1 else 0) := by positivity
        linarith
      · rw [ite_eq_right hB]
        by_cases hC : N ≤ z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0
        · rw [ite_eq_left hC]
          exact hf_nn w hw w' hw'
        · rw [ite_eq_right hC]
    have hsum_le :
        (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
          κ z.1.1 {w} * κ z.1.2 {w'} *
            ENNReal.ofReal (combLyapunov coordX parity R N
              ((w, w'), z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0))) ≤
        ENNReal.ofReal
          (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
            (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal * fstep (w, w')) := by
      have hterm : ∀ w ∈ stepSupp z.1.1, ∀ w' ∈ stepSupp z.1.2,
          κ z.1.1 {w} * κ z.1.2 {w'} *
            ENNReal.ofReal (combLyapunov coordX parity R N
              ((w, w'), z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0)) ≤
          ENNReal.ofReal ((κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal * fstep (w, w')) := by
        intro w hw w' hw'
        conv_lhs =>
          rw [← ENNReal.ofReal_toReal (measure_ne_top (κ z.1.1) {w}),
            ← ENNReal.ofReal_toReal (measure_ne_top (κ z.1.2) {w'}),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hle_step w hw w' hw')
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      refine (Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun w' hw' ↦
        hterm w hw w' hw').trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun w hw ↦ Finset.sum_nonneg fun w' hw' ↦
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hf_nn w hw w' hw')]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun w' hw' ↦
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hf_nn w hw w' hw')]
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hval : combLyapunov coordX parity R N z =
        (combPotential R (coordX z.1.1) (coordX z.1.2) +
          14 * (R : ℝ) * (2 * ((N - z.2 : ℕ) : ℝ) +
            if coordX z.1.1 = coordX z.1.2 then 1 else 0)) / (R : ℝ) ^ 2 := by
      dsimp [combLyapunov]
      rw [ite_eq_right (not_not.mpr hp), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hval]
    have hR2_pos : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
    have hsum_div :
        (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
          (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal * fstep (w, w')) =
        (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
          (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
            (combPotential R (coordX w) (coordX w') + 14 * (R : ℝ) *
              (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) : ℕ) : ℝ) +
                if coordX w = coordX w' then 1 else 0))) * ((R : ℝ) ^ 2)⁻¹ := by
      simp only [fstep, div_eq_mul_inv]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [hsum_div, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hR2_pos.le)
    by_cases hne : coordX z.1.1 ≠ coordX z.1.2
    · have hpot_le := sum_combPotential_step_ne hk hp hR1 hR2 hne
      have hcnt_le : ∀ w ∈ stepSupp z.1.1, ∀ w' ∈ stepSupp z.1.2,
          (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) : ℕ) : ℝ) +
            if coordX w = coordX w' then 1 else 0) ≤
          (2 * ((N - z.2 : ℕ) : ℝ) + if coordX z.1.1 = coordX z.1.2 then 1 else 0) := by
        intro w _ w' _
        rw [ite_eq_right hne]
        by_cases hww' : coordX w = coordX w'
        · have hm : HorizMeetStep coordX z.1 (w, w') :=
            ⟨hww', by by_contra! h; exact hne (h.1.symm.trans (hww'.trans h.2))⟩
          rw [ite_eq_left hm, ite_eq_left hww']
          exact_mod_cast (by omega : 2 * (N - (z.2 + 1)) + 1 ≤ 2 * (N - z.2) + 0)
        · have hm : ¬ HorizMeetStep coordX z.1 (w, w') := fun h ↦ hww' h.1
          rw [ite_eq_right hm, ite_eq_right hww']
          exact_mod_cast (by omega : 2 * (N - (z.2 + 0)) + 0 ≤ 2 * (N - z.2) + 0)
      have hsum1 := sum_toReal_stepSupp_eq_one hk.stepSupp_mem z.1.1
      have hsum2 := sum_toReal_stepSupp_eq_one hk.stepSupp_mem z.1.2
      have hsum_p : (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
          (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal) = 1 := by
        simp_rw [← Finset.mul_sum, hsum2, mul_one, hsum1]
      have hcnt_sum :
          (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
            (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal * (14 * (R : ℝ) *
              (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) : ℕ) : ℝ) +
                if coordX w = coordX w' then 1 else 0))) ≤
          14 * (R : ℝ) * (2 * ((N - z.2 : ℕ) : ℝ) +
            if coordX z.1.1 = coordX z.1.2 then 1 else 0) := by
        calc (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
                (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal * (14 * (R : ℝ) *
                  (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) : ℕ) : ℝ) +
                    if coordX w = coordX w' then 1 else 0)))
            ≤ ∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
                (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
                  (14 * (R : ℝ) * (2 * ((N - z.2 : ℕ) : ℝ) +
                    if coordX z.1.1 = coordX z.1.2 then 1 else 0)) :=
              Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun w' hw' ↦
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcnt_le w hw w' hw')
                  (by positivity)) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          _ = 14 * (R : ℝ) * (2 * ((N - z.2 : ℕ) : ℝ) +
                if coordX z.1.1 = coordX z.1.2 then 1 else 0) := by
              simp_rw [← Finset.sum_mul, hsum_p, one_mul]
      have hterm_add : ∀ w w',
          (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
            (combPotential R (coordX w) (coordX w') + 14 * (R : ℝ) *
              (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) : ℕ) : ℝ) +
                if coordX w = coordX w' then 1 else 0)) =
          (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
            combPotential R (coordX w) (coordX w') +
          (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal * (14 * (R : ℝ) *
            (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) : ℕ) : ℝ) +
              if coordX w = coordX w' then 1 else 0)) := fun w w' ↦ by ring
      simp_rw [hterm_add, Finset.sum_add_distrib]
      exact add_le_add hpot_le hcnt_sum
    · have heq : coordX z.1.1 = coordX z.1.2 := not_ne_iff.mp hne
      have hpoint_eq : ∀ w ∈ stepSupp z.1.1, ∀ w' ∈ stepSupp z.1.2,
          combPotential R (coordX w) (coordX w') + 14 * (R : ℝ) *
            (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) : ℕ) : ℝ) +
              if coordX w = coordX w' then 1 else 0) ≤
          combPotential R (coordX z.1.1) (coordX z.1.2) +
            14 * (R : ℝ) * (2 * ((N - z.2 : ℕ) : ℝ) +
              if coordX z.1.1 = coordX z.1.2 then 1 else 0) +
            2 * (coordX z.1.1 : ℝ) *
              (((coordX w - coordX z.1.1 : ℤ) : ℝ) + ((coordX w' - coordX z.1.2 : ℤ) : ℝ)) := by
        intro w hw w' hw'
        have h1 := hk.step_coordX_abs z.1.1 w hw
        have h2 := hk.step_coordX_abs z.1.2 w' hw'
        rw [ite_eq_left heq]
        have hpot0 : combPotential R (coordX z.1.1) (coordX z.1.2) =
            2 * (coordX z.1.1 : ℝ) ^ 2 := by
          dsimp [combPotential]; rw [heq]; simp; ring
        rw [hpot0]
        by_cases hzero : coordX w = coordX z.1.1 ∧ coordX w' = coordX z.1.2
        · have hnot : ¬ HorizMeetStep coordX z.1 (w, w') := by
            rw [horizMeetStep_def]; dsimp only; omega
          have hww' : coordX w = coordX w' := by omega
          rw [ite_eq_right hnot, ite_eq_left hww', add_zero]
          dsimp [combPotential]
          rw [hzero.1, hzero.2, heq]
          simp only [sub_self, Int.natAbs_zero, Nat.cast_zero, Int.cast_zero, mul_zero,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero]
          linarith
        · have hcnt_drop :
              (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) : ℕ) : ℝ) +
                if coordX w = coordX w' then 1 else 0) ≤
              (2 * ((N - z.2 : ℕ) : ℝ) + 1) - 1 := by
            by_cases hww' : coordX w = coordX w'
            · have hm : HorizMeetStep coordX z.1 (w, w') :=
                ⟨hww', Or.inl fun (h : coordX w = coordX z.1.1) ↦ hzero ⟨h, by omega⟩⟩
              rw [ite_eq_left hm, ite_eq_left hww']
              have hcast : 2 * ((N - (z.2 + 1) : ℕ) : ℝ) + 2 ≤ 2 * ((N - z.2 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 2 * (N - (z.2 + 1)) + 2 ≤ 2 * (N - z.2))
              linarith
            · have hm : ¬ HorizMeetStep coordX z.1 (w, w') := fun h ↦ hww' h.1
              rw [ite_eq_right hm, ite_eq_right hww', add_zero, add_zero]
              linarith
          have hd_le : ((coordX w' - coordX w).natAbs : ℝ) ≤ 2 := by
            exact_mod_cast (by omega : (coordX w' - coordX w).natAbs ≤ 2)
          have hsq : ((coordX w' - coordX w).natAbs : ℝ) ^ 2 =
              ((coordX w' : ℝ) - (coordX w : ℝ)) ^ 2 := by
            rw [int_natAbs_sq_real, Int.cast_sub]
          have hwx : (coordX w : ℝ) = (coordX z.1.1 : ℝ) + ((coordX w - coordX z.1.1 : ℤ) : ℝ) := by
            push_cast; ring
          have hw'x : (coordX w' : ℝ) =
              (coordX z.1.1 : ℝ) + ((coordX w' - coordX z.1.2 : ℤ) : ℝ) := by
            rw [← heq]; push_cast; ring
          have hdx2 : ((coordX w - coordX z.1.1 : ℤ) : ℝ) ^ 2 ≤ 1 := by
            have h' : (coordX w - coordX z.1.1) ^ 2 ≤ 1 := by
              rw [← Int.natAbs_sq]; exact_mod_cast Nat.pow_le_pow_left h1 2
            exact_mod_cast h'
          have hdx'2 : ((coordX w' - coordX z.1.2 : ℤ) : ℝ) ^ 2 ≤ 1 := by
            have h' : (coordX w' - coordX z.1.2) ^ 2 ≤ 1 := by
              rw [← Int.natAbs_sq]; exact_mod_cast Nat.pow_le_pow_left h2 2
            exact_mod_cast h'
          have hR_ge : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          have h2R1 :
              2 * ((2 * R + 1 : ℕ) : ℝ) * ((coordX w' - coordX w).natAbs : ℝ) ≤ 12 * (R : ℝ) := by
            have h3R : ((2 * R + 1 : ℕ) : ℝ) ≤ 3 * (R : ℝ) := by
              exact_mod_cast (by omega : 2 * R + 1 ≤ 3 * R)
            nlinarith [show (0 : ℝ) ≤ ((coordX w' - coordX w).natAbs : ℝ) by positivity]
          have hdx_prod :
              2 * ((coordX w - coordX z.1.1 : ℤ) : ℝ) * ((coordX w' - coordX z.1.2 : ℤ) : ℝ) ≤
                2 * (R : ℝ) := by
            have hsq_diff : (0 : ℝ) ≤ (((coordX w - coordX z.1.1 : ℤ) : ℝ) -
                ((coordX w' - coordX z.1.2 : ℤ) : ℝ)) ^ 2 := sq_nonneg _
            nlinarith
          have halg : (coordX w : ℝ) ^ 2 + (coordX w' : ℝ) ^ 2 -
              ((coordX w' : ℝ) - (coordX w : ℝ)) ^ 2 =
              2 * (coordX z.1.1 : ℝ) ^ 2 +
                2 * (coordX z.1.1 : ℝ) *
                  (((coordX w - coordX z.1.1 : ℤ) : ℝ) + ((coordX w' - coordX z.1.2 : ℤ) : ℝ)) +
                2 * ((coordX w - coordX z.1.1 : ℤ) : ℝ) * ((coordX w' - coordX z.1.2 : ℤ) : ℝ) := by
            rw [hwx, hw'x]; ring
          have hpot_diff : combPotential R (coordX w) (coordX w') ≤
              2 * (coordX z.1.1 : ℝ) ^ 2 +
                2 * (coordX z.1.1 : ℝ) *
                  (((coordX w - coordX z.1.1 : ℤ) : ℝ) + ((coordX w' - coordX z.1.2 : ℤ) : ℝ)) +
                14 * (R : ℝ) := by
            dsimp [combPotential]; rw [hsq]; linarith [halg, h2R1, hdx_prod]
          have hcnt_mul : 14 * (R : ℝ) *
              (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) : ℕ) : ℝ) +
                if coordX w = coordX w' then 1 else 0) ≤
              14 * (R : ℝ) * (2 * ((N - z.2 : ℕ) : ℝ) + 1) - 14 * (R : ℝ) := by
            nlinarith [show (0 : ℝ) ≤ 14 * (R : ℝ) by positivity]
          linarith
      have hsum1 := sum_toReal_stepSupp_eq_one hk.stepSupp_mem z.1.1
      have hsum2 := sum_toReal_stepSupp_eq_one hk.stepSupp_mem z.1.2
      have hsum_p : (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
          (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal) = 1 := by
        simp_rw [← Finset.mul_sum, hsum2, mul_one, hsum1]
      let D₁ : ℝ :=
        ∑ w ∈ stepSupp z.1.1, (κ z.1.1 {w}).toReal * ((coordX w - coordX z.1.1 : ℤ) : ℝ)
      let D₂ : ℝ :=
        ∑ w' ∈ stepSupp z.1.2, (κ z.1.2 {w'}).toReal * ((coordX w' - coordX z.1.2 : ℤ) : ℝ)
      have hsum_dx : (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
          (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
            (2 * (coordX z.1.1 : ℝ) * ((coordX w - coordX z.1.1 : ℤ) : ℝ))) =
          2 * (coordX z.1.1 : ℝ) * D₁ := by
        have h1 : ∀ w, (∑ w' ∈ stepSupp z.1.2, (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
            (2 * (coordX z.1.1 : ℝ) * ((coordX w - coordX z.1.1 : ℤ) : ℝ))) =
            2 * (coordX z.1.1 : ℝ) *
              ((κ z.1.1 {w}).toReal * ((coordX w - coordX z.1.1 : ℤ) : ℝ)) := by
          intro w; rw [← Finset.sum_mul, ← Finset.mul_sum, hsum2, mul_one]; ring
        simp_rw [h1, ← Finset.mul_sum]; dsimp only [D₁]
      have hsum_dx' : (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
          (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
            (2 * (coordX z.1.1 : ℝ) * ((coordX w' - coordX z.1.2 : ℤ) : ℝ))) =
          2 * (coordX z.1.1 : ℝ) * D₂ := by
        have h1 : ∀ w, (∑ w' ∈ stepSupp z.1.2, (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
            (2 * (coordX z.1.1 : ℝ) * ((coordX w' - coordX z.1.2 : ℤ) : ℝ))) =
            (κ z.1.1 {w}).toReal * (2 * (coordX z.1.1 : ℝ) * D₂) := by
          intro w
          have h2 : ∀ w', (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
              (2 * (coordX z.1.1 : ℝ) * ((coordX w' - coordX z.1.2 : ℤ) : ℝ)) =
              ((κ z.1.1 {w}).toReal * (2 * (coordX z.1.1 : ℝ))) *
                ((κ z.1.2 {w'}).toReal * ((coordX w' - coordX z.1.2 : ℤ) : ℝ)) := fun w' ↦ by ring
          simp_rw [h2, ← Finset.mul_sum, mul_assoc]; dsimp only [D₂]
        simp_rw [h1, ← Finset.sum_mul, hsum1, one_mul]
      have hdrift : (coordX z.1.1 : ℝ) * (D₁ + D₂) = 0 := by
        dsimp only [D₁, D₂]
        by_cases hx0 : coordX z.1.1 = 0
        · rw [hx0, Int.cast_zero, zero_mul]
        · rw [hk.step_drift_eq_zero z.1.1 hx0, hk.step_drift_eq_zero z.1.2 (heq ▸ hx0),
            add_zero, mul_zero]
      let K₀ : ℝ := combPotential R (coordX z.1.1) (coordX z.1.2) +
        14 * (R : ℝ) * (2 * ((N - z.2 : ℕ) : ℝ) +
          if coordX z.1.1 = coordX z.1.2 then 1 else 0)
      have hsplit2 : (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
          (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
            (K₀ + 2 * (coordX z.1.1 : ℝ) *
              (((coordX w - coordX z.1.1 : ℤ) : ℝ) + ((coordX w' - coordX z.1.2 : ℤ) : ℝ)))) =
          K₀ + 2 * ((coordX z.1.1 : ℝ) * (D₁ + D₂)) := by
        have hterm2 : ∀ w w',
            (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
              (K₀ + 2 * (coordX z.1.1 : ℝ) *
                (((coordX w - coordX z.1.1 : ℤ) : ℝ) + ((coordX w' - coordX z.1.2 : ℤ) : ℝ))) =
            ((κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal) * K₀ +
            ((κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
              (2 * (coordX z.1.1 : ℝ) * ((coordX w - coordX z.1.1 : ℤ) : ℝ)) +
             (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
              (2 * (coordX z.1.1 : ℝ) * ((coordX w' - coordX z.1.2 : ℤ) : ℝ))) := fun w w' ↦ by ring
        simp_rw [hterm2, Finset.sum_add_distrib]
        rw [hsum_dx, hsum_dx']
        simp_rw [← Finset.sum_mul, hsum_p, one_mul]
        ring
      calc (∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
              (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
                (combPotential R (coordX w) (coordX w') + 14 * (R : ℝ) *
                  (2 * ((N - (z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) : ℕ) : ℝ) +
                    if coordX w = coordX w' then 1 else 0)))
          ≤ ∑ w ∈ stepSupp z.1.1, ∑ w' ∈ stepSupp z.1.2,
              (κ z.1.1 {w}).toReal * (κ z.1.2 {w'}).toReal *
                (K₀ + 2 * (coordX z.1.1 : ℝ) *
                  (((coordX w - coordX z.1.1 : ℤ) : ℝ) +
                    ((coordX w' - coordX z.1.2 : ℤ) : ℝ))) :=
            Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun w' hw' ↦
              mul_le_mul_of_nonneg_left (hpoint_eq w hw w' hw')
                (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ = K₀ := by rw [hsplit2, hdrift, mul_zero, add_zero]
  · have hzero : ∀ w ∈ stepSupp z.1.1, ∀ w' ∈ stepSupp z.1.2,
        combLyapunov coordX parity R N
          ((w, w'), z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0) = 0 := by
      intro w hw w' hw'
      have hp' : parity w ≠ parity w' := by
        rw [hk.step_parity z.1.1 w hw, hk.step_parity z.1.2 w' hw']
        intro h; exact hp (add_right_cancel h)
      exact ite_eq_left hp'
    have hterm0 : ∀ w ∈ stepSupp z.1.1, ∀ w' ∈ stepSupp z.1.2,
        κ z.1.1 {w} * κ z.1.2 {w'} *
          ENNReal.ofReal (combLyapunov coordX parity R N
            ((w, w'), z.2 + if HorizMeetStep coordX z.1 (w, w') then 1 else 0)) = 0 :=
      fun w hw w' hw' ↦ by rw [hzero w hw w' hw', ENNReal.ofReal_zero, mul_zero]
    rw [Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun w' hw' ↦ hterm0 w hw w' hw']
    simp

private lemma auxCombKernel_fst_map {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (coordX : S → ℤ) (u u' : S) :
    (markovChainLaw (Measure.dirac ((u, u'), (0 : ℕ))) (auxCombKernel κ coordX)).map
        (fun ω n ↦ (ω n).1) =
      markovChainLaw (Measure.dirac (u, u')) (κ ∥ₖ κ) := by
  have hmeas : Measurable (fun z : (S × S) × ℕ ↦ z.1) := measurable_of_countable _
  have hdirac : Measure.dirac (u, u') =
      (Measure.dirac ((u, u'), (0 : ℕ))).map (fun z : (S × S) × ℕ ↦ z.1) :=
    (Measure.map_dirac' hmeas ((u, u'), (0 : ℕ))).symm
  rw [hdirac]
  refine Measure.markovChainLaw_map_comp (Measure.dirac ((u, u'), (0 : ℕ)))
    (auxCombKernel κ coordX) (κ ∥ₖ κ) hmeas fun z ↦ ?_
  have h1 : (auxCombKernel κ coordX z).map (fun z : (S × S) × ℕ ↦ z.1) =
      (((κ ∥ₖ κ) z.1).map fun q ↦
        (q, z.2 + if HorizMeetStep coordX z.1 q then 1 else 0)).map
        (fun z : (S × S) × ℕ ↦ z.1) := rfl
  rw [h1, Measure.map_map hmeas (measurable_of_countable _)]
  exact Measure.map_id

private lemma parallelComp_stepSupp_eq_one {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {stepSupp : S → Finset S} (hsupp : ∀ u w, w ∉ stepSupp u → κ u {w} = 0) (u u' : S) :
    ((κ ∥ₖ κ) (u, u')) ((stepSupp u : Set S) ×ˢ (stepSupp u' : Set S)) = 1 := by
  have h1 : ∀ x : S, κ x (stepSupp x : Set S) = 1 := fun x ↦ by
    have hset : (stepSupp x : Set S) = ⋃ w ∈ stepSupp x, ({w} : Set S) := by
      ext y; simp
    rw [hset, measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a)]
    simpa [lintegral_one] using (lintegral_kernel_eq_sum κ hsupp x (fun _ ↦ 1)).symm
  rw [Kernel.parallelComp_apply, Measure.prod_prod, h1 u, h1 u', mul_one]

private lemma ae_pair_step_of_auxCombKernel {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (coordX : S → ℤ) (z₀ : (S × S) × ℕ) (A : Set (((S × S) × ℕ) × ((S × S) × ℕ)))
    (hstep : ∀ z : (S × S) × ℕ, ((κ ∥ₖ κ) z.1) {q : S × S |
      (z, (q, z.2 + if HorizMeetStep coordX z.1 q then 1 else 0)) ∈ A} = 1) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac z₀) (auxCombKernel κ coordX),
      ∀ n : ℕ, (ω n, ω (n + 1)) ∈ A := by
  have hA : MeasurableSet A := countable_measurableSet A
  rw [ae_all_iff]
  intro n
  have hpre : (fun ω : ℕ → (S × S) × ℕ ↦ (ω n, ω (n + 1))) ⁻¹' A =
      (shift ((S × S) × ℕ))^[n] ⁻¹' {ω | (ω 0, ω 1) ∈ A} := by
    ext ω; simp [Set.mem_ofPred_eq, shift_iterate_apply, Nat.add_comm]
  have hm01 : MeasurableSet {ω : ℕ → (S × S) × ℕ | (ω 0, ω 1) ∈ A} :=
    hA.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hprob : markovChainLaw (Measure.dirac z₀) (auxCombKernel κ coordX)
      ((fun ω ↦ (ω n, ω (n + 1))) ⁻¹' A) = 1 := by
    rw [hpre, ← Measure.map_apply (measurable_shift_iterate n) hm01,
      Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hm01 (Kernel.aemeasurable _)]
    have h1 : ∀ z, (auxCombKernel κ coordX).markovChainKernel z {ω | (ω 0, ω 1) ∈ A} = 1 := by
      intro z
      rw [Kernel.markovChainKernel_apply]
      have hpre1 : {ω : ℕ → (S × S) × ℕ | (ω 0, ω 1) ∈ A} =
          ({ω | ω 0 = z} ∩ {ω | (z, ω 1) ∈ A}) ∪
            ({ω | ω 0 ≠ z} ∩ {ω | (ω 0, ω 1) ∈ A}) := by
        ext ω; by_cases h0 : ω 0 = z <;> simp [h0]
      have hnull : markovChainLaw (Measure.dirac z) (auxCombKernel κ coordX)
          ({ω | ω 0 ≠ z} ∩ {ω | (ω 0, ω 1) ∈ A}) = 0 :=
        measure_mono_null Set.inter_subset_left
          (ae_iff.mp ((auxCombKernel κ coordX).ae_eval_zero_eq_self z))
      have hB : MeasurableSet[Filtration.piLE 0] {ω : ℕ → (S × S) × ℕ | ω 0 = z} := by
        rw [Filtration.piLE_eq_comap_prefix]
        exact ⟨{w : Fin 1 → (S × S) × ℕ | w 0 = z}, countable_measurableSet _, by ext ω; simp⟩
      have hC : MeasurableSet {y : (S × S) × ℕ | (z, y) ∈ A} := countable_measurableSet _
      have hinter : ({ω : ℕ → (S × S) × ℕ | ω 0 = z} ∩ {ω | (z, ω 1) ∈ A}) =
          {ω | ω 0 = z} ∩ (fun ω ↦ ω 1) ⁻¹' {y | (z, y) ∈ A} := rfl
      have hdisj : Disjoint ({ω : ℕ → (S × S) × ℕ | ω 0 = z} ∩ {ω | (z, ω 1) ∈ A})
          ({ω | ω 0 ≠ z} ∩ {ω | (ω 0, ω 1) ∈ A}) :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ h2.1 h1.1
      have hm_right : MeasurableSet ({ω : ℕ → (S × S) × ℕ | ω 0 ≠ z} ∩ {ω | (ω 0, ω 1) ∈ A}) :=
        ((measurableSet_singleton z).compl.preimage (measurable_pi_apply 0)).inter
          (hA.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))
      rw [hpre1, measure_union hdisj hm_right,
        hnull, add_zero, hinter,
        Measure.markovChainLaw_inter_preimage_eval_succ _ _ 0 hB hC]
      have hm0 : MeasurableSet {ω : ℕ → (S × S) × ℕ | ω 0 = z} :=
        (measurableSet_singleton z).preimage (measurable_pi_apply 0)
      have heqOn : Set.EqOn
          (fun ω : ℕ → (S × S) × ℕ ↦ (auxCombKernel κ coordX) (ω 0) {y | (z, y) ∈ A})
          (fun _ ↦ (1 : ℝ≥0∞)) {ω | ω 0 = z} := fun ω (hω : ω 0 = z) ↦ by
        dsimp only; rw [hω]
        have h2 : (auxCombKernel κ coordX z) {y | (z, y) ∈ A} =
            (((κ ∥ₖ κ) z.1).map fun q ↦
              (q, z.2 + if HorizMeetStep coordX z.1 q then 1 else 0)) {y | (z, y) ∈ A} := rfl
        rw [h2, Measure.map_apply (measurable_of_countable _) hC]
        exact hstep z
      rw [setLIntegral_congr_fun hm0 heqOn, MeasureTheory.setLIntegral_const, one_mul,
        (ae_iff_measure_eq_one _ hm0).mp ((auxCombKernel κ coordX).ae_eval_zero_eq_self z)]
    simp_rw [h1]; simp
  exact (ae_iff_measure_eq_one _
    (hA.preimage ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))))).mpr hprob

private lemma auxCombKernel_snd_ae_eq {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (coordX : S → ℤ) (u u' : S) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac ((u, u'), (0 : ℕ))) (auxCombKernel κ coordX),
      ∀ n : ℕ, (ω n).2 = horizMeetCount coordX (fun k ↦ (ω k).1.1) (fun k ↦ (ω k).1.2) n := by
  let A : Set (((S × S) × ℕ) × ((S × S) × ℕ)) :=
    {ab | ab.2.2 = ab.1.2 + if HorizMeetStep coordX ab.1.1 ab.2.1 then 1 else 0}
  have hstep : ∀ z : (S × S) × ℕ, ((κ ∥ₖ κ) z.1) {q : S × S |
      (z, (q, z.2 + if HorizMeetStep coordX z.1 q then 1 else 0)) ∈ A} = 1 := fun z ↦ by
    have huniv : {q : S × S |
        (z, (q, z.2 + if HorizMeetStep coordX z.1 q then 1 else 0)) ∈ A} = Set.univ := by
      ext q; simp [A]
    rw [huniv, measure_univ]
  filter_upwards [(auxCombKernel κ coordX).ae_eval_zero_eq_self ((u, u'), (0 : ℕ)),
    ae_pair_step_of_auxCombKernel κ coordX ((u, u'), (0 : ℕ)) A hstep] with ω h0 hst n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn := hst n
    simp only [A, Set.mem_ofPred_eq] at hn
    rw [hn, ih, horizMeetCount_succ]

private lemma measurable_horizMeetCount_pair {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (coordX : S → ℤ) (m : ℕ) :
    Measurable (fun p : (ℕ → S) × (ℕ → S) ↦ horizMeetCount coordX p.1 p.2 m) := by
  induction m with
  | zero => simp only [horizMeetCount_zero]; exact measurable_const
  | succ m ih =>
    simp only [horizMeetCount_succ]
    refine ih.add ?_
    have hm : Measurable (fun ab : (S × S) × (S × S) ↦
        if HorizMeetStep coordX ab.1 ab.2 then (1 : ℕ) else 0) := measurable_of_countable _
    let π : (ℕ → S) × (ℕ → S) → (S × S) × (S × S) :=
      fun p ↦ ((p.1 m, p.2 m), (p.1 (m + 1), p.2 (m + 1)))
    have hπ : Measurable π := by fun_prop
    exact hm.comp hπ

private lemma auxCombKernel_pair_prob {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (coordX : S → ℤ)
    (u u' : S) {E : Set ((ℕ → S) × (ℕ → S))} (hE : MeasurableSet E) :
    ((markovChainLaw (Measure.dirac u) κ).prod (markovChainLaw (Measure.dirac u') κ)) E =
      markovChainLaw (Measure.dirac ((u, u'), (0 : ℕ))) (auxCombKernel κ coordX)
        {ω | (fun k ↦ (ω k).1.1, fun k ↦ (ω k).1.2) ∈ E} := by
  let E_prod : Set (ℕ → S × S) := {q | (fun k ↦ (q k).1, fun k ↦ (q k).2) ∈ E}
  have hE_prod : MeasurableSet E_prod := hE.preimage (by fun_prop)
  have hzip : Measurable (fun p : (ℕ → S) × (ℕ → S) ↦ fun n ↦ (p.1 n, p.2 n)) := by fun_prop
  have h1 : ((markovChainLaw (Measure.dirac u) κ).prod
      (markovChainLaw (Measure.dirac u') κ)) E =
      markovChainLaw (Measure.dirac (u, u')) (κ ∥ₖ κ) E_prod := by
    rw [show E = (fun p : (ℕ → S) × (ℕ → S) ↦ fun n ↦ (p.1 n, p.2 n)) ⁻¹' E_prod from rfl,
      ← Measure.map_apply hzip hE_prod,
      ← Measure.markovChainLaw_parallelComp (Measure.dirac u) (Measure.dirac u') κ κ,
      Measure.dirac_prod_dirac]
  have h2 : markovChainLaw (Measure.dirac ((u, u'), (0 : ℕ))) (auxCombKernel κ coordX)
      {ω | (fun k ↦ (ω k).1.1, fun k ↦ (ω k).1.2) ∈ E} =
      markovChainLaw (Measure.dirac (u, u')) (κ ∥ₖ κ) E_prod := by
    rw [show {ω : ℕ → (S × S) × ℕ | (fun k ↦ (ω k).1.1, fun k ↦ (ω k).1.2) ∈ E} =
      (fun (ω : ℕ → (S × S) × ℕ) n ↦ (ω n).1) ⁻¹' E_prod from rfl,
      ← Measure.map_apply (by fun_prop) hE_prod, auxCombKernel_fst_map]
  exact h1.trans h2.symm

private lemma combWalkKernel_horizMeetTime_ge_exitTime_lt {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    {stepSupp : S → Finset S} {coordX : S → ℤ} {parity : S → ZMod 2}
    (hk : CombWalkKernel κ stepSupp coordX parity) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ N : ℕ, 1 ≤ N → ∀ u u' : S,
      parity u = parity u' → (coordX u).natAbs ≤ N → (coordX u').natAbs ≤ N →
      ((markovChainLaw (Measure.dirac u) κ).prod (markovChainLaw (Measure.dirac u') κ)).real
        {p : (ℕ → S) × (ℕ → S) |
          horizMeetTime coordX N p.1 p.2 ≥
            min (exitTime coordX (d * N) p.1) (exitTime coordX (d * N) p.2)} < ε := by
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (56 / ε)
  refine ⟨max d₀ 2, le_max_right d₀ 2, fun N hN u u' hp hu hu' ↦ ?_⟩
  set d := max d₀ 2
  have hd2 : 2 ≤ d := le_max_right d₀ 2
  have hd_gt : 56 / ε < (d : ℝ) := lt_of_lt_of_le hd₀ (Nat.cast_le.mpr (le_max_left d₀ 2))
  set R := d * N
  have hR : 1 ≤ R := Nat.mul_pos (by omega) hN
  have hRN : N ≤ R := Nat.le_mul_of_pos_left N (by omega)
  let B : Set ((S × S) × ℕ) := {q | R ≤ (coordX q.1.1).natAbs ∨ R ≤ (coordX q.1.2).natAbs}
  let C₀ : Set ((S × S) × ℕ) :=
    {q | N ≤ q.2 ∧ (coordX q.1.1).natAbs < R ∧ (coordX q.1.2).natAbs < R}
  let C : Set ((S × S) × ℕ) := C₀ ∪ {q | parity q.1.1 ≠ parity q.1.2}
  have hB : MeasurableSet B := countable_measurableSet B
  have hC : MeasurableSet C := countable_measurableSet C
  have hsuper := (auxCombKernel κ coordX).ennrealHitBeforeProb_le_of_superharmonic
    (g := fun q ↦ ENNReal.ofReal (combLyapunov coordX parity R N q)) hB hC
    (measurable_of_countable _)
    (fun q ⟨hqB, hqC⟩ ↦ by
      have hpq : parity q.1.1 = parity q.1.2 := by_contra fun hne ↦ hqC (Or.inr hne)
      have hqB' : R ≤ (coordX q.1.1).natAbs ∨ R ≤ (coordX q.1.2).natAbs := hqB
      dsimp [combLyapunov]
      rw [ite_eq_right (not_not.mpr hpq), ite_eq_left hqB', ENNReal.ofReal_one])
    (fun q hqBC ↦ combLyapunov_superharmonic hk hR q
      (fun h ↦ hqBC (h.elim Or.inl (fun h' ↦ Or.inr (Or.inl h')))))
    ((u, u'), (0 : ℕ))
  let P_aux := markovChainLaw (Measure.dirac ((u, u'), (0 : ℕ))) (auxCombKernel κ coordX)
  let P_pair := (markovChainLaw (Measure.dirac u) κ).prod (markovChainLaw (Measure.dirac u') κ)
  have hparity_ae : ∀ᵐ ω ∂P_aux, ∀ n : ℕ, parity (ω n).1.1 = parity (ω n).1.2 := by
    let A : Set (((S × S) × ℕ) × ((S × S) × ℕ)) :=
      {ab | parity ab.2.1.1 = parity ab.1.1.1 + 1 ∧ parity ab.2.1.2 = parity ab.1.1.2 + 1}
    have hstep : ∀ z : (S × S) × ℕ, ((κ ∥ₖ κ) z.1) {q : S × S |
        (z, (q, z.2 + if HorizMeetStep coordX z.1 q then 1 else 0)) ∈ A} = 1 := fun z ↦ by
      have hsub : ((stepSupp z.1.1 : Set S) ×ˢ (stepSupp z.1.2 : Set S)) ⊆ {q : S × S |
          (z, (q, z.2 + if HorizMeetStep coordX z.1 q then 1 else 0)) ∈ A} := by
        rintro ⟨w, w'⟩ ⟨hw, hw'⟩
        exact ⟨hk.step_parity z.1.1 w hw, hk.step_parity z.1.2 w' hw'⟩
      exact le_antisymm prob_le_one
        ((parallelComp_stepSupp_eq_one κ hk.stepSupp_mem z.1.1 z.1.2).symm.trans_le
          (measure_mono hsub))
    filter_upwards [(auxCombKernel κ coordX).ae_eval_zero_eq_self ((u, u'), (0 : ℕ)),
      ae_pair_step_of_auxCombKernel κ coordX ((u, u'), (0 : ℕ)) A hstep] with ω h0 hst n
    induction n with
    | zero => simp [h0, hp]
    | succ n ih =>
      have hn := hst n
      simp only [A, Set.mem_ofPred_eq] at hn
      rw [hn.1, hn.2, ih]
  have hexit1 : ∀ᵐ ω₁ ∂markovChainLaw (Measure.dirac u) κ, exitTime coordX R ω₁ ≠ ⊤ := by
    filter_upwards [hk.ae_exit_ball R hR u] with ω₁ ⟨n, hn⟩
    exact ne_top_of_le_ne_top (WithTop.natCast_ne_top n)
      ((exitTime_le_iff coordX hR ω₁ n).mpr ⟨n, le_rfl, hn⟩)
  let E_pair : Set ((ℕ → S) × (ℕ → S)) :=
    {p | horizMeetTime coordX N p.1 p.2 ≥ min (exitTime coordX R p.1) (exitTime coordX R p.2)}
  have hE_pair_meas : MeasurableSet E_pair := by
    have hset : E_pair = ⋂ m : ℕ,
        ({p : (ℕ → S) × (ℕ → S) | N ≤ horizMeetCount coordX p.1 p.2 m}ᶜ ∪
         {p : (ℕ → S) × (ℕ → S) |
           (∃ j ≤ m, R ≤ (coordX (p.1 j)).natAbs) ∨
           (∃ j ≤ m, R ≤ (coordX (p.2 j)).natAbs)}) := by
      ext p
      simp only [E_pair, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
      · by_cases hm : N ≤ horizMeetCount coordX p.1 p.2 m
        · have h2 := h.trans ((horizMeetTime_le_iff_le_horizMeetCount coordX p.1 p.2 N m).mpr hm)
          rcases min_le_iff.mp h2 with h21 | h22
          · exact Or.inr (Or.inl ((exitTime_le_iff coordX hR p.1 m).mp h21))
          · exact Or.inr (Or.inr ((exitTime_le_iff coordX hR p.2 m).mp h22))
        · exact Or.inl hm
      · change min (exitTime coordX R p.1) (exitTime coordX R p.2) ≤ horizMeetTime coordX N p.1 p.2
        cases hτ : horizMeetTime coordX N p.1 p.2 with
        | top => exact le_top
        | coe m =>
          have hm := (horizMeetTime_le_iff_le_horizMeetCount coordX p.1 p.2 N m).mp hτ.le
          rcases h m with hnot | hle1 | hle2
          · exact absurd hm hnot
          · exact min_le_of_left_le ((exitTime_le_iff coordX hR p.1 m).mpr hle1)
          · exact min_le_of_right_le ((exitTime_le_iff coordX hR p.2 m).mpr hle2)
    rw [hset]
    refine MeasurableSet.iInter fun m ↦ (MeasurableSet.compl ?_).union ?_
    · exact (measurableSet_Ici : MeasurableSet (Set.Ici N)).preimage
        (measurable_horizMeetCount_pair coordX m)
    · have hu1 : {p : (ℕ → S) × (ℕ → S) | ∃ j ≤ m, R ≤ (coordX (p.1 j)).natAbs} =
          ⋃ j ∈ Finset.range (m + 1),
            ((fun p : (ℕ → S) × (ℕ → S) ↦ p.1 j) ⁻¹' {s : S | R ≤ (coordX s).natAbs}) := by
        ext p; simp
      have hu2 : {p : (ℕ → S) × (ℕ → S) | ∃ j ≤ m, R ≤ (coordX (p.2 j)).natAbs} =
          ⋃ j ∈ Finset.range (m + 1),
            ((fun p : (ℕ → S) × (ℕ → S) ↦ p.2 j) ⁻¹' {s : S | R ≤ (coordX s).natAbs}) := by
        ext p; simp
      rw [show {p : (ℕ → S) × (ℕ → S) | (∃ j ≤ m, R ≤ (coordX (p.1 j)).natAbs) ∨
          (∃ j ≤ m, R ≤ (coordX (p.2 j)).natAbs)} = _ from congrArg₂ (· ∪ ·) hu1 hu2]
      refine (Finset.measurableSet_biUnion _ fun j _ ↦ ?_).union
        (Finset.measurableSet_biUnion _ fun j _ ↦ ?_)
      · exact (countable_measurableSet _).preimage ((measurable_pi_apply j).comp measurable_fst)
      · exact (countable_measurableSet _).preimage ((measurable_pi_apply j).comp measurable_snd)
  let E_aux : Set (ℕ → (S × S) × ℕ) := {ω | (fun k ↦ (ω k).1.1, fun k ↦ (ω k).1.2) ∈ E_pair}
  have hP_eq : P_pair E_pair = P_aux E_aux :=
    auxCombKernel_pair_prob κ coordX u u' hE_pair_meas
  have hexit_aux : ∀ᵐ ω ∂P_aux, exitTime coordX R (fun k ↦ (ω k).1.1) ≠ ⊤ := by
    have hm1 : Measurable (exitTime coordX R) := by
      have hex : exitTime coordX R =
          hittingAfter (fun m w ↦ w m) {u | R ≤ (coordX u).natAbs} 0 := by
        funext ω; exact (exitTime_def coordX R ω).trans (ite_eq_right (by omega))
      rw [hex]
      exact (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (countable_measurableSet {u : S | R ≤ (coordX u).natAbs})).measurable'
    let F_pair : Set ((ℕ → S) × (ℕ → S)) := {p | exitTime coordX R p.1 ≠ ⊤}
    have hF_pair_meas : MeasurableSet F_pair :=
      ((measurableSet_singleton (⊤ : WithTop ℕ)).preimage (hm1.comp measurable_fst)).compl
    have hm_exit : MeasurableSet {ω₁ : ℕ → S | exitTime coordX R ω₁ ≠ ⊤} :=
      ((measurableSet_singleton (⊤ : WithTop ℕ)).preimage hm1).compl
    have hF_prob : P_aux {ω | (fun k ↦ (ω k).1.1, fun k ↦ (ω k).1.2) ∈ F_pair} = 1 := by
      rw [← auxCombKernel_pair_prob κ coordX u u' hF_pair_meas]
      have hset : F_pair = {ω₁ | exitTime coordX R ω₁ ≠ ⊤} ×ˢ (Set.univ : Set (ℕ → S)) := by
        ext p; simp [F_pair]
      rw [hset, Measure.prod_prod, (ae_iff_measure_eq_one _ hm_exit).mp hexit1,
        measure_univ, mul_one]
    exact (ae_iff_measure_eq_one P_aux (hF_pair_meas.preimage (by fun_prop))).mpr hF_prob
  let G : Set (ℕ → (S × S) × ℕ) :=
    {ω | ∀ n, parity (ω n).1.1 = parity (ω n).1.2} ∩
    {ω | ∀ n, (ω n).2 = horizMeetCount coordX (fun k ↦ (ω k).1.1) (fun k ↦ (ω k).1.2) n} ∩
    {ω | exitTime coordX R (fun k ↦ (ω k).1.1) ≠ ⊤}
  have hG_null : P_aux Gᶜ = 0 := by
    have h1 : P_aux {ω | ∀ n, parity (ω n).1.1 = parity (ω n).1.2}ᶜ = 0 := ae_iff.mp hparity_ae
    have h2 : P_aux {ω | ∀ n, (ω n).2 =
        horizMeetCount coordX (fun k ↦ (ω k).1.1) (fun k ↦ (ω k).1.2) n}ᶜ = 0 :=
      ae_iff.mp (auxCombKernel_snd_ae_eq κ coordX u u')
    have h3 : P_aux {ω | exitTime coordX R (fun k ↦ (ω k).1.1) ≠ ⊤}ᶜ = 0 :=
      ae_iff.mp hexit_aux
    have hcompl : Gᶜ = ({ω | ∀ n, parity (ω n).1.1 = parity (ω n).1.2}ᶜ ∪
        {ω | ∀ n, (ω n).2 = horizMeetCount coordX (fun k ↦ (ω k).1.1) (fun k ↦ (ω k).1.2) n}ᶜ) ∪
        {ω | exitTime coordX R (fun k ↦ (ω k).1.1) ≠ ⊤}ᶜ := by
      ext ω; simp [G, or_assoc]
    rw [hcompl]
    exact measure_union_null (measure_union_null h1 h2) h3
  have h_imp : ∀ ω, ω ∈ E_aux → ω ∈ G → ω ∈ hitBeforeEvent B C := by
    intro ω hE ⟨⟨hp_all, hcnt_all⟩, hex1⟩
    set p₁ : ℕ → S := fun k ↦ (ω k).1.1
    set p₂ : ℕ → S := fun k ↦ (ω k).1.2
    have hle_meet : min (exitTime coordX R p₁) (exitTime coordX R p₂) ≤
        horizMeetTime coordX N p₁ p₂ := hE
    have hθ_ne_top : min (exitTime coordX R p₁) (exitTime coordX R p₂) ≠ ⊤ :=
      ne_top_of_le_ne_top hex1 (min_le_left _ _)
    cases hθ : min (exitTime coordX R p₁) (exitTime coordX R p₂) with
    | top => exact absurd hθ hθ_ne_top
    | coe m =>
      have hm_cases : (R ≤ (coordX (p₁ m)).natAbs ∨ R ≤ (coordX (p₂ m)).natAbs) ∧
          (∀ j < m, (coordX (p₁ j)).natAbs < R ∧ (coordX (p₂ j)).natAbs < R) := by
        rcases min_eq_iff.mp hθ with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · obtain ⟨hm1, hj1⟩ := (exitTime_eq_iff coordX hR p₁ m).mp h1
          refine ⟨Or.inl hm1, fun j hj ↦ ⟨hj1 j hj, ?_⟩⟩
          by_contra! hj2
          have hle2 := (exitTime_le_iff coordX hR p₂ j).mpr ⟨j, le_rfl, hj2⟩
          have hmj_nat : m ≤ j := WithTop.coe_le_coe.mp (by rw [← h1]; exact h2.trans hle2)
          omega
        · obtain ⟨hm2, hj2⟩ := (exitTime_eq_iff coordX hR p₂ m).mp h2
          refine ⟨Or.inr hm2, fun j hj ↦ ⟨?_, hj2 j hj⟩⟩
          by_contra! hj1
          have hle1 := (exitTime_le_iff coordX hR p₁ j).mpr ⟨j, le_rfl, hj1⟩
          have hmj_nat : m ≤ j := WithTop.coe_le_coe.mp (by rw [← h2]; exact h1.trans hle1)
          omega
      have hmB : ω m ∈ B := hm_cases.1
      have hhitB : hittingAfter (fun k w ↦ w k) B 0 ω ≤ (m : WithTop ℕ) :=
        hittingAfter_le_of_mem (Nat.zero_le m) hmB
      have hnotC : ∀ j ≤ m, ω j ∉ C := by
        intro j hjm hjC
        rcases hjC with ⟨hjN, hjR1, hjR2⟩ | hjp
        · rcases eq_or_lt_of_le hjm with rfl | hlt
          · exact hm_cases.1.elim (fun h ↦ absurd h (not_le.mpr hjR1))
              (fun h ↦ absurd h (not_le.mpr hjR2))
          · have hjm_wt : (j : WithTop ℕ) < (m : WithTop ℕ) := WithTop.coe_lt_coe.mpr hlt
            have hlt_meet : (j : WithTop ℕ) < horizMeetTime coordX N p₁ p₂ := by
              rw [hθ] at hle_meet
              exact lt_of_lt_of_le hjm_wt hle_meet
            have hnot_le : ¬ (horizMeetTime coordX N p₁ p₂ ≤ (j : WithTop ℕ)) :=
              not_le.mpr hlt_meet
            rw [horizMeetTime_le_iff_le_horizMeetCount, ← hcnt_all j] at hnot_le
            exact hnot_le hjN
        · exact hjp (hp_all j)
      have hhitC : (m : WithTop ℕ) < hittingAfter (fun k w ↦ w k) C 0 ω := by
        by_contra! hleC
        obtain ⟨j, ⟨_, hjm⟩, hjC⟩ := (hittingAfter_le_iff (i := m)).mp hleC
        exact hnotC j hjm hjC
      exact mem_hitBeforeEvent_iff.mpr (lt_of_le_of_lt hhitB hhitC)
  have hP_le : P_pair E_pair ≤ P_aux (hitBeforeEvent B C) := by
    rw [hP_eq]
    calc P_aux E_aux
        ≤ P_aux (hitBeforeEvent B C ∪ Gᶜ) :=
          measure_mono fun ω hω ↦ by
            by_cases hG : ω ∈ G
            · exact Or.inl (h_imp ω hω hG)
            · exact Or.inr hG
      _ ≤ P_aux (hitBeforeEvent B C) + P_aux Gᶜ := measure_union_le _ _
      _ = P_aux (hitBeforeEvent B C) := by rw [hG_null, add_zero]
  have hL_lt : combLyapunov coordX parity R N ((u, u'), 0) < ε := by
    have hN_pos : 0 < N := by omega
    have huR : (coordX u).natAbs < R :=
      lt_of_le_of_lt hu (lt_mul_of_one_lt_left hN_pos (by omega : 1 < d))
    have hu'R : (coordX u').natAbs < R :=
      lt_of_le_of_lt hu' (lt_mul_of_one_lt_left hN_pos (by omega : 1 < d))
    have hN0 : ¬ (N ≤ 0) := by omega
    dsimp [combLyapunov]
    rw [ite_eq_right (not_not.mpr hp), ite_eq_right (by omega), ite_eq_right hN0]
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hR2_pos : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
    rw [div_lt_iff₀ hR2_pos]
    have hNR_le : (N : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRN
    have hx_le : ∀ w : S, (coordX w).natAbs ≤ N → (coordX w : ℝ) ^ 2 ≤ (N : ℝ) * (R : ℝ) :=
      fun w hw ↦ by
        have h1 : (coordX w : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
          rw [← int_natAbs_sq_real]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hw) 2
        exact h1.trans (by nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity])
    have hx2 := hx_le u hu
    have hx'2 := hx_le u' hu'
    have hdiff_le : ((coordX u' - coordX u).natAbs : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (by omega : (coordX u' - coordX u).natAbs ≤ 2 * N)
    have h2R1_le : ((2 * R + 1 : ℕ) : ℝ) ≤ 3 * (R : ℝ) := by
      exact_mod_cast (by omega : 2 * R + 1 ≤ 3 * R)
    have hpot_le : combPotential R (coordX u) (coordX u') ≤ 14 * (N : ℝ) * (R : ℝ) := by
      dsimp [combPotential]
      have hmul : 2 * ((2 * R + 1 : ℕ) : ℝ) * ((coordX u' - coordX u).natAbs : ℝ) ≤
          2 * (3 * (R : ℝ)) * (2 * (N : ℝ)) := by gcongr
      linarith [sq_nonneg ((coordX u' - coordX u).natAbs : ℝ)]
    have hind_le : (if coordX u = coordX u' then (1 : ℝ) else 0) ≤ (N : ℝ) := by
      have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      split_ifs <;> linarith
    have h56 : 56 * (N : ℝ) < ε * ((d : ℝ) * (N : ℝ)) := by
      have h1 : 56 < ε * (d : ℝ) := ((div_lt_iff₀ hε).mp hd_gt).trans_eq (mul_comm _ _)
      nlinarith [show (0 : ℝ) < (N : ℝ) by exact_mod_cast hN]
    have hR_eq : (R : ℝ) = (d : ℝ) * (N : ℝ) := by exact_mod_cast (rfl : R = d * N)
    rw [hR_eq]; nlinarith
  have hreal_le : P_pair.real E_pair ≤ combLyapunov coordX parity R N ((u, u'), 0) := by
    rw [measureReal_def]
    have h_enn : P_pair E_pair ≤ ENNReal.ofReal (combLyapunov coordX parity R N ((u, u'), 0)) :=
      hP_le.trans ((auxCombKernel κ coordX).ennrealHitBeforeProb_def B C ((u, u'), 0) ▸ hsuper)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn).trans_eq
      (ENNReal.toReal_ofReal (combLyapunov_nonneg _ _ _ _ _))
  exact hreal_le.trans_lt hL_lt

end CombWalkBound

/-! ### 2. Instantiation on `combGraph` and `halfCombGraph` -/

section Instantiations

private lemma toReal_transitionKernelOfMatrix_srwMatrix {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (u w : V) :
    (transitionKernelOfMatrix G.srwMatrix u {w}).toReal = G.srwMatrix u w := by
  rw [transitionKernelOfMatrix_apply_singleton, ENNReal.toReal_ofReal (G.srwMatrix_nonneg u w)]

private lemma lintegral_transitionKernelOfMatrix_srwMatrix {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v : V, 0 < G.degree v) (φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) (u : V) :
    ∫⁻ v, ENNReal.ofReal (φ v) ∂(transitionKernelOfMatrix G.srwMatrix u) =
      ENNReal.ofReal (∑ v ∈ G.neighborFinset u, G.srwMatrix u v * φ v) := by
  let _ := isMarkovKernel_transitionKernelOfMatrix (G.isStochasticMatrix_srwMatrix hdeg)
  rw [lintegral_countable']
  have hterm : ∀ v : V,
      ENNReal.ofReal (φ v) * transitionKernelOfMatrix G.srwMatrix u {v} =
        ENNReal.ofReal (G.srwMatrix u v * φ v) := fun v ↦ by
    rw [transitionKernelOfMatrix_apply_singleton, ← ENNReal.ofReal_mul (hφ v), mul_comm]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := G.neighborFinset u) (fun v hv ↦ by
    rw [G.srwMatrix_of_not_adj (by rwa [← G.mem_neighborFinset]), zero_mul, ENNReal.ofReal_zero])]
  exact (ENNReal.ofReal_sum_of_nonneg fun v _ ↦
    mul_nonneg (G.srwMatrix_nonneg u v) (hφ v)).symm

private lemma ae_exit_ball_of_lyapunov {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v : V, 0 < G.degree v) (coordX : V → ℤ) (R : ℕ) (Φ : V → ℝ)
    (hΦ_nn : ∀ v, (coordX v).natAbs < R → 0 ≤ Φ v)
    (hΦ_zero : ∀ u v, (coordX u).natAbs < R → G.Adj u v → R ≤ (coordX v).natAbs → Φ v = 0)
    (hΦ_drift : ∀ v, (coordX v).natAbs < R →
      1 + ∑ w ∈ G.neighborFinset v, G.srwMatrix v w * Φ w ≤ Φ v)
    (u : V) :
    ∀ᵐ ω ∂pathLaw G.srwMatrix u, ∃ n : ℕ, R ≤ (coordX (ω n)).natAbs := by
  have hst := G.isStochasticMatrix_srwMatrix hdeg
  let κ := transitionKernelOfMatrix G.srwMatrix
  let _ := isMarkovKernel_transitionKernelOfMatrix hst
  rw [pathLaw_eq_markovChainLaw hst u]
  let A : Set V := {v | R ≤ (coordX v).natAbs}
  let W : V → ℝ := fun v ↦ if R ≤ (coordX v).natAbs then 0 else Φ v
  have hW_nn : ∀ v, 0 ≤ W v := fun v ↦ by
    dsimp [W]; split_ifs with hv
    · exact le_rfl
    · exact hΦ_nn v (not_le.mp hv)
  have hmean : κ.meanSetHittingTime A u ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (κ.meanSetHittingTime_le_of_superharmonic (countable_measurableSet A)
        (measurable_of_countable _) (fun v hvA ↦ by
          have hvR : (coordX v).natAbs < R := not_le.mp hvA
          rw [lintegral_transitionKernelOfMatrix_srwMatrix G hdeg W hW_nn v, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun w _ ↦
              mul_nonneg (G.srwMatrix_nonneg v w) (hW_nn w)),
            show W v = Φ v from ite_eq_right hvA]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum_eq : ∑ w ∈ G.neighborFinset v, G.srwMatrix v w * W w =
              ∑ w ∈ G.neighborFinset v, G.srwMatrix v w * Φ w := by
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            dsimp [W]
            split_ifs with hwR
            · rw [hΦ_zero v w hvR ((mem_neighborFinset G v w).mp hw) hwR]
            · rfl
          exact hsum_eq ▸ hΦ_drift v hvR) u)
  have hprob := κ.hittingAfter_ne_top_of_meanSetHittingTime_ne_top (countable_measurableSet A) hmean
  have hm : MeasurableSet {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) A 0 ω ≠ ⊤} :=
    ((measurableSet_singleton (⊤ : WithTop ℕ)).preimage
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (countable_measurableSet A)).measurable').compl
  filter_upwards [(ae_iff_measure_eq_one _ hm).mpr hprob] with ω hω
  cases hhit : hittingAfter (fun k w ↦ w k) A 0 ω with
  | top => exact absurd hhit hω
  | coe n =>
    obtain ⟨j, _, hjA⟩ := (hittingAfter_le_iff (i := n)).mp hhit.le
    exact ⟨j, hjA⟩

/-- A simple random walk on `combGraph f` exits every finite horizontal box `combBall f (R - 1)`
in finite time almost surely (`R ≥ 1`). -/
theorem combGraph_ae_exit_ball (f : ℤ → ℕ) {R : ℕ} (hR : 1 ≤ R) (u : CombVertex f) :
    ∀ᵐ ω ∂pathLaw (combGraph f).srwMatrix u, ∃ n : ℕ, R ≤ (ω n).1.1.natAbs := by
  set H : ℕ := combRunningMax f R
  have hH : 1 ≤ H := one_le_combRunningMax f R
  let Φ : CombVertex f → ℝ := fun v ↦
    4 * (H : ℝ) * ((R : ℝ) ^ 2 - (v.1.1 : ℝ) ^ 2) +
      (2 * (H : ℝ) * (v.1.2.natAbs : ℝ) - (v.1.2 : ℝ) ^ 2)
  refine ae_exit_ball_of_lyapunov (combGraph f) (combGraph_degree_pos f)
    (fun v ↦ v.1.1) R Φ ?_ ?_ ?_ u
  · intro v hvR
    have h1 : (v.1.1 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
      rw [← int_natAbs_sq_real]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hvR.le) 2
    have hyH : v.1.2.natAbs ≤ H := by
      have hf : f v.1.1 ≤ H := le_combRunningMax f (by omega) (by omega)
      have h1' := v.2.1; have h2' := v.2.2; omega
    have h2 : (v.1.2 : ℝ) ^ 2 ≤ 2 * (H : ℝ) * (v.1.2.natAbs : ℝ) := by
      have hle : (v.1.2.natAbs : ℝ) ≤ 2 * (H : ℝ) := by
        exact_mod_cast (by omega : v.1.2.natAbs ≤ 2 * H)
      calc (v.1.2 : ℝ) ^ 2 = (v.1.2.natAbs : ℝ) ^ 2 := (int_natAbs_sq_real v.1.2).symm
        _ = (v.1.2.natAbs : ℝ) * (v.1.2.natAbs : ℝ) := sq _
        _ ≤ (2 * (H : ℝ)) * (v.1.2.natAbs : ℝ) :=
          mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
    dsimp [Φ]; nlinarith [show (0 : ℝ) ≤ (H : ℝ) by positivity]
  · intro a b ha hadj hb
    rw [combGraph_adj] at hadj
    have hbR : b.1.1.natAbs = R := by omega
    have hb0 : b.1.2 = 0 := by omega
    have hbsq : (b.1.1 : ℝ) ^ 2 = (R : ℝ) ^ 2 := by rw [← int_natAbs_sq_real, hbR]
    simp [Φ, hb0, hbsq]
  · intro v hvR
    rw [sum_srwMatrix_combGraph Φ v]
    have hH_ge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hf_nat : f v.1.1 ≤ H := le_combRunningMax f (by omega) (by omega)
    have hf_le : (f v.1.1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hf_nat
    dsimp only [Φ]
    by_cases hy : v.1.2 = 0
    · rw [dite_eq_left hy]
      by_cases hf : 1 ≤ f v.1.1
      · rw [dite_eq_left hf]
        simp only [hy, Int.cast_zero, Int.natAbs_zero, Nat.cast_zero, mul_zero,
          Int.natAbs_one, Nat.cast_one, mul_one, Int.cast_one, one_pow, Int.natAbs_neg,
          Int.cast_neg, neg_sq]
        push_cast; linarith
      · rw [dite_eq_right hf]
        simp only [hy, Int.cast_zero, Int.natAbs_zero, Nat.cast_zero, mul_zero]
        push_cast; linarith
    · rw [dite_eq_right hy]
      by_cases hypos : 0 < v.1.2
      · rw [dite_eq_left hypos]
        have ha0 : ((v.1.2 : ℤ).natAbs : ℝ) = (v.1.2 : ℝ) :=
          congrArg Int.cast (Int.natAbs_of_nonneg hypos.le)
        have ha_sub : (((v.1.2 - 1 : ℤ).natAbs : ℝ)) = (v.1.2 : ℝ) - 1 := by
          simpa using congrArg (Int.cast : ℤ → ℝ)
            (Int.natAbs_of_nonneg (by omega : 0 ≤ v.1.2 - 1))
        by_cases hlt : v.1.2 < (f v.1.1 : ℤ)
        · rw [dite_eq_left hlt]
          have ha_add : (((v.1.2 + 1 : ℤ).natAbs : ℝ)) = (v.1.2 : ℝ) + 1 := by
            simpa using congrArg (Int.cast : ℤ → ℝ)
              (Int.natAbs_of_nonneg (by omega : 0 ≤ v.1.2 + 1))
          rw [ha0, ha_sub, ha_add]; push_cast; linarith
        · rw [dite_eq_right hlt]
          have hv_le : (v.1.2 : ℝ) ≤ (H : ℝ) := by
            exact_mod_cast (by have := v.2.2; omega : v.1.2 ≤ (H : ℤ))
          rw [ha0, ha_sub]; push_cast; linarith
      · rw [dite_eq_right hypos]
        have hyneg : v.1.2 < 0 := by omega
        have ha0 : ((v.1.2 : ℤ).natAbs : ℝ) = -(v.1.2 : ℝ) := by
          simpa using congrArg (Int.cast : ℤ → ℝ) (Int.ofNat_natAbs_of_nonpos hyneg.le)
        have ha_add : (((v.1.2 + 1 : ℤ).natAbs : ℝ)) = -(v.1.2 : ℝ) - 1 := by
          have h1 : ((v.1.2 + 1 : ℤ).natAbs : ℤ) = -v.1.2 - 1 := by
            rw [Int.ofNat_natAbs_of_nonpos (by omega)]; ring
          have h2 := congrArg (Int.cast : ℤ → ℝ) h1
          rw [Int.cast_natCast, Int.cast_sub, Int.cast_neg, Int.cast_one] at h2; exact h2
        by_cases hgt : -(f v.1.1 : ℤ) < v.1.2
        · rw [dite_eq_left hgt]
          have ha_sub : (((v.1.2 - 1 : ℤ).natAbs : ℝ)) = -(v.1.2 : ℝ) + 1 := by
            have h1 : ((v.1.2 - 1 : ℤ).natAbs : ℤ) = -v.1.2 + 1 := by
              rw [Int.ofNat_natAbs_of_nonpos (by omega)]; ring
            have h2 := congrArg (Int.cast : ℤ → ℝ) h1
            rw [Int.cast_natCast, Int.cast_add, Int.cast_neg, Int.cast_one] at h2; exact h2
          rw [ha0, ha_add, ha_sub]; push_cast; linarith
        · rw [dite_eq_right hgt]
          have hv_ge : -(H : ℝ) ≤ (v.1.2 : ℝ) := by
            exact_mod_cast (by have := v.2.1; omega : -(H : ℤ) ≤ v.1.2)
          rw [ha0, ha_add]; push_cast; linarith

/-- A simple random walk on `halfCombGraph f` exits every finite horizontal box
`halfCombBall f (R - 1)` in finite time almost surely (`R ≥ 1`). -/
theorem halfCombGraph_ae_exit_ball (f : ℕ → ℕ) {R : ℕ} (hR : 1 ≤ R) (u : HalfCombVertex f) :
    ∀ᵐ ω ∂pathLaw (halfCombGraph f).srwMatrix u, ∃ n : ℕ, R ≤ (ω n).1.1 := by
  set H : ℕ := halfCombRunningMax f R
  have hH : 1 ≤ H := one_le_halfCombRunningMax f R
  let Φ : HalfCombVertex f → ℝ := fun v ↦
    4 * (H : ℝ) * ((R : ℝ) ^ 2 - (v.1.1 : ℝ) ^ 2) +
      (2 * (H : ℝ) * (v.1.2 : ℝ) - (v.1.2 : ℝ) ^ 2)
  simpa only [Int.natAbs_natCast] using
    ae_exit_ball_of_lyapunov (halfCombGraph f) (halfCombGraph_degree_pos f)
      (fun v ↦ (v.1.1 : ℤ)) R Φ
      (fun v hvR ↦ by
        have hvR' : v.1.1 < R := by simpa using hvR
        have h1 : (v.1.1 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hvR'.le) 2
        have hyH : (v.1.2 : ℝ) ≤ (H : ℝ) :=
          Nat.cast_le.mpr (v.2.trans (le_halfCombRunningMax f hvR'.le))
        dsimp [Φ]
        nlinarith [show (0 : ℝ) ≤ (H : ℝ) by positivity, show (0 : ℝ) ≤ (v.1.2 : ℝ) by positivity])
      (fun a b ha hadj hb ↦ by
        rw [halfCombGraph_adj] at hadj
        have ha' : a.1.1 < R := by simpa using ha
        have hb' : R ≤ b.1.1 := by simpa using hb
        have hbR : b.1.1 = R := by omega
        have hb0 : b.1.2 = 0 := by omega
        simp [Φ, hbR, hb0])
      (fun v hvR ↦ by
        have hvR' : v.1.1 < R := by simpa using hvR
        rw [sum_srwMatrix_halfCombGraph Φ v]
        have hH_ge : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH
        have hf_le : (f v.1.1 : ℝ) ≤ (H : ℝ) :=
          Nat.cast_le.mpr (le_halfCombRunningMax f hvR'.le)
        dsimp only [Φ]
        by_cases hy : v.1.2 = 0
        · rw [ite_eq_left hy]
          by_cases hx : v.1.1 = 0
          · rw [ite_eq_left hx]
            by_cases hf : 1 ≤ f 0
            · rw [dite_eq_left hf]
              simp only [hx, hy, Nat.cast_zero, mul_zero, Nat.cast_one, mul_one, one_pow]
              linarith
            · rw [dite_eq_right hf]
              simp only [hx, hy, Nat.cast_zero, mul_zero, Nat.cast_one, one_pow]
              linarith
          · have hxpos : 1 ≤ v.1.1 := by omega
            rw [ite_eq_right hx]
            have hx_sub : ((v.1.1 - 1 : ℕ) : ℝ) = (v.1.1 : ℝ) - 1 := by
              rw [Nat.cast_sub hxpos, Nat.cast_one]
            by_cases hf : 1 ≤ f v.1.1
            · rw [dite_eq_left hf, hx_sub]
              simp only [hy, Nat.cast_zero, mul_zero, Nat.cast_one, mul_one, one_pow]
              push_cast; linarith
            · rw [dite_eq_right hf, hx_sub]
              simp only [hy, Nat.cast_zero, mul_zero]; push_cast; linarith
        · have hypos : 1 ≤ v.1.2 := by omega
          rw [ite_eq_right hy]
          have hy_sub : ((v.1.2 - 1 : ℕ) : ℝ) = (v.1.2 : ℝ) - 1 := by
            rw [Nat.cast_sub hypos, Nat.cast_one]
          by_cases hlt : v.1.2 < f v.1.1
          · rw [dite_eq_left hlt, hy_sub]; push_cast; linarith
          · rw [dite_eq_right hlt, hy_sub]
            have hv_le : (v.1.2 : ℝ) ≤ (H : ℝ) :=
              Nat.cast_le.mpr (v.2.trans (le_halfCombRunningMax f hvR'.le))
            linarith)
      u

private lemma zmod2_eq_of_even_sum {a b : ℤ} (h : Even (a + b)) :
    (a : ZMod 2) = (b : ZMod 2) := by
  obtain ⟨k, hk⟩ := h
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  exact ⟨k - a, by omega⟩

private lemma combGraph_combWalkKernel (f : ℤ → ℕ)
    [IsMarkovKernel (transitionKernelOfMatrix (combGraph f).srwMatrix)] :
    CombWalkKernel (transitionKernelOfMatrix (combGraph f).srwMatrix)
      (fun u ↦ (combGraph f).neighborFinset u) (fun u ↦ u.1.1)
      (fun u ↦ ((u.1.1 + u.1.2 : ℤ) : ZMod 2)) where
  stepSupp_mem u w hw := by
    rw [transitionKernelOfMatrix_apply_singleton,
      (combGraph f).srwMatrix_of_not_adj (by rwa [← mem_neighborFinset]), ENNReal.ofReal_zero]
  step_coordX_abs u w hw := by rw [mem_neighborFinset, combGraph_adj] at hw; omega
  step_parity u w hw := by
    rw [mem_neighborFinset, combGraph_adj] at hw
    have hneg : (-1 : ZMod 2) = 1 := by decide
    rcases (by omega : (w.1.1 + w.1.2 : ℤ) = u.1.1 + u.1.2 + 1 ∨
        (w.1.1 + w.1.2 : ℤ) = u.1.1 + u.1.2 - 1) with h | h
    · rw [h, Int.cast_add, Int.cast_one]
    · rw [h, Int.cast_sub, Int.cast_one, sub_eq_add_neg, hneg]
  step_backbone_parity u w hw hne := by
    rw [mem_neighborFinset, combGraph_adj] at hw
    have hy : u.1.2 = 0 := by omega
    simp [hy]
  step_drift_eq_zero u _ := by
    simp_rw [toReal_transitionKernelOfMatrix_srwMatrix]
    rw [sum_srwMatrix_combGraph (fun w ↦ ((w.1.1 - u.1.1 : ℤ) : ℝ)) u]
    split_ifs <;> simp
  step_drift_nonneg u _ := by
    simp_rw [toReal_transitionKernelOfMatrix_srwMatrix]
    rw [sum_srwMatrix_combGraph (fun w ↦ ((w.1.1 - u.1.1 : ℤ) : ℝ)) u]
    split_ifs <;> simp
  step_drift_zero_of_neg u _ _ _ := by
    simp_rw [toReal_transitionKernelOfMatrix_srwMatrix]
    rw [sum_srwMatrix_combGraph (fun w ↦ ((w.1.1 - u.1.1 : ℤ) : ℝ)) u]
    split_ifs <;> simp
  ae_exit_ball R hR u := by
    have hst := (combGraph f).isStochasticMatrix_srwMatrix (combGraph_degree_pos f)
    simpa [pathLaw_eq_markovChainLaw hst u] using combGraph_ae_exit_ball f hR u

private lemma halfCombGraph_combWalkKernel (f : ℕ → ℕ)
    [IsMarkovKernel (transitionKernelOfMatrix (halfCombGraph f).srwMatrix)] :
    CombWalkKernel (transitionKernelOfMatrix (halfCombGraph f).srwMatrix)
      (fun u ↦ (halfCombGraph f).neighborFinset u) (fun u ↦ (u.1.1 : ℤ))
      (fun u ↦ (((u.1.1 + u.1.2 : ℕ) : ℤ) : ZMod 2)) where
  stepSupp_mem u w hw := by
    rw [transitionKernelOfMatrix_apply_singleton,
      (halfCombGraph f).srwMatrix_of_not_adj (by rwa [← mem_neighborFinset]), ENNReal.ofReal_zero]
  step_coordX_abs u w hw := by rw [mem_neighborFinset, halfCombGraph_adj] at hw; omega
  step_parity u w hw := by
    rw [mem_neighborFinset, halfCombGraph_adj] at hw
    have hneg : (-1 : ZMod 2) = 1 := by decide
    rcases (by omega : ((w.1.1 + w.1.2 : ℕ) : ℤ) = ((u.1.1 + u.1.2 : ℕ) : ℤ) + 1 ∨
        ((w.1.1 + w.1.2 : ℕ) : ℤ) = ((u.1.1 + u.1.2 : ℕ) : ℤ) - 1) with h | h
    · rw [h, Int.cast_add, Int.cast_one]
    · rw [h, Int.cast_sub, Int.cast_one, sub_eq_add_neg, hneg]
  step_backbone_parity u w hw hne := by
    rw [mem_neighborFinset, halfCombGraph_adj] at hw
    have hy : u.1.2 = 0 := by omega
    simp [hy]
  step_drift_eq_zero u hne := by
    have hxpos : 1 ≤ u.1.1 := by omega
    have hx_add : ((u.1.1 + 1 : ℕ) : ℝ) = (u.1.1 : ℝ) + 1 := by push_cast; ring
    have hx_sub : ((u.1.1 - 1 : ℕ) : ℝ) = (u.1.1 : ℝ) - 1 := by
      rw [Nat.cast_sub hxpos, Nat.cast_one]
    simp_rw [toReal_transitionKernelOfMatrix_srwMatrix]
    rw [sum_srwMatrix_halfCombGraph (fun w ↦ (((w.1.1 : ℤ) - (u.1.1 : ℤ) : ℤ) : ℝ)) u]
    by_cases hy : u.1.2 = 0
    · rw [ite_eq_left hy, ite_eq_right (by omega : u.1.1 ≠ 0)]
      by_cases hf : 1 ≤ f u.1.1
      · rw [dite_eq_left hf]; dsimp only
        simp_rw [Int.cast_sub, Int.cast_natCast]; rw [hx_add, hx_sub]; ring
      · rw [dite_eq_right hf]; dsimp only
        simp_rw [Int.cast_sub, Int.cast_natCast]; rw [hx_add, hx_sub]; ring
    · rw [ite_eq_right hy]
      split_ifs <;> simp
  step_drift_nonneg u h0 := by
    have hx0 : u.1.1 = 0 := by omega
    simp_rw [toReal_transitionKernelOfMatrix_srwMatrix]
    rw [sum_srwMatrix_halfCombGraph (fun w ↦ (((w.1.1 : ℤ) - (u.1.1 : ℤ) : ℤ) : ℝ)) u]
    by_cases hy : u.1.2 = 0
    · rw [ite_eq_left hy, ite_eq_left hx0]
      by_cases hf : 1 ≤ f 0
      · rw [dite_eq_left hf]; dsimp only; simp [hx0]
      · rw [dite_eq_right hf]; dsimp only; simp [hx0]
    · rw [ite_eq_right hy]
      split_ifs <;> simp
  step_drift_zero_of_neg _ u' _ hneg := by omega
  ae_exit_ball R hR u := by
    have hst := (halfCombGraph f).isStochasticMatrix_srwMatrix (halfCombGraph_degree_pos f)
    simpa [pathLaw_eq_markovChainLaw hst u] using halfCombGraph_ae_exit_ball f hR u

/-- **Chen–Chen horizontal meeting bound on `combGraph f`**: for any `ε > 0`, there exists `d ≥ 2`
such that for all `N ≥ 1` and all same-parity starting vertices `u, u' ∈ combBall f N`, the
probability that `N` horizontal meetings occur at or after the first exit from
`combBall f (d * N - 1)` is strictly less than `ε`. -/
theorem combGraph_horizMeetTime_ge_exitTime_lt (f : ℤ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ N : ℕ, 1 ≤ N → ∀ u u' : CombVertex f,
      (combGraph f).SameWalkParity u u' → u ∈ combBall f N → u' ∈ combBall f N →
      ((pathLaw (combGraph f).srwMatrix u).prod
        (pathLaw (combGraph f).srwMatrix u')).real
        {p : (ℕ → CombVertex f) × (ℕ → CombVertex f) |
          combHorizMeetTime f N p.1 p.2 ≥
            min (combExitTime f (d * N) p.1) (combExitTime f (d * N) p.2)} < ε := by
  have hst := (combGraph f).isStochasticMatrix_srwMatrix (combGraph_degree_pos f)
  let _ := isMarkovKernel_transitionKernelOfMatrix hst
  obtain ⟨d, hd, hbound⟩ :=
    combWalkKernel_horizMeetTime_ge_exitTime_lt (combGraph_combWalkKernel f) hε
  refine ⟨d, hd, fun N hN u u' hpar hu hu' ↦ ?_⟩
  rw [pathLaw_eq_markovChainLaw hst u, pathLaw_eq_markovChainLaw hst u']
  have hp : ((u.1.1 + u.1.2 : ℤ) : ZMod 2) = ((u'.1.1 + u'.1.2 : ℤ) : ZMod 2) := by
    rw [combGraph_sameWalkParity_iff] at hpar
    exact zmod2_eq_of_even_sum (by simpa [add_assoc] using hpar)
  exact hbound N hN u u' hp hu hu'

/-- **Chen–Chen horizontal meeting bound on `halfCombGraph f`**: for any `ε > 0`, there exists
`d ≥ 2` such that for all `N ≥ 1` and all same-parity starting vertices `u, u' ∈ halfCombBall f N`,
the probability that `N` horizontal meetings occur at or after the first exit from
`halfCombBall f (d * N - 1)` is strictly less than `ε`. -/
theorem halfCombGraph_horizMeetTime_ge_exitTime_lt (f : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ N : ℕ, 1 ≤ N → ∀ u u' : HalfCombVertex f,
      (halfCombGraph f).SameWalkParity u u' → u ∈ halfCombBall f N → u' ∈ halfCombBall f N →
      ((pathLaw (halfCombGraph f).srwMatrix u).prod
        (pathLaw (halfCombGraph f).srwMatrix u')).real
        {p : (ℕ → HalfCombVertex f) × (ℕ → HalfCombVertex f) |
          halfCombHorizMeetTime f N p.1 p.2 ≥
            min (halfCombExitTime f (d * N) p.1) (halfCombExitTime f (d * N) p.2)} < ε := by
  have hst := (halfCombGraph f).isStochasticMatrix_srwMatrix (halfCombGraph_degree_pos f)
  let _ := isMarkovKernel_transitionKernelOfMatrix hst
  obtain ⟨d, hd, hbound⟩ :=
    combWalkKernel_horizMeetTime_ge_exitTime_lt (halfCombGraph_combWalkKernel f) hε
  refine ⟨d, hd, fun N hN u u' hpar hu hu' ↦ ?_⟩
  rw [pathLaw_eq_markovChainLaw hst u, pathLaw_eq_markovChainLaw hst u']
  have hp : (((u.1.1 + u.1.2 : ℕ) : ℤ) : ZMod 2) = (((u'.1.1 + u'.1.2 : ℕ) : ℤ) : ZMod 2) := by
    rw [halfCombGraph_sameWalkParity_iff] at hpar
    have hev : Even (((u.1.1 + u.1.2 : ℕ) : ℤ) + ((u'.1.1 + u'.1.2 : ℕ) : ℤ)) := by
      obtain ⟨k, hk⟩ := hpar
      exact ⟨k, by omega⟩
    exact zmod2_eq_of_even_sum hev
  exact hbound N hN u u' hp hu hu'

end Instantiations

end SimpleGraph
