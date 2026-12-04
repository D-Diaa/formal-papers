module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Agmon–Hörmander Besov Spaces and Smooth Monotone Cutoffs

This module develops the dyadic shell decomposition of a normed space, the Agmon–Hörmander Besov
spaces $B_s$, $B_s^*$, and $B_{s,0}^*$ together with their polynomially weighted $L^2$ counterparts
$L^2_s$, finite and countable $L^2$ Pythagorean identities across dyadic shells, the dyadic shell
characterization of $L^2_s$, and the existence of a smooth monotone cutoff function
$\chi \in C^\infty(\mathbb{R})$ whose negative derivative admits a smooth square root.

Equivalent continuous-ball characterizations of $B_s^*$ and $B_{s,0}^*$ and the full strict
inclusion chain relating $L^2_s$, $B_s$, $B_{s,0}^*$, and $B_s^*$ are proved in
`PaperLib.Analysis.Sobolev.AgmonBesovChain`.

All results are proved under standard Lean axioms.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

public section

namespace AgmonBesov

/-! ### Dyadic radii and dyadic shells -/

/-- The `ν`-th dyadic radius `2 ^ ν` as a real number. -/
def dyadicRadius (ν : ℕ) : ℝ := (2 : ℝ) ^ ν

/-- Unfolding lemma for `dyadicRadius`. -/
theorem dyadicRadius_def (ν : ℕ) : dyadicRadius ν = (2 : ℝ) ^ ν := by
  rfl

/-- The `0`-th dyadic radius is `1`. -/
@[simp]
theorem dyadicRadius_zero : dyadicRadius 0 = 1 := by
  simp [dyadicRadius]

/-- Successor recurrence for `dyadicRadius`. -/
@[simp]
theorem dyadicRadius_succ (ν : ℕ) : dyadicRadius (ν + 1) = 2 * dyadicRadius ν := by
  simp [dyadicRadius, pow_succ, mul_comm]

/-- Every dyadic radius is strictly positive. -/
theorem dyadicRadius_pos (ν : ℕ) : 0 < dyadicRadius ν := by
  rw [dyadicRadius_def]
  exact pow_pos (by norm_num : (0 : ℝ) < 2) ν

/-- Every dyadic radius is at least `1`. -/
theorem one_le_dyadicRadius (ν : ℕ) : 1 ≤ dyadicRadius ν := by
  rw [dyadicRadius_def]
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

/-- The `ν`-th dyadic shell in a normed additive group `E`: the unit open ball for `ν = 0`,
and the open annulus `B(0, 2^(ν+1)) \ B(0, 2^ν)` for `ν + 1`. -/
def dyadicShell (E : Type*) [NormedAddCommGroup E] : ℕ → Set E
  | 0 => Metric.ball (0 : E) 1
  | ν + 1 => Metric.ball (0 : E) ((2 : ℝ) ^ (ν + 1)) \ Metric.ball (0 : E) ((2 : ℝ) ^ ν)

/-- The `0`-th dyadic shell is the open unit ball. -/
@[simp]
theorem dyadicShell_zero (E : Type*) [NormedAddCommGroup E] :
    dyadicShell E 0 = Metric.ball (0 : E) 1 := by
  rfl

/-- The `(ν + 1)`-th dyadic shell is the annulus `B(0, 2^(ν+1)) \ B(0, 2^ν)`. -/
@[simp]
theorem dyadicShell_succ (E : Type*) [NormedAddCommGroup E] (ν : ℕ) :
    dyadicShell E (ν + 1) =
      Metric.ball (0 : E) ((2 : ℝ) ^ (ν + 1)) \ Metric.ball (0 : E) ((2 : ℝ) ^ ν) := by
  rfl

/-- Every dyadic shell is a Borel measurable set. -/
theorem measurableSet_dyadicShell {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (ν : ℕ) :
    MeasurableSet (dyadicShell E ν) := by
  cases ν with
  | zero => exact Metric.isOpen_ball.measurableSet
  | succ ν => exact Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet

/-- Elements of the `ν`-th dyadic shell have norm strictly less than `2 ^ ν`. -/
theorem norm_lt_of_mem_dyadicShell {E : Type*} [NormedAddCommGroup E]
    {ν : ℕ} {x : E} (hx : x ∈ dyadicShell E ν) : ‖x‖ < (2 : ℝ) ^ ν := by
  cases ν with
  | zero =>
    simpa [dyadicShell_zero, Metric.mem_ball, dist_zero_right] using hx
  | succ ν =>
    have hmem : x ∈ Metric.ball (0 : E) ((2 : ℝ) ^ (ν + 1)) := hx.1
    simpa [Metric.mem_ball, dist_zero_right] using hmem

/-- Elements of the `(ν + 1)`-th dyadic shell have norm at least `2 ^ ν`. -/
theorem le_norm_of_mem_dyadicShell_succ {E : Type*} [NormedAddCommGroup E]
    {ν : ℕ} {x : E} (hx : x ∈ dyadicShell E (ν + 1)) : (2 : ℝ) ^ ν ≤ ‖x‖ := by
  have hnot : x ∉ Metric.ball (0 : E) ((2 : ℝ) ^ ν) := hx.2
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
  exact hnot

/-- Each dyadic shell is contained in the open ball of radius `2 ^ ν`. -/
theorem dyadicShell_subset_ball {E : Type*} [NormedAddCommGroup E] (ν : ℕ) :
    dyadicShell E ν ⊆ Metric.ball (0 : E) ((2 : ℝ) ^ ν) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact norm_lt_of_mem_dyadicShell hx

/-- Distinct dyadic shells are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicShell (E : Type*) [NormedAddCommGroup E] :
    Pairwise (Function.onFun Disjoint (dyadicShell E)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  obtain ⟨k, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
  have hi : ‖x‖ < (2 : ℝ) ^ i := norm_lt_of_mem_dyadicShell hxi
  have hj : (2 : ℝ) ^ k ≤ ‖x‖ := le_norm_of_mem_dyadicShell_succ hxj
  have hik : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.lt_succ_iff.mp hlt)
  linarith

/-- The union of the first `N + 1` dyadic shells is the open ball of radius `2 ^ N`. -/
theorem biUnion_dyadicShell_le (E : Type*) [NormedAddCommGroup E] (N : ℕ) :
    (⋃ ν ≤ N, dyadicShell E ν) = Metric.ball (0 : E) ((2 : ℝ) ^ N) := by
  induction N with
  | zero =>
    ext x
    simp [dyadicShell_zero]
  | succ N ih =>
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ν, hν, hx⟩
      have hnorm : ‖x‖ < (2 : ℝ) ^ ν := norm_lt_of_mem_dyadicShell hx
      have hpow : (2 : ℝ) ^ ν ≤ (2 : ℝ) ^ (N + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hν
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hnorm hpow
    · intro hx
      by_cases hprev : x ∈ Metric.ball (0 : E) ((2 : ℝ) ^ N)
      · rw [← ih] at hprev
        simp only [Set.mem_iUnion, exists_prop] at hprev
        obtain ⟨ν, hν, hxν⟩ := hprev
        exact ⟨ν, le_trans hν (Nat.le_succ N), hxν⟩
      · exact ⟨N + 1, le_rfl, ⟨hx, hprev⟩⟩

/-- The dyadic shells partition the entire space `E`. -/
theorem iUnion_dyadicShell (E : Type*) [NormedAddCommGroup E] :
    (⋃ ν : ℕ, dyadicShell E ν) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  have hlt : ‖x‖ < (2 : ℝ) ^ N := by
    have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    exact lt_trans hN hpow
  have hxball : x ∈ Metric.ball (0 : E) ((2 : ℝ) ^ N) := by
    rwa [Metric.mem_ball, dist_zero_right]
  rw [← biUnion_dyadicShell_le E N] at hxball
  simp only [Set.mem_iUnion, exists_prop] at hxball
  obtain ⟨ν, _, hxν⟩ := hxball
  exact Set.mem_iUnion.mpr ⟨ν, hxν⟩

/-- On a nontrivial finite-dimensional real normed space equipped with an additive Haar
measure, every dyadic shell has strictly positive measure. -/
theorem volume_dyadicShell_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (ν : ℕ) :
    0 < volume (dyadicShell E ν) := by
  have hball1_pos : 0 < volume (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hball1_lt : volume (Metric.ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  cases ν with
  | zero => exact hball1_pos
  | succ ν =>
    rw [dyadicShell_succ]
    have hsub :
        Metric.ball (0 : E) ((2 : ℝ) ^ ν) ⊆ Metric.ball (0 : E) ((2 : ℝ) ^ (ν + 1)) := by
      refine Metric.ball_subset_ball ?_
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ ν)
    rw [measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne]
    refine tsub_pos_iff_lt.mpr ?_
    rw [Measure.addHaar_ball (μ := volume) (0 : E) (r := (2 : ℝ) ^ ν) (by positivity),
      Measure.addHaar_ball (μ := volume) (0 : E) (r := (2 : ℝ) ^ (ν + 1)) (by positivity)]
    have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
    have hpow_lt : ((2 : ℝ) ^ ν) ^ Module.finrank ℝ E <
        ((2 : ℝ) ^ (ν + 1)) ^ Module.finrank ℝ E := by
      gcongr
      · norm_num
      · exact Nat.lt_succ_self ν
    exact ENNReal.mul_lt_mul_left hball1_pos.ne' hball1_lt.ne
      (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hpow_lt)

/-- On a finite-dimensional real normed space equipped with an additive Haar measure,
every dyadic shell has finite measure. -/
theorem volume_dyadicShell_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (ν : ℕ) :
    volume (dyadicShell E ν) < ⊤ :=
  lt_of_le_of_lt (measure_mono (dyadicShell_subset_ball ν)) measure_ball_lt_top

/-! ### Agmon–Hörmander Besov seminorms and function spaces -/

/-- The `L²` extended seminorm of `u` restricted to the `ν`-th dyadic shell. -/
noncomputable def shellL2ENorm {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (ν : ℕ) (u : E → F) : ℝ≥0∞ :=
  eLpNorm (Set.indicator (dyadicShell E ν) u) 2 volume

/-- Unfolding lemma for `shellL2ENorm`. -/
theorem shellL2ENorm_def {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (ν : ℕ) (u : E → F) :
    shellL2ENorm ν u = eLpNorm (Set.indicator (dyadicShell E ν) u) 2 volume := by
  rfl

/-- The Agmon–Hörmander Besov seminorm `‖u‖_{B_s}` in `ℝ≥0∞`. -/
noncomputable def agmonBesovENorm {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (s : ℝ) (u : E → F) : ℝ≥0∞ :=
  ∑' ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u

/-- Unfolding lemma for `agmonBesovENorm`. -/
theorem agmonBesovENorm_def {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (s : ℝ) (u : E → F) :
    agmonBesovENorm s u =
      ∑' ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u := by
  rfl

/-- The dual Agmon–Hörmander Besov seminorm `‖u‖_{B_s^*}` in `ℝ≥0∞`. -/
noncomputable def agmonBesovDualENorm {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (s : ℝ) (u : E → F) : ℝ≥0∞ :=
  ⨆ ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u

/-- Unfolding lemma for `agmonBesovDualENorm`. -/
theorem agmonBesovDualENorm_def {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (s : ℝ) (u : E → F) :
    agmonBesovDualENorm s u =
      ⨆ ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u := by
  rfl

/-- Local square-integrability on every open ball centered at the origin. -/
def MemL2Loc {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (u : E → F) : Prop :=
  ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (Metric.ball (0 : E) R))

/-- Unfolding equivalence for `MemL2Loc`. -/
theorem memL2Loc_iff {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (u : E → F) :
    MemL2Loc u ↔ ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (Metric.ball (0 : E) R)) :=
  Iff.rfl

/-- Membership in the Agmon–Hörmander Besov space `B_s`. -/
def MemAgmonBesov {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (s : ℝ) (u : E → F) : Prop :=
  MemL2Loc u ∧ agmonBesovENorm s u < ⊤

/-- Unfolding equivalence for `MemAgmonBesov`. -/
theorem memAgmonBesov_iff {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (s : ℝ) (u : E → F) :
    MemAgmonBesov s u ↔ MemL2Loc u ∧ agmonBesovENorm s u < ⊤ :=
  Iff.rfl

/-- Membership in the dual Agmon–Hörmander Besov space `B_s^*`. -/
def MemAgmonBesovDual {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (s : ℝ) (u : E → F) : Prop :=
  MemL2Loc u ∧ agmonBesovDualENorm s u < ⊤

/-- Unfolding equivalence for `MemAgmonBesovDual`. -/
theorem memAgmonBesovDual_iff {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (s : ℝ) (u : E → F) :
    MemAgmonBesovDual s u ↔ MemL2Loc u ∧ agmonBesovDualENorm s u < ⊤ :=
  Iff.rfl

/-- Membership in the vanishing dual Agmon–Hörmander Besov space `B_{s,0}^*`. -/
def MemAgmonBesovDualZero {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (s : ℝ) (u : E → F) : Prop :=
  MemL2Loc u ∧
    Tendsto (fun ν : ℕ ↦ ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u)
      atTop (𝓝 0)

/-- Unfolding equivalence for `MemAgmonBesovDualZero`. -/
theorem memAgmonBesovDualZero_iff {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] (s : ℝ) (u : E → F) :
    MemAgmonBesovDualZero s u ↔
      MemL2Loc u ∧
        Tendsto (fun ν : ℕ ↦ ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u)
          atTop (𝓝 0) :=
  Iff.rfl

/-- Membership in the polynomially weighted `L²` space `L²_s` with Japanese-bracket
weight `(1 + ‖x‖^2)^(s/2)`. -/
def MemWeightedL2 {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : ℝ) (u : E → F) : Prop :=
  MemLp (fun x : E ↦ ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) • u x) 2 volume

/-- Unfolding equivalence for `MemWeightedL2`. -/
theorem memWeightedL2_iff {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : ℝ) (u : E → F) :
    MemWeightedL2 s u ↔
      MemLp (fun x : E ↦ ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) • u x) 2 volume :=
  Iff.rfl

/-! ### `L²` shell decomposition and weight comparison -/

private lemma eLpNorm_two_sq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (μ : Measure α) {f : α → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf

private lemma eLpNorm_indicator_two_sq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (μ : Measure α) {s : Set α} (hs : MeasurableSet s) {f : α → F}
    (hf : AEStronglyMeasurable (s.indicator f) μ) :
    eLpNorm (s.indicator f) 2 μ ^ (2 : ℝ) = ∫⁻ x in s, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_two_sq μ hf, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

/-- Finite Pythagorean identity for the `L²` seminorm on a dyadic ball. -/
theorem eLpNorm_ball_two_pow_sq {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [NormedAddCommGroup F] (N : ℕ) (u : E → F) :
    eLpNorm (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ N)) u) 2 volume ^ (2 : ℝ) =
      ∑ ν ∈ Finset.range (N + 1), shellL2ENorm ν u ^ (2 : ℝ) := by
  have hball : Metric.ball (0 : E) ((2 : ℝ) ^ N) =
      ⋃ ν ∈ Finset.range (N + 1), dyadicShell E ν := by
    rw [← biUnion_dyadicShell_le E N]
    ext x
    simp
  by_cases hmeas :
      AEStronglyMeasurable (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ N)) u) volume
  · have hmeas_shell : ∀ ν ∈ Finset.range (N + 1),
        AEStronglyMeasurable (Set.indicator (dyadicShell E ν) u) volume := by
      intro ν hν
      have hsub : dyadicShell E ν ⊆ Metric.ball (0 : E) ((2 : ℝ) ^ N) := by
        intro x hx
        rw [hball]
        exact Set.mem_biUnion hν hx
      have heq : Set.indicator (dyadicShell E ν) u =
          Set.indicator (dyadicShell E ν)
            (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ N)) u) := by
        ext x
        by_cases hx : x ∈ dyadicShell E ν
        · simp [hx, hsub hx]
        · simp [hx]
      rw [heq]
      exact hmeas.indicator (measurableSet_dyadicShell ν)
    rw [eLpNorm_indicator_two_sq volume Metric.isOpen_ball.measurableSet hmeas, hball]
    rw [lintegral_biUnion_finset]
    · refine Finset.sum_congr rfl fun ν hν ↦ ?_
      rw [shellL2ENorm_def,
        eLpNorm_indicator_two_sq volume (measurableSet_dyadicShell ν) (hmeas_shell ν hν)]
    · intro i _ j _ hij
      exact pairwise_disjoint_dyadicShell E hij
    · intro i _
      exact measurableSet_dyadicShell i
  · have hlhs : eLpNorm (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ N)) u) 2 volume ^
        (2 : ℝ) = ⊤ := by
      rw [eLpNorm_of_not_aestronglyMeasurable hmeas, ENNReal.top_rpow_of_pos (by norm_num)]
    have hex : ∃ ν ∈ Finset.range (N + 1),
        ¬ AEStronglyMeasurable (Set.indicator (dyadicShell E ν) u) volume := by
      by_contra hall
      push Not at hall
      have hsum_eq : Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ N)) u =
          fun x ↦ ∑ ν ∈ Finset.range (N + 1), Set.indicator (dyadicShell E ν) u x := by
        ext x
        by_cases hx : x ∈ Metric.ball (0 : E) ((2 : ℝ) ^ N)
        · rw [Set.indicator_of_mem hx]
          rw [hball] at hx
          rcases Set.mem_iUnion₂.mp hx with ⟨ν₀, hν₀, hx₀⟩
          rw [Finset.sum_eq_single ν₀]
          · simp [hx₀]
          · intro ν _ hne
            have hnot : x ∉ dyadicShell E ν :=
              Set.disjoint_left.mp (pairwise_disjoint_dyadicShell E hne.symm) hx₀
            simp [hnot]
          · intro hnot
            exact absurd hν₀ hnot
        · rw [Set.indicator_of_notMem hx]
          symm
          refine Finset.sum_eq_zero fun ν hν ↦ ?_
          have hnot : x ∉ dyadicShell E ν := fun hmem ↦
            hx (hball.symm ▸ Set.mem_biUnion hν hmem)
          simp [hnot]
      apply hmeas
      rw [hsum_eq]
      exact Finset.aestronglyMeasurable_fun_sum _ hall
    rcases hex with ⟨ν₀, hν₀, hnot⟩
    have hrhs : ∑ ν ∈ Finset.range (N + 1), shellL2ENorm ν u ^ (2 : ℝ) = ⊤ := by
      refine eq_top_iff.mpr ?_
      have hterm : shellL2ENorm ν₀ u ^ (2 : ℝ) = ⊤ := by
        rw [shellL2ENorm_def, eLpNorm_of_not_aestronglyMeasurable hnot,
          ENNReal.top_rpow_of_pos (by norm_num)]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun ν ↦ shellL2ENorm ν u ^ (2 : ℝ))
        (fun _ _ ↦ zero_le) hν₀
    rw [hlhs, hrhs]

/-- Countable Pythagorean identity decomposing the global `L²` seminorm across dyadic shells. -/
theorem eLpNorm_sq_eq_tsum_shellL2ENorm_sq {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [NormedAddCommGroup F] (u : E → F) :
    eLpNorm u 2 volume ^ (2 : ℝ) = ∑' ν : ℕ, shellL2ENorm ν u ^ (2 : ℝ) := by
  by_cases hmeas : AEStronglyMeasurable u volume
  · rw [eLpNorm_two_sq volume hmeas]
    have huniv : ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂volume =
        ∫⁻ x in (⋃ ν : ℕ, dyadicShell E ν), ‖u x‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [iUnion_dyadicShell, Measure.restrict_univ]
    rw [huniv, lintegral_iUnion measurableSet_dyadicShell (pairwise_disjoint_dyadicShell E)]
    refine tsum_congr fun ν ↦ ?_
    rw [shellL2ENorm_def,
      eLpNorm_indicator_two_sq volume (measurableSet_dyadicShell ν)
        (hmeas.indicator (measurableSet_dyadicShell ν))]
  · have hlhs : eLpNorm u 2 volume ^ (2 : ℝ) = ⊤ := by
      rw [eLpNorm_of_not_aestronglyMeasurable hmeas, ENNReal.top_rpow_of_pos (by norm_num)]
    have hex : ∃ ν : ℕ, ¬ AEStronglyMeasurable (Set.indicator (dyadicShell E ν) u) volume := by
      by_contra hall
      push Not at hall
      have hrest : ∀ ν : ℕ, AEStronglyMeasurable u (volume.restrict (dyadicShell E ν)) :=
        fun ν ↦ (aestronglyMeasurable_indicator_iff (measurableSet_dyadicShell ν)).mp (hall ν)
      have hunion : AEStronglyMeasurable u (volume.restrict (⋃ ν : ℕ, dyadicShell E ν)) :=
        AEStronglyMeasurable.iUnion hrest
      rw [iUnion_dyadicShell, Measure.restrict_univ] at hunion
      exact hmeas hunion
    rcases hex with ⟨ν₀, hnot⟩
    have hrhs : (∑' ν : ℕ, shellL2ENorm ν u ^ (2 : ℝ)) = ⊤ := by
      refine eq_top_iff.mpr ?_
      have hterm : shellL2ENorm ν₀ u ^ (2 : ℝ) = ⊤ := by
        rw [shellL2ENorm_def, eLpNorm_of_not_aestronglyMeasurable hnot,
          ENNReal.top_rpow_of_pos (by norm_num)]
      rw [← hterm]
      exact le_tsum (fun ν ↦ shellL2ENorm ν u ^ (2 : ℝ)) ν₀
    rw [hlhs, hrhs]

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ∑ i ∈ s, f i ^ (2 : ℝ) ≤ (∑ i ∈ s, f i) ^ (2 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine le_trans (add_le_add le_rfl ih) ?_
    simp only [ENNReal.rpow_two, sq]
    calc f a * f a + (∑ i ∈ s, f i) * (∑ i ∈ s, f i)
        ≤ f a * f a + f a * (∑ i ∈ s, f i) +
            ((∑ i ∈ s, f i) * f a + (∑ i ∈ s, f i) * (∑ i ∈ s, f i)) :=
          add_le_add le_self_add le_add_self
      _ = (f a + ∑ i ∈ s, f i) * (f a + ∑ i ∈ s, f i) := by ring

/-- The `L²` seminorm on the dyadic ball `B(0, 2^N)` is bounded by the sum of the first
`N + 1` dyadic shell `L²` seminorms. -/
theorem eLpNorm_ball_two_pow_le_sum {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [NormedAddCommGroup F] (N : ℕ) (u : E → F) :
    eLpNorm (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ N)) u) 2 volume ≤
      ∑ ν ∈ Finset.range (N + 1), shellL2ENorm ν u := by
  have hsq : eLpNorm (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ N)) u) 2 volume ^ (2 : ℝ) ≤
      (∑ ν ∈ Finset.range (N + 1), shellL2ENorm ν u) ^ (2 : ℝ) := by
    rw [eLpNorm_ball_two_pow_sq]
    exact sum_sq_le_sq_sum _ _
  have h := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h
  norm_num at h
  exact h

/-- Each dyadic shell `L²` seminorm is bounded by the `L²` seminorm on the enclosing ball
`B(0, 2^ν)`. -/
theorem shellL2ENorm_le_ball {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [NormedAddCommGroup F] (ν : ℕ) (u : E → F) :
    shellL2ENorm ν u ≤
      eLpNorm (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ ν)) u) 2 volume := by
  by_cases hmeas :
      AEStronglyMeasurable (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ ν)) u) volume
  · have hmeas_shell : AEStronglyMeasurable (Set.indicator (dyadicShell E ν) u) volume := by
      have heq : Set.indicator (dyadicShell E ν) u =
          Set.indicator (dyadicShell E ν)
            (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ ν)) u) := by
        ext x
        by_cases hx : x ∈ dyadicShell E ν
        · simp [hx, dyadicShell_subset_ball ν hx]
        · simp [hx]
      rw [heq]
      exact hmeas.indicator (measurableSet_dyadicShell ν)
    rw [shellL2ENorm_def]
    refine eLpNorm_mono hmeas_shell fun x ↦ ?_
    by_cases hx : x ∈ dyadicShell E ν
    · have hxb : x ∈ Metric.ball (0 : E) ((2 : ℝ) ^ ν) := dyadicShell_subset_ball ν hx
      simp [hx, hxb]
    · simp [hx]
  · rw [eLpNorm_of_not_aestronglyMeasurable hmeas]
    exact le_top

/-- Locally `L²` functions have finite `L²` seminorm on every dyadic shell. -/
theorem shellL2ENorm_lt_top_of_memL2Loc {E F : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup F] {u : E → F}
    (hu : MemL2Loc u) (ν : ℕ) :
    shellL2ENorm ν u < ⊤ := by
  have hball := hu ((2 : ℝ) ^ ν) (by positivity)
  refine lt_of_le_of_lt (shellL2ENorm_le_ball ν u) ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.nullMeasurableSet]
  exact hball.eLpNorm_lt_top

/-- Locally `L²` functions are a.e. strongly measurable on the whole space. -/
theorem aestronglyMeasurable_of_memL2Loc {E F : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [NormedAddCommGroup F] {u : E → F} (hu : MemL2Loc u) :
    AEStronglyMeasurable u volume := by
  have huniv : (⋃ n : ℕ, Metric.ball (0 : E) ((n : ℝ) + 1)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hmeas :
      AEStronglyMeasurable u (volume.restrict (⋃ n : ℕ, Metric.ball (0 : E) ((n : ℝ) + 1))) :=
    AEStronglyMeasurable.iUnion fun n ↦
      (hu ((n : ℝ) + 1) (by positivity)).aestronglyMeasurable
  rwa [huniv, Measure.restrict_univ] at hmeas

private lemma japaneseBracket_bounds_on_dyadicShell {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) {ν : ℕ} {x : E} (hx : x ∈ dyadicShell E ν) :
    (2 : ℝ) ^ (-|s|) * ((2 : ℝ) ^ ν) ^ s ≤ (1 + ‖x‖ ^ 2) ^ (s / 2) ∧
      (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (2 : ℝ) ^ |s| * ((2 : ℝ) ^ ν) ^ s := by
  have hlow : (2 : ℝ) ^ (-2 : ℝ) * ((2 : ℝ) ^ ν) ^ 2 ≤ 1 + ‖x‖ ^ 2 := by
    cases ν with
    | zero =>
      have : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
      rw [this]
      nlinarith [sq_nonneg ‖x‖]
    | succ ν =>
      have hge : (2 : ℝ) ^ ν ≤ ‖x‖ := le_norm_of_mem_dyadicShell_succ hx
      have hsq : ((2 : ℝ) ^ ν) ^ 2 ≤ ‖x‖ ^ 2 := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ν]
      have hrew : (2 : ℝ) ^ (-2 : ℝ) * ((2 : ℝ) ^ (ν + 1)) ^ 2 = ((2 : ℝ) ^ ν) ^ 2 := by
        have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
        rw [h2, pow_succ]
        ring
      linarith
  have hhigh : 1 + ‖x‖ ^ 2 ≤ (2 : ℝ) ^ (2 : ℝ) * ((2 : ℝ) ^ ν) ^ 2 := by
    have hlt : ‖x‖ < (2 : ℝ) ^ ν := norm_lt_of_mem_dyadicShell hx
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ ν) ^ 2 :=
      one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hsq : ‖x‖ ^ 2 ≤ ((2 : ℝ) ^ ν) ^ 2 := by nlinarith [norm_nonneg x]
    have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h2]
    linarith
  have hpow_b : (((2 : ℝ) ^ ν) ^ 2) ^ (s / 2) = ((2 : ℝ) ^ ν) ^ s := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ν) 2, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have h1 := Real.rpow_le_rpow (by positivity) hlow (by linarith : 0 ≤ s / 2)
    have h2 := Real.rpow_le_rpow (by positivity) hhigh (by linarith : 0 ≤ s / 2)
    rw [Real.mul_rpow (by positivity) (by positivity), hpow_b,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1 h2
    have he1 : (-2 : ℝ) * (s / 2) = -s := by ring
    have he2 : (2 : ℝ) * (s / 2) = s := by ring
    rw [he1] at h1
    rw [he2] at h2
    exact ⟨h1, h2⟩
  · rw [abs_of_nonpos hs, neg_neg]
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hhigh (by linarith : s / 2 ≤ 0)
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith : s / 2 ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity), hpow_b,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1 h2
    have he1 : (2 : ℝ) * (s / 2) = s := by ring
    have he2 : (-2 : ℝ) * (s / 2) = -s := by ring
    rw [he1] at h1
    rw [he2] at h2
    exact ⟨h1, h2⟩

/-- Dyadic shell characterization of the weighted space `L²_s`: a function belongs to
`L²_s` if and only if it is locally `L²` and its dyadic shell `L²` norms are `ℓ²`-summable
with weight `2^(ν s)`. -/
theorem memWeightedL2_iff_tsum_sq {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (s : ℝ) (u : E → F) :
    MemWeightedL2 s u ↔
      MemL2Loc u ∧
        (∑' ν : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u) ^ (2 : ℝ)) < ⊤ := by
  let w : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)
  let winv : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)
  have hw_cont : Continuous w :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
  have hwinv_cont : Continuous winv :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
  have hwu_sq : eLpNorm (fun x ↦ w x • u x) 2 volume ^ (2 : ℝ) =
      ∑' ν : ℕ, shellL2ENorm ν (fun x ↦ w x • u x) ^ (2 : ℝ) :=
    eLpNorm_sq_eq_tsum_shellL2ENorm_sq _
  have hshell_comp : ∀ ν : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (-|s|)) *
          (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u) ≤
        shellL2ENorm ν (fun x ↦ w x • u x) ∧
      shellL2ENorm ν (fun x ↦ w x • u x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ |s|) *
          (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u) := by
    intro ν
    have hlow : ENNReal.ofReal ((2 : ℝ) ^ (-|s|) * ((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u ≤
        shellL2ENorm ν (fun x ↦ w x • u x) := by
      let c : ℝ := (2 : ℝ) ^ (-|s|) * ((2 : ℝ) ^ ν) ^ s
      have hc_nonneg : 0 ≤ c := by positivity
      by_cases hmeas :
          AEStronglyMeasurable (Set.indicator (dyadicShell E ν) (fun x ↦ w x • u x)) volume
      · have hmeas_u : AEStronglyMeasurable (Set.indicator (dyadicShell E ν) u) volume := by
          have heq : Set.indicator (dyadicShell E ν) u =
              fun x ↦ winv x • Set.indicator (dyadicShell E ν) (fun y ↦ w y • u y) x := by
            ext x
            by_cases hx : x ∈ dyadicShell E ν
            · simp only [Set.indicator_of_mem hx, smul_smul, winv, w]
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2)]
              have : -s / 2 + s / 2 = 0 := by ring
              rw [this, Real.rpow_zero, one_smul]
            · simp [hx]
          rw [heq]
          exact hwinv_cont.aestronglyMeasurable.smul hmeas
        rw [shellL2ENorm_def, shellL2ENorm_def]
        have hsmul : ENNReal.ofReal c * eLpNorm (Set.indicator (dyadicShell E ν) u) 2 volume =
            eLpNorm (c • Set.indicator (dyadicShell E ν) u) 2 volume := by
          rw [eLpNorm_const_smul, eNorm_eq_nnNorm, Real.nnNorm_of_nonneg hc_nonneg,
            ENNReal.ofReal_eq_coe_nnreal]
        rw [hsmul]
        refine eLpNorm_mono (hmeas_u.const_smul c) fun x ↦ ?_
        by_cases hx : x ∈ dyadicShell E ν
        · have hb := (japaneseBracket_bounds_on_dyadicShell s hx).1
          simp only [Pi.smul_apply, Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hc_nonneg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ w x)]
          exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
        · simp [hx]
      · rw [shellL2ENorm_def (u := fun x ↦ w x • u x),
          eLpNorm_of_not_aestronglyMeasurable hmeas]
        exact le_top
    have hhigh : shellL2ENorm ν (fun x ↦ w x • u x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ |s| * ((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u := by
      let c : ℝ := (2 : ℝ) ^ |s| * ((2 : ℝ) ^ ν) ^ s
      have hc_nonneg : 0 ≤ c := by positivity
      by_cases hmeas : AEStronglyMeasurable (Set.indicator (dyadicShell E ν) u) volume
      · have hmeas_wu :
            AEStronglyMeasurable
              (Set.indicator (dyadicShell E ν) (fun x ↦ w x • u x)) volume := by
          have heq : Set.indicator (dyadicShell E ν) (fun x ↦ w x • u x) =
              fun x ↦ w x • Set.indicator (dyadicShell E ν) u x := by
            ext x
            by_cases hx : x ∈ dyadicShell E ν <;> simp [hx]
          rw [heq]
          exact hw_cont.aestronglyMeasurable.smul hmeas
        rw [shellL2ENorm_def, shellL2ENorm_def]
        calc eLpNorm (Set.indicator (dyadicShell E ν) (fun x ↦ w x • u x)) 2 volume
            ≤ eLpNorm (c • Set.indicator (dyadicShell E ν) u) 2 volume := by
              refine eLpNorm_mono hmeas_wu fun x ↦ ?_
              by_cases hx : x ∈ dyadicShell E ν
              · have hb := (japaneseBracket_bounds_on_dyadicShell s hx).2
                simp only [Pi.smul_apply, Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg hc_nonneg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ w x)]
                exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
              · simp [hx]
          _ ≤ ‖c‖ₑ * eLpNorm (Set.indicator (dyadicShell E ν) u) 2 volume :=
              eLpNorm_const_smul_le
          _ = ENNReal.ofReal c * eLpNorm (Set.indicator (dyadicShell E ν) u) 2 volume := by
              rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg hc_nonneg, ENNReal.ofReal_eq_coe_nnreal]
      · rw [shellL2ENorm_def (u := u), eLpNorm_of_not_aestronglyMeasurable hmeas,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < c)).ne']
        exact le_top
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc] at hlow hhigh
    exact ⟨hlow, hhigh⟩
  constructor
  · intro hu
    have hu_meas : AEStronglyMeasurable u volume := by
      have h1 : AEStronglyMeasurable (fun x ↦ winv x • (w x • u x)) volume :=
        hwinv_cont.aestronglyMeasurable.smul hu.aestronglyMeasurable
      have heq : (fun x ↦ winv x • (w x • u x)) = u := by
        ext x
        rw [smul_smul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2)]
        have : -s / 2 + s / 2 = 0 := by ring
        rw [this, Real.rpow_zero, one_smul]
      rwa [heq] at h1
    have htsum_lt :
        (∑' ν : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u) ^ (2 : ℝ)) < ⊤ := by
      have hle :
          ENNReal.ofReal ((2 : ℝ) ^ (-|s|)) ^ (2 : ℝ) *
            ∑' ν : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u) ^ (2 : ℝ) ≤
          eLpNorm (fun x ↦ w x • u x) 2 volume ^ (2 : ℝ) := by
        rw [hwu_sq, ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun ν ↦ ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.rpow_le_rpow (hshell_comp ν).1 (by norm_num)
      have hwu_lt : eLpNorm (fun x ↦ w x • u x) 2 volume ^ (2 : ℝ) < ⊤ :=
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) hu.eLpNorm_lt_top.ne
      have hc_pos : ENNReal.ofReal ((2 : ℝ) ^ (-|s|)) ^ (2 : ℝ) ≠ 0 := by
        refine (ENNReal.rpow_pos ?_ ENNReal.ofReal_ne_top).ne'
        exact ENNReal.ofReal_pos.mpr (by positivity)
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hc_pos] at hle
      exact not_lt_of_ge hle hwu_lt
    refine ⟨fun R _ ↦ ?_, htsum_lt⟩
    rw [memLp_iff, ← eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.nullMeasurableSet]
    obtain ⟨N, hN⟩ := exists_nat_gt R
    have hRle : R ≤ (2 : ℝ) ^ N := by
      have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    have hball_sub : Metric.ball (0 : E) R ⊆ Metric.ball (0 : E) ((2 : ℝ) ^ N) :=
      Metric.ball_subset_ball hRle
    have hle_ball : eLpNorm (Set.indicator (Metric.ball (0 : E) R) u) 2 volume ≤
        eLpNorm (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ N)) u) 2 volume := by
      refine eLpNorm_mono (hu_meas.indicator Metric.isOpen_ball.measurableSet) fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball (0 : E) R
      · simp [hx, hball_sub hx]
      · simp [hx]
    refine lt_of_le_of_lt hle_ball (lt_of_le_of_lt (eLpNorm_ball_two_pow_le_sum N u) ?_)
    refine ENNReal.sum_lt_top.mpr fun ν _ ↦ ?_
    have hterm_lt : (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u) ^ (2 : ℝ) < ⊤ :=
      lt_of_le_of_lt (le_tsum (fun k ↦
        (ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * shellL2ENorm k u) ^ (2 : ℝ)) ν) htsum_lt
    have hmul_lt : ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hterm_lt
      exact lt_irrefl ⊤ hterm_lt
    have hw_ne : ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hw_ne] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  · rintro ⟨_, htsum⟩
    rw [memWeightedL2_iff, memLp_iff]
    have hsq_le : eLpNorm (fun x ↦ w x • u x) 2 volume ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ |s|) ^ (2 : ℝ) *
          ∑' ν : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u) ^ (2 : ℝ) := by
      rw [hwu_sq, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ν ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.rpow_le_rpow (hshell_comp ν).2 (by norm_num)
    have hsq_lt : eLpNorm (fun x ↦ w x • u x) 2 volume ^ (2 : ℝ) < ⊤ :=
      lt_of_le_of_lt hsq_le
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          htsum)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hsq_lt
    exact lt_irrefl ⊤ hsq_lt

/-! ### Smooth monotone cutoff with smooth square-root derivative -/

/-- A smooth monotone cutoff function `χ : ℝ → ℝ` equal to `1` on `(-∞, 4/3]`, equal to `0`
on `[5/3, ∞)`, with nonnegatively signed `-χ'` admitting a smooth square root. -/
def IsSmoothCutoff (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧
    (∀ t ≤ (4 : ℝ) / 3, χ t = 1) ∧
    (∀ t ≥ (5 : ℝ) / 3, χ t = 0) ∧
    (∀ t, 0 ≤ -deriv χ t) ∧
    ContDiff ℝ ∞ (fun t ↦ Real.sqrt (-deriv χ t))

/-- Unfolding equivalence for `IsSmoothCutoff`. -/
theorem isSmoothCutoff_iff (χ : ℝ → ℝ) :
    IsSmoothCutoff χ ↔
      ContDiff ℝ ∞ χ ∧
        (∀ t ≤ (4 : ℝ) / 3, χ t = 1) ∧
        (∀ t ≥ (5 : ℝ) / 3, χ t = 0) ∧
        (∀ t, 0 ≤ -deriv χ t) ∧
        ContDiff ℝ ∞ (fun t ↦ Real.sqrt (-deriv χ t)) :=
  Iff.rfl

/-- The rescaled cutoff `t ↦ χ (t / R)`. -/
noncomputable def cutoffScale (χ : ℝ → ℝ) (R t : ℝ) : ℝ := χ (t / R)

/-- The complementary rescaled cutoff `t ↦ 1 - χ (t / R)`. -/
noncomputable def cutoffCompl (χ : ℝ → ℝ) (R t : ℝ) : ℝ := 1 - χ (t / R)

/-- Pointwise evaluation of `cutoffScale`. -/
@[simp]
theorem cutoffScale_apply (χ : ℝ → ℝ) (R t : ℝ) : cutoffScale χ R t = χ (t / R) := by
  rfl

/-- Pointwise evaluation of `cutoffCompl`. -/
@[simp]
theorem cutoffCompl_apply (χ : ℝ → ℝ) (R t : ℝ) : cutoffCompl χ R t = 1 - χ (t / R) := by
  rfl

/-- The rescaled cutoff and its complement form a partition of unity. -/
theorem cutoffScale_add_cutoffCompl (χ : ℝ → ℝ) (R t : ℝ) :
    cutoffScale χ R t + cutoffCompl χ R t = 1 := by
  simp [cutoffScale_apply, cutoffCompl_apply]

/-- Every smooth cutoff satisfying `IsSmoothCutoff` is antitone. -/
theorem IsSmoothCutoff.antitone {χ : ℝ → ℝ} (hχ : IsSmoothCutoff χ) : Antitone χ := by
  refine antitone_of_deriv_nonpos (hχ.1.differentiable (by simp)) fun t ↦ ?_
  linarith [hχ.2.2.2.1 t]

/-- Every smooth cutoff satisfies `0 ≤ χ t`. -/
theorem IsSmoothCutoff.nonneg {χ : ℝ → ℝ} (hχ : IsSmoothCutoff χ) (t : ℝ) : 0 ≤ χ t := by
  rcases le_total t ((5 : ℝ) / 3) with hle | hge
  · rw [← hχ.2.2.1 ((5 : ℝ) / 3) le_rfl]
    exact hχ.antitone hle
  · rw [hχ.2.2.1 t hge]

/-- Every smooth cutoff satisfies `χ t ≤ 1`. -/
theorem IsSmoothCutoff.le_one {χ : ℝ → ℝ} (hχ : IsSmoothCutoff χ) (t : ℝ) : χ t ≤ 1 := by
  rcases le_total t ((4 : ℝ) / 3) with hle | hge
  · rw [hχ.2.1 t hle]
  · rw [← hχ.2.1 ((4 : ℝ) / 3) le_rfl]
    exact hχ.antitone hge

/-- The rescaled cutoff `cutoffScale χ R` is smooth for every `R : ℝ`. -/
theorem IsSmoothCutoff.contDiff_cutoffScale {χ : ℝ → ℝ} (hχ : IsSmoothCutoff χ) (R : ℝ) :
    ContDiff ℝ ∞ (cutoffScale χ R) :=
  hχ.1.comp (contDiff_id.div_const R)

/-- The complementary rescaled cutoff `cutoffCompl χ R` is smooth for every `R : ℝ`. -/
theorem IsSmoothCutoff.contDiff_cutoffCompl {χ : ℝ → ℝ} (hχ : IsSmoothCutoff χ) (R : ℝ) :
    ContDiff ℝ ∞ (cutoffCompl χ R) :=
  contDiff_const.sub (hχ.contDiff_cutoffScale R)

/-- For `R > 0`, `cutoffScale χ R t = 1` whenever `t ≤ (4 / 3) * R`. -/
theorem IsSmoothCutoff.cutoffScale_eq_one {χ : ℝ → ℝ} (hχ : IsSmoothCutoff χ)
    {R t : ℝ} (hR : 0 < R) (ht : t ≤ (4 : ℝ) / 3 * R) :
    cutoffScale χ R t = 1 :=
  hχ.2.1 (t / R) ((div_le_iff₀ hR).mpr ht)

/-- For `R > 0`, `cutoffScale χ R t = 0` whenever `(5 / 3) * R ≤ t`. -/
theorem IsSmoothCutoff.cutoffScale_eq_zero {χ : ℝ → ℝ} (hχ : IsSmoothCutoff χ)
    {R t : ℝ} (hR : 0 < R) (ht : (5 : ℝ) / 3 * R ≤ t) :
    cutoffScale χ R t = 0 :=
  hχ.2.2.1 (t / R) ((le_div_iff₀ hR).mpr ht)

/-- Existence of a smooth monotone cutoff function with smooth square-root negative derivative. -/
theorem exists_isSmoothCutoff : ∃ χ : ℝ → ℝ, IsSmoothCutoff χ := by
  let f : ContDiffBump ((3 : ℝ) / 2) :=
    { rIn := 1 / 12
      rOut := 1 / 8
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hf_zero_le : ∀ t ≤ (4 : ℝ) / 3, f t = 0 := by
    intro t ht
    refine f.zero_of_le_dist ?_
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  have hf_zero_ge : ∀ t ≥ (5 : ℝ) / 3, f t = 0 := by
    intro t ht
    refine f.zero_of_le_dist ?_
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  let g : ℝ → ℝ := fun t ↦ (f t) ^ 2
  have hg_smooth : ContDiff ℝ ∞ g := f.contDiff.pow 2
  have hg_cont : Continuous g := hg_smooth.continuous
  let I : ℝ := ∫ s in (4 : ℝ) / 3..(5 : ℝ) / 3, g s
  have hI_pos : 0 < I := by
    refine intervalIntegral.integral_pos (by norm_num : (4 : ℝ) / 3 < (5 : ℝ) / 3)
      hg_cont.continuousOn (fun x _ ↦ sq_nonneg (f x)) ?_
    refine ⟨(3 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hf1 : f ((3 : ℝ) / 2) = 1 :=
      f.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    simp [g, hf1]
  let χ : ℝ → ℝ := fun t ↦ 1 - (∫ s in (4 : ℝ) / 3..t, g s) / I
  have hderiv : ∀ t : ℝ, HasDerivAt χ (-g t / I) t := by
    intro t
    have hint : HasDerivAt (fun u ↦ ∫ s in (4 : ℝ) / 3..u, g s) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable _ _)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hg_cont.continuousAt
    have h1 : HasDerivAt (fun u ↦ 1 + -((∫ s in (4 : ℝ) / 3..u, g s) / I)) (-(g t / I)) t :=
      ((hint.div_const I).neg).const_add (1 : ℝ)
    have hfun : (fun u ↦ 1 + -((∫ s in (4 : ℝ) / 3..u, g s) / I)) = χ := by
      ext u
      dsimp only [χ]
      ring
    rw [hfun, ← neg_div] at h1
    exact h1
  have hderiv_eq : deriv χ = fun t ↦ -g t / I := by
    ext t
    exact (hderiv t).deriv
  have hχ_smooth : ContDiff ℝ ∞ χ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
    rw [hderiv_eq]
    exact hg_smooth.neg.div_const I
  refine ⟨χ, hχ_smooth, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hint0 : ∫ s in (4 : ℝ) / 3..t, g s = 0 := by
      have hzero : ∀ s ∈ Set.uIoc ((4 : ℝ) / 3) t, g s = 0 := by
        intro s hs
        rw [Set.uIoc_of_ge ht] at hs
        simp [g, hf_zero_le s hs.2]
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hzero),
        intervalIntegral.integral_zero]
    simp [χ, hint0]
  · intro t ht
    have hsplit : ∫ s in (4 : ℝ) / 3..t, g s =
        (∫ s in (4 : ℝ) / 3..(5 : ℝ) / 3, g s) + (∫ s in (5 : ℝ) / 3..t, g s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have hint0 : ∫ s in (5 : ℝ) / 3..t, g s = 0 := by
      have hzero : ∀ s ∈ Set.uIoc ((5 : ℝ) / 3) t, g s = 0 := by
        intro s hs
        rw [Set.uIoc_of_le ht] at hs
        simp [g, hf_zero_ge s hs.1.le]
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hzero),
        intervalIntegral.integral_zero]
    simp [χ, hsplit, hint0, I, div_self hI_pos.ne']
  · intro t
    rw [hderiv_eq]
    have hneg : -(-g t / I) = g t / I := by ring
    rw [hneg]
    exact div_nonneg (sq_nonneg _) hI_pos.le
  · have hsqrt : (fun t ↦ Real.sqrt (-deriv χ t)) = fun t ↦ f t / Real.sqrt I := by
      ext t
      rw [hderiv_eq]
      have hneg : -(-g t / I) = (f t / Real.sqrt I) ^ 2 := by
        dsimp only [g]
        rw [div_pow, Real.sq_sqrt hI_pos.le]
        ring
      rw [hneg, Real.sqrt_sq (div_nonneg f.nonneg (Real.sqrt_nonneg I))]
    rw [hsqrt]
    exact f.contDiff.div_const (Real.sqrt I)

end AgmonBesov

end
